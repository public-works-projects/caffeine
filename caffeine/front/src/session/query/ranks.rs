use super::{BTreeSet, Decl, DeclKind, Obligation, Query, Write, symbol};
use crate::session::encode::{Scheme, sort_smt, sort_source};
use caffeine_kernel::syntax::Applied;

impl Query {
    pub(super) fn copied_declarations(&mut self, declarations: &[Decl]) {
        // The captured text keeps the parser's source declaration order.
        // SMT re-entry may emit those declarations in a different order.
        self.declaration_origins.extend(
            declarations
                .iter()
                .filter_map(declaration_origin)
                .map(|origin| format!("Copied declaration · {origin}")),
        );
    }

    fn display_declaration(&mut self, line: String, origin: String) {
        writeln!(self.display, "{line}").unwrap();
        self.declaration_origins.push(origin);
    }

    pub(super) fn declarations(
        &mut self,
        prefix: &[Decl],
        goal: &Obligation,
    ) -> Result<(), String> {
        for decl in prefix {
            if matches!(decl.kind, DeclKind::Data(_) | DeclKind::Sort)
                && matches!(
                    decl.name.as_str(),
                    "Real"
                        | "String"
                        | "Array"
                        | "Seq"
                        | "RegEx"
                        | "BitVec"
                        | "FloatingPoint"
                        | "RoundingMode"
                )
            {
                return Err(format!(
                    "Sort '{}' conflicts with a built-in Z3 sort. Rename it for discovery.",
                    decl.name
                ));
            }
            if matches!(decl.kind, DeclKind::Sort)
                && let Some(origin) = declaration_origin(decl)
            {
                writeln!(self.script, "(declare-sort {} 0)", symbol(&decl.name)).unwrap();
                self.display_declaration(format!("sort {}", decl.name), origin);
            }
        }
        self.datatypes(prefix)?;
        for decl in prefix {
            if matches!(decl.kind, DeclKind::Function(..) | DeclKind::Def(..))
                && let Some(origin) = declaration_origin(decl)
            {
                let (args, out) = goal
                    .signatures
                    .get(&decl.name)
                    .ok_or_else(|| format!("Missing checked rank for '{}'", decl.name))?;
                self.signature(decl, args, out, origin)?;
                if matches!(decl.kind, DeclKind::Def(..)) {
                    self.definitions.insert(decl.name.clone());
                }
            }
        }
        Ok(())
    }

    fn datatypes(&mut self, prefix: &[Decl]) -> Result<(), String> {
        let sorts: BTreeSet<_> = prefix
            .iter()
            .filter(|decl| matches!(decl.kind, DeclKind::Sort | DeclKind::Data(_)))
            .map(|decl| decl.name.as_str())
            .chain(["Bool", "Int"])
            .collect();
        let mut heads = Vec::new();
        let mut bodies = Vec::new();
        for decl in prefix {
            if let DeclKind::Data(constructors) = &decl.kind
                && let Some(origin) = declaration_origin(decl)
            {
                let name = &decl.name;
                if !decl.sort_params.is_empty() {
                    return Err(format!(
                        "Parameterized datatype '{name}' is unsupported in queries"
                    ));
                }
                for field in constructors.iter().flat_map(|c| &c.fields) {
                    if !sorts.contains(field.as_str()) {
                        return Err(format!(
                            "Datatype '{name}' requires sort '{field}' in the query"
                        ));
                    }
                }
                heads.push(format!("({} 0)", symbol(name)));
                let body = constructors.iter().map(constructor_smt).collect::<Vec<_>>();
                bodies.push(format!("({})", body.join(" ")));
                let display = constructors
                    .iter()
                    .map(constructor_source)
                    .collect::<Vec<_>>();
                self.display_declaration(format!("data {name} = {}", display.join(" | ")), origin);
            }
        }
        if !heads.is_empty() {
            writeln!(
                self.script,
                "(declare-datatypes ({}) ({}))",
                heads.join(" "),
                bodies.join(" ")
            )
            .unwrap();
        }
        Ok(())
    }

    fn signature(
        &mut self,
        decl: &Decl,
        args: &[String],
        out: &str,
        origin: String,
    ) -> Result<(), String> {
        let sorts = if decl.sort_params.is_empty() {
            Default::default()
        } else {
            if !matches!(decl.kind, DeclKind::Function(..)) {
                return Err(format!(
                    "Parameterized definition '{}' is unsupported in queries",
                    decl.name
                ));
            }
            let rank = Scheme::new(&decl.name, &decl.sort_params, args, out)?;
            self.schemes.insert(decl.name.clone(), rank);
            self.sort_variables(&decl.sort_params)
        };
        let domain = args
            .iter()
            .map(|a| sort_smt(a, &sorts))
            .collect::<Vec<_>>()
            .join(" ");
        let display_sorts = self.source_sort_variables(&decl.sort_params, []);
        let display_params = decl
            .sort_params
            .iter()
            .map(|formal| display_sorts[formal].clone())
            .collect::<Vec<_>>();
        let f = Applied::key(&decl.name, &display_params);
        let out_display = sort_source(out, &display_sorts);
        let args_display = args
            .iter()
            .map(|arg| sort_source(arg, &display_sorts))
            .collect::<Vec<_>>()
            .join(", ");
        let rank = if args.is_empty() {
            format!("constant {f}: {out_display}")
        } else if out == "Bool" {
            format!("predicate {f}({args_display})")
        } else {
            format!("function {f}({args_display}) -> {out_display}")
        };
        self.display_declaration(rank, origin);
        writeln!(
            self.script,
            "(declare-fun {} ({domain}) {})",
            symbol(&decl.name),
            sort_smt(out, &sorts)
        )
        .unwrap();
        Ok(())
    }

    pub(super) fn locals(&mut self, goal: &Obligation, order: &[&str]) {
        let mut seen = BTreeSet::new();
        for n in order
            .iter()
            .copied()
            .chain(goal.locals.keys().map(String::as_str))
        {
            if let Some(sort) = goal.locals.get(n)
                && seen.insert(n)
            {
                writeln!(
                    self.script,
                    "(declare-const {} {})",
                    symbol(n),
                    sort_smt(sort, &self.rigids)
                )
                .unwrap();
                self.display_declaration(
                    format!("constant {n}: {sort}"),
                    format!("Local {n} of sort {sort}"),
                );
            }
        }
    }
}

fn declaration_origin(decl: &Decl) -> Option<String> {
    let name = &decl.name;
    match decl.kind {
        DeclKind::Sort if !matches!(name.as_str(), "Bool" | "Int") => Some(format!("Sort {name}")),
        DeclKind::Data(_) => Some(format!("Datatype of sort {name}")),
        DeclKind::Function(..) | DeclKind::Def(..) if !name.starts_with('$') => {
            Some(format!("Signature of {name}"))
        }
        _ => None,
    }
}

fn constructor_smt(ctor: &caffeine_kernel::syntax::Constructor) -> String {
    let name = symbol(&ctor.name);
    let mut body = format!("({name}");
    // This namespace cannot collide with any Caffeine declaration.
    for (index, sort) in ctor.fields.iter().enumerate() {
        write!(
            body,
            " (|$caffeine.field.{}.{index}| {})",
            ctor.name,
            symbol(sort)
        )
        .unwrap();
    }
    body.push(')');
    body
}

fn constructor_source(ctor: &caffeine_kernel::syntax::Constructor) -> String {
    if ctor.fields.is_empty() {
        ctor.name.clone()
    } else {
        format!("{}({})", ctor.name, ctor.fields.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use caffeine_kernel::syntax::{Constructor, Pos};

    fn data(name: &str, constructors: &[(&str, &[&str])]) -> Decl {
        let constructors = constructors
            .iter()
            .map(|(name, fields)| Constructor {
                name: (*name).into(),
                fields: fields.iter().map(|s| (*s).into()).collect(),
            })
            .collect();
        Decl {
            sort_params: Vec::new(),
            pos: Pos::default(),
            name: name.into(),
            kind: DeclKind::Data(constructors),
        }
    }

    #[test]
    fn datatype_heads_precede_mutual_and_recursive_fields() {
        let types = [
            data("Tree", &[("Leaf", &[]), ("Node", &["Forest"])]),
            data("Forest", &[("Nil", &[]), ("Cons", &["Tree", "Forest"])]),
        ];
        let mut query = Query::default();
        query.datatypes(&types).unwrap();
        assert_eq!(
            query.script,
            concat!(
                "(declare-datatypes ((Tree 0) (Forest 0)) ",
                "(((Leaf) (Node (|$caffeine.field.Node.0| Forest))) ",
                "((Nil) (Cons (|$caffeine.field.Cons.0| Tree) (|$caffeine.field.Cons.1| Forest)))))\n",
            )
        );
        assert_eq!(
            query.display,
            "data Tree = Leaf | Node(Forest)\ndata Forest = Nil | Cons(Tree, Forest)\n"
        );
    }

    #[test]
    fn missing_field_sort_rejects_the_incomplete_query() {
        let mut query = Query::default();
        let err = query
            .datatypes(&[data("Tree", &[("Leaf", &["Value"])])])
            .unwrap_err();
        assert!(err.contains("requires sort 'Value'"));
        assert!(query.script.is_empty());
    }
}
