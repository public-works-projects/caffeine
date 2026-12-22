use super::{BTreeSet, Decl, DeclKind, Obligation, Query, Write, symbol};

impl Query {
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
            if decl.name != "Int" && matches!(decl.kind, DeclKind::Sort) {
                writeln!(self.script, "(declare-sort {} 0)", symbol(&decl.name)).unwrap();
                writeln!(self.display, "sort {}", decl.name).unwrap();
            }
        }
        self.datatypes(prefix)?;
        for decl in prefix {
            if !decl.name.starts_with('$')
                && matches!(decl.kind, DeclKind::Function(..) | DeclKind::Def(..))
            {
                let (args, out) = &goal.signatures[&decl.name];
                self.signature(&decl.name, args, out);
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
            if let DeclKind::Data(constructors) = &decl.kind {
                let name = &decl.name;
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
                writeln!(self.display, "data {name} = {}", display.join(" | ")).unwrap();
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

    fn signature(&mut self, f: &str, args: &[String], out: &str) {
        let domain = args.iter().map(|a| symbol(a)).collect::<Vec<_>>().join(" ");
        let rank = if args.is_empty() {
            format!("constant {f}: {out}")
        } else if out == "Bool" {
            format!("predicate {f}({})", args.join(", "))
        } else {
            format!("function {f}({}) -> {out}", args.join(", "))
        };
        writeln!(self.display, "{rank}").unwrap();
        writeln!(
            self.script,
            "(declare-fun {} ({domain}) {})",
            symbol(f),
            symbol(out)
        )
        .unwrap();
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
                    symbol(sort)
                )
                .unwrap();
                writeln!(self.display, "constant {n}: {sort}").unwrap();
            }
        }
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
