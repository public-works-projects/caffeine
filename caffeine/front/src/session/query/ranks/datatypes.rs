//! R-SORT-02. Emit native datatype families in dependency order. A
//! nested occurrence can refer through a separately declared family.
use super::{
    BTreeSet, Decl, DeclKind, Query, Scheme, Write, declaration_origin, query_source_name,
    sort_smt, sort_source, symbol,
};
use crate::session::encode::{SortNames, term_symbol};
use caffeine_kernel::{
    components,
    syntax::{Applied, Constructor},
};
use std::collections::BTreeMap;

struct Family<'a> {
    decl: &'a Decl,
    constructors: &'a [Constructor],
}

impl Family<'_> {
    fn fields(&self) -> impl Iterator<Item = &str> {
        self.constructors
            .iter()
            .flat_map(|ctor| ctor.fields.iter().map(String::as_str))
    }

    fn native(&self) -> (String, String) {
        let decl = self.decl;
        let names: SortNames = decl
            .sort_params
            .iter()
            .enumerate()
            .map(|(i, formal)| (formal.clone(), format!("$caffeine.data.{i}")))
            .collect();
        let head = format!("({} {})", symbol(&decl.name), names.len());
        let body = self
            .constructors
            .iter()
            .map(|ctor| constructor_smt(ctor, &names))
            .collect::<Vec<_>>();
        let mut body = format!("({})", body.join(" "));
        if !names.is_empty() {
            let parameters = decl
                .sort_params
                .iter()
                .map(|formal| names[formal].as_str())
                .collect::<Vec<_>>()
                .join(" ");
            body = format!("(par ({parameters}) {body})");
        }
        (head, body)
    }
}

impl Query {
    pub(in crate::session::query) fn datatypes(&mut self, prefix: &[Decl]) -> Result<(), String> {
        let families = prefix
            .iter()
            .filter_map(|decl| match &decl.kind {
                DeclKind::Data(constructors) => Some(Family { decl, constructors }),
                _ => None,
            })
            .collect::<Vec<_>>();
        for group in groups(prefix, &families)? {
            let members = group
                .iter()
                .map(|&index| &families[index])
                .collect::<Vec<_>>();
            validate_nesting(&members)?;
            let (heads, bodies) = members
                .iter()
                .map(|family| family.native())
                .unzip::<_, _, Vec<_>, Vec<_>>();
            writeln!(
                self.script,
                "(declare-datatypes ({}) ({}))",
                heads.join(" "),
                bodies.join(" ")
            )
            .unwrap();
        }
        for family in families {
            self.show_family(&family)?;
        }
        Ok(())
    }

    fn show_family(&mut self, family: &Family<'_>) -> Result<(), String> {
        let decl = family.decl;
        if self.source_document && self.ordering_prelude && decl.name == "Ordering" {
            return Ok(());
        }
        let names = self.source_sort_variables(&decl.sort_params, []);
        let range = Applied::key(&decl.name, &decl.sort_params);
        if !decl.sort_params.is_empty() {
            for ctor in family.constructors {
                let rank = Scheme::new(&ctor.name, &decl.sort_params, &ctor.fields, &range)?;
                self.schemes.insert(ctor.name.clone(), rank);
            }
        }
        let name = sort_source(&range, &names);
        let body = family
            .constructors
            .iter()
            .map(|ctor| constructor_source(ctor, &names, !self.source_document))
            .collect::<Vec<_>>();
        let origin = declaration_origin(decl).expect("datatype origin");
        self.display_declaration(format!("data {name} = {}", body.join(" | ")), origin);
        Ok(())
    }
}

fn groups(prefix: &[Decl], families: &[Family<'_>]) -> Result<Vec<Vec<usize>>, String> {
    let mut sorts = BTreeMap::from([("Bool", (0, None)), ("Int", (0, None))]);
    for decl in prefix {
        if matches!(decl.kind, DeclKind::Sort) {
            sorts.insert(&decl.name, (0, None));
        }
    }
    for (index, family) in families.iter().enumerate() {
        let decl = family.decl;
        sorts.insert(&decl.name, (decl.sort_params.len(), Some(index)));
    }
    let mut graph = Vec::with_capacity(families.len());
    for family in families {
        let mut edges = BTreeSet::new();
        for field in family.fields() {
            field_dependencies(field, family.decl, &sorts, &mut edges)?;
        }
        graph.push(edges.into_iter().collect());
    }
    Ok(components(&graph))
}

fn field_dependencies(
    field: &str,
    decl: &Decl,
    sorts: &BTreeMap<&str, (usize, Option<usize>)>,
    edges: &mut BTreeSet<usize>,
) -> Result<(), String> {
    if decl.sort_params.iter().any(|formal| formal == field) {
        return Ok(());
    }
    let name = &decl.name;
    let applied = Applied::parse(field)
        .ok_or_else(|| format!("Invalid field sort '{field}' in datatype '{name}'"))?;
    let (arity, index) = sorts
        .get(applied.head)
        .ok_or_else(|| format!("Datatype '{name}' requires sort '{field}' in the query"))?;
    if *arity != applied.args.len() {
        return Err(format!(
            "Wrong sort arity for field '{field}' in datatype '{name}'"
        ));
    }
    edges.extend(index);
    for arg in applied.args {
        field_dependencies(arg, decl, sorts, edges)?;
    }
    Ok(())
}

fn mentions(names: &BTreeSet<&str>, sort: &str, formals: &[String]) -> bool {
    if formals.iter().any(|formal| formal == sort) {
        return false;
    }
    Applied::parse(sort).is_some_and(|sort| {
        names.contains(sort.head) || sort.args.iter().any(|arg| mentions(names, arg, formals))
    })
}

fn validate_nesting(members: &[&Family<'_>]) -> Result<(), String> {
    let names: BTreeSet<_> = members
        .iter()
        .map(|family| family.decl.name.as_str())
        .collect();
    for family in members {
        for field in family.fields() {
            let sort = Applied::parse(field).expect("validated datatype field");
            let nested = sort
                .args
                .iter()
                .any(|arg| mentions(&names, arg, &family.decl.sort_params));
            // [BarrettEtAlSMTLIB27] §4.2.3 excludes same-component
            // occurrences below a field's top sort. Z3 accepts the
            // checked concrete single-sort extension through an already
            // declared unary family, as exercised by R-SORT-02.
            let concrete = members.len() == 1
                && family.decl.sort_params.is_empty()
                && !names.contains(sort.head)
                && sort.args == [family.decl.name.as_str()];
            if nested && !concrete {
                return Err(format!(
                    "Unsupported recursive datatype nesting in field '{field}'"
                ));
            }
        }
    }
    Ok(())
}

fn constructor_smt(ctor: &Constructor, names: &SortNames) -> String {
    let name = term_symbol(&ctor.name);
    let mut result = format!("({name}");
    for (index, sort) in ctor.fields.iter().enumerate() {
        write!(
            result,
            " (|$caffeine.field.{}.{index}| {})",
            ctor.name,
            sort_smt(sort, names)
        )
        .unwrap();
    }
    result.push(')');
    result
}

fn constructor_source(ctor: &Constructor, names: &SortNames, anonymous: bool) -> String {
    let name = query_source_name(&ctor.name, anonymous);
    if ctor.fields.is_empty() {
        return name;
    }
    let fields = ctor
        .fields
        .iter()
        .map(|sort| sort_source(sort, names))
        .collect::<Vec<_>>();
    format!("{name}({})", fields.join(", "))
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

    #[test]
    fn applied_sort_dependencies_keep_closed_families_separate() {
        let mut list = data("List", &[("Nil", &[]), ("Cons", &["A", "List[A]"])]);
        list.sort_params.push("A".into());
        let tree = data("Tree", &[("Node", &["List[Tree]"])]);
        let mut query = Query::default();
        query.datatypes(&[tree, list]).unwrap();
        assert!(query.script.starts_with("(declare-datatypes ((List 1))"));
        assert!(query.script.contains("\n(declare-datatypes ((Tree 0))"));
        assert!(query.display.starts_with("data Tree = Node(List[Tree])\n"));
        assert_eq!(
            query.schemes.specialize("Nil[Tree]").unwrap(),
            Some((vec![], "List[Tree]".into()))
        );
        assert_eq!(
            query.schemes.specialize("Cons[List[Int]]").unwrap(),
            Some((
                vec!["List[Int]".into(), "List[List[Int]]".into()],
                "List[List[Int]]".into()
            ))
        );
    }

    #[test]
    fn rejects_unknown_actual_and_same_component_nesting() {
        let mut list = data("List", &[("Nil", &[]), ("Cons", &["A", "List[A]"])]);
        list.sort_params.push("A".into());
        let invalid = data("Missing", &[("Node", &["List[Unknown]"])]);
        let failure = Query::default()
            .datatypes(&[list.clone(), invalid])
            .unwrap_err();
        assert!(failure.contains("requires sort 'Unknown'"));

        let left = data("Left", &[("L", &["List[Right]"]), ("L0", &[])]);
        let right = data("Right", &[("R", &["Left"]), ("R0", &[])]);
        let failure = Query::default()
            .datatypes(&[list, left, right])
            .unwrap_err();
        assert!(failure.contains("Unsupported recursive datatype nesting"));
    }
}
