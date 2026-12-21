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
            self.declare(decl, goal);
        }
        Ok(())
    }

    fn declare(&mut self, d: &Decl, goal: &Obligation) {
        let name = &d.name;
        if name == "Int" || name.starts_with('$') {
            return;
        }
        match &d.kind {
            DeclKind::Sort | DeclKind::Data(_) => {
                writeln!(self.script, "(declare-sort {} 0)", symbol(name)).unwrap();
                writeln!(self.display, "sort {name}").unwrap();
                if let DeclKind::Data(ctors) = &d.kind {
                    self.warnings.push(format!(
                        "Z3 sees {name} as an uninterpreted sort and its constructors as functions."
                    ));
                    for c in ctors {
                        self.signature(&c.name, &c.fields, name);
                    }
                }
            }
            DeclKind::Function(..) | DeclKind::Def(..) => {
                let (args, out) = &goal.signatures[name];
                self.signature(name, args, out);
                if matches!(d.kind, DeclKind::Def(..)) {
                    self.definitions.insert(name.clone());
                }
            }
            _ => {}
        }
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
