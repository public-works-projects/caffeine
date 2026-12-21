use super::symbol;
use std::fmt::Write;

pub(super) struct Text {
    pub(super) smt: String,
    pub(super) caffeine: String,
}

pub(super) fn int_operator(name: &str) -> Option<&'static str> {
    match name {
        "$int.add" => Some("+"),
        "$int.mul" => Some("*"),
        "$int.lt" => Some("<"),
        "$int.gt" => Some(">"),
        "$int.le" => Some("<="),
        "$int.ge" => Some(">="),
        _ => None,
    }
}

impl Text {
    pub(super) fn name(name: &str) -> Self {
        Self {
            smt: symbol(name),
            caffeine: name.strip_prefix("$int.").unwrap_or(name).into(),
        }
    }

    pub(super) fn application(name: &str, args: &[Self]) -> Self {
        if args.is_empty() {
            return Self::name(name);
        }
        let conditional = name == "$ite" || name.starts_with("$ite.");
        let op = if conditional {
            "ite".into()
        } else {
            symbol(name)
        };
        let smt = format!("({op} {})", join(args, " ", |x| &x.smt));
        let caffeine = match args {
            [guard, yes, no] if conditional => format!(
                "(if {} then {} else {})",
                guard.caffeine, yes.caffeine, no.caffeine
            ),
            [left, right] if int_operator(name).is_some() => {
                format!("({} {op} {})", left.caffeine, right.caffeine)
            }
            _ => format!("{name}({})", join(args, ", ", |x| &x.caffeine)),
        };
        Self { smt, caffeine }
    }

    pub(super) fn infix(operator: &str, display: &str, left: Self, right: Self) -> Self {
        Self {
            smt: format!("({operator} {} {})", left.smt, right.smt),
            caffeine: format!("({} {display} {})", left.caffeine, right.caffeine),
        }
    }

    pub(super) fn negate(self) -> Self {
        Self {
            smt: format!("(not {})", self.smt),
            caffeine: format!("(not {})", self.caffeine),
        }
    }

    pub(super) fn forall(
        self,
        binders: &[(String, &str)],
        label: Option<&str>,
        groups: &[Vec<Self>],
    ) -> Self {
        let Self { mut smt, caffeine } = self;
        let mut metadata = String::new();
        if let Some(label) = label {
            let mut attrs = String::new();
            write!(metadata, " @qid({label})").unwrap();
            for group in groups {
                write!(attrs, " :pattern ({})", join(group, " ", |x| &x.smt)).unwrap();
                write!(
                    metadata,
                    " @trigger({})",
                    join(group, ", ", |x| &x.caffeine)
                )
                .unwrap();
            }
            smt = format!("(! {smt}{attrs} :qid {})", symbol(label));
        }
        let smt_binders = binders
            .iter()
            .map(|(name, sort)| format!("({} {})", symbol(name), symbol(sort)))
            .collect::<Vec<_>>()
            .join(" ");
        let caf_binders = binders
            .iter()
            .map(|(name, sort)| format!("{name}: {sort}"))
            .collect::<Vec<_>>()
            .join(", ");
        Self {
            smt: format!("(forall ({smt_binders}) {smt})"),
            caffeine: format!("(forall {caf_binders}{metadata}. {caffeine})"),
        }
    }
}

fn join(args: &[Text], separator: &str, pick: impl Fn(&Text) -> &str) -> String {
    args.iter().map(pick).collect::<Vec<_>>().join(separator)
}
