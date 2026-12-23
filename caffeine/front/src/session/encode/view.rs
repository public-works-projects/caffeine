use super::{
    SortView, query_source_name,
    scalar::{RealLiteral, operator},
    sort_smt, sort_source, symbol, term_symbol,
};
use std::fmt::Write;

pub(super) struct Text {
    pub(super) smt: String,
    pub(super) caffeine: String,
}

impl Text {
    pub(super) fn name(name: &str) -> Self {
        Self {
            smt: term_symbol(name),
            caffeine: name.strip_prefix("$int.").unwrap_or(name).into(),
        }
    }

    pub(super) fn query_name(name: &str, anonymous: bool) -> Self {
        let mut text = Self::name(name);
        if anonymous && text.caffeine == name {
            text.caffeine = query_source_name(name, anonymous);
        }
        text
    }

    pub(super) fn application(name: &str, args: &[Self], anonymous: bool) -> Result<Self, String> {
        if name.starts_with("$word.") {
            return super::word::application(name, args);
        }
        if name.starts_with("$scalar.") {
            return Err(format!("Missing checked arithmetic rank for '{name}'"));
        }
        if name.starts_with("$mixed.") {
            let conversion = crate::parser::mixed::rank(name)
                .ok_or_else(|| format!("Unknown checked conversion '{name}'"))?;
            let [arg] = args else {
                return Err(format!("Invalid checked conversion arity for '{name}'"));
            };
            return Ok(Self {
                smt: format!("({} {})", conversion.native, arg.smt),
                caffeine: format!("{}({})", conversion.source, arg.caffeine),
            });
        }
        if name.starts_with("$real.") {
            if args.is_empty()
                && let Some(literal) = RealLiteral::parse(name)
            {
                return Ok(Self::real_literal(literal));
            }
            if args.len() != 2 || operator(name).is_none() {
                return Err(format!("Invalid checked Real application '{name}'"));
            }
        }
        if args.is_empty() {
            return Ok(Self::query_name(name, anonymous));
        }
        let conditional = name == "$ite" || name.starts_with("$ite.");
        if conditional && let [guard, yes, no] = args {
            return Ok(Self::conditional(guard, yes, no));
        }
        let op = if conditional {
            "ite".into()
        } else {
            term_symbol(name)
        };
        let smt = format!("({op} {})", join(args, " ", |x| &x.smt));
        let caffeine = match args {
            [left, right] if operator(name).is_some() => {
                format!("({} {op} {})", left.caffeine, right.caffeine)
            }
            _ => format!(
                "{}({})",
                query_source_name(name, anonymous),
                join(args, ", ", |x| &x.caffeine)
            ),
        };
        Ok(Self { smt, caffeine })
    }

    pub(super) fn conditional(guard: &Self, yes: &Self, no: &Self) -> Self {
        Self {
            smt: format!("(ite {} {} {})", guard.smt, yes.smt, no.smt),
            caffeine: format!(
                "(if {} then {} else {})",
                guard.caffeine, yes.caffeine, no.caffeine
            ),
        }
    }

    pub(super) fn euclidean(rank: &str, left: &Self, right: &Self) -> Self {
        let native = term_symbol(rank);
        let source = caffeine_kernel::syntax::division::name(rank).expect("Euclidean rank");
        Self::binary_call(source, &native, left, right)
    }

    pub(super) fn binary_call(source: &str, native: &str, left: &Self, right: &Self) -> Self {
        Self {
            smt: format!("({native} {} {})", left.smt, right.smt),
            caffeine: format!("{source}({}, {})", left.caffeine, right.caffeine),
        }
    }

    pub(super) fn real_literal(literal: RealLiteral<'_>) -> Self {
        Self {
            smt: literal.smt(),
            caffeine: literal.source(),
        }
    }

    pub(super) fn specialized(name: &str, head: &str, args: &[Self]) -> Self {
        if args.is_empty() {
            return Self {
                smt: head.into(),
                caffeine: name.into(),
            };
        }
        Self {
            smt: format!("({head} {})", join(args, " ", |x| &x.smt)),
            caffeine: format!("{name}({})", join(args, ", ", |x| &x.caffeine)),
        }
    }

    pub(super) fn infix(operator: &str, display: &str, left: &Self, right: &Self) -> Self {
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
        view: &SortView<'_>,
    ) -> Self {
        let Self { mut smt, caffeine } = self;
        let mut metadata = String::new();
        if let Some(label) = label {
            let mut attrs = String::new();
            if view.metadata {
                if label == "$caffeine.anonymous" {
                    write!(metadata, " @qid(\"{label}\")").unwrap();
                } else {
                    write!(metadata, " @qid({label})").unwrap();
                }
            }
            for group in groups {
                write!(attrs, " :pattern ({})", join(group, " ", |x| &x.smt)).unwrap();
                if view.metadata {
                    write!(
                        metadata,
                        " @trigger({})",
                        join(group, ", ", |x| &x.caffeine)
                    )
                    .unwrap();
                }
            }
            smt = format!("(! {smt}{attrs} :qid {})", symbol(label));
        }
        let smt_binders = binders
            .iter()
            .map(|(name, sort)| format!("({} {})", term_symbol(name), sort_smt(sort, view.native)))
            .collect::<Vec<_>>()
            .join(" ");
        let caf_binders = binders
            .iter()
            .map(|(name, sort)| {
                let shown = query_source_name(name, view.metadata);
                format!("{shown}: {}", sort_source(sort, view.source))
            })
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
