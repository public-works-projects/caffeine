mod quantifier;

use super::{
    DEPTH_LIMIT, append, array,
    catalog::{
        ACCESSOR, CONSTRUCTOR, Catalog, RECOGNIZER, Rank, Role, STOCK_UNINTERPRETED, TESTER,
        UNINTERPRETED,
    },
    name,
    sorts::{Sort, Sorts},
    symbol, term_symbol,
};
use crate::snapshot::{declarations::logical_rank, division, mixed, real, word};
use caffeine_evidence::LIMIT;
use serde_json::Value;
use std::collections::BTreeSet;

pub(super) struct Reader<'a> {
    sorts: Sorts<'a>,
    catalog: Catalog<'a>,
    ranks: BTreeSet<Rank<'a>>,
    expanding_numeral: bool,
}

struct Term<'a> {
    text: String,
    sort: Sort<'a>,
}

struct Binder<'a> {
    name: String,
    sort: Sort<'a>,
}

impl<'a> Reader<'a> {
    pub(super) fn new(sorts: Sorts<'a>, catalog: Catalog<'a>) -> Self {
        Self {
            sorts,
            catalog,
            ranks: BTreeSet::new(),
            expanding_numeral: false,
        }
    }

    pub(super) fn assertion(&mut self, value: &'a Value) -> Result<String, String> {
        let Term { text, sort } = self.term(value, &mut Vec::new(), 0)?;
        if sort != Sort::Named("Bool") {
            return Err(format!("snapshot assertion must be Bool, found {sort}"));
        }
        Ok(text)
    }

    pub(super) fn preamble(&self) -> Result<String, String> {
        let mut output = String::new();
        if self.expanding_numeral {
            append(&mut output, &format!("{}\n", real::QUOTIENT_NOTE))?;
        }
        self.sorts.write(&mut output)?;
        self.catalog.write(&mut output)?;
        for rank in &self.ranks {
            append(&mut output, &format!("{}\n", rank.declaration()))?;
        }
        Ok(output)
    }

    fn term(
        &mut self,
        value: &'a Value,
        scope: &mut Vec<Binder<'a>>,
        depth: usize,
    ) -> Result<Term<'a>, String> {
        if depth >= DEPTH_LIMIT {
            return Err("snapshot term nesting limit exceeded".into());
        }
        let term = match array(value)? {
            [tag, head, kind, sort, args] if tag == "app" => {
                word::check_indexed_head(head)?;
                let head = name(head)?;
                let kind = kind.as_u64().ok_or("invalid snapshot declaration kind")?;
                let result = self.sorts.read(sort)?;
                let raw_args = array(args)?;
                let args = self.arguments(raw_args, scope, depth + 1)?;
                self.application(head, kind, result, args)?
            }
            [tag, index, sort] if tag == "var" => self.variable(index, sort, scope)?,
            [tag, binders, body, meta] if tag == "forall" || tag == "exists" => self.quantifier(
                if tag == "forall" { "forall" } else { "exists" },
                [binders, body, meta],
                scope,
                depth + 1,
            )?,
            _ => return Err("unsupported or malformed raw snapshot node".into()),
        };
        if term.text.len() > LIMIT {
            return Err("parametric snapshot expression exceeds the observation limit".into());
        }
        Ok(term)
    }

    fn arguments(
        &mut self,
        values: &'a [Value],
        scope: &mut Vec<Binder<'a>>,
        depth: usize,
    ) -> Result<Vec<Term<'a>>, String> {
        let mut arguments = Vec::new();
        let mut length = 0;
        for value in values {
            let argument = self.term(value, scope, depth)?;
            length += argument.text.len();
            if length > LIMIT {
                return Err("parametric snapshot arguments exceed the observation limit".into());
            }
            arguments.push(argument);
        }
        Ok(arguments)
    }

    fn variable(
        &mut self,
        index: &Value,
        sort: &'a Value,
        scope: &[Binder<'a>],
    ) -> Result<Term<'a>, String> {
        let index = index
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid snapshot binder index")?;
        let sort = self.sorts.read(sort)?;
        let binder = scope
            .iter()
            .rev()
            .nth(index)
            .ok_or("unbound snapshot variable")?;
        if binder.sort != sort {
            return Err("snapshot variable sort does not match its binder".into());
        }
        Ok(Term {
            text: binder.name.clone(),
            sort,
        })
    }

    fn application(
        &mut self,
        head: &'a str,
        kind: u64,
        result: Sort<'a>,
        args: Vec<Term<'a>>,
    ) -> Result<Term<'a>, String> {
        let (args, inputs): (Vec<_>, Vec<_>) = args.into_iter().map(|a| (a.text, a.sort)).unzip();
        let role = match kind {
            UNINTERPRETED | STOCK_UNINTERPRETED => Role::Function,
            CONSTRUCTOR => Role::Constructor,
            ACCESSOR => Role::Selector,
            RECOGNIZER | TESTER => Role::Tester(kind),
            _ => {
                return logical(
                    head,
                    kind,
                    &inputs,
                    &args,
                    result,
                    &mut self.expanding_numeral,
                );
            }
        };
        mixed::check_declared_name(head)?;
        word::check_declared_name(head)?;
        real::check_declared_name(
            head,
            result == Sort::Named("Real") || inputs.contains(&Sort::Named("Real")),
        )?;
        let rank = Rank {
            name: head,
            role,
            inputs,
            result: result.clone(),
        };
        if role != Role::Function {
            self.catalog.datatype_role(&rank)?;
        }
        let text = rank.application(&args);
        self.ranks.insert(rank);
        Ok(Term { text, sort: result })
    }
}

fn logical<'a>(
    head: &str,
    kind: u64,
    inputs: &[Sort<'a>],
    args: &[String],
    result: Sort<'a>,
    expanding_numeral: &mut bool,
) -> Result<Term<'a>, String> {
    let head = crate::snapshot::interpreted_head(head, kind)?;
    if let Some(literal) = word::captured_literal(head, kind, result.word(), args.len())? {
        return Ok(Term {
            text: literal.source(),
            sort: result,
        });
    }
    if let Some(rank) = word::captured(head, kind)? {
        rank.check_result(
            inputs.iter().map(Sort::word),
            result.word(),
            result == Sort::Named("Bool"),
        )?;
        let text = format!("{}({})", rank.surface, args.join(", "));
        return Ok(Term { text, sort: result });
    }
    real::require_kind(
        head,
        kind,
        result == Sort::Named("Real") || inputs.contains(&Sort::Named("Real")),
    )?;
    let sort = result.to_string();
    let inputs = inputs.iter().map(ToString::to_string).collect::<Vec<_>>();
    if let Some(special) = real::special(head, kind, &sort, &inputs)? {
        let text = if special == real::QUOTIENT {
            format!("{}({})", real::SURFACE_QUOTIENT, args.join(", "))
        } else {
            let (text, expands) = real::surface(&special).ok_or("invalid captured Real numeral")?;
            *expanding_numeral |= expands;
            text
        };
        return Ok(Term { text, sort: result });
    }
    let division = division::captured(head, kind)?.and_then(division::surface);
    if let Some(rank) = mixed::captured(head, kind)? {
        rank.check(&inputs, &sort)?;
        let text = format!("{}({})", rank.surface, args.join(", "));
        return Ok(Term { text, sort: result });
    }
    if !logical_rank(head, &inputs, &sort)? {
        return Err(format!(
            "unsupported interpreted snapshot symbol '{head}' of kind {kind}"
        ));
    }
    if let Some(operator) = division {
        let text = format!("{operator}({})", args.join(", "));
        return Ok(Term { text, sort: result });
    }
    let text = match (head, args) {
        ("not", [value]) => format!("not {value}"),
        ("ite", [guard, yes, no]) => format!("(if {guard} then {yes} else {no})"),
        (head, []) => head.into(),
        (head, args) => {
            let operator = if head == "=>" { "implies" } else { head };
            format!("({})", args.join(&format!(" {operator} ")))
        }
    };
    Ok(Term { text, sort: result })
}
