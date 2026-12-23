//! Encode a checked obligation, retaining source binders where capture permits.
mod division;
pub(super) mod scalar;
mod sorts;
mod view;
mod word;

use self::division::Division;
use self::view::Text;
use super::pattern::Prepared;
use caffeine_kernel::syntax::{Expr, Param};
pub(super) use sorts::{Ranks, Scheme, SortNames, SortView, sort_smt, sort_source};
use std::collections::{BTreeMap, BTreeSet};

// [BarrettEtAlSMTLIB27] Barrett, Fontaine and Tinelli, The SMT-LIB
// Standard 2.7 (2026), §3.1. Quoting preserves symbol identity. Use SMT
// term names outside the source identifier grammar. Sorts and QIDs are separate.
fn native_term(name: &str) -> &str {
    match name {
        "div" => "$caffeine.user.div",
        "mod" => "$caffeine.user.mod",
        "to_real" => "$caffeine.user.to_real",
        "to_int" => "$caffeine.user.to_int",
        "is_int" => "$caffeine.user.is_int",
        _ => caffeine_discovery::snapshot::word_solver_alias(name).unwrap_or(name),
    }
}

pub(super) fn requires_alias(name: &str) -> bool {
    native_term(name) != name
}

pub(super) fn source_term(name: &str) -> &str {
    match name {
        "$caffeine.user.div" => "div",
        "$caffeine.user.mod" => "mod",
        "$caffeine.user.to_real" => "to_real",
        "$caffeine.user.to_int" => "to_int",
        "$caffeine.user.is_int" => "is_int",
        _ => caffeine_discovery::snapshot::word_surface_alias(name).unwrap_or(name),
    }
}

pub(super) fn term_symbol(name: &str) -> String {
    symbol(native_term(name))
}

pub(super) fn query_source_name(name: &str, anonymous: bool) -> String {
    if anonymous && let Some(alias) = caffeine_discovery::snapshot::ordering_query_alias(name) {
        return alias;
    }
    name.into()
}

pub(super) fn symbol(s: &str) -> String {
    if let Some(op) = scalar::operator(s) {
        return op.into();
    }
    if let Some(numeral) = s.strip_prefix("$int.") {
        // The worker's scanner recognizes signed atoms. A unary minus
        // application would change the numeral's shape in the parsed capture.
        return numeral.into();
    }
    if s.is_ascii() && !matches!(s, "let" | "as" | "par" | "match" | "_" | "!") {
        s.into()
    } else {
        format!("|{s}|")
    }
}

pub fn binders(formula: &Expr) -> Vec<Param> {
    let mut names = Vec::new();
    let mut pending = vec![formula];
    while let Some(body) = pending.pop() {
        match body {
            Expr::Forall(p, b) => {
                names.push(p.clone());
                pending.push(b);
            }
            Expr::Imp(a, b) | Expr::Eq(a, b) | Expr::Or(a, b) => {
                pending.push(b);
                pending.push(a);
            }
            Expr::App(_, args) => pending.extend(args.iter().rev()),
            _ => (),
        }
    }
    names
}

pub(super) struct Formula<'a> {
    reserved: &'a BTreeSet<String>,
    definitions: &'a BTreeSet<String>,
    label: &'a str,
    source: &'a [Param],
    patterns: &'a Prepared<'a>,
    ranks: &'a Ranks,
    signed_bytes: &'a mut usize,
    pub order: Vec<String>,
    pub aliases: Vec<String>,
    pub uses_definition: bool,
}

type Scope = BTreeMap<String, String>;

fn free(e: &Expr, name: &str) -> bool {
    match e {
        Expr::False => false,
        Expr::Name(n) => n == name,
        Expr::App(f, xs) => f == name || xs.iter().any(|x| free(x, name)),
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => free(a, name) || free(b, name),
        Expr::Forall(p, b) => p.name != name && free(b, name),
    }
}

impl Formula<'_> {
    pub fn new<'a>(
        reserved: &'a BTreeSet<String>,
        definitions: &'a BTreeSet<String>,
        label: &'a str,
        source: &'a [Param],
        patterns: &'a Prepared<'a>,
        ranks: &'a Ranks,
        signed_bytes: &'a mut usize,
    ) -> Formula<'a> {
        Formula {
            reserved,
            definitions,
            label,
            source,
            patterns,
            ranks,
            signed_bytes,
            order: Vec::new(),
            aliases: Vec::new(),
            uses_definition: false,
        }
    }

    pub fn encode(&mut self, expr: &Expr, view: &SortView<'_>) -> Result<(String, String), String> {
        let text = self.expr(expr, &Scope::new(), true, true, view)?;
        Ok((text.smt, text.caffeine))
    }

    fn expr(
        &mut self,
        expr: &Expr,
        scope: &Scope,
        labelled: bool,
        root: bool,
        view: &SortView<'_>,
    ) -> Result<Text, String> {
        let mut child = |x| self.expr(x, scope, labelled, false, view);
        Ok(match expr {
            Expr::False => Text::name("false"),
            Expr::Name(n) => {
                if let Some(bound) = scope.get(n) {
                    Text::query_name(bound, view.metadata)
                } else {
                    self.application(n, &[], view)?
                }
            }
            Expr::App(f, args) => {
                // Only trigger subtrees are encoded with labelling disabled.
                let division = Division::parse(f).map(|op| (op, op.divisor(args)));
                if let Some((op, divisor)) = division
                    && !labelled
                    && !op.native(divisor)
                {
                    return Err(format!(
                        "Trigger contains {}. Its division rewrite is unsupported in Z3 patterns",
                        op.source()
                    ));
                }
                let args = args.iter().map(child).collect::<Result<Vec<_>, _>>()?;
                if let Some((op, divisor)) = division {
                    op.expand(args, divisor, self.signed_bytes, view.metadata)?
                } else {
                    self.application(f, &args, view)?
                }
            }
            Expr::Eq(a, b) => Text::infix("=", "=", &child(a)?, &child(b)?),
            Expr::Imp(a, b) if **b == Expr::False => child(a)?.negate(),
            Expr::Imp(a, b) => Text::infix("=>", "implies", &child(a)?, &child(b)?),
            Expr::Or(a, b) => Text::infix("or", "or", &child(a)?, &child(b)?),
            Expr::Forall(..) => self.quantifier(expr, scope, labelled, root, view)?,
        })
    }

    fn application(
        &mut self,
        name: &str,
        args: &[Text],
        view: &SortView<'_>,
    ) -> Result<Text, String> {
        if let Some((head, source)) = self.ranks.application(name, view, args.len())? {
            Ok(Text::specialized(&source, &head, args))
        } else {
            self.uses_definition |= self.definitions.contains(name);
            Text::application(name, args, view.metadata)
        }
    }

    fn binder(
        &mut self,
        param: &Param,
        body: &Expr,
        triggers: &mut Scope,
        source_sorts: &SortNames,
    ) -> String {
        let index = self.order.len();
        let source = self
            .patterns
            .binders
            .get(index)
            .or_else(|| self.source.get(index));
        let name = source
            .filter(|src| src.sort == param.sort)
            .map_or(&param.name, |src| &src.name);
        let mut fresh = name.clone();
        // Snapshots declare case locals at file scope. Alpha-rename before
        // solving so copying the capture never shadows those declarations.
        while self.reserved.contains(&fresh)
            || source_sorts.values().any(|name| name == &fresh)
            || self.order.iter().any(|name| name == native_term(&fresh))
            || (fresh != param.name && free(body, &fresh))
        {
            fresh.push('_');
        }
        let native = native_term(&fresh);
        if native != name {
            self.aliases.push(format!("binder {name} → {native}"));
        }
        if let Some(src) = source {
            triggers.insert(src.name.clone(), fresh.clone());
        }
        self.order.push(native.into());
        fresh
    }

    fn quantifier(
        &mut self,
        mut body: &Expr,
        parent: &Scope,
        labelled: bool,
        root: bool,
        view: &SortView<'_>,
    ) -> Result<Text, String> {
        let mut scope = parent.clone();
        let mut binders = Vec::new();
        let mut triggers = Scope::new();
        // Adjacent inner quantifiers must not acquire an outer rule's trigger.
        let max = if root && !self.patterns.groups.is_empty() {
            self.patterns.binders.len()
        } else {
            usize::MAX
        };
        while let Expr::Forall(p, inner) = body
            && binders.len() < max
        {
            let name = self.binder(p, body, &mut triggers, view.source);
            scope.insert(p.name.clone(), name.clone());
            binders.push((name, p.sort.as_str()));
            body = inner;
        }
        let text = self.expr(body, &scope, labelled, false, view)?;
        // CF-007. Without an explicit ID the SMT reader uses a numeric
        // source line. A second SMT read can only supply a text symbol.
        let label = labelled.then_some(if self.label.is_empty() {
            "$caffeine.anonymous"
        } else {
            self.label
        });
        let mut groups = Vec::new();
        if root && label.is_some() {
            for group in &self.patterns.groups {
                groups.push(
                    group
                        .iter()
                        .map(|p| self.expr(p, &triggers, false, false, view))
                        .collect::<Result<Vec<_>, _>>()?,
                );
            }
        }
        Ok(text.forall(&binders, label, &groups, view))
    }
}
