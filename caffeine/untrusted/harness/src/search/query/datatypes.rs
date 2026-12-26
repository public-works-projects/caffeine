//! Data types for Z3 as its own. A part that several forms of a type share
//! has one name in Caffeine. Z3 has one for each form, so a function stands for
//! all of them, with one equation for each form.
use super::{Names, Query};
use caffeine_view::inspection::{Prefix, Shape};
use std::collections::BTreeMap;

pub(super) struct Datatypes<'a> {
    /// By type and part: the name for Z3, and the type of the part.
    pub parts: BTreeMap<(&'a str, &'a str), (String, &'a str)>,
    /// By form and part.
    selectors: BTreeMap<(&'a str, &'a str), String>,
    /// The type of what each function gives.
    pub results: BTreeMap<&'a str, &'a str>,
}

impl<'a> Datatypes<'a> {
    pub fn new(prefix: &Prefix<'a>, reverse: &mut BTreeMap<String, &'a str>) -> Self {
        let results = prefix.symbols();
        let results = results.filter_map(|(name, _, output)| Some((name, output?)));
        let mut data = Self {
            parts: BTreeMap::new(),
            selectors: BTreeMap::new(),
            results: results.collect(),
        };
        for (kind, forms) in prefix.data() {
            for (form, parts) in &forms {
                for &(part, sort) in parts {
                    let has = |other: &&Shape| other.1.iter().any(|p| p.0 == part);
                    let own = format!("p{}", data.selectors.len());
                    let shared = format!("q{}", data.selectors.len());
                    let several = forms.iter().filter(has).count() > 1;
                    reverse.insert(own.clone(), part);
                    reverse.insert(shared.clone(), part);
                    let name = if several { shared } else { own.clone() };
                    data.selectors.insert((*form, part), own);
                    data.parts.entry((kind, part)).or_insert((name, sort));
                }
            }
        }
        data
    }
}

impl Names<'_> {
    pub(super) fn datatypes(&self, data: &BTreeMap<&str, Vec<Shape>>, query: &mut Query) {
        if data.is_empty() {
            return;
        }
        let kinds = data.keys().map(|kind| format!("({} 0)", self.sorts[kind]));
        let kinds: Vec<_> = kinds.collect();
        let forms = data.values().map(|forms| {
            let forms = forms.iter().map(|(form, parts)| {
                let parts = parts.iter().map(|&(part, sort)| {
                    let selector = &self.data.selectors[&(*form, part)];
                    format!(" ({selector} {})", self.sorts[sort])
                });
                format!("({}{})", self.symbols[*form], parts.collect::<String>())
            });
            format!("({})", forms.collect::<Vec<_>>().join(" "))
        });
        let forms: Vec<_> = forms.collect();
        let (kinds, forms) = (kinds.join(" "), forms.join(" "));
        query.smt += &format!("(declare-datatypes ({kinds}) ({forms}))\n");
        let names: Vec<_> = data.keys().copied().collect();
        query
            .declarations
            .push(format!("Data types {}", names.join(", ")));
        for (kind, forms) in data {
            let shown = forms.iter().map(|(form, parts)| {
                let parts = parts.iter().map(|(part, sort)| format!("{part}: {sort}"));
                super::declaration_head(form, &parts.collect::<Vec<_>>().join(", "))
            });
            let shown: Vec<_> = shown.collect();
            query.display += &format!("data {kind} {{ {} }}\n", shown.join(", "));
        }
        for (&(kind, part), (wire, sort)) in &self.data.parts {
            if wire.starts_with('q') {
                self.shared(kind, part, (wire, sort), &data[kind], query);
            }
        }
    }

    fn shared(
        &self,
        kind: &str,
        part: &str,
        (wire, sort): (&str, &str),
        forms: &[Shape],
        query: &mut Query,
    ) {
        let (of, gives) = (&self.sorts[kind], &self.sorts[sort]);
        query.smt += &format!("(declare-fun {wire} ({of}) {gives})\n");
        query
            .declarations
            .push(format!("Part {part} of {kind} · {wire}"));
        for (form, parts) in forms {
            let Some(at) = parts.iter().position(|p| p.0 == part) else {
                continue;
            };
            let vars = (0..parts.len()).map(|i| format!("v{i}"));
            let vars = vars.collect::<Vec<_>>().join(" ");
            let binders = parts.iter().enumerate();
            let binders = binders.map(|(i, p)| format!("(v{i} {})", self.sorts[p.1]));
            let binders = binders.collect::<Vec<_>>().join(" ");
            let says = format!("(= ({wire} ({} {vars})) v{at})", self.symbols[form]);
            let id = query.origins.len();
            let body = format!("(forall ({binders}) (! {says} :qid d{id}))");
            query.assert(body, format!("Part {part} of {form}"), &(0..0));
        }
    }
}
