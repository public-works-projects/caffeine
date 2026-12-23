//! R-SORT-01. Rigid proof sorts and schematic offers have distinct native names.
use super::{
    BTreeSet, Decl, Document, Obligation, Query, SortNames, Write, facts::spec_binders, patterns,
    scope::Selection,
};
use caffeine_kernel::syntax::{Applied, Pos};

pub(super) struct Display {
    name: String,
    allows: Vec<String>,
}

fn offered_scheme<'a>(doc: &'a Document, id: &str) -> Option<&'a Decl> {
    doc.decls
        .iter()
        .find(|decl| decl.name == id && !decl.sort_params.is_empty())
}

pub(super) fn named_view(doc: &Document, formals: &[String], selection: &Selection<'_>) -> bool {
    !formals.is_empty()
        || selection
            .declarations
            .iter()
            .any(|d| !d.sort_params.is_empty())
        || selection
            .offered
            .iter()
            .any(|(_, _, id)| offered_scheme(doc, id).is_some())
}

impl Query {
    pub(super) fn rigid_sorts(&mut self, parameters: &[String]) {
        for (index, formal) in parameters.iter().enumerate() {
            let rigid = format!("$caffeine.rigid.{index}");
            writeln!(self.script, "(declare-sort {rigid} 0)").unwrap();
            self.rigids.insert(formal.clone(), rigid);
            let mut shown = formal.clone();
            if super::ranks::native_sort(formal) {
                shown.push('_');
                while !self.reserved.insert(shown.clone()) {
                    shown.push('_');
                }
                self.aliases.push(format!("sort {formal} → {shown}"));
                self.displayed_sorts.insert(formal.clone(), shown.clone());
            }
            writeln!(self.display, "sort {shown}").unwrap();
            self.declaration_origins
                .push(format!("Rigid sort parameter {formal}"));
        }
    }

    pub(super) fn sort_variables(&mut self, parameters: &[String]) -> SortNames {
        let mut names = SortNames::new();
        for formal in parameters {
            let native = format!("$caffeine.type.{}", self.next_sort_variable);
            self.next_sort_variable += 1;
            writeln!(self.script, "(declare-type-var {native})").unwrap();
            names.insert(formal.clone(), native);
        }
        names
    }

    pub(super) fn source_sort_variables<'a>(
        &self,
        parameters: &[String],
        term_names: impl IntoIterator<Item = &'a str>,
    ) -> SortNames {
        let term_names = term_names.into_iter().collect::<BTreeSet<_>>();
        let mut names = if self.source_document {
            SortNames::new()
        } else {
            self.displayed_sorts.clone()
        };
        let mut used = BTreeSet::new();
        for formal in parameters {
            let mut fresh = formal.clone();
            while self.reserved.contains(&fresh)
                || term_names.contains(fresh.as_str())
                || used.contains(&fresh)
                || fresh != *formal && parameters.contains(&fresh)
            {
                fresh.push('_');
            }
            used.insert(fresh.clone());
            names.insert(formal.clone(), fresh);
        }
        names
    }

    pub(super) fn open_display(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        offers: &[(Pos, &str, &str)],
    ) -> Result<Option<Display>, String> {
        let schemes = offers
            .iter()
            .filter_map(|(pos, name, id)| offered_scheme(doc, id).map(|decl| (*pos, *name, decl)))
            .collect::<Vec<_>>();
        if !self.display.is_empty() {
            self.display.push('\n');
        }
        if !self.source_document {
            self.display.push_str("spec {\n");
            return Ok(None);
        }
        self.warnings.push(
            "The Caffeine view writes schematic offers as named specs with explicit allow lines. Solver trigger and quantifier metadata appear in the SMT view.".into(),
        );
        let mut allows = Vec::new();
        let mut seen = BTreeSet::new();
        for (pos, name, decl) in schemes {
            // Each scheme has one native identity even with repeated offers.
            if !seen.insert(name) {
                continue;
            }
            self.display_offer(doc, goal, pos, name, decl)?;
            allows.push(name.to_owned());
        }
        let mut name = String::from("query_goal");
        while self.reserved.contains(&name) {
            name.push('_');
        }
        writeln!(self.display, "spec {name}() {{").unwrap();
        Ok(Some(Display { name, allows }))
    }

    fn display_offer(
        &mut self,
        doc: &Document,
        goal: &Obligation,
        pos: Pos,
        name: &str,
        decl: &Decl,
    ) -> Result<(), String> {
        let id = &decl.name;
        let expr = goal.globals.get(id).ok_or("Missing offered scheme")?;
        let origin = format!("allow {name} at line {} · {id}", pos.line);
        let source = spec_binders(decl, expr)?;
        let groups = patterns(doc, id, expr, goal, None, &self.schemes)?;
        let sorts = self.sort_variables(&decl.sort_params);
        let variables = decl.sort_params.iter().map(|p| sorts[p].clone()).collect();
        self.sort_offers.insert(id.clone(), variables);
        let written = self.source_sort_variables(
            &decl.sort_params,
            source.iter().map(|param| param.name.as_str()),
        );
        let body = self.assertion(origin, id, &source, &groups, expr, Some((&sorts, &written)))?;
        let parameters = decl
            .sort_params
            .iter()
            .map(|formal| written[formal].clone())
            .collect::<Vec<_>>();
        let signature = Applied::key(id, &parameters);
        let inline = doc.inline_postulates.contains(id);
        if inline {
            self.display.push_str("postulate ");
        }
        writeln!(self.display, "spec {signature}() {{\n    {body}\n}}").unwrap();
        if !inline {
            writeln!(self.display, "postulate {id}").unwrap();
        }
        self.display.push('\n');
        Ok(())
    }

    pub(super) fn finish_display(&mut self, display: Option<Display>, goal: &str) {
        if let Some(Display { name, allows }) = display {
            writeln!(self.display, "\n    show {goal}\n}}").unwrap();
            writeln!(self.display, "proof {name} {{").unwrap();
            for allow in allows {
                writeln!(self.display, "    allow {allow}").unwrap();
            }
            self.display.push_str("    close\n}\n");
        } else {
            self.display.push_str("\n    show false\n}\n");
        }
    }
}
