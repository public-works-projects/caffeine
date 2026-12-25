//! Say why there is no proof.
use super::gaps::Gaps;
use super::link::Instance;
use super::style::ORDER;
use super::{Search, Site};
use std::rc::Rc;

impl Gaps<'_, '_, '_> {
    /// Z3 knows a way for the rules and the page to hold and the goal not.
    pub(super) fn fails(&self, site: &Site) -> String {
        let goal = self.asker.forms.show(site.goal.expect("a goal"));
        let scope = self.asker.scope;
        let mut text = match scope.not_offered.is_empty() && scope.rules.is_empty() {
            true => format!("{goal} does not follow. No rule is offered."),
            false => format!("{goal} does not follow from the rules offered here."),
        };
        if !scope.not_offered.is_empty() {
            let names = scope.not_offered.join(", ");
            text += &format!(" Not offered: {names}.");
        }
        text
    }

    pub(super) fn unsettled(&self, site: &Site) -> String {
        let goal = self.asker.forms.show(site.goal.expect("a goal"));
        format!(
            "Z3 gave up on {goal} before it knew whether it follows, \
             and no proof was found from what it had looked at."
        )
    }

    pub(super) fn why(&self, rows: &[Rc<Instance>], site: &Site) -> String {
        let forms = &self.asker.forms;
        let goal = forms.show(site.goal.expect("a goal"));
        let mut text = format!("Still need {goal}. The available instances do not connect to it.");
        let search = Search::new(forms, ORDER[0], rows, site, self.work);
        if let Some(blocked) = search.blocked(rows, site) {
            text += &format!(" {blocked}");
        }
        if !self.asker.scope.not_offered.is_empty() {
            let names = self.asker.scope.not_offered.join(", ");
            text += &format!(" Not offered: {names}.");
        }
        for gap in &self.asker.gaps {
            text += &format!(" {gap}");
        }
        text
    }
}
