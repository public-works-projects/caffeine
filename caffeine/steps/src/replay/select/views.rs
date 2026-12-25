//! Private Wide inputs. The two authored implication views of an iff
//! share its actual evidence ID, including during case coverage.
use super::*;

pub(super) struct Views<'p, 'a> {
    pub formulas: Vec<&'p Formula<'a>>,
    pub sources: Vec<usize>,
}

impl<'p, 'a> Views<'p, 'a> {
    pub fn new(proof: &'p Proof<'a>, visible: &[usize]) -> Self {
        let (formulas, sources) = visible
            .iter()
            .flat_map(|&id| proof.facts[id].views().map(move |formula| (formula, id)))
            .unzip();
        Self { formulas, sources }
    }
}

pub(super) fn source_ids(views: &[usize], indices: Vec<usize>) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    indices
        .into_iter()
        .map(|index| views[index])
        .filter(|&id| seen.insert(id))
        .collect()
}
