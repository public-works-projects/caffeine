//! Only submitted and opened rows have public IDs. A use of a private
//! conditional points at the real body plus the discharged hypotheses.
//! Record each recipe separately: the same body can have several types.
use caffeine_proofs::replay::{Origin, Proof};
use serde_json::{Value, json};

pub(super) struct Occurrences {
    public: Vec<usize>,
}

impl Occurrences {
    pub fn new(proof: &Proof, end: usize) -> Self {
        let mut public = Vec::with_capacity(end);
        let mut next = 0;
        for fact in &proof.facts[..end] {
            if let Origin::Conditional { body, .. } = fact.origin {
                public.push(public[body]);
            } else {
                public.push(next);
                next += 1;
            }
        }
        Self { public }
    }

    pub fn id(&self, id: usize) -> usize {
        self.public[id]
    }

    pub fn list(&self, ids: &[usize]) -> Vec<usize> {
        ids.iter().map(|&id| self.id(id)).collect()
    }

    pub fn witnesses(&self, proof: &Proof, ids: &[usize]) -> Vec<usize> {
        let mut result = vec![];
        for &id in ids {
            result.push(self.id(id));
            let mut current = id;
            while let Origin::Conditional { body, guards } = &proof.facts[current].origin {
                result.extend(self.list(guards));
                current = *body;
            }
        }
        result
    }

    pub fn pairs(&self, bindings: &[[usize; 2]]) -> Vec<[usize; 2]> {
        bindings
            .iter()
            .map(|pair| pair.map(|id| self.id(id)))
            .collect()
    }

    pub fn evidence(
        &self,
        proof: &Proof,
        row: &mut Value,
        sources: &[usize],
        discharged: &[usize],
    ) {
        let mut inputs = vec![];
        let mut all = self.list(discharged);
        for &id in sources {
            let fact = &proof.facts[id];
            if !fact.conditional() {
                continue;
            }
            let mut guards = vec![];
            let mut original = id;
            while let Origin::Conditional {
                body,
                guards: local,
            } = &proof.facts[original].origin
            {
                guards.extend(self.list(local));
                original = *body;
            }
            all.extend(&guards);
            inputs.push(
                json!({"formula":fact.formula.to_string(),"body":self.id(original),
                "assumptions":guards,"scope":fact.scope,"span":super::range(&fact.span)}),
            );
        }
        if !inputs.is_empty() {
            row["conditional_inputs"] = Value::Array(inputs);
            all.sort_unstable();
            all.dedup();
        }
        row["discharged"] = json!(all);
    }
}
