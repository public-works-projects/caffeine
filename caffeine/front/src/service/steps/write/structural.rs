//! R-STEPS-06/07. Virtual dependencies for conjunction and disjunction.
//! Keep them in the backward slice, but never emit a proof line for them.
use super::{Line, Result, application, equality::Pool};
use caffeine_steps::inspection::Formula;
use serde_json::Value;

// Keep the writer's existing conjunction grouping for search dependencies.
// Whole citations compare against the checker separately in application.
pub(super) fn key(f: &Formula) -> String {
    fn normalized<'a>(f: &Formula<'a>) -> Formula<'a> {
        match f {
            Formula::Atomic(_) | Formula::False | Formula::Not(_) => f.clone(),
            Formula::And(_) => Formula::And(f.parts().into_iter().map(normalized).collect()),
            Formula::Or(v) => Formula::Or(v.iter().map(normalized).collect()),
            Formula::Implies(a, b) => Formula::Implies(normalized(a).into(), normalized(b).into()),
            Formula::Iff(a, b) => Formula::Iff(normalized(a).into(), normalized(b).into()),
        }
    }
    if f.atom().is_some() {
        f.to_string()
    } else {
        normalized(f).to_string()
    }
}

impl Pool {
    fn edge(&mut self, formula: String, premises: Vec<String>) -> Result<()> {
        self.reserve(formula.len() + premises.iter().map(String::len).sum::<usize>())?;
        self.structural.push(Line {
            text: String::new(),
            observed: Value::Null,
            reason: None,
            offer: None,
            kind: "structural",
            formula,
            premises,
        });
        Ok(())
    }

    // Only build introductions for formulas actually required by the source.
    pub(super) fn require(&mut self, f: &Formula) -> Result<()> {
        match f {
            Formula::Atomic(a) => self.record(a),
            Formula::Implies(..) | Formula::Iff(..) | Formula::Not(_) | Formula::False => Ok(()),
            Formula::And(parts) | Formula::Or(parts) => {
                let key = self::key(f);
                if self.demands.contains(&key) {
                    return Ok(());
                }
                self.reserve(key.len())?;
                self.demands.insert(key.clone());
                for part in parts {
                    self.require(part)?;
                }
                if matches!(f, Formula::And(_)) {
                    self.edge(key, f.parts().into_iter().map(self::key).collect())
                } else {
                    for part in parts {
                        self.edge(key.clone(), vec![self::key(part)])?;
                    }
                    Ok(())
                }
            }
        }
    }

    pub(super) fn output(&mut self, f: &Formula, goal: &Formula) -> Result<()> {
        if let Some(a) = f.atom() {
            return self.record(a);
        }
        if matches!(f, Formula::And(_)) {
            let parent = key(f);
            for part in f.parts() {
                self.edge(key(part), vec![parent.clone()])?;
                if let Some(a) = part.atom() {
                    self.record(a)?;
                }
                if matches!(part, Formula::Implies(..)) && part != goal {
                    // This citation is usable only after the projecting line.
                    let mut line =
                        application(self, part, goal, part.to_string(), Value::Null, None)?;
                    self.reserve(part.to_string().len())?;
                    line.premises.push(key(part));
                    self.structural.push(line);
                }
            }
        }
        Ok(())
    }
}

// A target with the exact residual head permits a partial application.
pub(super) fn partial(from: &Formula, tail: &Formula, goal: &Formula) -> Option<usize> {
    let Formula::Implies(to, end) = goal else {
        return None;
    };
    (tail == end.as_ref()
        && from.parts().len() > to.parts().len()
        && from.parts().ends_with(&to.parts()))
    .then(|| from.parts().len() - to.parts().len())
}

// A mixed goal can require an implication *as data*. Keep its matching
// instance or suffix as well as the ordinary fully applied candidate.
pub(super) fn alternatives(
    pool: &mut Pool,
    instance: &Formula,
    goal: &Formula,
    reason: &str,
    observed: &Value,
    offer: Option<usize>,
) -> Result<()> {
    let (Formula::And(parts) | Formula::Or(parts)) = goal else {
        return Ok(());
    };
    for part in parts {
        pool.reserve(1)?;
        if matches!(part, Formula::Implies(..))
            && !(offer.is_none() && instance == part)
            && yields(instance, part)
        {
            let mut line =
                application(pool, instance, part, reason.into(), observed.clone(), offer)?;
            if offer.is_none() {
                pool.reserve(reason.len())?;
                line.premises.push(key(instance));
            }
            pool.structural.push(line);
        } else {
            alternatives(pool, instance, part, reason, observed, offer)?;
        }
    }
    Ok(())
}

fn yields(mut from: &Formula, wanted: &Formula) -> bool {
    while let Formula::Implies(h, tail) = from {
        if from == wanted || partial(h, tail, wanted).is_some() {
            return true;
        }
        from = tail;
    }
    false
}
