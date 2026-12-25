//! R-STEPS-29. A cited `or` as an either-way step. Each side by itself gives
//! the claim, and at least one of them uses its case. The author wrote the
//! split, so forcing without it does not make the split idle. If forcing
//! alone does not reach the claim, each side must give it by one row.
use super::letters::{Lit, TRUE};
use super::seeds::Source;
use super::state::{Level, NEVER, State};
use super::sweep::{Evidence, Proof, Question, Seed, Trial};
use super::{Core, Exhausted, Line, Reason};
use caffeine_language::syntax::Formula;

impl<'a> Core<'a> {
    pub(super) fn either_way(
        &mut self,
        state: &mut State,
        claim: Lit,
        (line, floor): (Line<'_, 'a>, Level),
        source: &Source,
        work: &mut usize,
    ) -> Result<Option<Proof>, Exhausted> {
        let Formula::Or(sides) = line.reason.written() else {
            return Ok(None);
        };
        // What definitions say holds beside each side.
        let mut says = vec![];
        if let Reason::Defined { says: formula, .. } = line.reason {
            let lit = self.db.formula(formula);
            says = self.db.parts(lit);
        }
        let level = place(source, floor);
        let row = source.seeds.iter().find_map(|seed| seed.row);
        let (mut plain, mut used) = (0, NEVER);
        let mut proofs = vec![];
        for side in sides {
            let lit = self.db.formula(side);
            let seeds = self.db.parts(lit).into_iter();
            let mut seeds: Vec<_> = seeds.map(|lit| Seed { lit, level, row }).collect();
            seeds.extend(says.iter().map(|&lit| Seed {
                lit,
                level: floor,
                row: None,
            }));
            let ask = Question {
                seeds: &seeds,
                floor,
                mark_denial: false,
                usable: line.usable,
            };
            let one = Trial::new(state, &ask, work).prove(&mut self.db, claim)?;
            if one.plain == NEVER {
                return Ok(None);
            }
            // A side that cannot arise says nothing about the claim.
            let uses = one.level < NEVER
                && Trial::new(state, &ask, work)
                    .prove(&mut self.db, !TRUE)?
                    .plain
                    == NEVER;
            plain = plain.max(one.plain);
            if uses {
                used = used.min(one.level);
            }
            proofs.push((uses, one));
        }
        if used == NEVER {
            return Ok(None);
        }
        let mut evidence = Evidence::default();
        for (uses, one) in &proofs {
            evidence.include(if *uses {
                &one.evidence
            } else {
                &one.plain_evidence
            });
        }
        evidence.cited.extend(row);
        evidence.rows.extend(row);
        Ok(Some(Proof {
            plain,
            level: plain.max(used).max(level),
            plain_evidence: evidence.clone(),
            evidence,
        }))
    }

    pub(super) fn either_row(
        &mut self,
        state: &mut State,
        claim: Lit,
        (line, floor): (Line<'_, 'a>, Level),
        source: &Source,
        work: &mut usize,
    ) -> Result<Option<Proof>, Exhausted> {
        let reason = line.reason.written();
        let Formula::Or(sides) = reason else {
            return Ok(None);
        };
        let mut level = place(source, floor);
        let mut evidence = Evidence::default();
        for side in sides {
            let side = !self.db.formula(side);
            let needed = self.db.or(vec![side, claim]);
            // The claim itself as a case is a proof the author must write.
            if self.by_form(needed, work)? {
                return Ok(None);
            }
            level = level.max(self.stands(state, needed, line.usable, &mut evidence, work)?);
            if level == NEVER {
                return Ok(None);
            }
        }
        evidence
            .cited
            .extend(source.seeds.iter().filter_map(|seed| seed.row));
        evidence.rows.extend(&evidence.cited);
        Ok(Some(Proof {
            plain: level,
            level,
            plain_evidence: evidence.clone(),
            evidence,
        }))
    }
}

// The outermost place where the whole split is available.
fn place(source: &Source, floor: Level) -> Level {
    let levels = source.seeds.iter().map(|seed| seed.level);
    levels.max().unwrap_or(0).max(floor)
}
