//! Finder settings are separate from proof lines. A completed group takes
//! effect atomically, even if the cursor is in the middle of a name list.
use caffeine_language::{Result, Span, fail, read::Reader};

#[derive(Default)]
pub struct Offers<'a> {
    // An empty group is a reset.
    groups: Vec<(Span, Vec<&'a str>)>,
}

impl<'a> Offers<'a> {
    pub fn read(&mut self, p: &mut Reader<'a>) -> Result<()> {
        let start = p.here().start;
        let mut names = vec![];
        if !p.eat(".") {
            p.expect("allow")?;
            loop {
                let name = p.name()?;
                if p.heads.get(name) == Some(&0) && p.empty_tuple() {
                    p.expect("(")?;
                    p.expect(")")?;
                }
                names.push(name);
                if !p.eat(",") {
                    break;
                }
            }
        }
        if !matches!(p.current(), "" | "}") && !p.newline() {
            return fail("invalid", p.here(), "Expected the end of a search setting");
        }
        self.groups.push((p.through(start), names));
        Ok(())
    }

    pub fn at(&self, offset: usize) -> impl Iterator<Item = (&'a str, Span)> + '_ {
        let end = self.groups.partition_point(|(span, _)| span.end <= offset);
        let start = self.groups[..end]
            .iter()
            .rposition(|(_, names)| names.is_empty())
            .map_or(0, |i| i + 1);
        self.groups[start..end]
            .iter()
            .flat_map(|(span, names)| names.iter().map(move |&name| (name, span.clone())))
    }
}
