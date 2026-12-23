//! A canonical spelling for a declaration and ordered tuple of sort arguments.
//! No arity or scope information is trusted until checked in the environment.
#[derive(Debug, PartialEq, Eq)]
pub struct Applied<'a> {
    pub head: &'a str,
    pub args: Vec<&'a str>,
}

impl<'a> Applied<'a> {
    pub const MAX_DEPTH: usize = 32;
    pub const MAX_ARITY: usize = 96;

    /// The owning declaration for scheduling. Replay validates the entire key.
    pub fn owner(name: &str) -> &str {
        name.split_once('[').map_or(name, |(head, _)| head)
    }

    pub fn parse(name: &'a str) -> Option<Self> {
        let (term, tail) = Self::read(name, 0)?;
        tail.is_empty().then_some(term)
    }

    fn read(input: &'a str, depth: usize) -> Option<(Self, &'a str)> {
        if depth > Self::MAX_DEPTH {
            return None;
        }
        let end = input.find(['[', ']', ',']).unwrap_or(input.len());
        let (head, mut tail) = input.split_at(end);
        let mut chars = head.chars();
        let first = chars.next()?;
        if !(first.is_alphabetic() || first == '_')
            || !chars.all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '!'))
        {
            return None;
        }
        let mut args = Vec::new();
        if let Some(mut rest) = tail.strip_prefix('[') {
            loop {
                if args.len() >= Self::MAX_ARITY {
                    return None;
                }
                let (_, after) = Self::read(rest, depth + 1)?;
                args.push(&rest[..rest.len() - after.len()]);
                if let Some(end) = after.strip_prefix(']') {
                    tail = end;
                    break;
                }
                rest = after.strip_prefix(',')?;
            }
        }
        Some((Self { head, args }, tail))
    }

    pub fn key(head: &str, args: &[String]) -> String {
        if args.is_empty() {
            head.to_owned()
        } else {
            format!("{head}[{}]", args.join(","))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_tuple_with_nested_commas() {
        let a = Applied::parse("f[树,Pair[X,List[Y]],X]").unwrap();
        assert_eq!(a.head, "f");
        assert_eq!(a.args, ["树", "Pair[X,List[Y]]", "X"]);
        for bad in [
            "f[]",
            "f[1]",
            "f[x,]",
            "f[x]x",
            "f[[a]]",
            "f[x, y]",
            "f[x][y]",
            "$int.add[X]",
        ] {
            assert_eq!(Applied::parse(bad), None, "{bad}");
        }
        let deep = format!("{}T{}", "f[".repeat(33), "]".repeat(33));
        assert!(Applied::parse(&deep).is_none());
    }
}
