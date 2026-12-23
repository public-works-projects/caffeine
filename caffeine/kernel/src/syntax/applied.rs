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
    pub const MAX_BYTES: usize = 4096;

    /// SORT-APP. [BlanchettePaskevich2013] Blanchette & Paskevich, TFF1
    /// (2013), §§2–3. Only sort leaves change. Never traverse an actual
    /// in the caller's namespace as if it belonged to this scheme.
    pub fn substitute(
        name: &str,
        actuals: &std::collections::BTreeMap<&str, &str>,
    ) -> Option<String> {
        if name.len() > Self::MAX_BYTES {
            return None;
        }
        Applied::parse(name)?;
        let mut out = String::new();
        let mut start = 0;
        // Delimiters are single-byte ASCII. A token immediately followed
        // by '[' names a constructor or function, never a formal sort.
        for (end, delimiter) in name
            .match_indices(['[', ',', ']'])
            .chain(std::iter::once((name.len(), "")))
        {
            let token = &name[start..end];
            let replacement =
                if token.is_empty() || delimiter == "[" || token.as_bytes()[0].is_ascii_digit() {
                    token
                } else if let Some(&sort) = actuals.get(token) {
                    if sort.len() > Self::MAX_BYTES {
                        return None;
                    }
                    Applied::parse(sort)?;
                    sort
                } else {
                    token
                };
            if out.len() + replacement.len() + delimiter.len() > Self::MAX_BYTES {
                return None;
            }
            out.push_str(replacement);
            out.push_str(delimiter);
            start = end + delimiter.len();
        }
        // Composition can exceed the nesting limit even if both inputs fit.
        Applied::parse(&out)?;
        Some(out)
    }

    /// The owning declaration for scheduling. Replay validates the entire key.
    pub fn owner(name: &str) -> &str {
        if super::word::width(name).is_some() {
            return name;
        }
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
        if head == "Word" {
            let (_, remaining) = tail.strip_prefix('[')?.split_once(']')?;
            let head = &input[..input.len() - remaining.len()];
            super::word::width(head)?;
            return Some((
                Self {
                    head,
                    args: Vec::new(),
                },
                remaining,
            ));
        }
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
    fn simultaneous_substitution_only_rewrites_sort_leaves() {
        let args = std::collections::BTreeMap::from([("A", "Pair[B,A]"), ("B", "A")]);
        assert_eq!(
            Applied::substitute("A[B,List[A]]", &args).as_deref(),
            Some("A[A,List[Pair[B,A]]]")
        );
        assert_eq!(
            Applied::substitute("A", &args).as_deref(),
            Some("Pair[B,A]")
        );
        assert_eq!(
            Applied::substitute("f[A]", &std::collections::BTreeMap::from([("A", "X,Y")])),
            None
        );
    }

    #[test]
    fn substitution_bounds_the_result_even_when_inputs_fit() {
        let limit = format!(
            "{}A{}",
            "F[".repeat(Applied::MAX_DEPTH),
            "]".repeat(Applied::MAX_DEPTH)
        );
        let long = "A".repeat(Applied::MAX_BYTES / 2);
        for actual in [limit, long] {
            assert!(Applied::parse(&actual).is_some());
            let args = std::collections::BTreeMap::from([("A", actual.as_str())]);
            assert_eq!(Applied::substitute("F[A,A]", &args), None);
        }
        let wide = format!("F[{}A]", "A,".repeat(Applied::MAX_ARITY));
        assert_eq!(Applied::substitute(&wide, &Default::default()), None);
    }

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

    #[test]
    fn word_widths_are_part_of_an_indivisible_sort_leaf() {
        let leaf = Applied::parse("Word[8]").unwrap();
        assert_eq!(leaf.head, "Word[8]");
        assert!(leaf.args.is_empty());
        let rank = Applied::parse("f[Pair[A,Word[64]],Word[1]]").unwrap();
        assert_eq!(rank.args, ["Pair[A,Word[64]]", "Word[1]"]);
        let actuals = std::collections::BTreeMap::from([("A", "Word[32]"), ("8", "Bool")]);
        assert_eq!(
            Applied::substitute("f[A,Word[8]]", &actuals).as_deref(),
            Some("f[Word[32],Word[8]]")
        );
        for bad in [
            "Word",
            "Word[0]",
            "Word[01]",
            "Word[65]",
            "Word[+8]",
            "Word[-1]",
            "Word[8,9]",
            "Word[A]",
            "Word[Word[8]]",
            "Pair[Word[8],1]",
            "f[8]",
        ] {
            assert_eq!(Applied::parse(bad), None, "{bad}");
        }
    }
}
