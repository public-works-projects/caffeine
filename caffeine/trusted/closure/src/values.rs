//! What the forms of a data type say of equal values.
use super::*;

impl<'a, L: Copy + Ord> Classes<'a, L> {
    /// The term of this class that is written in a form.
    pub fn form(&self, node: Node) -> Option<Node> {
        self.forms[self.class[node]]
    }

    // The parts taken of the values in this class are those of its form.
    pub(super) fn take_parts(
        &mut self,
        class: usize,
        written: Node,
        forms: &Forms<'a>,
        todo: &mut VecDeque<Joined<L>>,
    ) {
        let (name, args) = &self.nodes[written];
        let form = forms.named(name).expect("a form");
        for &node in &self.uses[class] {
            self.work += 1;
            let (part, of) = &self.nodes[node];
            if let [value] = of.as_slice()
                && let Some(at) = form.parts.iter().position(|known| known.0 == *part)
            {
                todo.push_back((node, args[at], None, Some((written, *value))));
            }
        }
    }

    // Two classes become one. Compare their forms before that.
    pub(super) fn join_forms(
        &mut self,
        from: usize,
        into: usize,
        forms: &Forms<'a>,
        todo: &mut VecDeque<Joined<L>>,
    ) {
        match (self.forms[from], self.forms[into]) {
            (Some(one), Some(other)) if self.nodes[one].0 == self.nodes[other].0 => {
                let args = self.nodes[one].1.iter().zip(&self.nodes[other].1);
                let same = Some((one, other));
                todo.extend(args.map(|(&a, &b)| (a, b, None, same)));
            }
            (Some(one), Some(other)) => self.clashes.push((one, other)),
            (Some(one), None) => {
                self.take_parts(into, one, forms, todo);
                self.forms[into] = Some(one);
            }
            (None, Some(other)) => self.take_parts(from, other, forms, todo),
            (None, None) => (),
        }
    }

    pub(super) fn hold(&mut self) {
        self.held.clear();
        for &node in &self.written {
            self.held.entry(self.class[node]).or_default().push(node);
        }
    }

    // Whether there may be a circle since the last look. Local derivation: a new
    // one goes through a class that grew. The parts of equal values are equal, so
    // one form of each class shows all there is below it, unless two of them
    // clash.
    pub(super) fn may_turn(&mut self) -> bool {
        let grown = std::mem::take(&mut self.grown);
        if !self.circles.is_empty() || !self.clashes.is_empty() {
            return true;
        }
        // True once all below it is known to be free of circles.
        let mut met = BTreeMap::new();
        for start in grown {
            let mut todo = vec![(self.class[start], false)];
            while let Some((class, done)) = todo.pop() {
                if done {
                    met.insert(class, true);
                    continue;
                }
                match met.get(&class) {
                    Some(true) => continue,
                    Some(false) => return true,
                    None => (),
                }
                self.work += 1;
                let Some(form) = self.forms[class] else {
                    met.insert(class, true);
                    continue;
                };
                met.insert(class, false);
                todo.push((class, true));
                let args = self.nodes[form].1.iter();
                todo.extend(args.map(|&arg| (self.class[arg], false)));
            }
        }
        false
    }

    // [BarrettEtAl2007] §3.3, rule Cycle: no value is a part of itself.
    // Adapted: the walk goes over the terms already here and makes no parts,
    // and the circle becomes a clause of its equations. First drop what no
    // circle can reach. Then look for the shortest circle through each
    // term, so that a cited equation finds its own.
    pub(super) fn find_circles(&mut self) {
        self.hold();
        let parts = |held: &BTreeMap<usize, Vec<Node>>, class: usize| -> Vec<usize> {
            let forms = held.get(&class).into_iter().flatten();
            let args = forms.flat_map(|&form| &self.nodes[form].1);
            let args = args.map(|&arg| self.class[arg]);
            args.filter(|class| held.contains_key(class)).collect()
        };
        let mut above = BTreeMap::<usize, usize>::new();
        for &class in self.held.keys() {
            above.entry(class).or_default();
            for part in parts(&self.held, class) {
                *above.entry(part).or_default() += 1;
            }
        }
        let mut free: Vec<_> = above.iter().filter(|c| *c.1 == 0).map(|c| *c.0).collect();
        while let Some(class) = free.pop() {
            above.remove(&class);
            for part in parts(&self.held, class) {
                let left = above.get_mut(&part).expect("not yet dropped");
                *left -= 1;
                if *left == 0 {
                    free.push(part);
                }
            }
        }
        self.work += self.written.len();
        for at in 0..self.written.len() {
            if self.spent() {
                return;
            }
            let form = self.written[at];
            if above.contains_key(&self.class[form])
                && let Some(mut circle) = self.way(&[form], form)
            {
                circle.sort_unstable();
                self.circles.insert(circle);
            }
        }
    }

    /// Equal terms that are written in two different forms: all pairs, or as
    /// many as this.
    pub fn clashing(&self, most: usize) -> Vec<(Node, Node)> {
        let mut pairs = vec![];
        let clashing = self.clashes.iter().map(|pair| self.class[pair.0]);
        for class in clashing.collect::<BTreeSet<_>>() {
            let forms = &self.held[&class];
            for (at, &one) in forms.iter().enumerate() {
                let other = forms[at + 1..].iter();
                let other = other.filter(|&&other| self.nodes[one].0 != self.nodes[other].0);
                pairs.extend(other.map(|&other| (one, other)));
                if pairs.len() > most {
                    return pairs;
                }
            }
        }
        pairs
    }

    /// The way from a value down to a part of it, as equal pairs, if the
    /// second is a part of the first at some depth.
    pub fn inside(&mut self, whole: Node, part: Node) -> Option<Vec<(Node, Node)>> {
        let forms = self.held.get(&self.class[whole])?.clone();
        let mut way = self.way(&forms, part)?;
        let first = way.pop().expect("a first form");
        way.push((whole, first.1));
        Some(way)
    }

    /// Each step of a circle, from a part of a form to the next form, with the
    /// shortest way round after it.
    /// A citation may join these though the shortest circle does without.
    pub fn round(&mut self) -> Vec<Vec<(Node, Node)>> {
        let mut found = vec![];
        for form in self.written.clone() {
            if self.spent() {
                break;
            }
            let args: BTreeSet<_> = self.nodes[form].1.iter().copied().collect();
            for arg in args {
                let next = self.held.get(&self.class[arg]);
                for next in next.cloned().unwrap_or_default() {
                    if next == arg {
                        continue;
                    }
                    if next == form {
                        found.push(vec![(arg, form)]);
                    } else if let Some(mut way) = self.way(&[next], form) {
                        way.retain(|pair| pair.0 != pair.1);
                        way.insert(0, (arg, next));
                        found.push(way);
                    }
                }
            }
        }
        found
    }

    // From one of these forms down to a value. The last pair names the form
    // that the way starts from, equal to itself.
    fn way(&mut self, from: &[Node], goal: Node) -> Option<Vec<(Node, Node)>> {
        let mut steps: Vec<_> = from.iter().map(|&form| (form, form, None)).collect();
        let mut seen = BTreeSet::new();
        let mut at = 0;
        while let Some(&(_, form, _)) = steps.get(at) {
            let nodes = Rc::clone(&self.nodes);
            for &arg in &nodes[form].1 {
                self.work += 1;
                let class = self.class[arg];
                if class == self.class[goal] {
                    let mut way = vec![(arg, goal)];
                    let mut back = Some(at);
                    while let Some(step) = back {
                        let (arg, form, before) = steps[step];
                        way.push((arg, form));
                        back = before;
                    }
                    return Some(way);
                }
                if seen.insert(class) {
                    // A part written in its form needs no equation.
                    let forms = self.held.get(&class).into_iter().flatten();
                    let (own, other): (Vec<_>, Vec<_>) = forms.partition(|&&f| f == arg);
                    let forms = own.into_iter().chain(other);
                    steps.extend(forms.map(|&form| (arg, form, Some(at))));
                }
            }
            at += 1;
        }
        None
    }
}
