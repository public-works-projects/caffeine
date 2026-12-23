//! [NieuwenhuisOliveras2007] Fast congruence closure and extensions,
//! §§4–5. Keep the original endpoints of successful merges separately
//! from class representatives. Our small finite pool uses repeated scans
//! and eager, already justified equation edges instead of recursive labels.
use super::{Result, Work};

pub(super) struct Forest {
    parent: Vec<usize>,
    size: Vec<usize>,
    edges: Vec<Vec<(usize, bool)>>,
}

impl Forest {
    pub fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            size: vec![1; n],
            edges: vec![vec![]; n],
        }
    }

    pub fn root(&self, mut x: usize) -> usize {
        while self.parent[x] != x {
            x = self.parent[x];
        }
        x
    }

    pub fn link(&mut self, a: usize, b: usize) {
        let (mut x, mut y) = (self.root(a), self.root(b));
        if x == y {
            return;
        }
        if self.size[x] < self.size[y] {
            std::mem::swap(&mut x, &mut y);
        }
        self.size[x] += self.size[y];
        self.parent[y] = x;
        self.edges[a].push((b, true));
        self.edges[b].push((a, false));
    }

    // Each triple traverses u to v. True means the source fact reads u = v.
    pub fn path(&self, a: usize, b: usize, work: &mut Work) -> Result<Vec<(usize, usize, bool)>> {
        work.spend(self.parent.len())?;
        let mut prev = vec![None; self.parent.len()];
        let mut stack = vec![a];
        while let Some(u) = stack.pop() {
            if u == b {
                break;
            }
            for &(v, forward) in &self.edges[u] {
                if v != a && prev[v].is_none() {
                    prev[v] = Some((u, forward));
                    stack.push(v);
                }
            }
        }
        let mut path = vec![];
        let mut v = b;
        while v != a {
            let (u, forward) = prev[v].ok_or("Missing equality explanation")?;
            path.push((u, v, forward));
            v = u;
        }
        path.reverse();
        Ok(path)
    }
}
