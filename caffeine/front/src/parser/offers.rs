//! Search offers are editor metadata. A dot discards their visible prefix.
use std::{iter::Chain, ops::Range, slice, sync::Arc};

use caffeine_kernel::syntax::Pos;

type Offer = (Pos, String);
pub(super) type SharedOffers = Arc<[Offer]>;

/// An inherited offer prefix and a range in the proof body's shared offers.
#[derive(Clone, Debug, Default)]
pub struct Offers {
    inherited: Option<SharedOffers>,
    local: SharedOffers,
    range: Range<usize>,
}

impl Offers {
    pub fn iter(&self) -> Chain<slice::Iter<'_, Offer>, slice::Iter<'_, Offer>> {
        let inherited = self.inherited.as_deref().unwrap_or_default();
        inherited
            .iter()
            .chain(self.local[self.range.clone()].iter())
    }

    pub fn is_empty(&self) -> bool {
        self.range.is_empty() && self.inherited.as_deref().is_none_or(<[_]>::is_empty)
    }
}

impl<'a> IntoIterator for &'a Offers {
    type Item = &'a Offer;
    type IntoIter = Chain<slice::Iter<'a, Offer>, slice::Iter<'a, Offer>>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl FromIterator<Offer> for Offers {
    fn from_iter<T: IntoIterator<Item = Offer>>(items: T) -> Self {
        let local: SharedOffers = items.into_iter().collect();
        let range = 0..local.len();
        Self {
            inherited: None,
            local,
            range,
        }
    }
}

#[derive(Debug)]
pub(super) struct SearchEvent {
    pub pos: Pos,
    pub name: Option<String>,
    pub span: Range<usize>,
}

#[derive(Debug, Default)]
pub(super) struct SearchHistory {
    events: Vec<SearchEvent>,
    resets: Vec<usize>,
}

impl SearchHistory {
    pub fn push(&mut self, event: SearchEvent) {
        if event.name.is_none() {
            self.resets.push(self.events.len());
        }
        self.events.push(event);
    }

    pub fn append(&mut self, other: Self) {
        let start = self.events.len();
        self.resets
            .extend(other.resets.into_iter().map(|index| start + index));
        self.events.extend(other.events);
    }

    pub fn complete_at(&self, offset: usize) -> usize {
        self.events
            .partition_point(|event| event.span.end <= offset)
    }

    pub fn span(&self, index: usize) -> Option<&Range<usize>> {
        self.events.get(index).map(|event| &event.span)
    }

    pub fn written(&self) -> impl Iterator<Item = (Pos, Option<String>)> + '_ {
        self.events
            .iter()
            .map(|event| (event.pos, event.name.clone()))
    }

    pub fn inherit(&self) -> Option<SharedOffers> {
        let first = self.after_reset(self.events.len()).unwrap_or_default();
        let offers: SharedOffers = self.events[first..].iter().filter_map(offer).collect();
        (!offers.is_empty()).then_some(offers)
    }

    pub fn resolve(&self, completed: usize, visible: &mut Vec<(String, Range<usize>)>) {
        let first = self.after_reset(completed).map_or(0, |first| {
            visible.clear();
            first
        });
        visible.extend(
            self.events[first..completed]
                .iter()
                .filter_map(|event| Some((event.name.as_ref()?.clone(), event.span.clone()))),
        );
    }

    fn after_reset(&self, completed: usize) -> Option<usize> {
        let resets = self.resets.partition_point(|&index| index < completed);
        self.resets
            .get(resets.checked_sub(1)?)
            .map(|index| index + 1)
    }

    pub fn slots(&self, inherited: Option<SharedOffers>) -> SlotOffers<'_> {
        SlotOffers {
            events: self.events.iter().peekable(),
            inherited,
            local: self.events.iter().filter_map(offer).collect(),
            range: 0..0,
        }
    }
}

fn offer(event: &SearchEvent) -> Option<Offer> {
    Some((event.pos, event.name.as_ref()?.clone()))
}

/// Visits check sites in order, storing each written offer once per body.
pub(super) struct SlotOffers<'a> {
    events: std::iter::Peekable<slice::Iter<'a, SearchEvent>>,
    inherited: Option<SharedOffers>,
    local: SharedOffers,
    range: Range<usize>,
}

impl SlotOffers<'_> {
    pub fn at(&mut self, offset: usize) -> Offers {
        while self
            .events
            .peek()
            .is_some_and(|event| event.span.end <= offset)
        {
            let event = self.events.next().expect("peeked event");
            if event.name.is_some() {
                self.range.end += 1;
            } else {
                self.inherited = None;
                self.range.start = self.range.end;
            }
        }
        Offers {
            inherited: self.inherited.clone(),
            local: self.local.clone(),
            range: self.range.clone(),
        }
    }
}
