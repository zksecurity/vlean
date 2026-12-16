use super::*;

pub(super) fn partition(group: &[usize], unit: usize) -> impl DoubleEndedIterator<Item = &[usize]> {
    let at = group.iter().position(|&i| i == unit).unwrap();
    [&group[..at], &group[at..=at], &group[at + 1..]]
        .into_iter()
        .filter(|part| !part.is_empty())
}

pub(super) fn probe(index: usize, unit: usize) -> Reply {
    Reply {
        index,
        indices: vec![unit],
        cached: false,
        outcome: Outcome::Escalate,
        timings: RecordingTimings::default(),
    }
}
