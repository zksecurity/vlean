"""Write the fixed Lean 4.36 Init recording workload to stdout."""
import json

# Unit ranges are half open. Row estimates fix the dispatch order between runs.
groups = [
    (646437, 0, 1238),
    (6211, 4421, 4426),
    (666941, 5492, 5695),
    (317975, 10257, 10509),
    (486685, 14823, 14937),
    (748643, 18408, 18561),
    (615497, 21761, 22050),
    (318785, 25325, 25442),
    (493356, 29117, 29362),
    (618943, 32486, 32761),
    (891296, 36868, 37086),
    (680976, 41254, 41451),
    (98958, 41081, 41106),
    (733417, 41075, 41081, 47191, 47498),
    (398682, 52259, 52397),
    (631179, 57117, 57337),
]
jobs = []
for rows, *bounds in groups:
    indices = []
    for first, end in zip(bounds[::2], bounds[1::2]):
        indices.extend(range(first, end))
    jobs.append(dict(indices=indices, rows=rows))
print(json.dumps(jobs))
