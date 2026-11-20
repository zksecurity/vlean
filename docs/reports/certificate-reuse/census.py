"""Count first and repeated wire conclusions in a bincode kernel certificate.

Run from the repository root. Each input certificate has a separate fact set.
Publication rows with several bus messages are reported separately.
"""

import argparse
import collections
import json
import mmap
import re
import struct


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def read(self, length):
        start = self.pos
        self.pos += length
        return self.data[start:self.pos]

    def skip(self, length):
        self.pos += length

    def integer(self, fmt="<Q"):
        value, = struct.unpack_from(fmt, self.data, self.pos)
        self.skip(struct.calcsize(fmt))
        return value

    def fields(self):
        fields = {}
        for _ in range(self.integer()):
            name = self.read(self.integer()).decode()
            wire_type = self.integer("<I")
            if wire_type == 0:
                fields[name] = self.integer()
            elif wire_type == 1:
                fields[name] = self.read(32)
            else:
                assert wire_type == 2
                fields[name] = self.read(32 * self.integer())
        return fields

    def skip_stores(self):
        for store in range(4):
            self.skip(4)
            for _ in range(self.integer()):
                self.skip(12)
                tag = self.integer("<I")
                if store == 0:
                    if tag >= 9:
                        self.skip(self.integer() * (4 if tag == 9 else 1))
                    else:
                        self.skip(8 * (1, 2, 1, 2, 2, 2, 2, 3, 3)[tag])
                    self.skip(32)
                elif store == 1:
                    self.skip(8 * (1 + (0, 1, 2, 2, 1)[tag]))
                else:
                    self.skip(16 * tag + (24 if store == 2 else 16))
        for _ in range(self.integer()):
            self.skip(40)
            if self.integer("B"):
                self.skip(32 * self.integer())
        self.skip(4)
        for _ in range(self.integer()):
            self.skip(32)
            if self.integer("B"):
                self.skip(8)
            self.skip(40)
            if self.integer("<I"):
                self.skip(8)
        for _ in range(self.integer()):
            self.skip(104)
            self.fields()
            self.skip(32 * self.integer() + 2)
        self.skip(8 * self.integer())


def projection(rule):
    name = rule["rule"]
    if name.startswith(("adm-", "nested-publish-", "nested-spec-")) or name in {
        "family-ctor", "nested-map-seal", "admission-span"
    }:
        return None
    args = re.findall(r"[\w']+(?:\+[\w']+)?", rule["conclusion"])
    if name == "block-type":
        args[1] = "specs"
    elif name == "nested-site-replace":
        args[4] = "head"
    elif name == "ctor-parent":
        args = ["CtorOf", "k", "c", "j"]
    return args[0], tuple(tuple(int(x) if x.isdecimal() else x for x in arg.split("+"))
                          for arg in args[1:])


def count(path, schemas):
    first = set()
    local = collections.defaultdict(set)
    counts = collections.defaultdict(lambda: [0, 0, 0])
    maximum = 0
    with open(path, "rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as data:
        rows = Reader(data)
        rows.skip_stores()
        for _ in range(rows.integer()):
            name = rows.read(rows.integer()).decode()
            fields = rows.fields()
            rank = rows.integer() if rows.integer("B") else 0
            maximum = max(maximum, rank)
            spec = schemas[name]
            if spec is None:
                # Keep the complete publication witness and rank under its own rule.
                fact = (name, rank, tuple(sorted(fields.items())))
            else:
                relation, args = spec
                if relation == "NestedVisit" and fields["original"] == 1:
                    fields["local_sources"] = fields["recipe"] = 0
                terms = []
                for arg in args:
                    values = [fields[x] if isinstance(x, str) else x for x in arg]
                    terms.append(values[0] if len(values) == 1 else sum(values))
                fact = (relation, *terms)
            counts[name][0] += 1
            counts[name][1 + (fact in first)] += 1
            first.add(fact)
            local[name].add(fact)
        assert rows.pos == len(data)
    return dict(file=path, rule_rows=sum(v[0] for v in counts.values()),
                distinct=len(first), max_rank=maximum, rows_first_repeat=counts,
                distinct_by_rule={k: len(v) for k, v in local.items()})


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("certificates", nargs="+")
    with open("docs/rule-fields.json") as file:
        schemas = {s["rule"]: projection(s) for s in json.load(file)["rules"]}
    for path in args.parse_args().certificates:
        print(json.dumps(count(path, schemas), sort_keys=True), flush=True)
