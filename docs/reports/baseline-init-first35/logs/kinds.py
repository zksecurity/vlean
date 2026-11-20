import json, sys
names = {0: ""}; kinds = {}
for line in open("target/c3-native-init.ndjson"):
    d = json.loads(line)
    if "in" in d:
        s = d.get("str") or d.get("num")
        p = names[s["pre"]]; c = s["str"] if "str" in d else str(s["i"])
        names[d["in"]] = c if not p else p + "." + c
    else:
        for k in ("thm", "def", "opaque", "axiom", "quot"):
            if k in d: kinds[names[d[k]["name"]]] = k
json.dump(kinds, open(sys.argv[1], "w"))
