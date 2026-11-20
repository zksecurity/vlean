import json, subprocess, sys, time, hashlib
B = "target/baseline"; EXPORT = "target/c3-native-init.ndjson"
m = json.load(open(f"{B}/run/manifest.json")); root = m["after_root"]
def name(t): return [{"str": c} for c in t.split(".")]
def pos(t): return next((i, j) for i, xs in enumerate(m["batches"]) for j, e in enumerate(xs) if e["name"] == t)
def run(label, theorem, opening_of, root=root):
    b, e = pos(opening_of)
    pol = f"{B}/verify/{label}.policy.json"; op = f"{B}/verify/{label}.opening.json"
    json.dump({"root": root, "theorem": name(theorem), "allowed_axioms": [], "before": []}, open(pol, "w"))
    oarg = [f"{B}/bin/vlean-plan", "opening", f"{B}/run/manifest.json", str(b), str(e)]
    open(op, "wb").write(subprocess.check_output(oarg))
    varg = ["/usr/bin/time", "-f", "%e %M", f"{B}/bin/vlean-verify", EXPORT, pol, op, f"{B}/run/final.proof"]
    r = subprocess.run(varg, capture_output=True, text=True)
    el, kib = r.stderr.strip().splitlines()[-1].split()
    try: reply = json.loads(r.stdout)
    except Exception: reply = None
    rec = {"label": label, "theorem": theorem, "opening_of": opening_of, "batch": b, "entry": e,
           "opening_argv": oarg, "verifier_argv": varg[3:], "exit": r.returncode, "seconds": float(el), "peak_rss_kib": int(kib),
           "reply": reply, "stderr": "\n".join(r.stderr.strip().splitlines()[:-1])[-1500:]}
    print(label, theorem, "exit", r.returncode, el, "s", kib, "KiB", (reply or {}).get("conditional"), rec["stderr"][-300:].replace("\n"," | "), flush=True)
    return rec
out = []
for t in ["Subtype.mk", "IO.RealWorld.nonemptyType", "Nat.le.refl", "instPowNat"]:
    out.append(run("accept-" + t, t, t))
out.append(run("reject-outside-Iff.mp", "Iff.mp", "Subtype.mk"))
out.append(run("reject-outside-PProd.mk", "PProd.mk", "instPowNat"))
bad = list(root); bad[0] = (bad[0] + 1) % 2013265921
out.append(run("reject-wrong-root-Subtype.mk", "Subtype.mk", "Subtype.mk", bad))
json.dump(out, open(f"{B}/verify/results.json", "w"), indent=2)
