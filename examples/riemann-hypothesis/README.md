# Riemann hypothesis

This archived example uses hash v6. Use the CLI from commit `0a94f8e85` with these artifacts.

This standalone VLean proof of Mathlib’s `RiemannHypothesis` comes from
[the compact Lean formalization of Levent Alpöge’s proof](https://github.com/gio54321/grh-lean/tree/13a36bd23f0dc36958ae65956f0ff23d5b4220a1/grh-compact).

The compact claim combines the [Mathlib proof](../mathlib/) with the original
compact formalization. Verification starts at the empty root and needs only
the claim and the challenge. Run from this directory with `vlean` and Elan
on your path.

```console
$ vlean comparator --claim riemannHypothesis.vclaim
Theorem riemannHypothesis 3ce705e034b7e6c30f5148f80d350c7f2eecde4e1f9bc0570b772d183fb3891d axioms=[Classical.choice,Quot.sound,propext]
Result: accepted
```

To open another declaration, first [unpack the Mathlib publication](../mathlib/README.md).
The RH publication stores 38,906 new declarations and references the base
layout for the other 739,452. Both files are needed to open `riemannZeta`.

```sh
tar -xzf riemannHypothesis.vlean.tar.gz
vlean open riemannHypothesis.vlean riemannZeta --base ../mathlib/Mathlib.vlean -o zeta.vclaim
```

See the [run configuration and timings](../../docs/gpu-proving.md#published-examples).
