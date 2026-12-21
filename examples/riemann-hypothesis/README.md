# Riemann hypothesis

This standalone VLean proof of Mathlib’s `RiemannHypothesis` comes from
[the compact Lean formalization of Levent Alpöge’s proof](https://github.com/gio54321/grh-lean/tree/5a9e26bc3a82b0fd49b81b78a68f1b1ac6c39611/grh-compact).

Run from this directory with `vlean` and Elan on your path.

```console
$ vlean comparator --claim riemannHypothesis.vclaim
Theorem riemannHypothesis 3ce705e034b7e6c30f5148f80d350c7f2eecde4e1f9bc0570b772d183fb3891d axioms=[Classical.choice,Quot.sound,propext]
Result: accepted
```

The full witness contains 403,374 leaves. These commands open `riemannZeta`.

```sh
tar -xzf riemannHypothesis.vlean.tar.gz
vlean open riemannHypothesis.vlean riemannZeta -o zeta.vclaim
```
