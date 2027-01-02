# Mathlib

This archived example uses hash v6. Use the CLI from commit `0a94f8e85` with these artifacts.

This [publication](Mathlib.vlean.gz) covers 739,452 declarations from the Lean
4.36 Mathlib export, including Init and Std. Its proof starts at the empty
tree. The [RH example](../riemann-hypothesis/) extends this exact tree.

Run from this directory. The gzip file is stored with Git LFS. If your
checkout already contains the full file, skip the first command.

```sh
git lfs pull --include="examples/mathlib/Mathlib.vlean.gz"
gzip -dc Mathlib.vlean.gz > Mathlib.vlean
echo '824c86f34648309ad05ba443fb106603aa1e1b51bc412aecf544efe8258cec60  Mathlib.vlean' | sha256sum -c -
```

Open one theorem and verify its address with the three permitted Lean axioms.

```sh
vlean open Mathlib.vlean TensorProduct.AlgebraTensorModule.rTensor_tensor -o tensor.vclaim
vlean verify tensor.vclaim \
  --address 34f0bf7115f1b58f3464c49408b49a9836be9067090ee8d10568ef892ac3cbc2 \
  --allow-axiom 060a036f61da9c9d1e07c555315561cf5d99b2a846b8d9f2670066a346c33bbc \
  --allow-axiom 194c418f2ddc888028cf4061091a7188025ab09736d184bb490a0b512f7427c8 \
  --allow-axiom 76f1e97f01a1cc483784e2a96c6400c27505e1087211bd60446b46330b1e9bc4
```

The publication root is `084ec02d5f6f05d4519ba5ab1c796e6074e1bdc65bbf960f19fe5afa51875979`.
See [how the examples were produced and checked](../../docs/gpu-proving.md#published-examples).
