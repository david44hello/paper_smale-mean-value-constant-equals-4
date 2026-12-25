<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-12-000015](https://palomar-registry.org/entry?id=PALOMAR-2026-11-12-000015&version=1). Also built by [Paperlane](https://pragyaangaur.dev/paperlane/lean/david44hello/paper_smale-mean-value-constant-equals-4.html).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered November 12, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_smale-mean-value-constant-equals-4/
<!-- LIVE-LINKS-END -->

# Smale's mean value constant (1981) equals 4: a Lean 4 proof

## What is proved

For a complex polynomial p of degree d >= 2 with p(0) = 0 and p'(0) = 1, let m(p) be the least value of |p(b)|/|b| over the critical points b of p (the zeros of p') (for p'(0) = 1 this is the paper's S(p)). Let K(d) be the supremum of m(p) over all such p of degree d, and let K* be the supremum of K(d) over all d >= 2. K* is Smale's mean value constant.

Two theorems in `Smale/P030/Contract.lean`:

1. `Smale.P030.kstar_eq_four`: the constant K* equals 4.

   ```lean
   theorem kstar_eq_four : Kstar = ((4 : ℝ) : EReal)
   ```

2. `Smale.P030.tendsto_Kd_four`: K(d) tends to 4 as d tends to infinity.

   ```lean
   theorem tendsto_Kd_four : Filter.Tendsto Smale.Kd Filter.atTop (nhds ((4 : ℝ) : EReal))
   ```

The definitions `Smale.Kd` and `Smale.Kstar` are in `Smale/Defs/Basic.lean`. They are taken in `EReal`, the extended real numbers, where every supremum exists.

The paper defines K(d) in its own normalization: p of degree d >= 2 with p(0) = 0 and p'(0) ≠ 0, and S(p) = the least value of |p(c)/(c p'(0))| over the critical points c of p. Dividing p by p'(0) shows that this gives the same K(d) and the same K*. The third theorem is the paper's Theorem 1.1 in the paper's own normalization, with the definitions `KdGen` and `KstarGen` of `Smale/P030/Rows/DefsGen.lean`:

3. `Smale.P030.Rows.thm_1_1`, in `Smale/P030/Rows/Thm11.lean`: K(d) tends to 4 as d tends to infinity, and K* = 4.

   ```lean
   theorem thm_1_1 : Tendsto KdGen atTop (𝓝 ((4 : ℝ) : EReal)) ∧ KstarGen = ((4 : ℝ) : EReal)
   ```

For the degreewise bounds in the short abstract, [`Smale.Koebe.Kd_le_four`](Smale/Proofs/CFLBound.lean#L374) proves K(d) ≤ 4 and [`Smale.P030.Kd_lt_four`](Smale/P030/Contract.lean#L427) proves K(d) < 4 for d ≥ 2. [`Smale.P030.Rows.KdGen_eq_Kd`](Smale/P030/Rows/Thm11.lean#L66) identifies this normalized K(d) with the paper’s K(d) in Theorem 1.1, so no finite degree attains the supremum.

## Taken as given

Nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The proof has no `sorry` and adds no axiom. `Challenge.lean` restates the three theorems with their proofs left open (`sorry`), as the Palomar registry asks; it is not part of the proof. The upper bound K* <= 4 (Smale's theorem) is proved here too, not assumed.

## How to verify

You need `elan`. The toolchain is fixed in `lean-toolchain` (Lean v4.35.0), and Mathlib is fixed at v4.35.0 in `lake-manifest.json`.

```
git clone --branch v3.10 https://github.com/david44hello/paper_smale-mean-value-constant-equals-4
cd paper_smale-mean-value-constant-equals-4/lean
lake exe cache get
lake build
```

Then, in a file that imports `Smale`, run:

```lean
#print axioms Smale.P030.kstar_eq_four
#print axioms Smale.P030.tendsto_Kd_four
#print axioms Smale.P030.Rows.thm_1_1
```

Each must print `[propext, Classical.choice, Quot.sound]`.

## Status

Of the paper's numbered results, only Theorem 1.1 is stated here in the paper's form. `lake comparator` accepted all three theorems above on November 11, 2026.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
