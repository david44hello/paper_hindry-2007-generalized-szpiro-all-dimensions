# Trace-dual DVR lattice inclusion, tame inertia averaging, and Smith-normal-form conductor bounds

The [single compared theorem](RegistryChallenge.lean) proves the coordinate-free trace-dual DVR lattice inclusion `(π ^ δ) • M ⊆ Λ_S`, general DVR quotient length bound `0 ≤ c_v ≤ g δ / e`, tame inertia group averaging `im(Λ_S → W) = W^I` on `W = QuotSMulTop π M`, Smith-normal-form elementary-divisor length bound `Module.length S (M ⧸ Λ_S) ≤ (g - dim_κ W^I) · δ`, tame conductor refinement `c_v ≤ (1 - 1 / e)(a_v / 2)`, and `g ≥ 2` conductor absorption, formalizing the commutative-algebra and representation-theoretic core of [Section 4 (Proposition 4.1, lines 671–708, and `g ≥ 2` absorption, lines 895–903)](https://doi.org/10.5281/zenodo.25143998) (also posted on [Hexagon](https://hexagonmath.org/2612.01591)).

The [proof](RegistrySolution.lean) imports only Mathlib, and both statement and proof use zero custom definitions, zero custom interface structures, and zero custom axioms. The [guide](WHAT_TO_READ.md) explains the DVR length, Smith normal form, and tame group-averaging arguments and lists the [30 separate supporting declarations](CLAIM_MAP.tsv) in `HindrySzpiro` (17 unconditional core theorems, the unconditional fixed-`K` numerical implication `C28`, 2 inhabited interface consistency witnesses `C29`–`C30`, and 10 conditional paper-level results on explicit external interfaces). The comparison excludes Néron models, Weil restriction `Res_{S/R}`, the semiabelian special-fiber geometric argument (lines 710–717, including the `ℓ`-adic Tate-module injection eq. (4.3) at lines 711–714 and derivation of `2q ≤ a_v` at line 717), abelian varieties, Faltings/theta/Weil heights, Siegel moduli spaces, toroidal compactifications, Theorem 1.1 (line 296), Corollary 1.2 (line 309), Sections 3 and 5 (`g = 1`), and Remark 3.6.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 31 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
