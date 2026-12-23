# Hindry's (2007) Generalized Szpiro Conjecture Holds in All Dimensions

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/JECUG.IFQER  
**Preprint (Zenodo, v3):** [10.5281/zenodo.25548845](https://doi.org/10.5281/zenodo.25548845) ([all versions: 10.5281/zenodo.25143998](https://doi.org/10.5281/zenodo.25143998))  
**Hexagon:** [hexagon:2612.01591](https://hexagonmath.org/2612.01591)  

## Abstract

Building on the bounded-degree truncated Vojta inequality for projective pairs of log general type (OpenAI, December 2026 preprint), we prove Hindry's (2007) generalized Szpiro conjecture in every dimension g >= 1 without assuming semistability. For every number field of degree at most d, every ε > 0, and every g-dimensional abelian variety of arbitrary reduction type, both the unstable Néron and stable Faltings heights are bounded by (g/2 + ε) times the sum of the normalized field discriminant and normalized log-conductor, up to an additive constant depending only on g, d, ε. This achieves Hindry's conjectured leading slope uniformly in bounded degree and proves the generalized Szpiro conjectures of Gao and Gu (August 2026 preprint). The proof combines Brunebarbe's hyperbolicity and higher-dimensional Arakelov inequality on Siegel moduli spaces with tame different–boundary cancellation, a standalone trace-dual conductor bound for g >= 2, and an analysis of minimal Weierstrass invariants on P^1 \ {0, 1, ∞} for g = 1.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). One standalone compared theorem formalizes the commutative-algebra and representation-theoretic core of Proposition 4.1 (equations (4.1)–(4.2)) and the g >= 2 conductor absorption step unconditionally; in the supporting library, 18 auxiliary arithmetic/algebra lemmas (Sections 2–5 and fixed-K equation (1.1)) and 2 interface-consistency witnesses are proved unconditionally, and 10 paper-level statements (Lemmas 3.1–3.3, Theorem 3.4, Remark 3.5, Corollary 1.2, Proposition 4.1, and Theorem 1.1) are proved from explicit hypotheses standing for cited results and arithmetic-geometry inputs passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Remark 3.6, effective computability for g = 1, and the arithmetic-geometry realizations (abelian varieties, Néron models, Weil restriction, the ℓ-adic Tate-module injection (4.3), heights, and Siegel moduli spaces) are not formalized in Lean.

## Contents

- `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.pdf` — Complete manuscript (v3, 21 pages, 2 figures, 1 table; Sections 1–6).
- `Goel_Hindry_2007_Generalized_Szpiro_Conjecture_All_Dimensions_v3.tex` — Self-contained single-file LaTeX source (all vector figures inline).

## Rights

Copyright (C) Dave Goel 2026. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 01:55:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
