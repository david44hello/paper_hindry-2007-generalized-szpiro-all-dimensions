/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import HindrySzpiro.Defs.Interfaces
public import HindrySzpiro.Proofs.Dimensions
public import HindrySzpiro.Proofs.TraceDual
public import HindrySzpiro.Proofs.LocalDiscBoundary
public import HindrySzpiro.Proofs.EllipticLocal
public import HindrySzpiro.Proofs.MainAssembly
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

@[expose] public section
noncomputable section
namespace HindrySzpiro

open scoped BigOperators Classical

/-!
# Paper Statement Surface

This file presents the Lean 4 statements and verified proofs for:
1. All pure-Mathlib unconditional core theorems underlying the paper (dimension parameters,
   Arakelov convex slope optimization, rational `η` choice for `g = 1`, `ℓ₂`-vs-`ℓ_∞` norm
   bound, wild different inequality, Proposition 4.1's trace-dual lattice inclusion,
   DVR quotient length bounds via `Module.length` and `Submodule.exists_smith_normal_form_of_rank_eq`,
   tame group averaging, `g ≥ 2` conductor absorption & `g = 1` crossover failure, and
   Section 5's local minimal-Weierstrass & `v | 6` bounds); and
2. Conditional arithmetic versions of the following results of the paper
   (Lemma 3.1, Lemma 3.2, Lemma 3.3, Theorem 3.4, Remark 3.5, Corollary 1.2,
   Proposition 4.1, Theorem 1.1, and the fixed-`K` Hindry inequality eq. (1.1);
   Remark 3.6 and effective computability for `g = 1` are not included),
   together with inhabited non-vacuity witness theorems for all interface structures.
-/

/-! ### Part I: Pure-Mathlib Unconditional Core Theorems -/

/-- Section 2.2 (`eq:dim-params`): For every `g ≥ 1`, `G = 8g` and `n_G = 24(4G + 1)`
satisfy `n_G = 768g + 24`, `n_G > 12G`, `3 ∣ n_G`, `8 ∣ n_G`, `2 ∣ n_G`, and `3 ≤ n_G`. -/
theorem dim_params_properties (g : ℕ) (hg : 1 ≤ g) :
    levelN g = 768 * g + 24 ∧
    levelN g > 12 * dimG g ∧
    3 ∣ levelN g ∧
    8 ∣ levelN g ∧
    2 ∣ levelN g ∧
    3 ≤ levelN g :=
  Proofs.dim_params_properties_proof g hg

/-- Section 3.2 (Arakelov convex combination weights): For `g ≥ 1`, `τ₀ > 0`, `a ≥ 1`,
setting `b_a = (aG/2 + 1/τ₀)⁻¹`, `w₁ = b_a · (aG/2)`, and `w₂ = b_a / τ₀` gives
positive convex weights summing to `1` that combine `2/G` and `τ₀` into `b_a · a` and `b_a`. -/
theorem convex_slope_combination (g a : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (τ₀ : ℝ) (hτ : 0 < τ₀) :
    let b := slopeAux g τ₀ a
    let w₁ := b * ((a : ℝ) * (dimG g : ℝ) / 2)
    let w₂ := b / τ₀
    0 < b ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
    w₁ * (2 / (dimG g : ℝ)) = b * (a : ℝ) ∧
    w₂ * τ₀ = b :=
  Proofs.convex_slope_combination_proof g a hg ha τ₀ hτ

/-- Section 3.2 (`eq:a-eta-choice`): For every `g ≥ 1`, `τ₀ > 0`, `ε > 0`, there exist
an integer `a ≥ 1` and a real `0 < η < 1` such that
`(8 a (1 - η) b_a)⁻¹ ≤ g/2 + ε`. -/
theorem exists_slope_params (g : ℕ) (hg : 1 ≤ g) (τ₀ ε : ℝ) (hτ : 0 < τ₀) (hε : 0 < ε) :
    ∃ (a : ℕ) (η : ℝ), 1 ≤ a ∧ 0 < η ∧ η < 1 ∧
      (8 * (a : ℝ) * (1 - η) * slopeAux g τ₀ a)⁻¹ ≤ (g : ℝ) / 2 + ε :=
  Proofs.exists_slope_params_proof g hg τ₀ ε hτ hε

/-- Section 5 (rational tolerance choice for `[OAI26]` Corollary 1.1): For every real
`ε > 0`, there exists a rational `η : ℚ` with `0 < η < 1/6` such that `η' := η / (1 - η)`
is positive rational, `(1 - η)(1 + η') = 1`, and `(2 - 12 η)⁻¹ ≤ 1/2 + ε`. -/
theorem exists_elliptic_rational_eta (ε : ℝ) (hε : 0 < ε) :
    ∃ (η : ℚ), 0 < (η : ℝ) ∧ (η : ℝ) < 1 / 6 ∧
      let η' : ℚ := η / (1 - η)
      0 < η' ∧ (1 - (η : ℝ)) * (1 + (η' : ℝ)) = 1 ∧
      (2 - 12 * (η : ℝ))⁻¹ ≤ 1 / 2 + ε :=
  Proofs.exists_elliptic_rational_eta_proof ε hε

/-- Section 3.1 (Lemma 3.3 `ℓ₂`-vs-`ℓ_∞` comparison): For any finite nonempty index type `ι`
and vector `v : ι → ℂ`, `√(∑ i, ‖v i‖²) ≤ √(#ι) · sup_i ‖v i‖`. -/
theorem ell2_le_sqrt_card_mul_ellInf {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) :=
  Proofs.ell2_le_sqrt_card_mul_ellInf_proof v

/-- Log form of `ell2_le_sqrt_card_mul_ellInf` for any nonzero complex vector
(individual coordinates may vanish as long as at least one coordinate is nonzero). -/
theorem log_ell2_le_log_ellInf {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℂ)
    (hv : ∃ i : ι, v i ≠ 0) :
    (1 / 2 : ℝ) * Real.log (∑ i : ι, ‖v i‖ ^ 2) ≤
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) +
        (1 / 2 : ℝ) * Real.log (Fintype.card ι : ℝ) :=
  Proofs.log_ell2_le_log_ellInf_proof v hv

/-- Section 3.1 (`eq:wild-diff`): For `p ≥ 2`, `1 ≤ e_w ≤ D_G`, `1 ≤ e_vp`,
`e_w - 1 + e_w · e_vp · v_p(e_w) ≤ e_w · e_vp · (1 + log D_G / log p)`. -/
theorem wild_different_exponent_bound (p e_w e_vp D_G : ℕ)
    (hp : 2 ≤ p) (hew : 1 ≤ e_w) (hevp : 1 ≤ e_vp) (hle : e_w ≤ D_G) :
    ((e_w - 1 + e_w * e_vp * Nat.factorization e_w p : ℕ) : ℝ) ≤
      ((e_w * e_vp : ℕ) : ℝ) * (1 + Real.log (D_G : ℝ) / Real.log (p : ℝ)) :=
  Proofs.wild_different_exponent_bound p e_w e_vp D_G hp hew hevp hle

/-- Section 4 (Proposition 4.1, trace-dual inclusion `eq:trace-inclusions`):
Over commutative rings `R` and `S` with `[Algebra R S]`, given an `R`-submodule `Λ` of an
`S`-module `M`, an `S`-submodule `Λ' ≤ M`, an `R`-linear trace map `Tr : M →ₗ[R] M` with
`Tr(Λ') ⊆ Λ`, a finite family `b : ι → S`, and dual elements `d : ι → S` for `t : S`
satisfying the trace-dual expansion `∀ z ∈ Λ', t • z = ∑ i, b i • Tr (d i • z)`,
we have `t • z ∈ Submodule.span S (Λ : Set M)` for every `z ∈ Λ'`. -/
theorem trace_dual_lattice_inclusion {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Fintype ι]
    (Λ : Submodule R M) (Λ' : Submodule S M) (Tr : M →ₗ[R] M)
    (hTr : ∀ z ∈ Λ', Tr z ∈ Λ)
    (b d : ι → S) (t : S)
    (hdual : ∀ z ∈ Λ', t • z = ∑ i : ι, b i • Tr (d i • z)) :
    ∀ z ∈ Λ', t • z ∈ Submodule.span S (Λ : Set M) :=
  Proofs.trace_dual_lattice_inclusion_proof Λ Λ' Tr hTr b d t hdual

/-- Coordinate specialization of `trace_dual_lattice_inclusion` on `M = Fin g → S` where the
trace-dual identity is derived directly from a ring-level trace-dual basis `{b_i}, {d_i}`
of `S` over `R` (`∀ s : S, ∑ i, b i * algebraMap R S (Tr_S (d i * s)) = t * s`). -/
theorem trace_dual_coord_inclusion {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] (g : ℕ) (Tr_S : S →ₗ[R] R)
    (b d : ι → S) (t : S)
    (hbasis : ∀ s : S, ∑ i : ι, b i * algebraMap R S (Tr_S (d i * s)) = t * s)
    (Λ : Submodule R (Fin g → S)) (Λ' : Submodule S (Fin g → S))
    (hTr : ∀ z ∈ Λ', (fun j => algebraMap R S (Tr_S (z j))) ∈ Λ) :
    ∀ z ∈ Λ', t • z ∈ Submodule.span S (Λ : Set (Fin g → S)) :=
  Proofs.trace_dual_coord_inclusion_proof g Tr_S b d t hbasis Λ Λ' hTr

/-- Section 4 (Proposition 4.1, DVR quotient length for `(π^k)`): Over any discrete valuation
ring `S` with uniformizer `π` (`Irreducible π`), `Module.length S (S ⧸ Ideal.span {π ^ k}) = k`. -/
theorem dvr_length_quotient_pow_uniformizer {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) (k : ℕ) :
    Module.length S (S ⧸ Ideal.span ({π ^ k} : Set S)) = k :=
  Proofs.dvr_length_quotient_pow_uniformizer_proof π hπ k

/-- Section 4 (Proposition 4.1, general bound `0 ≤ c_v ≤ g δ / e`): Over any discrete
valuation ring `S` with uniformizer `π`, for any free rank-`g` `S`-module `M` and submodule
`N ≤ M` satisfying `(π ^ δ) • M ≤ N`, we have `Module.length S (M ⧸ N) ≤ g * δ`. -/
theorem dvr_quotient_length_le_rank_mul_delta {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M]
    (π : S) (hπ : Irreducible π) (g δ : ℕ) (b : Module.Basis (Fin g) S M)
    (N : Submodule S M) (hinc : ∀ z : M, (π ^ δ) • z ∈ N) :
    Module.length S (M ⧸ N) ≤ (g * δ : ℕ) :=
  Proofs.dvr_quotient_length_le_rank_mul_delta_proof π hπ g δ b N hinc

/-- Section 4 (Proposition 4.1, tame inertia averaging): Let a finite group `I` act `κ`-linearly
on a vector space `W` over a field `κ` with `(Fintype.card I : κ) ≠ 0`. If a subspace `U ≤ W`
lies inside the `I`-fixed points and contains every `I`-orbit sum `∑ σ : I, σ • w`, then
`U` equals the `I`-fixed subspace. -/
theorem tame_group_averaging_eq_fixedPoints {κ W I : Type*} [Field κ] [AddCommGroup W]
    [Module κ W] [Group I] [Fintype I] [DistribMulAction I W] [SMulCommClass I κ W]
    (hcard : (Fintype.card I : κ) ≠ 0)
    (U : Submodule κ W)
    (hU_le : ∀ u ∈ U, ∀ σ : I, σ • u = u)
    (hTr : ∀ w : W, (∑ σ : I, σ • w) ∈ U) :
    ∀ w : W, w ∈ U ↔ ∀ σ : I, σ • w = w :=
  Proofs.tame_group_averaging_eq_fixedPoints_proof hcard U hU_le hTr

/-- Section 4 (Proposition 4.1, tame elementary-divisor rank bound `c_v ≤ (1 - 1/e) q`):
Over any discrete valuation ring `S` with uniformizer `π` and residue field
`κ := S ⧸ Ideal.span {π}`, let `M` be a free rank-`g` `S`-module and `N ≤ M` a submodule
with `(π ^ δ) • M ≤ N`. If the reduction image `redModImage π b N` has `κ`-dimension
`g - q` (for `q ≤ g`), then `Module.length S (M ⧸ N) ≤ q * δ`. -/
theorem dvr_tame_quotient_length_le_q_mul_delta {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M]
    (π : S) (hπ : Irreducible π) (g δ q : ℕ) (hq : q ≤ g)
    (b : Module.Basis (Fin g) S M) (N : Submodule S M)
    (hinc : ∀ z : M, (π ^ δ) • z ∈ N)
    (hdim : Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b N) = g - q) :
    Module.length S (M ⧸ N) ≤ (q * δ : ℕ) :=
  Proofs.dvr_tame_quotient_length_le_q_mul_delta_proof π hπ g δ q hq b N hinc hdim

/-- Section 4 (Conductor absorption for `g ≥ 2` and `a_v ≤ 1` vanishing):
For `g ≥ 2`, `e ≥ 1`, `q, a_v : ℕ`, `c_v ≥ 0`, `ε > 0`, if `2q ≤ a_v` and
`c_v ≤ (1 - 1/e) q`, then (1) `a_v ≤ 1 → q = 0 ∧ c_v = 0`,
(2) `a_v ≥ 2 → c_v ≤ a_v / 2 ∧ a_v / 2 ≤ (g/2)(a_v - 1)`, and
(3) `(if a_v = 0 then 0 else g/2 + ε) + c_v ≤ (g/2 + ε) a_v`. -/
theorem tame_conductor_budget_ge2 (g e q a_v : ℕ) (c_v ε : ℝ)
    (hg : 2 ≤ g) (he : 1 ≤ e) (hc0 : 0 ≤ c_v) (hε : 0 < ε)
    (hqa : 2 * q ≤ a_v) (hcv : c_v ≤ (1 - 1 / (e : ℝ)) * (q : ℝ)) :
    (a_v ≤ 1 → q = 0 ∧ c_v = 0) ∧
    (2 ≤ a_v → c_v ≤ (a_v : ℝ) / 2 ∧ (a_v : ℝ) / 2 ≤ ((g : ℝ) / 2) * ((a_v : ℝ) - 1)) ∧
    ((if a_v = 0 then (0 : ℝ) else (g : ℝ) / 2 + ε) + c_v ≤ ((g : ℝ) / 2 + ε) * (a_v : ℝ)) :=
  Proofs.tame_conductor_budget_ge2_proof g e q a_v c_v ε hg he hc0 hε hqa hcv

/-- Section 4 / Section 5 crossover witness: at `g = 1` and `a_v = 2`, the inequality
`a_v / 2 ≤ (g/2)(a_v - 1)` fails (`1 > 1/2`), necessitating the `ℙ¹ \ {0,1,∞}` route. -/
theorem g1_crossover_fails :
    ((2 : ℝ) / 2) > ((1 : ℝ) / 2) * ((2 : ℝ) - 1) :=
  Proofs.g1_crossover_fails_proof

/-- Section 5 (`eq:local-elliptic`): For `u_v, b_v, a_v, R_v : ℕ` with `m_v = min(3 u_v, 2 b_v) < 12`,
`R_v ≤ 1`, good reduction (`a_v = 0 → m_v = 0 ∧ (R_v = 1 → 1 ≤ u_v + b_v)`), and
multiplicative reduction (`a_v = 1 → u_v = 0`), we have `R_v + m_v ≤ u_v + b_v + a_v`
(equivalently `(R_v : ℤ) + m_v - u_v - b_v ≤ a_v`). -/
theorem elliptic_local_ineq_v_ndiv_6 (u_v b_v a_v R_v : ℕ)
    (hm : min (3 * u_v) (2 * b_v) < 12)
    (hR : R_v ≤ 1)
    (hgood : a_v = 0 → min (3 * u_v) (2 * b_v) = 0 ∧ (R_v = 1 → 1 ≤ u_v + b_v))
    (hmult : a_v = 1 → u_v = 0) :
    (R_v : ℤ) + (min (3 * u_v) (2 * b_v) : ℤ) - (u_v : ℤ) - (b_v : ℤ) ≤ (a_v : ℤ) :=
  Proofs.elliptic_local_ineq_v_ndiv_6 u_v b_v a_v R_v hm hR hgood hmult

/-- Section 5 (`v | 6` uniform bound): Under the denominator bounds at `v | 2` and `v | 3`
and local degree identities `∑_{v|p} e(v|p) f(v|p) = d_K`, we have
`(1/d_K) ∑_{v|2} (1 + m_v) log N_v + (1/d_K) ∑_{v|3} (1 + m_v) log N_v ≤ 25 log 2 + 19 log 3`. -/
theorem elliptic_places_div_6_bound {ι : Type*} (d_K : ℕ) (hdK : 1 ≤ d_K)
    (S2 S3 : Finset ι) (e_vp f_vp m_v : ι → ℕ) (logNv : ι → ℝ)
    (he : ∀ v, 1 ≤ e_vp v)
    (hlog2 : ∀ v ∈ S2, logNv v = (f_vp v : ℝ) * Real.log 2)
    (hlog3 : ∀ v ∈ S3, logNv v = (f_vp v : ℝ) * Real.log 3)
    (hdeg2 : ∑ v ∈ S2, e_vp v * f_vp v = d_K)
    (hdeg3 : ∑ v ∈ S3, e_vp v * f_vp v = d_K)
    (hm2 : ∀ v ∈ S2, m_v v < max (12 + 3 * (4 * e_vp v)) (12 + 2 * (5 * e_vp v)))
    (hm3 : ∀ v ∈ S3, m_v v < max (12 + 3 * e_vp v) (12 + 2 * (3 * e_vp v))) :
    (1 / (d_K : ℝ)) * (∑ v ∈ S2, (1 + (m_v v : ℝ)) * logNv v +
                       ∑ v ∈ S3, (1 + (m_v v : ℝ)) * logNv v) ≤ ellipticDivSixConst :=
  Proofs.elliptic_places_div_6_bound d_K hdK S2 S3 e_vp f_vp m_v logNv he hlog2 hlog3 hdeg2 hdeg3 hm2 hm3

/-! ### Part II: Numbered Paper Results (Main Theorems, Lemmas, Proposition, Corollary) -/

/-- Lemma 3.1 (Empty interior exceptional locus via Brunebarbe `[Bru20a]`):
For every `g ≥ 1`, `(X°, Δ)` is of log general type and `E(X°, Δ) = Δ`
(equivalently, `U = X° \ E(X°, Δ) = A_G(n_G)°`). -/
theorem lem_empty_exc (g : ℕ) (hg : 1 ≤ g) (I : EmptyExcInput g) :
    I.logGeneralType I.wholeVariety ∧
    (∀ x : I.Point, exceptionalLocus I x ↔ I.isBoundary x) :=
  Proofs.lem_empty_exc_proof g hg I

/-- Lemma 3.2 (Discriminant and truncated boundary bounds on `K'`):
(1) Field-enlargement monotonicity `d(F) + N^{(1)}_F ≤ d(K') + N^{(1)}_{K'}`;
(2) Tame and wild discriminant bound `eq:disc-bound` with explicit `C_disc(g)`;
(3) Truncated boundary bound `eq:boundary-count` and exact tame cancellation `eq:tame-cancel`. -/
theorem lem_disc_boundary (g : ℕ) (D : DiscBoundaryData g) :
    (D.dF_val + D.N1_F ≤ D.dK'_val + D.N1_K') ∧
    (D.dK'_val ≤ D.dK_val +
      (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
      (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_pg, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
      wildDiscConst D.S_G D.D_G) ∧
    (D.N1_K' ≤ (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v) ∧
    (D.dK'_val + D.N1_K' ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G) :=
  Proofs.lem_disc_boundary g D

/-- Lemma 3.3 (One-sided Hodge height comparison):
With explicit `c₃(G) := c₂(G) + log N_Θ + c₁(G)/4 > 0`, every interior point satisfies
`h_Fal(B) ≤ h_ω(x) + c₃(G)`. -/
theorem lem_hodge_height (G : ℕ) (hG : 1 ≤ G) (H : HodgeHeightInput G) :
    let c3 := H.c2 + Real.log (thetaCount G : ℝ) + H.c1 / 4
    0 < c3 ∧ ∀ x : H.Point, H.hFal x ≤ H.hOmega x + c3 :=
  Proofs.lem_hodge_height_proof G hG H

/-- Theorem 3.4 (Sharp Stable Generalized Szpiro Inequality, `eq:stable-szpiro`):
Building on Premise (V) (`[OAI26]` Thm. B & Thm. 14.1 preprint) and Brunebarbe's
Arakelov slope (`[Bru20b]` preprint), for every `g, d ≥ 1` and `ε > 0`, there exists
`C_Szp(g, d, ε) > 0` such that every `A/K` with `[K : ℚ] ≤ d` satisfies
`h_Fal(A) ≤ (g/2 + ε)(d(K) + d_K⁻¹ ∑_{v ∈ B_mult ⊔ B_pg} log N_v) + C_Szp`. -/
theorem thm_stable_szpiro (g d : ℕ) (ctx : StableSzpiroContext g d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_Szp : ℝ, 0 < C_Szp ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        C_Szp :=
  Proofs.thm_stable_szpiro_proof g d ctx ε hε fun D =>
    have h := Proofs.lem_disc_boundary g D
    le_trans h.1 h.2.2.2

/-- Remark 3.5 (Unsharp linear slope without `[Bru20b]`): Applying Premise (V) directly to
`H₀` with `c = τ₀ / 2` and `m_G H₀ - ω` very ample (`h_ω ≤ m_G h_{H_0} + c_M`) already
yields a linear stable Szpiro bound with slope `m_G / (4 τ₀)` (zero `[Bru20b]` input). -/
theorem rem_modularity_unsharp (g d m_G : ℕ) (hm : 1 ≤ m_G)
    (ctx : BaseModuliContext g d) (c_M : ℝ)
    (h_amp : ∀ x : ctx.Point, ctx.premiseV.hOmega x ≤ (m_G : ℝ) * ctx.premiseV.hH0 x + c_M)
    (h_V0 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ctx.Point, ctx.premiseV.degOverK0 x ≤ d * ctx.D_G →
      (ctx.premiseV.τ₀ / 2) * ctx.premiseV.hH0 x ≤ ctx.premiseV.dF x + ctx.premiseV.N1F x + C₀) :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((m_G : ℝ) / (4 * ctx.premiseV.τ₀)) *
        ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) + C_lin :=
  Proofs.rem_modularity_unsharp_proof g d m_G hm ctx c_M h_amp h_V0 fun D =>
    have h := Proofs.lem_disc_boundary g D
    le_trans h.1 h.2.2.2

/-- Corollary 1.2 (Non-Semistable Master Bound and Gao–Gu Conjectures 12.1 & 1.7):
(1) Non-semistable master bound (`eq:master-nonss`) and `K = ℚ, ε = 1/2` specialization
    with slope `(g+1)/2` (`eq:master-Q`);
(2) Linear generalized Szpiro for semistable `A/K` (`[GG26]` Conj. 12.1, `eq:gg-121`);
(3) Weak generalized Szpiro (`[GG26]` Conj. 1.7, `eq:gg-17`: `s_{A/K} ≤ κ₁` and
    `h_Fal(A) ≤ κ₂ h_∂(A)`). -/
theorem cor_master_gg (g d : ℕ) (ctx : StableSzpiroContext g d)
    (dK_fixed : ℕ) (dK_val_fixed : ℝ) (GG : GaoGuSemistableData ctx dK_fixed dK_val_fixed) :
    (∀ ε : ℝ, 0 < ε → ∃ C_Szp : ℝ, 0 < C_Szp ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        C_Szp) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A : ctx.AV, (ctx.discData A).d_K = 1 → (ctx.discData A).dK_val = 0 →
      ctx.hFal A ≤ (((g : ℝ) + 1) / 2) * badLogSum (ctx.discData A) + C₂) ∧
    (∀ ε : ℝ, 0 < ε → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      ctx.hFal A ≤ (((g : ℝ) / 2 + ε) / (dK_fixed : ℝ)) * GG.logCond A + κ₃) ∧
    (∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      GG.sRatio A ≤ κ₁ ∧ ctx.hFal A ≤ κ₂ * GG.hBoundTotal A) :=
  Proofs.cor_master_gg_proof g d ctx dK_fixed dK_val_fixed GG fun D =>
    have h := Proofs.lem_disc_boundary g D
    le_trans h.1 h.2.2.2

/-- Proposition 4.1 (Trace-dual Néron Lie-lattice conductor bound, `eq:cv-bounds`):
Over a discrete valuation ring `S` with uniformizer `π`, for a free rank-`g` lattice `M`
and submodule `N ≤ M` with `π^δ • M ≤ N` and ramification index `e ≥ 1`, defining
`c_v := (Module.length S (M ⧸ N)).toNat / e`:
(1) `0 ≤ c_v ≤ g δ / e`; and
(2) In the tame case (`δ = e - 1`, `dim_κ (redModImage π b N) = g - q` with `q ≤ g`, and
    `2q ≤ a_v`), `c_v ≤ (1 - 1/e) * (a_v / 2)`. -/
theorem prop_trace_dual {S M : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [AddCommGroup M] [Module S M] (π : S) (hπ : Irreducible π)
    (g δ e : ℕ) (he : 1 ≤ e) (b : Module.Basis (Fin g) S M)
    (N : Submodule S M) (hinc : ∀ z : M, (π ^ δ) • z ∈ N) :
    let c_v : ℝ := ((Module.length S (M ⧸ N)).toNat : ℝ) / (e : ℝ)
    (0 ≤ c_v ∧ c_v ≤ (g : ℝ) * (δ : ℝ) / (e : ℝ)) ∧
    (∀ (q a_v : ℕ), δ = e - 1 → q ≤ g → 2 * q ≤ a_v →
      Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b N) = g - q →
      c_v ≤ (1 - 1 / (e : ℝ)) * ((a_v : ℝ) / 2)) :=
  Proofs.prop_trace_dual_proof π hπ g δ e he b N hinc

/-- Theorem 1.1 for `g ≥ 2` (Hindry's Generalized Szpiro Conjecture, `eq:hindry-main`):
Derives the wild bound `c_v ≤ g e(v|p)(1 + log_p D_G)`, tame bound `c_v ≤ (1 - 1/e_v) q_v`,
and `2 q_v ≤ a_v` from raw elementary-divisor and Tate-module data in `UnstableJumpContext`,
combines with Theorem 3.4, and absorbs `c_v ≤ (g/2)(a_v - 1)`. -/
theorem thm_hindry_szpiro_ge2 (g d : ℕ) (ctx : UnstableJumpContext g d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_HS : ℝ, 0 < C_HS ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ctx.hFalt A ∧
      ctx.hFalt A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + ctx.F_K A) + C_HS :=
  Proofs.thm_hindry_szpiro_ge2_proof g d ctx ε hε
    (fun D => have h := Proofs.lem_disc_boundary g D; le_trans h.1 h.2.2.2)
    Proofs.wild_different_exponent_bound

/-- Theorem 1.1 for `g = 1` (Elliptic curves via `ℙ¹ \ {0, 1, ∞}`, Section 5):
Handles both Case 1 (`C_4 C_6 = 0`) and Case 2 (`C_4 C_6 ≠ 0`, using `[OAI26]` Corollary 1.1
at positive rational tolerance `η'`). -/
theorem thm_hindry_szpiro_g1 (d : ℕ) (ctx : EllipticSzpiroContext d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_HS : ℝ, 0 < C_HS ∧ ∀ E : ctx.EC,
      ctx.hFal E ≤ ctx.hFalt E ∧
      ctx.hFalt E ≤ ((1 : ℝ) / 2 + ε) * (ctx.dK_val E + ctx.F_K E) + C_HS :=
  Proofs.thm_hindry_szpiro_g1 d ctx ε hε

/-- Theorem 1.1 (Hindry's Generalized Szpiro Conjecture in All Dimensions `g ≥ 1`,
`eq:hindry-main`): Unified all-dimension statement covering both `g = 1` (Section 5) and
`g ≥ 2` (Sections 3–4). -/
theorem thm_hindry_szpiro (g d : ℕ) (hg : 1 ≤ g)
    (ctx1 : g = 1 → EllipticSzpiroContext d)
    (ctxGe2 : 2 ≤ g → UnstableJumpContext g d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C_HS : ℝ, 0 < C_HS ∧
      (∀ (h1 : g = 1), ∀ E : (ctx1 h1).EC,
        (ctx1 h1).hFal E ≤ (ctx1 h1).hFalt E ∧
        (ctx1 h1).hFalt E ≤ ((g : ℝ) / 2 + ε) * ((ctx1 h1).dK_val E + (ctx1 h1).F_K E) + C_HS) ∧
      (∀ (h2 : 2 ≤ g), ∀ A : (ctxGe2 h2).AV,
        (ctxGe2 h2).hFal A ≤ (ctxGe2 h2).hFalt A ∧
        (ctxGe2 h2).hFalt A ≤
          ((g : ℝ) / 2 + ε) * (((ctxGe2 h2).discData A).dK_val + (ctxGe2 h2).F_K A) + C_HS) := by
  by_cases h1 : g = 1
  · obtain ⟨C, hC_pos, hC⟩ := thm_hindry_szpiro_g1 d (ctx1 h1) ε hε
    refine ⟨C, hC_pos, fun h1' E => ?_, fun h2 => absurd h2 (by omega)⟩
    have hE := hC E
    have h1_eq : h1' = h1 := Subsingleton.elim _ _
    subst h1_eq
    simpa [h1'] using hE
  · have h2 : 2 ≤ g := by omega
    obtain ⟨C, hC_pos, hC⟩ := thm_hindry_szpiro_ge2 g d (ctxGe2 h2) ε hε
    refine ⟨C, hC_pos, fun h1' => absurd h1' h1, fun h2' A => ?_⟩
    have h2_eq : h2' = h2 := Subsingleton.elim _ _
    subst h2_eq
    exact hC A

/-- Fixed-`K` original Hindry Conjecture 3.4 (`eq:hindry-orig`): for any fixed number field
of degree `d_K ≥ 1` with `d(K) ≥ 0` and unnormalized log-conductor `L = d_K · F_K(A) ≥ 0`,
Theorem 1.1 implies `h_Falt(A/K) ≤ (g/2 + ε) L + C_ε(g, K)` with
`C_ε(g, K) := (g/2 + ε) d(K) + C_HS`. -/
theorem thm_hindry_orig_fixed_K (g d_K : ℕ) (hdK : 1 ≤ d_K)
    (ε dK_val hFalt F_K C_HS : ℝ) (hε : 0 < ε) (hdKv : 0 ≤ dK_val) (hFK : 0 ≤ F_K)
    (hMain : hFalt ≤ ((g : ℝ) / 2 + ε) * (dK_val + F_K) + C_HS) :
    hFalt ≤ ((g : ℝ) / 2 + ε) * ((d_K : ℝ) * F_K) + (((g : ℝ) / 2 + ε) * dK_val + C_HS) :=
  Proofs.thm_hindry_orig_fixed_K_proof g d_K hdK ε dK_val hFalt F_K C_HS hε hdKv hFK hMain

/-! ### Part III: Inhabited Non-Vacuity Witnesses for All External-Input Interfaces -/

/-- Non-vacuity with genuinely inhabited underlying types:
- `EmptyExcInput g` with an inhabited `Point`;
- `StableSzpiroContext g d` (for all `g ≥ 1`, `d ≥ 1`) with an inhabited `AV` AND a
  `GaoGuSemistableData` with a semistable witness `A : ctx.AV`;
- `EllipticSzpiroContext d` (for all `d ≥ 1`) with BOTH a Case 1 (`C_4 C_6 = 0`) witness
  AND a Case 2 (`C_4 C_6 ≠ 0`) witness. -/
theorem interfaces_nonvacuous_stable (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    (∃ I : EmptyExcInput g, Nonempty I.Point) ∧
    (∃ ctx : StableSzpiroContext g d, ∃ GG : GaoGuSemistableData ctx 1 0,
      ∃ A : ctx.AV, GG.isSemistableOverK A) ∧
    (∃ ctxE : EllipticSzpiroContext d,
      (∃ E₁ : ctxE.EC, ctxE.isC4C6Zero E₁) ∧
      (∃ E₂ : ctxE.EC, ¬ ctxE.isC4C6Zero E₂)) :=
  Proofs.interfaces_nonvacuous_stable_proof g d hg hd

/-- Non-vacuity of `UnstableJumpContext g d` (for all `g ≥ 2`, `d ≥ 1`) with an inhabited `AV`. -/
theorem interfaces_nonvacuous_unstable (g d : ℕ) (hg : 2 ≤ g) (hd : 1 ≤ d) :
    ∃ ctx : UnstableJumpContext g d, Nonempty ctx.AV :=
  Proofs.interfaces_nonvacuous_unstable_proof g d hg hd

end HindrySzpiro
