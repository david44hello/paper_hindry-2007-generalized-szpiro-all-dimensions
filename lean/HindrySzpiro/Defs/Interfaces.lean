/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.WithBot

@[expose] public section
noncomputable section
namespace HindrySzpiro

open scoped BigOperators Classical

/-!
# Explicit External-Literature and Arithmetic-Geometry Interfaces

Mathlib v4.35.0 does not currently contain abelian varieties, Néron models, Faltings
heights, Siegel moduli spaces, toroidal compactifications, theta heights, or the
December 2026 bounded-degree truncated Vojta preprint `[OAI26]`. Rather than introducing
any custom foundational declarations, every cited external result and arithmetic-geometry
object enters below as an explicit named hypothesis structure, quoting its exact source
citing each external source neutrally as an explicit hypothesis. Every proved theorem in `HindrySzpiro`
rests strictly on Lean's three standard logical foundations.
-/

/-! ### Section 3.1: Empty Interior Exceptional Locus (Lemma 3.1) -/

/-- Interface for Lemma 3.1 (`E(X°, Δ) = Δ` on a toroidal compactification of `A_G(n_G)°`).
External inputs:
- Brunebarbe `[Bru20a]` Theorem 1.1 (explicit threshold `n > 12G` in
  `arXiv:1606.03972v1` Theorems 1.6, 2.9, 8.3): every subvariety of `A_G(n)_ℂ` is of
  general type (`K_{V_ℂ}` big) whenever `n > 12G`.
- Effectivity of `Δ_{V_ℂ}`: `K_{V_ℂ}` big implies `K_{V_ℂ} + Δ_{V_ℂ}` big.
- Flat base change of cohomology (`K_{V_ℂ} + Δ_{V_ℂ}` big implies `K_V + Δ_V` big over
  `K₀̄`). -/
structure EmptyExcInput (g : ℕ) where
  Point : Type
  Subvariety : Type
  isBoundary : Point → Prop
  subvarContainedInDelta : Subvariety → Prop
  isPosDimIntegral : Subvariety → Prop
  memSubvar : Point → Subvariety → Prop
  wholeVariety : Subvariety
  whole_posDim : isPosDimIntegral wholeVariety
  whole_notInDelta : ¬ subvarContainedInDelta wholeVariety
  /-- Complex canonical bundle `K_{V_ℂ}` is big on a resolution `V` of `Y`. -/
  canonicalBigC : Subvariety → Prop
  /-- Complex log-canonical bundle `K_{V_ℂ} + Δ_{V_ℂ}` is big. -/
  logCanonicalBigC : Subvariety → Prop
  /-- Log-canonical bundle `K_V + Δ_V` is big over `K₀̄` (i.e. `Y` is of log general type). -/
  logGeneralType : Subvariety → Prop
  /-- Brunebarbe `[Bru20a]`: for level `n > 12G`, every positive-dimensional
  subvariety meeting the interior has `K_{V_ℂ}` big. -/
  brunebarbe_strong_hyperbolicity :
    levelN g > 12 * dimG g →
    ∀ Y : Subvariety, isPosDimIntegral Y → ¬ subvarContainedInDelta Y → canonicalBigC Y
  /-- Effectivity of the reduced boundary divisor `Δ_{V_ℂ}`: `K_{V_ℂ}` big implies
  `K_{V_ℂ} + Δ_{V_ℂ}` big. -/
  effective_boundary_preserves_big :
    ∀ Y : Subvariety, canonicalBigC Y → logCanonicalBigC Y
  /-- Flat base change of cohomology between `K₀̄` and `ℂ`. -/
  flat_base_change_big :
    ∀ Y : Subvariety, logCanonicalBigC Y → logGeneralType Y

/-- Geometric exceptional locus `E(X°, Δ)`: the union of `Δ` and all positive-dimensional
integral closed subvarieties not contained in `Δ` that fail to be of log general type. -/
def exceptionalLocus {g : ℕ} (I : EmptyExcInput g) (x : I.Point) : Prop :=
  I.isBoundary x ∨
    ∃ Y : I.Subvariety, I.isPosDimIntegral Y ∧ ¬ I.subvarContainedInDelta Y ∧
      ¬ I.logGeneralType Y ∧ I.memSubvar x Y

/-! ### Section 3.1: Discriminant and Truncated Boundary Data (Lemma 3.2) -/

/-- Concrete finite-place arithmetic data for `F = K₀(x_A) ⊆ K' = K(Z(A)[n_G])` over `K`
in Lemma 3.2. Captures discriminant transitivity, Serre's different bounds (`[Ser79]`
Ch. III Prop. 13 & Rem. 1), Néron-Ogg-Shafarevich (`[ST68]` Thm. 1),
and good-reduction extension to `X° \ D` (`[FC90]` Ch. I Prop. 1.7). -/
structure DiscBoundaryData (g : ℕ) where
  /-- Fixed finite set of excluded rational primes `S_G ∩ M_ℚ^0`. -/
  S_G : Finset ℕ
  S_G_ge_two : ∀ p ∈ S_G, 2 ≤ p
  /-- Group order `D_G = #GSp_{2G}(ℤ/n_G ℤ) ≥ 1`. -/
  D_G : ℕ
  D_G_pos : 1 ≤ D_G
  /-- Degree `d_K = [K : ℚ] ≥ 1`, `[K' : K] ≥ 1`, `[F : ℚ] ≥ 1`, `[K' : F] ≥ 1`. -/
  d_K : ℕ
  d_K_pos : 1 ≤ d_K
  degK'K : ℕ
  degK'K_pos : 1 ≤ degK'K
  degFQ : ℕ
  degFQ_pos : 1 ≤ degFQ
  degK'F : ℕ
  degK'F_pos : 1 ≤ degK'F
  deg_tower : degFQ * degK'F = d_K * degK'K
  /-- Normalized discriminants `d(K)`, `d(F)`, `d(K')`. -/
  dK_val : ℝ
  dF_val : ℝ
  dK'_val : ℝ
  /-- Finite set of places of `F` outside `S_G` where `x_A mod w ∈ D`, and places `u | w`
  of `K'` above each such `w`. -/
  PlaceF : Type
  placesF : Finset PlaceF
  PlaceK'AboveF : Type
  placesAboveF : PlaceF → Finset PlaceK'AboveF
  placesAboveF_disj : ∀ w₁ ∈ placesF, ∀ w₂ ∈ placesF, w₁ ≠ w₂ →
    Disjoint (placesAboveF w₁) (placesAboveF w₂)
  logNwF : PlaceF → ℝ
  logNuF : PlaceK'AboveF → ℝ
  logNuF_nonneg : ∀ u, 0 ≤ logNuF u
  e_u_w : PlaceK'AboveF → ℕ
  e_u_w_pos : ∀ u, 1 ≤ e_u_w u
  diff_K'F : PlaceK'AboveF → ℕ
  /-- Serre `[Ser79]` Ch. III Prop. 13: `v_u(D_{K'/F}) ≥ e(u|w) - 1`. -/
  diff_K'F_ge : ∀ u, e_u_w u - 1 ≤ diff_K'F u
  /-- Local degree identity: `[K':F] log N_w = ∑_{u | w} e(u|w) log N_u`. -/
  local_deg_K'F : ∀ w ∈ placesF,
    (degK'F : ℝ) * logNwF w = ∑ u ∈ placesAboveF w, (e_u_w u : ℝ) * logNuF u
  /-- Transitivity of discriminants for `K'/F`: `d(K') - d(F)` is at least the sum of
  local different contributions at places `u | w` for `w ∈ placesF`. -/
  disc_transitivity_K'F :
    (1 / ((d_K * degK'K : ℕ) : ℝ)) *
      ∑ w ∈ placesF, ∑ u ∈ placesAboveF w, (diff_K'F u : ℝ) * logNuF u ≤ dK'_val - dF_val
  /-- Truncated boundary count over `F`: `N^{(1)}_{S_{K_0}}(Δ, x_A)`. -/
  N1_F : ℝ
  N1_F_eq : N1_F = (1 / (degFQ : ℝ)) * ∑ w ∈ placesF, logNwF w
  /-- Truncated boundary count over `K'`: `N^{(1)}_{S_{K_0}, K'}(Δ, x_A)`. -/
  N1_K' : ℝ
  /-- Contact persistence: every contact `w ∈ placesF` persists at every `u | w` in `K'`. -/
  N1_K'_ge_aboveF :
    (1 / ((d_K * degK'K : ℕ) : ℝ)) *
      ∑ w ∈ placesF, ∑ u ∈ placesAboveF w, logNuF u ≤ N1_K'
  /-- Finite places of `K` partitioned into wild (`v | p ∈ S_G`), potentially multiplicative
  (`B_mult`), and potentially good (`B_pg`). -/
  PlaceK : Type
  B_mult : Finset PlaceK
  B_pg : Finset PlaceK
  B_disj : Disjoint B_mult B_pg
  wildPlaces : ℕ → Finset PlaceK
  logNv : PlaceK → ℝ
  logNv_nonneg : ∀ v, 0 ≤ logNv v
  /-- Common Galois ramification index `e_v = e(w|v) ≥ 1` at `v` (all `w | v` share `e_v`). -/
  e_v : PlaceK → ℕ
  e_v_pos : ∀ v, 1 ≤ e_v v
  e_v_le_DG : ∀ v, e_v v ≤ D_G
  /-- Local invariants at wild places `v | p ∈ S_G` and places `w | v` of `K'`. -/
  e_vp : PlaceK → ℕ
  e_vp_pos : ∀ v, 1 ≤ e_vp v
  f_vp : PlaceK → ℕ
  logNv_above_p : ∀ p ∈ S_G, ∀ v ∈ wildPlaces p, logNv v = (f_vp v : ℝ) * Real.log (p : ℝ)
  local_deg_K_Q : ∀ p ∈ S_G, ∑ v ∈ wildPlaces p, e_vp v * f_vp v = d_K
  PlaceK' : Type
  placesAboveK : PlaceK → Finset PlaceK'
  e_wv : PlaceK' → ℕ
  f_wv : PlaceK' → ℕ
  diff_K'K : PlaceK' → ℕ
  e_wv_pos : ∀ w, 1 ≤ e_wv w
  e_wv_le_DG : ∀ w, e_wv w ≤ D_G
  local_deg_K'K : ∀ v, ∑ w ∈ placesAboveK v, e_wv w * f_wv w = degK'K
  /-- Galois symmetry on tame places `B_mult ∪ B_pg`: `e(w|v) = e_v`. -/
  galois_e_eq : ∀ v ∈ B_mult ∪ B_pg, ∀ w ∈ placesAboveK v, e_wv w = e_v v
  /-- Tame different formula (`[Ser79]` Ch. III Prop. 13) for `v ∤ S_G`. -/
  tame_diff_eq : ∀ v ∈ B_mult ∪ B_pg, ∀ w ∈ placesAboveK v, diff_K'K w = e_v v - 1
  /-- Wild different Eisenstein bound (`[Ser79]` Ch. III Prop. 13 & Rem. 1) for `v | p ∈ S_G`. -/
  wild_diff_le : ∀ p ∈ S_G, ∀ v ∈ wildPlaces p, ∀ w ∈ placesAboveK v,
    diff_K'K w ≤ e_wv w - 1 + e_wv w * e_vp v * Nat.factorization (e_wv w) p
  /-- Transitivity of discriminants for `K'/K` combined with Néron-Ogg-Shafarevich (`[ST68]`
  Thm. 1: unramified outside `S_G ∪ B_mult ∪ B_pg`). -/
  disc_transitivity_K'K :
    dK'_val ≤ dK_val +
      (1 / (d_K : ℝ)) *
        (∑ v ∈ B_mult ∪ B_pg,
          (1 / (degK'K : ℝ)) * ∑ w ∈ placesAboveK v, (diff_K'K w : ℝ) * (f_wv w : ℝ) * logNv v) +
      (1 / (d_K : ℝ)) *
        ∑ p ∈ S_G, ∑ v ∈ wildPlaces p,
          (1 / (degK'K : ℝ)) * ∑ w ∈ placesAboveK v, (diff_K'K w : ℝ) * (f_wv w : ℝ) * logNv v
  /-- Supplied moduli contact-support bound (Section 3.1, Lemma 3.2(3)): every contact place
  `w ∤ S_G` lies above `B_mult`, contributing `log N_w = f(w|v) log N_v` (the paper deduces
  this from good-reduction extension via `[FC90]` Ch. I Prop. 1.7; the geometric
  realization itself is outside Lean). -/
  boundary_above_Bmult :
    N1_K' ≤ (1 / ((d_K * degK'K : ℕ) : ℝ)) *
      ∑ v ∈ B_mult, ∑ w ∈ placesAboveK v, (f_wv w : ℝ) * logNv v

/-! ### Section 3.1: One-Sided Hodge Height Comparison (Lemma 3.3) -/

/-- Interface for Lemma 3.3 (`h_Fal(B) ≤ h_ω(x) + c_3(G)`).
Supplied height comparisons (the geometric realization is outside Lean):
- Section 3.1 theta eighth-power Weil height estimate `8 h_{ℓ_∞}(P_even(x)) ≤ 4 h_ω(x) + c₁(G)`
  (derived in the paper from `[Igu72]` Ch. V + `[Paz12]` §2.3.4).
- `ℓ₂`-vs-`ℓ_∞` theta height comparison `h_Θ(B) ≤ h_{ℓ_∞}(P_even(x)) + (1/2) log N_Θ`
  (motivated locally by our standalone theorem `log_ell2_le_log_ellInf`; individual even
  theta coordinates may vanish as long as not all vanish).
- Pazuki `[Paz12]` Theorem 1.1 combined with Minkowski reduction:
  `h_Fal(B) ≤ 2 h_Θ(B) + c₂(G)`. -/
structure HodgeHeightInput (G : ℕ) where
  Point : Type
  hFal : Point → ℝ
  hOmega : Point → ℝ
  hEllInf : Point → ℝ
  hTheta : Point → ℝ
  c1 : ℝ
  c2 : ℝ
  c1_pos : 0 < c1
  c2_pos : 0 < c2
  h_theta8_le_hOmega : ∀ x : Point, 8 * hEllInf x ≤ 4 * hOmega x + c1
  h_theta_le_ellInf : ∀ x : Point, hTheta x ≤ hEllInf x + (1 / 2) * Real.log (thetaCount G : ℝ)
  h_fal_le_two_theta : ∀ x : Point, hFal x ≤ 2 * hTheta x + c2

/-! ### Section 3.2: Premise (V), Arakelov Slope, and Stable Szpiro (Theorem 3.4) -/

/-- Premise (V) (`[OAI26]` Theorem B eq. (1.3) and Theorem 14.1, Dec 11, 2026 preprint
preprint, commit `0a7d702`): bounded-degree truncated Vojta inequality on `U = X \ E(X, D)`
for ample bundles `H_a = aω + H₀` with strict slope `0 < c < τ(H_a)`, field `F = K₀(x)`,
degree `[F : K₀] ≤ r`, and fixed integral model. -/
structure PremiseVInput (g : ℕ) (Point : Type) where
  hOmega : Point → ℝ
  hH0 : Point → ℝ
  /-- Lower bound on the fixed ample height representative `h_{H_0}`. -/
  hH0_lower : ℝ
  hH0_ge : ∀ x : Point, hH0_lower ≤ hH0 x
  /-- Uniform log-canonical slope `τ₀ = τ(X°, Δ, H₀) > 0` (`[OAI26]` Thm. 14.1 preprint). -/
  τ₀ : ℝ
  τ₀_pos : 0 < τ₀
  /-- Uniform log-canonical slope `τ(a) = τ(X°, Δ, H_a)` for `H_a = aω + H₀` (`a ≥ 1`). -/
  τ_a : ℕ → ℝ
  /-- Degree `[F : K₀]` of `x` over `K₀`. -/
  degOverK0 : Point → ℕ
  /-- Normalized discriminant `d(F)` of `F = K₀(x)`. -/
  dF : Point → ℝ
  /-- Truncated boundary count `N^{(1)}_{S_{K_0}}(Δ, x)` over `F = K₀(x)`. -/
  N1F : Point → ℝ
  /-- `[OAI26]` Theorem B eq. (1.3) (preprint): for every `a ≥ 1`, every degree bound
  `r ≥ 1`, and every real `0 < c < τ(a)`, there exists `C > 0` such that
  `c * (a * h_ω(x) + h_{H_0}(x)) ≤ d(F) + N_S^{(1)}(Δ, x) + C` whenever `[F : K₀] ≤ r`. -/
  vojta_bound :
    ∀ (a : ℕ), 1 ≤ a → ∀ (r : ℕ), 1 ≤ r → ∀ (c : ℝ), 0 < c → c < τ_a a →
      ∃ C : ℝ, 0 < C ∧ ∀ x : Point, degOverK0 x ≤ r →
        c * ((a : ℝ) * hOmega x + hH0 x) ≤ dF x + N1F x + C

/-- Brunebarbe's higher-dimensional Arakelov slope input (`[Bru20b]` Theorem 1.6,
Remark 1.7, Example 1.8, 2020 preprint `arXiv:2007.12965`): convex combination
of pseudoeffective classes `P_V - (2/G) f^*ω` and `P_V - τ₀ f^* H₀` gives
`τ(X°, Δ, aω + H₀) ≥ b_a = (aG/2 + 1/τ₀)⁻¹`. -/
structure ArakelovSlopeInput (g : ℕ) {Point : Type} (V : PremiseVInput g Point) where
  /-- Abstract convex cone of pseudoeffective divisor classes on each resolution `V`. -/
  Res : Type
  Class : Type
  addClass : Class → Class → Class
  smulClass : ℝ → Class → Class
  Psef : Res → Class → Prop
  psef_convex : ∀ (Y : Res) (w₁ w₂ : ℝ) (D₁ D₂ : Class),
    0 ≤ w₁ → 0 ≤ w₂ → w₁ + w₂ = 1 → Psef Y D₁ → Psef Y D₂ →
    Psef Y (addClass (smulClass w₁ D₁) (smulClass w₂ D₂))
  /-- Parameterized divisor class `P_V - α f^*ω - β f^* H₀`. -/
  divLinComb : Res → ℝ → ℝ → Class
  divLinComb_convex_eq : ∀ (Y : Res) (a : ℕ) (w₁ w₂ : ℝ),
    w₁ + w₂ = 1 → w₁ * (2 / (dimG g : ℝ)) = slopeAux g V.τ₀ a * (a : ℝ) →
    w₂ * V.τ₀ = slopeAux g V.τ₀ a →
    addClass
      (smulClass w₁ (divLinComb Y (2 / (dimG g : ℝ)) 0))
      (smulClass w₂ (divLinComb Y 0 V.τ₀)) =
    divLinComb Y (slopeAux g V.τ₀ a * (a : ℝ)) (slopeAux g V.τ₀ a)
  /-- Brunebarbe `[Bru20b]` Ex. 1.8 (preprint): `P_V - (2/G) f^*ω` is pseudoeffective. -/
  bru20b_psef : ∀ Y : Res, Psef Y (divLinComb Y (2 / (dimG g : ℝ)) 0)
  /-- Definition of `τ₀` (`[OAI26]` Thm. 14.1 preprint): `P_V - τ₀ f^* H₀` is pseudoeffective. -/
  tau0_psef : ∀ Y : Res, Psef Y (divLinComb Y 0 V.τ₀)
  /-- Definition of `τ(a)` as inf-sup slope: if `P_V - b (a f^*ω + f^* H₀)` is pseudoeffective
  on every resolution `Y`, then `b ≤ τ(a)`. -/
  le_tau_of_psef : ∀ (a : ℕ) (b : ℝ), 1 ≤ a → 0 ≤ b →
    (∀ Y : Res, Psef Y (divLinComb Y (b * (a : ℝ)) b)) → b ≤ V.τ_a a

/-- Base moduli context for Siegel moduli height bounds (everything in Theorem 3.4 except
Brunebarbe's Arakelov slope `[Bru20b]`). Used directly in Remark 3.5 for the unsharp
linear slope `m_G / (4 τ₀)`, and extended with `ArakelovSlopeInput` in `StableSzpiroContext`. -/
structure BaseModuliContext (g d : ℕ) where
  hg : 1 ≤ g
  hd : 1 ≤ d
  S_G : Finset ℕ
  S_G_ge_two : ∀ p ∈ S_G, 2 ≤ p
  D_G : ℕ
  D_G_pos : 1 ≤ D_G
  /-- Type of pairs `(K, A)` with `[K : ℚ] ≤ d` and `A/K` a `g`-dimensional abelian variety. -/
  AV : Type
  /-- Type of interior moduli points `x ∈ A_G(n_G)°(K₀̄)`. -/
  Point : Type
  moduliPt : AV → Point
  hFal : AV → ℝ
  /-- Zarhin's trick (`[Zar74]`, `[Fal83b]`, `[Ray85]`): `h_Fal(Z(A)) = 8 h_Fal(A)`. -/
  hodge : HodgeHeightInput (dimG g)
  hodgePoint : AV → hodge.Point
  zarhin_height : ∀ A : AV, hodge.hFal (hodgePoint A) = 8 * hFal A
  premiseV : PremiseVInput g Point
  hOmega_compat : ∀ A : AV, hodge.hOmega (hodgePoint A) = premiseV.hOmega (moduliPt A)
  /-- Per-variety discriminant and truncated boundary data (Lemma 3.2). -/
  discData : AV → DiscBoundaryData g
  discData_SG : ∀ A : AV, (discData A).S_G = S_G
  discData_DG : ∀ A : AV, (discData A).D_G = D_G
  discData_dK_le : ∀ A : AV, (discData A).d_K ≤ d
  discData_dK_nonneg : ∀ A : AV, 0 ≤ (discData A).dK_val
  discData_dF_compat : ∀ A : AV, (discData A).dF_val = premiseV.dF (moduliPt A)
  discData_N1F_compat : ∀ A : AV, (discData A).N1_F = premiseV.N1F (moduliPt A)
  discData_deg_compat : ∀ A : AV, premiseV.degOverK0 (moduliPt A) ≤ d * D_G

/-- Full context for Theorem 3.4 (Sharp Stable Generalized Szpiro Inequality) for fixed
dimension `g ≥ 1` and degree bound `d ≥ 1`, adding Brunebarbe's Arakelov slope `[Bru20b]`. -/
structure StableSzpiroContext (g d : ℕ) extends BaseModuliContext g d where
  arakelov : ArakelovSlopeInput g premiseV

/-- Normalized bad-place log-sum `d_K⁻¹ ∑_{v ∈ B_mult ⊔ B_pg} log N_v`. -/
def badLogSum {g : ℕ} (D : DiscBoundaryData g) : ℝ :=
  (1 / (D.d_K : ℝ)) *
    (∑ v ∈ D.B_mult, D.logNv v + ∑ v ∈ D.B_pg, D.logNv v)

/-! ### Section 3.2: Corollary 1.2 (Gao-Gu Conjectures) -/

/-- Semistable abelian variety data over a fixed number field `K` for Corollary 1.2(2)–(3).
External inputs:
- de Jong–Shokrieh `[dJS22]` Theorems A–B via Zarhin's trick (`eq:djs-boundary`):
  `h_{∂,fin}(A) ≤ 96 h_Fal(A) + 96 g log(π √2)`.
- Gao–Gu `[GG26]` (1.6)–(1.9) (Aug 31, 2026 preprint `arXiv:2608.22285v2`):
  `s_{A/K} ≥ 1/g`, `h_{∂,fin} = (s_{A/K}/d_K) log f`, `h_∂ ≥ max(h_{∂,fin}, (√3/2) g)`,
  and `s_{A/K} = 1/g` when `Bad(A/K) = ∅`. -/
structure GaoGuSemistableData {g d : ℕ} (ctx : StableSzpiroContext g d)
    (dK_fixed : ℕ) (dK_val_fixed : ℝ) where
  hdK_pos : 1 ≤ dK_fixed
  hdK_le : dK_fixed ≤ d
  hdK_nonneg : 0 ≤ dK_val_fixed
  isSemistableOverK : ctx.AV → Prop
  fixed_dK : ∀ A, isSemistableOverK A → (ctx.discData A).d_K = dK_fixed
  fixed_dK_val : ∀ A, isSemistableOverK A → (ctx.discData A).dK_val = dK_val_fixed
  /-- Semistability implies `B_pg(A/K) = ∅`. -/
  Bpg_empty : ∀ A, isSemistableOverK A → (ctx.discData A).B_pg = ∅
  /-- Conductor norm log `log f_{A/K} = ∑_{v ∈ Bad} r_v log N_v`. -/
  logCond : ctx.AV → ℝ
  hasBadPlace : ctx.AV → Prop
  /-- Every `v ∈ B_mult ⊆ Bad` has toric rank `r_v ≥ 1`. -/
  Bmult_le_logCond : ∀ A, isSemistableOverK A →
    ∑ v ∈ (ctx.discData A).B_mult, (ctx.discData A).logNv v ≤ logCond A
  /-- When `Bad(A/K) ≠ ∅`, `log f_{A/K} ≥ log 2`. -/
  logCond_ge_log2 : ∀ A, isSemistableOverK A → hasBadPlace A → Real.log 2 ≤ logCond A
  /-- Generalized Szpiro ratio `s_{A/K}` and boundary heights `h_{∂,fin}`, `h_∂`. -/
  sRatio : ctx.AV → ℝ
  hBoundFin : ctx.AV → ℝ
  hBoundTotal : ctx.AV → ℝ
  /-- `[GG26]` (1.6)–(1.9) (preprint). -/
  sRatio_ge : ∀ A, isSemistableOverK A → (1 : ℝ) / (g : ℝ) ≤ sRatio A
  sRatio_good : ∀ A, isSemistableOverK A → ¬ hasBadPlace A → sRatio A = (1 : ℝ) / (g : ℝ)
  hBoundFin_eq : ∀ A, isSemistableOverK A →
    hBoundFin A = (sRatio A / (dK_fixed : ℝ)) * logCond A
  hBoundTotal_ge_fin : ∀ A, isSemistableOverK A → hBoundFin A ≤ hBoundTotal A
  hBoundTotal_ge_arch : ∀ A, isSemistableOverK A →
    (Real.sqrt 3 / 2) * (g : ℝ) ≤ hBoundTotal A
  /-- de Jong–Shokrieh `[dJS22]` Thms. A–B via Zarhin's trick (`eq:djs-boundary`). -/
  djs_boundary : ∀ A, isSemistableOverK A →
    hBoundFin A ≤ 96 * ctx.hFal A + 96 * (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)

/-! ### Section 4: Unstable Néron Height Jump Context (`g ≥ 2`) -/

/-- Context combining Theorem 3.4 with RAW local elementary-divisor and Tate-module data
at every finite place for Theorem 1.1 in dimension `g ≥ 2`. Neither the wild bound
`c_v ≤ g δ/e` nor the tame bound `c_v ≤ (1 - 1/e) a_v / 2` nor `2q ≤ a_v` is assumed here:
all three are DERIVED in Lean from the raw elementary divisor exponents `k_i ≤ δ_v`,
Serre's wild/tame different formulas, and the Tate-module inertia rank inequality. -/
structure UnstableJumpContext (g d : ℕ) extends StableSzpiroContext g d where
  hg2 : 2 ≤ g
  hFalt : AV → ℝ
  /-- Normalized log-conductor `F_K(A) = d_K⁻¹ ∑_v a_v log N_v`. -/
  F_K : AV → ℝ
  /-- Local conductor exponent `a_v : ℕ` at each finite place `v` of `K`. -/
  a_v : (A : AV) → (discData A).PlaceK → ℕ
  /-- Raw elementary divisor exponents `k_1, ..., k_g : ℕ` of `Λ_S ⊆ Λ'` at place `v`. -/
  elemDiv : (A : AV) → (discData A).PlaceK → Fin g → ℕ
  /-- Local different exponent `δ_v = ord_E(D_{E/k}) : ℕ` at place `v`. -/
  diffExp : (A : AV) → (discData A).PlaceK → ℕ
  /-- Supplied elementary-divisor cap `k_i ≤ δ_v` (supplied arithmetic-geometry data; the
  standalone DVR/trace theorems in `TraceDual.lean` prove this algebraically for abstract
  DVRs without constructing Néron models or Weil restrictions in Lean). -/
  elemDiv_le_diff : ∀ A v i, elemDiv A v i ≤ diffExp A v
  /-- Finite support of nonzero jumps outside `S_G`, containing `B_mult ∪ B_pg`. -/
  tamePlaces : (A : AV) → Finset (discData A).PlaceK
  B_subset_tame : ∀ A, (discData A).B_mult ∪ (discData A).B_pg ⊆ tamePlaces A
  /-- Every place in `B_mult ∪ B_pg` has bad reduction (`a_v ≥ 1`). -/
  bad_av_pos : ∀ A, ∀ v ∈ (discData A).B_mult ∪ (discData A).B_pg, 1 ≤ a_v A v
  /-- Conductor definition lower bound on `tamePlaces` (`a_v ≥ 0` everywhere). -/
  tame_cond_le_FK : ∀ A,
    (1 / ((discData A).d_K : ℝ)) *
      ∑ v ∈ tamePlaces A, (a_v A v : ℝ) * (discData A).logNv v ≤ F_K A
  /-- Exact global jump identity (`eq:height-jump`):
  `h_Falt(A/K) - h_Fal(A) = d_K⁻¹ ∑_v c_v log N_v`, where `c_v = (∑_i k_i) / e_v`. -/
  height_jump_eq : ∀ A,
    hFalt A - hFal A =
      (1 / ((discData A).d_K : ℝ)) *
        (∑ p ∈ S_G, ∑ v ∈ (discData A).wildPlaces p,
          ((∑ i : Fin g, (elemDiv A v i : ℝ)) / ((discData A).e_v v : ℝ)) *
            (discData A).logNv v) +
      (1 / ((discData A).d_K : ℝ)) *
        ∑ v ∈ tamePlaces A,
          ((∑ i : Fin g, (elemDiv A v i : ℝ)) / ((discData A).e_v v : ℝ)) *
            (discData A).logNv v
  /-- Serre's wild different Eisenstein bound (`[Ser79]` Ch. III Prop. 13 & Rem. 1)
  at `v | p ∈ S_G`: `δ_v ≤ e_v - 1 + e_v · e(v|p) · v_p(e_v)`. -/
  wild_diff_exp_le : ∀ A, ∀ p ∈ S_G, ∀ v ∈ (discData A).wildPlaces p,
    diffExp A v ≤ (discData A).e_v v - 1 +
      (discData A).e_v v * (discData A).e_vp v * Nat.factorization ((discData A).e_v v) p
  /-- Tame different (`[Ser79]` Ch. III Prop. 13) at `v ∈ tamePlaces A`: `δ_v = e_v - 1`. -/
  tame_diff_exp_eq : ∀ A, ∀ v ∈ tamePlaces A, diffExp A v = (discData A).e_v v - 1
  /-- Dimension `dim_{ℚ_ℓ} (V_ℓ A)^{J_k}` of inertia invariants at tame places `v ∤ S_G`. -/
  inertiaRank : (A : AV) → (discData A).PlaceK → ℕ
  /-- Supplied inertia-rank comparison `dim_{ℚ_ℓ} (V_ℓ A)^{J_k} ≤ 2 (g - q_v)` (supplied
  arithmetic-geometry data corresponding to `eq:tate-inj` and the semiabelian `T_ℓ H` rank
  bound; the standalone averaging and DVR-rank theorems do not themselves construct the
  geometric identification with the Néron special fiber). -/
  tate_inj_rank : ∀ A, ∀ v ∈ tamePlaces A,
    inertiaRank A v ≤ 2 * (g - (Finset.univ.filter (fun i : Fin g => 0 < elemDiv A v i)).card)
  /-- Conductor lower bound (`a_v = (2g - dim (V_ℓ A)^{J_k}) + Swan`, `Swan ≥ 0`). -/
  conductor_ge_codim : ∀ A, ∀ v ∈ tamePlaces A,
    2 * g - inertiaRank A v ≤ a_v A v

/-! ### Section 5: Elliptic Curves on `ℙ¹ \ {0, 1, ∞}` (`g = 1`) -/

/-- Context for Theorem 1.1 in dimension `g = 1` (Section 5), explicitly separating
Case 1 (`C_4 C_6 = 0`, where one of `u_v, b_v ∈ WithTop ℕ` is `⊤`) and
Case 2 (`C_4 C_6 ≠ 0`, where `u_v, b_v ∈ ℕ` are finite), and using `[OAI26]`
Corollary 1.1 (preprint, p. 3) with positive **rational** tolerance `η' : ℚ`. -/
structure EllipticSzpiroContext (d : ℕ) where
  hd : 1 ≤ d
  EC : Type
  d_K : EC → ℕ
  d_K_pos : ∀ E, 1 ≤ d_K E
  d_K_le : ∀ E, d_K E ≤ d
  dK_val : EC → ℝ
  dK_nonneg : ∀ E, 0 ≤ dK_val E
  hFal : EC → ℝ
  hFalt : EC → ℝ
  hFal_le_hFalt : ∀ E, hFal E ≤ hFalt E
  F_K : EC → ℝ
  F_K_nonneg : ∀ E, 0 ≤ F_K E
  /-- Global invariants `T_E` and `M_E` from Section 5. -/
  T_E : EC → ℝ
  M_E : EC → ℝ
  M_E_nonneg : ∀ E, 0 ≤ M_E E
  /-- Height identity `h([C_4^3 : C_6^2]) = T_E - M_E` (`eq:elliptic-height-comp`). -/
  hProj : EC → ℝ
  hProj_eq : ∀ E, hProj E = T_E E - M_E E
  /-- Uniform archimedean comparison `12 h_Falt(E/K) ≤ T_E + C_arch` (`eq:elliptic-height-comp`). -/
  C_arch : ℝ
  C_arch_pos : 0 < C_arch
  twelve_hFalt_le : ∀ E, 12 * hFalt E ≤ T_E E + C_arch
  /-- Explicit dichotomy: Case 1 (`C_4 C_6 = 0`) vs Case 2 (`C_4 C_6 ≠ 0`). -/
  isC4C6Zero : EC → Prop
  /-- Finite places of `K` partitioned into `v | 2`, `v | 3`, and `v ∤ 6`. -/
  Place : EC → Type
  placesDiv2 : (E : EC) → Finset (Place E)
  placesDiv3 : (E : EC) → Finset (Place E)
  placesNdiv6 : (E : EC) → Finset (Place E)
  logNv : (E : EC) → Place E → ℝ
  logNv_nonneg : ∀ E v, 0 ≤ logNv E v
  e_vp : (E : EC) → Place E → ℕ
  f_vp : (E : EC) → Place E → ℕ
  e_vp_pos : ∀ E v, 1 ≤ e_vp E v
  logNv_div2 : ∀ E, ∀ v ∈ placesDiv2 E, logNv E v = (f_vp E v : ℝ) * Real.log 2
  logNv_div3 : ∀ E, ∀ v ∈ placesDiv3 E, logNv E v = (f_vp E v : ℝ) * Real.log 3
  local_deg_2 : ∀ E, ∑ v ∈ placesDiv2 E, e_vp E v * f_vp E v = d_K E
  local_deg_3 : ∀ E, ∑ v ∈ placesDiv3 E, e_vp E v * f_vp E v = d_K E
  /-- Minimal cancellation defect `m_v : ℕ` (`m_v < ∞` always), local conductor `a_v : ℕ`. -/
  m_v : (E : EC) → Place E → ℕ
  a_v : (E : EC) → Place E → ℕ
  /-- Global `M_E` decomposition over `v | 2`, `v | 3`, `v ∤ 6`. -/
  M_E_le_sum : ∀ E,
    M_E E ≤ (1 / (d_K E : ℝ)) *
      (∑ v ∈ placesDiv2 E, (m_v E v : ℝ) * logNv E v +
       ∑ v ∈ placesDiv3 E, (m_v E v : ℝ) * logNv E v +
       ∑ v ∈ placesNdiv6 E, (m_v E v : ℝ) * logNv E v)
  /-- Conductor sum over `v ∤ 6` is bounded by `F_K(E)`. -/
  cond_ndiv6_le : ∀ E,
    (1 / (d_K E : ℝ)) * ∑ v ∈ placesNdiv6 E, (a_v E v : ℝ) * logNv E v ≤ F_K E
  /-- Supplied minimal-model valuation bounds (derived in Section 5 from minimal Weierstrass
  models `[Sil94]` Ch. IV §9 & Thm. 10.2(a); geometric realization outside Lean):
  `m_v < 12` at `v ∤ 6`, and denominator bounds at `v | 2` (`48, 864`) and `v | 3`. -/
  mv_lt_12_ndiv6 : ∀ E, ∀ v ∈ placesNdiv6 E, m_v E v < 12
  mv_bound_div2 : ∀ E, ∀ v ∈ placesDiv2 E,
    m_v E v < max (12 + 3 * (4 * e_vp E v)) (12 + 2 * (5 * e_vp E v))
  mv_bound_div3 : ∀ E, ∀ v ∈ placesDiv3 E,
    m_v E v < max (12 + 3 * e_vp E v) (12 + 2 * (3 * e_vp E v))
  /-- Case 1 (`C_4 C_6 = 0`): `h([C_4^3 : C_6^2]) = 0`, `u_v, b_v ∈ WithTop ℕ` with
  `m_v = min(3 u_v, 2 b_v)`, and `m_v > 0` at `v ∤ 6` forces additive reduction `a_v ≥ 2`. -/
  case1_hProj_zero : ∀ E, isC4C6Zero E → hProj E = 0
  case1_u_top : (E : EC) → Place E → WithTop ℕ
  case1_b_top : (E : EC) → Place E → WithTop ℕ
  case1_mv_eq : ∀ E, isC4C6Zero E → ∀ v ∈ placesNdiv6 E,
    (m_v E v : WithTop ℕ) = min (3 * case1_u_top E v) (2 * case1_b_top E v)
  case1_mv_pos_additive : ∀ E, isC4C6Zero E → ∀ v ∈ placesNdiv6 E,
    0 < m_v E v → 2 ≤ a_v E v
  /-- Case 2 (`C_4 C_6 ≠ 0`): finite `u_v, b_v : ℕ`, contact indicator `R_v ∈ {0, 1}` at
  `v ∤ 6`, reduction-type properties (`[Sil94]` Ch. IV §9), product-formula bounds,
  and `[OAI26]` Corollary 1.1 (preprint, p. 3) with positive **rational** tolerance `η' : ℚ`. -/
  u_v : (E : EC) → Place E → ℕ
  b_v : (E : EC) → Place E → ℕ
  R_v : (E : EC) → Place E → ℕ
  case2_mv_eq : ∀ E, ¬ isC4C6Zero E → ∀ v ∈ placesNdiv6 E,
    m_v E v = min (3 * u_v E v) (2 * b_v E v)
  case2_Rv_le_one : ∀ E, ¬ isC4C6Zero E → ∀ v ∈ placesNdiv6 E, R_v E v ≤ 1
  case2_good : ∀ E, ¬ isC4C6Zero E → ∀ v ∈ placesNdiv6 E,
    a_v E v = 0 → m_v E v = 0 ∧ (R_v E v = 1 → 1 ≤ u_v E v + b_v E v)
  case2_mult : ∀ E, ¬ isC4C6Zero E → ∀ v ∈ placesNdiv6 E,
    a_v E v = 1 → u_v E v = 0
  /-- Supplied product-formula estimates (derived in Section 5 from the product formula for
  `C_4` and `C_6`; arithmetic realization outside Lean): `∑ u_v log N_v / d_K ≤ T_E / 3`
  and `∑ b_v log N_v / d_K ≤ T_E / 2`. -/
  case2_prod_u : ∀ E, ¬ isC4C6Zero E →
    (1 / (d_K E : ℝ)) * ∑ v ∈ placesNdiv6 E, (u_v E v : ℝ) * logNv E v ≤ T_E E / 3
  case2_prod_b : ∀ E, ¬ isC4C6Zero E →
    (1 / (d_K E : ℝ)) * ∑ v ∈ placesNdiv6 E, (b_v E v : ℝ) * logNv E v ≤ T_E E / 2
  /-- Unexcluded truncated count `N_K^{(1)}({0,1,∞}, x)` on `ℙ¹_ℤ` (no exclusions). -/
  N1_P1 : EC → ℝ
  N1_P1_le : ∀ E, ¬ isC4C6Zero E →
    N1_P1 E ≤ (1 / (d_K E : ℝ)) *
      (∑ v ∈ placesNdiv6 E, (R_v E v : ℝ) * logNv E v +
       ∑ v ∈ placesDiv2 E, logNv E v +
       ∑ v ∈ placesDiv3 E, logNv E v)
  /-- `[OAI26]` Corollary 1.1 (preprint, p. 3): for every positive rational `η' : ℚ`,
  there exists `C > 0` depending only on `(d, η')` such that every Case 2 elliptic curve
  over `[K : ℚ] ≤ d` satisfies `h(x) ≤ (1 + η') (N_K^{(1)}({0,1,∞}, x) + d(K)) + C`. -/
  oai26_cor11 :
    ∀ (η' : ℚ), 0 < η' →
      ∃ C : ℝ, 0 < C ∧ ∀ E, ¬ isC4C6Zero E →
        hProj E ≤ (1 + (η' : ℝ)) * (N1_P1 E + dK_val E) + C

end HindrySzpiro
