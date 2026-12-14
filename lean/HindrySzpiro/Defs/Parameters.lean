/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section
noncomputable section
namespace HindrySzpiro

open scoped BigOperators

/-!
# Dimension-Only Parameters, Constants, and Residue-Field Reduction

Concrete definitions for the Siegel moduli dimension `G = 8g`, congruence level
`n_G = 24(4G + 1) = 768g + 24`, even half-characteristic theta count
`N_Θ = 2^{G-1}(2^G + 1)`, auxiliary Arakelov slope `b_a`, wild-prime discriminant
constant `C_disc(g)`, Section 5 `v | 6` constant, and the canonical modulo-`π`
reduction map `redMod` on a free rank-`g` module over a ring `S`.
-/

/-- Zarhin-trick principally polarized dimension `G := 8g`. -/
def dimG (g : ℕ) : ℕ := 8 * g

/-- Fine Siegel moduli congruence level `n_G := 24(4G + 1) = 768g + 24`. -/
def levelN (g : ℕ) : ℕ := 24 * (4 * dimG g + 1)

/-- Number of even half-characteristic theta constants `N_Θ := 2^{G-1}(2^G + 1)`. -/
def thetaCount (G : ℕ) : ℕ := 2 ^ (G - 1) * (2 ^ G + 1)

/-- Auxiliary uniform slope lower bound `b_a := (aG/2 + 1/τ₀)⁻¹` for `H_a = aω + H₀`. -/
def slopeAux (g : ℕ) (τ₀ : ℝ) (a : ℕ) : ℝ :=
  ((a : ℝ) * (dimG g : ℝ) / 2 + 1 / τ₀)⁻¹

/-- Explicit wild-prime discriminant constant `C_disc(g) := ∑_{p ∈ S_G} (1 + log_p D_G) log p`. -/
def wildDiscConst (S_G : Finset ℕ) (D_G : ℕ) : ℝ :=
  ∑ p ∈ S_G, (1 + Real.log (D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)

/-- Explicit absolute constant bounding `(1/d_K) ∑_{v | 6} (1 + m_v) log N_v` in Section 5. -/
def ellipticDivSixConst : ℝ :=
  25 * Real.log 2 + 19 * Real.log 3

/-- Reduction modulo `π` of a free rank-`g` `S`-module `M` (with basis `b`) into the
residue-field vector space `Fin g → (S ⧸ Ideal.span {π})`. Its kernel is `π • ⊤`, and
the `κ`-dimension of `redModImage π b N` is independent of the choice of basis `b`. -/
def redMod {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (π : S) {g : ℕ} (b : Module.Basis (Fin g) S M) :
    M → (Fin g → (S ⧸ Ideal.span ({π} : Set S))) :=
  fun x i => Ideal.Quotient.mk (Ideal.span ({π} : Set S)) (b.repr x i)

/-- The `κ`-subspace of `W = M / π M ≅ (Fin g → κ)` spanned by the reduction of `N ≤ M`. -/
def redModImage {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (π : S) {g : ℕ} (b : Module.Basis (Fin g) S M) (N : Submodule S M) :
    Submodule (S ⧸ Ideal.span ({π} : Set S)) (Fin g → (S ⧸ Ideal.span ({π} : Set S))) :=
  Submodule.span (S ⧸ Ideal.span ({π} : Set S)) (redMod π b '' (N : Set M))

end HindrySzpiro
