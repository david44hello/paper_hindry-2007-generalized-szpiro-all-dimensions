/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HindrySzpiro.Proofs

open scoped BigOperators

/-!
# Dimension Parameters, Slope Optimization, Rational `η`, and `ℓ₂`-vs-`ℓ_∞` Norm
-/

theorem dim_params_properties_proof (g : ℕ) (hg : 1 ≤ g) :
    levelN g = 768 * g + 24 ∧
    levelN g > 12 * dimG g ∧
    3 ∣ levelN g ∧
    8 ∣ levelN g ∧
    2 ∣ levelN g ∧
    3 ≤ levelN g := by
  unfold levelN dimG
  refine ⟨by ring, by omega, ?_, ?_, ?_, by omega⟩
  · exact ⟨8 * (4 * (8 * g) + 1), by ring⟩
  · exact ⟨3 * (4 * (8 * g) + 1), by ring⟩
  · exact ⟨12 * (4 * (8 * g) + 1), by ring⟩

theorem convex_slope_combination_proof (g a : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (τ₀ : ℝ) (hτ : 0 < τ₀) :
    let b := slopeAux g τ₀ a
    let w₁ := b * ((a : ℝ) * (dimG g : ℝ) / 2)
    let w₂ := b / τ₀
    0 < b ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
    w₁ * (2 / (dimG g : ℝ)) = b * (a : ℝ) ∧
    w₂ * τ₀ = b := by
  have hgR : (0 : ℝ) < (dimG g : ℝ) := by
    unfold dimG
    have : 0 < 8 * g := by omega
    exact_mod_cast this
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hden : 0 < (a : ℝ) * (dimG g : ℝ) / 2 + 1 / τ₀ := by positivity
  have hb : 0 < slopeAux g τ₀ a := by
    unfold slopeAux
    exact inv_pos.mpr hden
  have hw₁ : 0 < slopeAux g τ₀ a * ((a : ℝ) * (dimG g : ℝ) / 2) := by positivity
  have hw₂ : 0 < slopeAux g τ₀ a / τ₀ := by positivity
  refine ⟨hb, hw₁, hw₂, ?_, ?_, ?_⟩
  · unfold slopeAux
    have hne : (a : ℝ) * (dimG g : ℝ) / 2 + 1 / τ₀ ≠ 0 := ne_of_gt hden
    have hτne : τ₀ ≠ 0 := ne_of_gt hτ
    field_simp
  · have hGne : (dimG g : ℝ) ≠ 0 := ne_of_gt hgR
    field_simp
  · have hτne : τ₀ ≠ 0 := ne_of_gt hτ
    field_simp

theorem exists_slope_params_proof (g : ℕ) (hg : 1 ≤ g) (τ₀ ε : ℝ) (hτ : 0 < τ₀) (hε : 0 < ε) :
    ∃ (a : ℕ) (η : ℝ), 1 ≤ a ∧ 0 < η ∧ η < 1 ∧
      (8 * (a : ℝ) * (1 - η) * slopeAux g τ₀ a)⁻¹ ≤ (g : ℝ) / 2 + ε := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  -- Pick `a ≥ 1` large enough that `1 / (8 * a * τ₀) ≤ ε / 2`.
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (1 / (4 * ε * τ₀))
  let a : ℕ := max 1 a₀
  have ha1 : 1 ≤ a := le_max_left 1 a₀
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ha_gt : 1 / (4 * ε * τ₀) < (a : ℝ) :=
    lt_of_lt_of_le ha₀ (by exact_mod_cast le_max_right 1 a₀)
  have hterm : 1 / (8 * (a : ℝ) * τ₀) < ε / 2 := by
    have h1 : 1 < 4 * ε * τ₀ * (a : ℝ) := by
      have hpos : 0 < 4 * ε * τ₀ := by positivity
      calc (1 : ℝ) = (1 / (4 * ε * τ₀)) * (4 * ε * τ₀) := by field_simp
        _ < (a : ℝ) * (4 * ε * τ₀) := by nlinarith
        _ = 4 * ε * τ₀ * (a : ℝ) := by ring
    have hden : 0 < 8 * (a : ℝ) * τ₀ := by positivity
    rw [div_lt_div_iff₀ hden (by positivity)]
    nlinarith
  -- Pick `η` small enough in `(0, 1)` so `(g/2 + ε/2) / (1 - η) ≤ g/2 + ε`.
  let η : ℝ := (ε / 2) / ((g : ℝ) / 2 + ε)
  have hdenη : 0 < (g : ℝ) / 2 + ε := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    rw [div_lt_one hdenη]
    linarith
  refine ⟨a, η, ha1, hη_pos, hη_lt1, ?_⟩
  have h1mη : 1 - η = ((g : ℝ) / 2 + ε / 2) / ((g : ℝ) / 2 + ε) := by
    dsimp [η]
    field_simp
    ring
  have h1mη_pos : 0 < 1 - η := by linarith
  have h_eq : (8 * (a : ℝ) * (1 - η) * slopeAux g τ₀ a)⁻¹ =
      ((g : ℝ) / 2 + 1 / (8 * (a : ℝ) * τ₀)) / (1 - η) := by
    unfold slopeAux dimG
    push_cast
    have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
    have hτ_ne : τ₀ ≠ 0 := ne_of_gt hτ
    have h1mη_ne : 1 - η ≠ 0 := ne_of_gt h1mη_pos
    have hden_ne : (a : ℝ) * (8 * (g : ℝ)) / 2 + 1 / τ₀ ≠ 0 := by positivity
    field_simp
  rw [h_eq, div_le_iff₀ h1mη_pos, h1mη]
  have h_rhs : ((g : ℝ) / 2 + ε) * (((g : ℝ) / 2 + ε / 2) / ((g : ℝ) / 2 + ε)) =
      (g : ℝ) / 2 + ε / 2 := by
    field_simp
  rw [h_rhs]
  linarith

theorem exists_elliptic_rational_eta_proof (ε : ℝ) (hε : 0 < ε) :
    ∃ (η : ℚ), 0 < (η : ℝ) ∧ (η : ℝ) < 1 / 6 ∧
      let η' : ℚ := η / (1 - η)
      0 < η' ∧ (1 - (η : ℝ)) * (1 + (η' : ℝ)) = 1 ∧
      (2 - 12 * (η : ℝ))⁻¹ ≤ 1 / 2 + ε := by
  -- We need `0 < η < 1/6` rational with `1 / (2 - 12 η) ≤ 1/2 + ε`,
  -- i.e. `12 η * (1/2 + ε) ≤ 2 ε`, i.e. `η ≤ ε / (3 + 6 ε)`.
  -- Choose `N : ℕ` with `N > max 7 ((3 + 6 ε) / ε)` and set `η = 1 / N`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (7 : ℝ) ((3 + 6 * ε) / ε))
  let N : ℕ := max 7 N₀
  have hN7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 7 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_gt : (3 + 6 * ε) / ε < (N : ℝ) := by
    have h1 : (3 + 6 * ε) / ε ≤ max (7 : ℝ) ((3 + 6 * ε) / ε) := le_max_right _ _
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 7 N₀
    linarith
  let η : ℚ := (1 : ℚ) / (N : ℚ)
  have hη_cast : (η : ℝ) = 1 / (N : ℝ) := by
    dsimp [η]
    push_cast
    rfl
  have hη_pos : 0 < (η : ℝ) := by rw [hη_cast]; positivity
  have hη_lt : (η : ℝ) < 1 / 6 := by
    rw [hη_cast, div_lt_div_iff₀ hN_pos (by positivity)]
    linarith
  have hη_posQ : (0 : ℚ) < η := by exact_mod_cast hη_pos
  have h1mη_posQ : (0 : ℚ) < 1 - η := by
    have hlt1 : (η : ℝ) < 1 := by linarith
    have hlt1Q : η < 1 := by exact_mod_cast hlt1
    linarith
  refine ⟨η, hη_pos, hη_lt, ?_, ?_, ?_⟩
  · exact div_pos hη_posQ h1mη_posQ
  · have h1mη_ne : (1 - (η : ℝ)) ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  · have hden_pos : 0 < 2 - 12 * (η : ℝ) := by linarith
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    have h1 : 3 + 6 * ε < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    have h2 : 12 * (η : ℝ) * (1 / 2 + ε) ≤ 2 * ε := by
      rw [hη_cast]
      have h_mul : 12 * (1 / (N : ℝ)) * (1 / 2 + ε) = (6 + 12 * ε) / (N : ℝ) := by ring
      rw [h_mul, div_le_iff₀ hN_pos]
      linarith
    linarith

theorem ell2_le_sqrt_card_mul_ellInf_proof {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (norm_nonneg (v i₀)) (Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ i₀))
  have hsum : ∑ i : ι, ‖v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
    calc ∑ i : ι, ‖v i‖ ^ 2
        ≤ ∑ _i : ι, M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖v i‖ ≤ M := Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ i)
          exact sq_le_sq' (by linarith [norm_nonneg (v i)]) hi
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (M ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (Fintype.card ι : ℝ) * M := by
        rw [Real.sqrt_sq hM_nonneg]

theorem log_ell2_le_log_ellInf_proof {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℂ)
    (hv : ∃ i : ι, v i ≠ 0) :
    (1 / 2 : ℝ) * Real.log (∑ i : ι, ‖v i‖ ^ 2) ≤
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)) +
        (1 / 2 : ℝ) * Real.log (Fintype.card ι : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hv
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖v i‖)
  have hM_pos : 0 < M := by
    have hnorm : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀
    exact lt_of_lt_of_le hnorm (Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ i₀))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    have h0 : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    have hle : ‖v i₀‖ ^ 2 ≤ ∑ i : ι, ‖v i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i₀)
    linarith
  have hsum : ∑ i : ι, ‖v i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
    calc ∑ i : ι, ‖v i‖ ^ 2
        ≤ ∑ _i : ι, M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖v i‖ ≤ M := Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ i)
          exact sq_le_sq' (by linarith [norm_nonneg (v i)]) hi
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hlog : Real.log (∑ i : ι, ‖v i‖ ^ 2) ≤ Real.log ((Fintype.card ι : ℝ) * M ^ 2) :=
    Real.log_le_log hsum_pos hsum
  rw [Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (sq_pos_of_pos hM_pos)), Real.log_pow] at hlog
  push_cast at hlog
  linarith

end HindrySzpiro.Proofs
