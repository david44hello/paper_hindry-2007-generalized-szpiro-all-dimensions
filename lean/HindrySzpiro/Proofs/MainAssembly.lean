/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import HindrySzpiro.Defs.Interfaces
public import HindrySzpiro.Proofs.Dimensions
public import HindrySzpiro.Proofs.TraceDual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HindrySzpiro.Proofs

open scoped BigOperators Classical

/-!
# Paper Main-Theorem Assembly & Inhabited Non-Vacuity Witnesses
-/

theorem lem_empty_exc_proof (g : ℕ) (hg : 1 ≤ g) (I : EmptyExcInput g) :
    I.logGeneralType I.wholeVariety ∧
    (∀ x : I.Point, exceptionalLocus I x ↔ I.isBoundary x) := by
  have hgt : levelN g > 12 * dimG g := (dim_params_properties_proof g hg).2.1
  have hlog : ∀ Y : I.Subvariety, I.isPosDimIntegral Y → ¬ I.subvarContainedInDelta Y →
      I.logGeneralType Y := by
    intro Y hpos hnot
    exact I.flat_base_change_big Y
      (I.effective_boundary_preserves_big Y (I.brunebarbe_strong_hyperbolicity hgt Y hpos hnot))
  refine ⟨hlog I.wholeVariety I.whole_posDim I.whole_notInDelta, fun x => ?_⟩
  constructor
  · rintro (hb | ⟨Y, hpos, hnot, hnotlog, _⟩)
    · exact hb
    · exact False.elim (hnotlog (hlog Y hpos hnot))
  · exact Or.inl

theorem lem_hodge_height_proof (G : ℕ) (_hG : 1 ≤ G) (H : HodgeHeightInput G) :
    let c3 := H.c2 + Real.log (thetaCount G : ℝ) + H.c1 / 4
    0 < c3 ∧ ∀ x : H.Point, H.hFal x ≤ H.hOmega x + c3 := by
  have hN_ge : 1 ≤ thetaCount G := by
    unfold thetaCount
    have h1 : 1 ≤ 2 ^ (G - 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ G + 1 := Nat.succ_pos _
    exact Nat.mul_pos h1 h2
  have hlog_nonneg : 0 ≤ Real.log (thetaCount G : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN_ge)
  refine ⟨by linarith [H.c1_pos, H.c2_pos, hlog_nonneg], fun x => ?_⟩
  have h1 := H.h_theta8_le_hOmega x
  have h2 := H.h_theta_le_ellInf x
  have h3 := H.h_fal_le_two_theta x
  linarith

private lemma badLogSum_nonneg {g : ℕ} (D : DiscBoundaryData g) : 0 ≤ badLogSum D := by
  unfold badLogSum
  have hd_pos : (0 : ℝ) < (D.d_K : ℝ) := by exact_mod_cast (show 0 < D.d_K by have := D.d_K_pos; omega)
  have h1 : 0 ≤ ∑ v ∈ D.B_mult, D.logNv v := Finset.sum_nonneg fun v _ => D.logNv_nonneg v
  have h2 : 0 ≤ ∑ v ∈ D.B_pg, D.logNv v := Finset.sum_nonneg fun v _ => D.logNv_nonneg v
  positivity

theorem thm_stable_szpiro_proof (g d : ℕ) (ctx : StableSzpiroContext g d) (ε : ℝ) (hε : 0 < ε)
    (hDisc : ∀ D : DiscBoundaryData g,
      D.dF_val + D.N1_F ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G) :
    ∃ C_Szp : ℝ, 0 < C_Szp ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        C_Szp := by
  have hG : 1 ≤ dimG g := by unfold dimG; have := ctx.hg; omega
  obtain ⟨a, η, ha1, hη0, hη1, hslope⟩ :=
    exists_slope_params_proof g ctx.hg ctx.premiseV.τ₀ ε ctx.premiseV.τ₀_pos hε
  obtain ⟨hb_pos, hw1_pos, hw2_pos, hw_sum, hw1_eq, hw2_eq⟩ :=
    convex_slope_combination_proof g a ctx.hg ha1 ctx.premiseV.τ₀ ctx.premiseV.τ₀_pos
  -- Step 1: Convex combination gives `b_a ≤ τ_a a`.
  have hb_le_tau : slopeAux g ctx.premiseV.τ₀ a ≤ ctx.premiseV.τ_a a := by
    apply ctx.arakelov.le_tau_of_psef a (slopeAux g ctx.premiseV.τ₀ a) ha1 (le_of_lt hb_pos)
    intro Y
    rw [← ctx.arakelov.divLinComb_convex_eq Y a
      (slopeAux g ctx.premiseV.τ₀ a * ((a : ℝ) * (dimG g : ℝ) / 2))
      (slopeAux g ctx.premiseV.τ₀ a / ctx.premiseV.τ₀) hw_sum hw1_eq hw2_eq]
    exact ctx.arakelov.psef_convex Y _ _ _ _ (le_of_lt hw1_pos) (le_of_lt hw2_pos) hw_sum
      (ctx.arakelov.bru20b_psef Y) (ctx.arakelov.tau0_psef Y)
  -- Step 2: Apply Premise (V) at `c = (1 - η) b_a < τ_a a` and `r = d * D_G`.
  let c : ℝ := (1 - η) * slopeAux g ctx.premiseV.τ₀ a
  have hc_pos : 0 < c := mul_pos (by linarith) hb_pos
  have hc_lt : c < ctx.premiseV.τ_a a := by
    have hlt : c < slopeAux g ctx.premiseV.τ₀ a := by
      dsimp [c]
      nlinarith
    exact lt_of_lt_of_le hlt hb_le_tau
  have hr_pos : 1 ≤ d * ctx.D_G := Nat.mul_pos ctx.hd ctx.D_G_pos
  obtain ⟨C_Voj, hCVoj_pos, hVoj⟩ := ctx.premiseV.vojta_bound a ha1 (d * ctx.D_G) hr_pos c hc_pos hc_lt
  obtain ⟨hc3_pos, hc3⟩ := lem_hodge_height_proof (dimG g) hG ctx.hodge
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hden_pos : 0 < 8 * (a : ℝ) * c := by positivity
  let C_raw : ℝ :=
    (wildDiscConst ctx.S_G ctx.D_G + C_Voj - c * ctx.premiseV.hH0_lower) / (8 * (a : ℝ) * c) +
    (ctx.hodge.c2 + Real.log (thetaCount (dimG g) : ℝ) + ctx.hodge.c1 / 4) / 8
  let C_Szp : ℝ := max 1 C_raw
  refine ⟨C_Szp, lt_of_lt_of_le zero_lt_one (le_max_left 1 C_raw), fun A => ?_⟩
  have hV := hVoj (ctx.moduliPt A) (ctx.discData_deg_compat A)
  have hH0 := ctx.premiseV.hH0_ge (ctx.moduliPt A)
  have hD := hDisc (ctx.discData A)
  rw [ctx.discData_dF_compat A, ctx.discData_N1F_compat A,
      ctx.discData_SG A, ctx.discData_DG A] at hD
  have hca_hOmega : (a : ℝ) * c * ctx.premiseV.hOmega (ctx.moduliPt A) ≤
      (ctx.discData A).dK_val + badLogSum (ctx.discData A) +
        (wildDiscConst ctx.S_G ctx.D_G + C_Voj - c * ctx.premiseV.hH0_lower) := by
    have h1 : c * ((a : ℝ) * ctx.premiseV.hOmega (ctx.moduliPt A) + ctx.premiseV.hH0_lower) ≤
        c * ((a : ℝ) * ctx.premiseV.hOmega (ctx.moduliPt A) + ctx.premiseV.hH0 (ctx.moduliPt A)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc_pos)
    linarith
  have hZ := ctx.zarhin_height A
  have hHod := hc3 (ctx.hodgePoint A)
  rw [hZ, ctx.hOmega_compat A] at hHod
  have h8 : 8 * (a : ℝ) * c * ctx.hFal A ≤
      ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        (wildDiscConst ctx.S_G ctx.D_G + C_Voj - c * ctx.premiseV.hH0_lower) +
        (a : ℝ) * c * (ctx.hodge.c2 + Real.log (thetaCount (dimG g) : ℝ) + ctx.hodge.c1 / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hHod (show 0 ≤ (a : ℝ) * c by positivity)
    linarith
  have hdiv : ctx.hFal A ≤
      (8 * (a : ℝ) * c)⁻¹ * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) + C_raw := by
    have h_step := (div_le_div_iff_of_pos_right hden_pos).mpr h8
    have h_lhs : 8 * (a : ℝ) * c * ctx.hFal A / (8 * (a : ℝ) * c) = ctx.hFal A := by
      field_simp
    have h_rhs :
        (((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
          (wildDiscConst ctx.S_G ctx.D_G + C_Voj - c * ctx.premiseV.hH0_lower) +
          (a : ℝ) * c * (ctx.hodge.c2 + Real.log (thetaCount (dimG g) : ℝ) + ctx.hodge.c1 / 4)) /
        (8 * (a : ℝ) * c) =
        (8 * (a : ℝ) * c)⁻¹ * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) + C_raw := by
      dsimp [C_raw]
      have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt haR_pos
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      field_simp
      ring
    rw [h_lhs, h_rhs] at h_step
    exact h_step
  have hnonneg : 0 ≤ (ctx.discData A).dK_val + badLogSum (ctx.discData A) :=
    add_nonneg (ctx.discData_dK_nonneg A) (badLogSum_nonneg (ctx.discData A))
  have hslope' : (8 * (a : ℝ) * c)⁻¹ ≤ (g : ℝ) / 2 + ε := by
    have heq : 8 * (a : ℝ) * c = 8 * (a : ℝ) * (1 - η) * slopeAux g ctx.premiseV.τ₀ a := by
      dsimp [c]; ring
    rw [heq]
    exact hslope
  have hmul_slope :
      (8 * (a : ℝ) * c)⁻¹ * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) ≤
        ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) :=
    mul_le_mul_of_nonneg_right hslope' hnonneg
  have hC : C_raw ≤ C_Szp := le_max_right 1 C_raw
  linarith

theorem rem_modularity_unsharp_proof (g d m_G : ℕ) (hm : 1 ≤ m_G)
    (ctx : BaseModuliContext g d) (c_M : ℝ)
    (h_amp : ∀ x : ctx.Point, ctx.premiseV.hOmega x ≤ (m_G : ℝ) * ctx.premiseV.hH0 x + c_M)
    (h_V0 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ctx.Point, ctx.premiseV.degOverK0 x ≤ d * ctx.D_G →
      (ctx.premiseV.τ₀ / 2) * ctx.premiseV.hH0 x ≤ ctx.premiseV.dF x + ctx.premiseV.N1F x + C₀)
    (hDisc : ∀ D : DiscBoundaryData g,
      D.dF_val + D.N1_F ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G) :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((m_G : ℝ) / (4 * ctx.premiseV.τ₀)) *
        ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) + C_lin := by
  have hG : 1 ≤ dimG g := by unfold dimG; have := ctx.hg; omega
  obtain ⟨C₀, hC0_pos, hV0⟩ := h_V0
  obtain ⟨hc3_pos, hc3⟩ := lem_hodge_height_proof (dimG g) hG ctx.hodge
  have hτ_pos : 0 < ctx.premiseV.τ₀ := ctx.premiseV.τ₀_pos
  have hm_pos : (0 : ℝ) < (m_G : ℝ) := by exact_mod_cast (show 0 < m_G by omega)
  let c3 := ctx.hodge.c2 + Real.log (thetaCount (dimG g) : ℝ) + ctx.hodge.c1 / 4
  let C_raw : ℝ :=
    ((m_G : ℝ) / (4 * ctx.premiseV.τ₀)) * (wildDiscConst ctx.S_G ctx.D_G + C₀) + (c_M + c3) / 8
  let C_lin : ℝ := max 1 C_raw
  refine ⟨C_lin, lt_of_lt_of_le zero_lt_one (le_max_left 1 C_raw), fun A => ?_⟩
  have hV := hV0 (ctx.moduliPt A) (ctx.discData_deg_compat A)
  have hD := hDisc (ctx.discData A)
  rw [ctx.discData_dF_compat A, ctx.discData_N1F_compat A,
      ctx.discData_SG A, ctx.discData_DG A] at hD
  have hH0_le : ctx.premiseV.hH0 (ctx.moduliPt A) ≤
      (2 / ctx.premiseV.τ₀) *
        ((ctx.discData A).dK_val + badLogSum (ctx.discData A) +
          wildDiscConst ctx.S_G ctx.D_G + C₀) := by
    have h1 : (ctx.premiseV.τ₀ / 2) * ctx.premiseV.hH0 (ctx.moduliPt A) ≤
        (ctx.discData A).dK_val + badLogSum (ctx.discData A) +
          wildDiscConst ctx.S_G ctx.D_G + C₀ := by linarith
    have hpos : 0 < ctx.premiseV.τ₀ / 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / ctx.premiseV.τ₀ by positivity)
    have h_lhs : (2 / ctx.premiseV.τ₀) * ((ctx.premiseV.τ₀ / 2) * ctx.premiseV.hH0 (ctx.moduliPt A)) =
        ctx.premiseV.hH0 (ctx.moduliPt A) := by
      field_simp
    rwa [h_lhs] at h2
  have hZ := ctx.zarhin_height A
  have hHod := hc3 (ctx.hodgePoint A)
  rw [hZ, ctx.hOmega_compat A] at hHod
  have hamp := h_amp (ctx.moduliPt A)
  have h_chain : 8 * ctx.hFal A ≤ (m_G : ℝ) * ctx.premiseV.hH0 (ctx.moduliPt A) + (c_M + c3) := by
    dsimp [c3]; linarith
  have h_mul := mul_le_mul_of_nonneg_left hH0_le (le_of_lt hm_pos)
  have h_alg :
      (m_G : ℝ) * ((2 / ctx.premiseV.τ₀) *
        ((ctx.discData A).dK_val + badLogSum (ctx.discData A) +
          wildDiscConst ctx.S_G ctx.D_G + C₀)) / 8 + (c_M + c3) / 8 =
      ((m_G : ℝ) / (4 * ctx.premiseV.τ₀)) *
        ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) + C_raw := by
    dsimp [C_raw]
    field_simp
    ring
  have hC : C_raw ≤ C_lin := le_max_right 1 C_raw
  linarith

theorem cor_master_gg_proof (g d : ℕ) (ctx : StableSzpiroContext g d)
    (dK_fixed : ℕ) (dK_val_fixed : ℝ) (GG : GaoGuSemistableData ctx dK_fixed dK_val_fixed)
    (hDisc : ∀ D : DiscBoundaryData g,
      D.dF_val + D.N1_F ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G) :
    (∀ ε : ℝ, 0 < ε → ∃ C_Szp : ℝ, 0 < C_Szp ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        C_Szp) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A : ctx.AV, (ctx.discData A).d_K = 1 → (ctx.discData A).dK_val = 0 →
      ctx.hFal A ≤ (((g : ℝ) + 1) / 2) * badLogSum (ctx.discData A) + C₂) ∧
    (∀ ε : ℝ, 0 < ε → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      ctx.hFal A ≤ (((g : ℝ) / 2 + ε) / (dK_fixed : ℝ)) * GG.logCond A + κ₃) ∧
    (∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      GG.sRatio A ≤ κ₁ ∧ ctx.hFal A ≤ κ₂ * GG.hBoundTotal A) := by
  have hPart1 : ∀ ε : ℝ, 0 < ε → ∃ C_Szp : ℝ, 0 < C_Szp ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + badLogSum (ctx.discData A)) +
        C_Szp := fun ε hε => thm_stable_szpiro_proof g d ctx ε hε hDisc
  have hPart1Q : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ A : ctx.AV,
      (ctx.discData A).d_K = 1 → (ctx.discData A).dK_val = 0 →
        ctx.hFal A ≤ (((g : ℝ) + 1) / 2) * badLogSum (ctx.discData A) + C₂ := by
    obtain ⟨C₂, hC2_pos, hC2⟩ := hPart1 (1 / 2) (by positivity)
    refine ⟨C₂, hC2_pos, fun A _ hd0 => ?_⟩
    have hA := hC2 A
    rw [hd0, zero_add] at hA
    have hslope : (g : ℝ) / 2 + 1 / 2 = ((g : ℝ) + 1) / 2 := by ring
    rwa [hslope] at hA
  have hdK_pos : (0 : ℝ) < (dK_fixed : ℝ) := by
    exact_mod_cast (show 0 < dK_fixed by have := GG.hdK_pos; omega)
  have hPart2 : ∀ ε : ℝ, 0 < ε → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      ctx.hFal A ≤ (((g : ℝ) / 2 + ε) / (dK_fixed : ℝ)) * GG.logCond A + κ₃ := by
    intro ε hε
    obtain ⟨C_Szp, hCSzp_pos, hCSzp⟩ := hPart1 ε hε
    have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    let κ₃ : ℝ := ((g : ℝ) / 2 + ε) * dK_val_fixed + C_Szp
    have hκ₃_pos : 0 < κ₃ := by
      have h1 : 0 ≤ ((g : ℝ) / 2 + ε) * dK_val_fixed :=
        mul_nonneg (by linarith) GG.hdK_nonneg
      dsimp [κ₃]
      linarith
    refine ⟨κ₃, hκ₃_pos, fun A hss => ?_⟩
    have hA := hCSzp A
    rw [GG.fixed_dK_val A hss] at hA
    have hbad : badLogSum (ctx.discData A) ≤ (1 / (dK_fixed : ℝ)) * GG.logCond A := by
      unfold badLogSum
      rw [GG.fixed_dK A hss, GG.Bpg_empty A hss, Finset.sum_empty, add_zero]
      exact mul_le_mul_of_nonneg_left (GG.Bmult_le_logCond A hss) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hbad (show 0 ≤ (g : ℝ) / 2 + ε by linarith)
    have h_eq : ((g : ℝ) / 2 + ε) * ((1 / (dK_fixed : ℝ)) * GG.logCond A) =
        (((g : ℝ) / 2 + ε) / (dK_fixed : ℝ)) * GG.logCond A := by ring
    dsimp [κ₃]
    linarith
  have hPart3 : ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ ∀ A : ctx.AV, GG.isSemistableOverK A →
      GG.sRatio A ≤ κ₁ ∧ ctx.hFal A ≤ κ₂ * GG.hBoundTotal A := by
    obtain ⟨κ₃, hκ₃_pos, hκ₃⟩ := hPart2 (1 / 2) (by positivity)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by have := ctx.hg; omega)
    let κ'₂ : ℝ := ((g : ℝ) + 1) / (2 * (dK_fixed : ℝ))
    have hκ'₂_eq : ((g : ℝ) / 2 + 1 / 2) / (dK_fixed : ℝ) = κ'₂ := by dsimp [κ'₂]; ring
    have hκ'₂_pos : 0 < κ'₂ := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_sqrt2_gt1 : 1 < Real.pi * Real.sqrt 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      nlinarith
    have hlog_pi_pos : 0 < Real.log (Real.pi * Real.sqrt 2) := Real.log_pos hpi_sqrt2_gt1
    let κ₁ : ℝ := 96 * (dK_fixed : ℝ) *
      (κ'₂ + (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / Real.log 2)
    let κ₂ : ℝ := κ'₂ * (g : ℝ) * (dK_fixed : ℝ) + 2 * κ₃ / (Real.sqrt 3 * (g : ℝ))
    have hκ₁_pos : 0 < κ₁ := by positivity
    have hκ₂_pos : 0 < κ₂ := by positivity
    refine ⟨κ₁, κ₂, hκ₁_pos, hκ₂_pos, fun A hss => ?_⟩
    have hA := hκ₃ A hss
    rw [hκ'₂_eq] at hA
    constructor
    · -- Prove `GG.sRatio A ≤ κ₁`.
      by_cases hbad : GG.hasBadPlace A
      · have hlogf_pos : 0 < GG.logCond A := lt_of_lt_of_le hlog2_pos (GG.logCond_ge_log2 A hss hbad)
        have hlogf_ge := GG.logCond_ge_log2 A hss hbad
        have hdjs := GG.djs_boundary A hss
        have hbf := GG.hBoundFin_eq A hss
        have h1 : (dK_fixed : ℝ) * GG.hBoundFin A = GG.sRatio A * GG.logCond A := by
          rw [hbf]
          field_simp
        have h2 : GG.sRatio A * GG.logCond A ≤
            96 * (dK_fixed : ℝ) * (κ'₂ * GG.logCond A + (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2))) := by
          rw [← h1]
          have hmul := mul_le_mul_of_nonneg_left hdjs (le_of_lt hdK_pos)
          nlinarith
        have hdiv : GG.sRatio A ≤
            96 * (dK_fixed : ℝ) * (κ'₂ + (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / GG.logCond A) := by
          rw [← mul_le_mul_iff_left₀ hlogf_pos]
          calc GG.sRatio A * GG.logCond A
              ≤ 96 * (dK_fixed : ℝ) * (κ'₂ * GG.logCond A + (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2))) := h2
            _ = 96 * (dK_fixed : ℝ) * (κ'₂ + (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / GG.logCond A) * GG.logCond A := by
                field_simp
        have hfrac : (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / GG.logCond A ≤
            (κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / Real.log 2 := by
          exact div_le_div_of_nonneg_left (by positivity) hlog2_pos hlogf_ge
        dsimp [κ₁]
        nlinarith
      · rw [GG.sRatio_good A hss hbad]
        have h_term1 : (1 : ℝ) / (g : ℝ) ≤ 96 * (dK_fixed : ℝ) * κ'₂ := by
          have h_eq : 96 * (dK_fixed : ℝ) * κ'₂ = 48 * ((g : ℝ) + 1) := by
            dsimp [κ'₂]; field_simp; ring
          rw [h_eq]
          have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast ctx.hg
          have hinv : (1 : ℝ) / (g : ℝ) ≤ 1 := div_le_one_of_le₀ hg1 (le_of_lt hg_pos)
          linarith
        have h_term2 : 0 ≤ 96 * (dK_fixed : ℝ) *
            ((κ₃ + (g : ℝ) * Real.log (Real.pi * Real.sqrt 2)) / Real.log 2) := by positivity
        dsimp [κ₁]
        linarith
    · -- Prove `ctx.hFal A ≤ κ₂ * GG.hBoundTotal A`.
      have hlogf_le : GG.logCond A ≤ (g : ℝ) * (dK_fixed : ℝ) * GG.hBoundFin A := by
        have hbf := GG.hBoundFin_eq A hss
        have hs := GG.sRatio_ge A hss
        have hlog_nonneg : 0 ≤ GG.logCond A := by
          have h0 : 0 ≤ ∑ v ∈ (ctx.discData A).B_mult, (ctx.discData A).logNv v :=
            Finset.sum_nonneg fun v _ => (ctx.discData A).logNv_nonneg v
          exact le_trans h0 (GG.Bmult_le_logCond A hss)
        have h1 : (1 / (g : ℝ) / (dK_fixed : ℝ)) * GG.logCond A ≤ GG.hBoundFin A := by
          rw [hbf]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hs (le_of_lt hdK_pos)) hlog_nonneg
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (g : ℝ) * (dK_fixed : ℝ) by positivity)
        have hlhs : (g : ℝ) * (dK_fixed : ℝ) * (1 / (g : ℝ) / (dK_fixed : ℝ) * GG.logCond A) =
            GG.logCond A := by
          field_simp
        rwa [hlhs] at h2
      have h1 : ctx.hFal A ≤ κ'₂ * (g : ℝ) * (dK_fixed : ℝ) * GG.hBoundFin A + κ₃ := by
        have hmul := mul_le_mul_of_nonneg_left hlogf_le (le_of_lt hκ'₂_pos)
        linarith
      have hfin_le := GG.hBoundTotal_ge_fin A hss
      have harch_le := GG.hBoundTotal_ge_arch A hss
      have hκ3_bound : κ₃ ≤ (2 * κ₃ / (Real.sqrt 3 * (g : ℝ))) * GG.hBoundTotal A := by
        have hpos_coeff : 0 ≤ 2 * κ₃ / (Real.sqrt 3 * (g : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left harch_le hpos_coeff
        have hlhs : (2 * κ₃ / (Real.sqrt 3 * (g : ℝ))) * ((Real.sqrt 3 / 2) * (g : ℝ)) = κ₃ := by
          have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
          field_simp
        rwa [hlhs] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hfin_le
        (show 0 ≤ κ'₂ * (g : ℝ) * (dK_fixed : ℝ) by positivity)
      dsimp [κ₂]
      linarith
  exact ⟨hPart1, hPart1Q, hPart2, hPart3⟩

theorem thm_hindry_szpiro_ge2_proof (g d : ℕ) (ctx : UnstableJumpContext g d) (ε : ℝ) (hε : 0 < ε)
    (hDisc : ∀ D : DiscBoundaryData g,
      D.dF_val + D.N1_F ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G)
    (hWild : ∀ (p e_w e_vp D_G : ℕ), 2 ≤ p → 1 ≤ e_w → 1 ≤ e_vp → e_w ≤ D_G →
      ((e_w - 1 + e_w * e_vp * Nat.factorization e_w p : ℕ) : ℝ) ≤
        ((e_w * e_vp : ℕ) : ℝ) * (1 + Real.log (D_G : ℝ) / Real.log (p : ℝ))) :
    ∃ C_HS : ℝ, 0 < C_HS ∧ ∀ A : ctx.AV,
      ctx.hFal A ≤ ctx.hFalt A ∧
      ctx.hFalt A ≤ ((g : ℝ) / 2 + ε) * ((ctx.discData A).dK_val + ctx.F_K A) + C_HS := by
  obtain ⟨C_Szp, hCSzp_pos, hSzp⟩ := thm_stable_szpiro_proof g d ctx.toStableSzpiroContext ε hε hDisc
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by have := ctx.hg2; omega)
  let C_HS : ℝ := max 1 (C_Szp + (g : ℝ) * wildDiscConst ctx.S_G ctx.D_G)
  refine ⟨C_HS, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun A => ?_⟩
  let D := ctx.discData A
  have hdK_pos : (0 : ℝ) < (D.d_K : ℝ) := by
    exact_mod_cast (show 0 < D.d_K by have := D.d_K_pos; omega)
  have hjump := ctx.height_jump_eq A
  -- Lower bound `hFal A ≤ hFalt A` (every term in `height_jump_eq` is nonnegative).
  have hwild_nonneg : 0 ≤ ∑ p ∈ ctx.S_G, ∑ v ∈ D.wildPlaces p,
      ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v := by
    apply Finset.sum_nonneg; intro p _
    apply Finset.sum_nonneg; intro v _
    apply mul_nonneg _ (D.logNv_nonneg v)
    apply div_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htame_nonneg : 0 ≤ ∑ v ∈ ctx.tamePlaces A,
      ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v := by
    apply Finset.sum_nonneg; intro v _
    apply mul_nonneg _ (D.logNv_nonneg v)
    apply div_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlower : ctx.hFal A ≤ ctx.hFalt A := by
    have h1 : 0 ≤ (1 / (D.d_K : ℝ)) *
        (∑ p ∈ ctx.S_G, ∑ v ∈ D.wildPlaces p,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v) := by positivity
    have h2 : 0 ≤ (1 / (D.d_K : ℝ)) *
        ∑ v ∈ ctx.tamePlaces A,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v := by positivity
    linarith
  -- Wild-prime contribution: derive `c_v ≤ g * e_vp * (1 + log_p D_G)` and sum via `∑ e f = d_K`.
  have hwild_bound :
      (1 / (D.d_K : ℝ)) *
        (∑ p ∈ ctx.S_G, ∑ v ∈ D.wildPlaces p,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v) ≤
        (g : ℝ) * wildDiscConst ctx.S_G ctx.D_G := by
    have hSG_eq : D.S_G = ctx.S_G := ctx.discData_SG A
    have hDG_eq : D.D_G = ctx.D_G := ctx.discData_DG A
    have hinner : ∀ p ∈ ctx.S_G,
        ∑ v ∈ D.wildPlaces p,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v ≤
        (D.d_K : ℝ) * ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
      intro p hp
      have hpD : p ∈ D.S_G := hSG_eq.symm ▸ hp
      have hp2 : 2 ≤ p := ctx.S_G_ge_two p hp
      have hterm : ∀ v ∈ D.wildPlaces p,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v ≤
          ((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
            ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
        intro v hv
        have hev_pos : (0 : ℝ) < (D.e_v v : ℝ) := by
          exact_mod_cast (show 0 < D.e_v v by have := D.e_v_pos v; omega)
        have hsum_k : ∑ i : Fin g, (ctx.elemDiv A v i : ℝ) ≤ (g : ℝ) * (ctx.diffExp A v : ℝ) := by
          calc ∑ i : Fin g, (ctx.elemDiv A v i : ℝ)
              ≤ ∑ _i : Fin g, (ctx.diffExp A v : ℝ) :=
                Finset.sum_le_sum fun i _ => by exact_mod_cast ctx.elemDiv_le_diff A v i
            _ = (g : ℝ) * (ctx.diffExp A v : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hdiff_le : (ctx.diffExp A v : ℝ) ≤
            ((D.e_v v * D.e_vp v : ℕ) : ℝ) * (1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) := by
          have h1 : (ctx.diffExp A v : ℝ) ≤
              ((D.e_v v - 1 + D.e_v v * D.e_vp v * Nat.factorization (D.e_v v) p : ℕ) : ℝ) := by
            exact_mod_cast ctx.wild_diff_exp_le A p hp v hv
          have h2 := hWild p (D.e_v v) (D.e_vp v) ctx.D_G hp2 (D.e_v_pos v) (D.e_vp_pos v)
            (hDG_eq ▸ D.e_v_le_DG v)
          exact le_trans h1 h2
        have hcv_le : (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ) ≤
            (g : ℝ) * (D.e_vp v : ℝ) * (1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) := by
          rw [div_le_iff₀ hev_pos]
          have hmul := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hg_pos)
          push_cast at hmul
          nlinarith
        have hlog := D.logNv_above_p p hpD v hv
        rw [hlog]
        have hflog_nonneg : 0 ≤ (D.f_vp v : ℝ) * Real.log (p : ℝ) := by
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
          positivity
        have hmul2 := mul_le_mul_of_nonneg_right hcv_le hflog_nonneg
        push_cast
        linarith
      calc ∑ v ∈ D.wildPlaces p,
            ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v
          ≤ ∑ v ∈ D.wildPlaces p, ((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
              ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (∑ v ∈ D.wildPlaces p, ((D.e_vp v * D.f_vp v : ℕ) : ℝ)) *
              ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
            rw [← Finset.sum_mul]
        _ = (D.d_K : ℝ) *
              ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
            congr 1
            exact_mod_cast D.local_deg_K_Q p hpD
    calc (1 / (D.d_K : ℝ)) *
          (∑ p ∈ ctx.S_G, ∑ v ∈ D.wildPlaces p,
            ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v)
        ≤ (1 / (D.d_K : ℝ)) *
          ∑ p ∈ ctx.S_G, (D.d_K : ℝ) *
            ((g : ℝ) * ((1 + Real.log (ctx.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = (g : ℝ) * wildDiscConst ctx.S_G ctx.D_G := by
          unfold wildDiscConst
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          field_simp
  -- Tame-place budget: derive `c_v ≤ (1 - 1/e_v) q_v` and `2 q_v ≤ a_v` from raw fields, then apply
  -- `tame_conductor_budget_ge2_proof`.
  have hbad_split :
      ((g : ℝ) / 2 + ε) * badLogSum D +
        (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
          ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v ≤
      ((g : ℝ) / 2 + ε) * ctx.F_K A := by
    have hbad_eq : badLogSum D =
        (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
          (if v ∈ D.B_mult ∪ D.B_pg then (1 : ℝ) else 0) * D.logNv v := by
      unfold badLogSum
      congr 1
      rw [← Finset.sum_union D.B_disj]
      have hite :
          ∑ v ∈ ctx.tamePlaces A, (if v ∈ D.B_mult ∪ D.B_pg then (1 : ℝ) else 0) * D.logNv v =
          ∑ v ∈ ctx.tamePlaces A, if v ∈ D.B_mult ∪ D.B_pg then D.logNv v else 0 := by
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hite, ← Finset.sum_filter]
      have hfilt : (ctx.tamePlaces A).filter (fun v => v ∈ D.B_mult ∪ D.B_pg) = D.B_mult ∪ D.B_pg := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨ctx.B_subset_tame A h, h⟩⟩
      rw [hfilt]
    have hcomb :
        ((g : ℝ) / 2 + ε) * badLogSum D +
          (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
            ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v =
        (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
          (((if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) +
            (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v) := by
      rw [hbad_eq]
      have h1 : ((g : ℝ) / 2 + ε) * ((1 / (D.d_K : ℝ)) *
          ∑ v ∈ ctx.tamePlaces A, (if v ∈ D.B_mult ∪ D.B_pg then (1 : ℝ) else 0) * D.logNv v) =
          (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
            (if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) * D.logNv v := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [h1, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hcomb]
    have hterm_le : ∀ v ∈ ctx.tamePlaces A,
        ((if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) +
          (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v ≤
        ((g : ℝ) / 2 + ε) * ((ctx.a_v A v : ℝ) * D.logNv v) := by
      intro v hv
      let Q : Finset (Fin g) := Finset.univ.filter (fun i => 0 < ctx.elemDiv A v i)
      let q : ℕ := Q.card
      have hq_le_g : q ≤ g := by
        calc q = Q.card := rfl
          _ ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_card (Finset.subset_univ Q)
          _ = g := Fintype.card_fin g
      -- Derive `2 * q ≤ a_v` from `tate_inj_rank` and `conductor_ge_codim`.
      have h2q_le : 2 * q ≤ ctx.a_v A v := by
        have htate : ctx.inertiaRank A v ≤ 2 * (g - q) := ctx.tate_inj_rank A v hv
        have hcond := ctx.conductor_ge_codim A v hv
        omega
      -- Derive `c_v ≤ (1 - 1/e_v) * q` from `elemDiv_le_diff` and `tame_diff_exp_eq`.
      have hev_pos : (0 : ℝ) < (D.e_v v : ℝ) := by
        exact_mod_cast (show 0 < D.e_v v by have := D.e_v_pos v; omega)
      have hsum_q : ∑ i : Fin g, (ctx.elemDiv A v i : ℝ) ≤ (q : ℝ) * ((D.e_v v - 1 : ℕ) : ℝ) := by
        have hsplit : ∑ i : Fin g, (ctx.elemDiv A v i : ℝ) =
            ∑ i ∈ Q, (ctx.elemDiv A v i : ℝ) + ∑ i ∈ Finset.univ \ Q, (ctx.elemDiv A v i : ℝ) := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Q)]
        have hzero : ∑ i ∈ Finset.univ \ Q, (ctx.elemDiv A v i : ℝ) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hnot : ¬ (0 < ctx.elemDiv A v i) := by
            have := (Finset.mem_sdiff.mp hi).2
            simpa [Q] using this
          have h0 : ctx.elemDiv A v i = 0 := by omega
          simp [h0]
        rw [hsplit, hzero, add_zero]
        calc ∑ i ∈ Q, (ctx.elemDiv A v i : ℝ)
            ≤ ∑ _i ∈ Q, ((D.e_v v - 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              have := ctx.elemDiv_le_diff A v i
              rw [ctx.tame_diff_exp_eq A v hv] at this
              exact_mod_cast this
          _ = (q : ℝ) * ((D.e_v v - 1 : ℕ) : ℝ) := by simp [q, Finset.sum_const, nsmul_eq_mul]
      have hcv_le : (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ) ≤
          (1 - 1 / (D.e_v v : ℝ)) * (q : ℝ) := by
        have hsub : ((D.e_v v - 1 : ℕ) : ℝ) = (D.e_v v : ℝ) - 1 := by
          rw [Nat.cast_sub (D.e_v_pos v), Nat.cast_one]
        rw [div_le_iff₀ hev_pos]
        have h_rhs : (1 - 1 / (D.e_v v : ℝ)) * (q : ℝ) * (D.e_v v : ℝ) =
            (q : ℝ) * ((D.e_v v : ℝ) - 1) := by field_simp
        rw [h_rhs, ← hsub]
        exact hsum_q
      have hcv0 : 0 ≤ (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (le_of_lt hev_pos)
      have hbudget := (tame_conductor_budget_ge2_proof g (D.e_v v) q (ctx.a_v A v)
        ((∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) ε
        ctx.hg2 (D.e_v_pos v) hcv0 hε h2q_le hcv_le).2.2
      have hite_le :
          (if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) ≤
          (if ctx.a_v A v = 0 then (0 : ℝ) else (g : ℝ) / 2 + ε) := by
        split_ifs with hB ha0
        · exfalso
          have := ctx.bad_av_pos A v hB
          omega
        · exact le_rfl
        · exact le_rfl
        · positivity
      have hcoeff :
          (if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) +
            (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ) ≤
          ((g : ℝ) / 2 + ε) * (ctx.a_v A v : ℝ) := by linarith
      calc ((if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) +
            (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v
          ≤ (((g : ℝ) / 2 + ε) * (ctx.a_v A v : ℝ)) * D.logNv v :=
            mul_le_mul_of_nonneg_right hcoeff (D.logNv_nonneg v)
        _ = ((g : ℝ) / 2 + ε) * ((ctx.a_v A v : ℝ) * D.logNv v) := by ring
    calc (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
          ((if v ∈ D.B_mult ∪ D.B_pg then (g : ℝ) / 2 + ε else 0) +
            (∑ i : Fin g, (ctx.elemDiv A v i : ℝ)) / (D.e_v v : ℝ)) * D.logNv v
        ≤ (1 / (D.d_K : ℝ)) * ∑ v ∈ ctx.tamePlaces A,
          ((g : ℝ) / 2 + ε) * ((ctx.a_v A v : ℝ) * D.logNv v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = ((g : ℝ) / 2 + ε) * ((1 / (D.d_K : ℝ)) *
          ∑ v ∈ ctx.tamePlaces A, (ctx.a_v A v : ℝ) * D.logNv v) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ((g : ℝ) / 2 + ε) * ctx.F_K A :=
          mul_le_mul_of_nonneg_left (ctx.tame_cond_le_FK A) (by positivity)
  have hSzpA := hSzp A
  have hC : C_Szp + (g : ℝ) * wildDiscConst ctx.S_G ctx.D_G ≤ C_HS := le_max_right 1 _
  refine ⟨hlower, ?_⟩
  linarith

theorem thm_hindry_orig_fixed_K_proof (g d_K : ℕ) (hdK : 1 ≤ d_K)
    (ε dK_val hFalt F_K C_HS : ℝ) (hε : 0 < ε) (_hdKv : 0 ≤ dK_val) (hFK : 0 ≤ F_K)
    (hMain : hFalt ≤ ((g : ℝ) / 2 + ε) * (dK_val + F_K) + C_HS) :
    hFalt ≤ ((g : ℝ) / 2 + ε) * ((d_K : ℝ) * F_K) + (((g : ℝ) / 2 + ε) * dK_val + C_HS) := by
  have hdK1 : (1 : ℝ) ≤ (d_K : ℝ) := by exact_mod_cast hdK
  have hslope : 0 ≤ (g : ℝ) / 2 + ε := by positivity
  have h1 : F_K ≤ (d_K : ℝ) * F_K := by nlinarith
  nlinarith

/-! ### Inhabited Non-Vacuity Witnesses -/

private def sampleDiscData (g : ℕ) : DiscBoundaryData g where
  S_G := ∅
  S_G_ge_two := by intro p hp; simp at hp
  D_G := 1
  D_G_pos := le_rfl
  d_K := 1
  d_K_pos := le_rfl
  degK'K := 1
  degK'K_pos := le_rfl
  degFQ := 1
  degFQ_pos := le_rfl
  degK'F := 1
  degK'F_pos := le_rfl
  deg_tower := rfl
  dK_val := 0
  dF_val := 0
  dK'_val := 0
  PlaceF := Unit
  placesF := ∅
  PlaceK'AboveF := Unit
  placesAboveF := fun _ => ∅
  placesAboveF_disj := by intro w₁ hw₁; simp at hw₁
  logNwF := fun _ => 0
  logNuF := fun _ => 0
  logNuF_nonneg := fun _ => le_rfl
  e_u_w := fun _ => 1
  e_u_w_pos := fun _ => le_rfl
  diff_K'F := fun _ => 0
  diff_K'F_ge := fun _ => le_rfl
  local_deg_K'F := by intro w hw; simp at hw
  disc_transitivity_K'F := by simp
  N1_F := 0
  N1_F_eq := by simp
  N1_K' := 0
  N1_K'_ge_aboveF := by simp
  PlaceK := Unit
  B_mult := ∅
  B_pg := ∅
  B_disj := Finset.disjoint_empty_left _
  wildPlaces := fun _ => ∅
  logNv := fun _ => 0
  logNv_nonneg := fun _ => le_rfl
  e_v := fun _ => 1
  e_v_pos := fun _ => le_rfl
  e_v_le_DG := fun _ => le_rfl
  e_vp := fun _ => 1
  e_vp_pos := fun _ => le_rfl
  f_vp := fun _ => 1
  logNv_above_p := by intro p hp; simp at hp
  local_deg_K_Q := by intro p hp; simp at hp
  PlaceK' := Unit
  placesAboveK := fun _ => {()}
  e_wv := fun _ => 1
  f_wv := fun _ => 1
  diff_K'K := fun _ => 0
  e_wv_pos := fun _ => le_rfl
  e_wv_le_DG := fun _ => le_rfl
  local_deg_K'K := fun _ => by simp
  galois_e_eq := by intro v hv; simp at hv
  tame_diff_eq := by intro v hv; simp at hv
  wild_diff_le := by intro p hp; simp at hp
  disc_transitivity_K'K := by simp
  boundary_above_Bmult := by simp

private def sampleHodgeInput (G : ℕ) : HodgeHeightInput G where
  Point := Unit
  hFal := fun _ => 0
  hOmega := fun _ => 0
  hEllInf := fun _ => 0
  hTheta := fun _ => 0
  c1 := 1
  c2 := 1
  c1_pos := zero_lt_one
  c2_pos := zero_lt_one
  h_theta8_le_hOmega := fun _ => by norm_num
  h_theta_le_ellInf := fun _ => by
    have h1 : 1 ≤ thetaCount G := by
      unfold thetaCount
      exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.succ_pos _)
    have hlog : 0 ≤ Real.log (thetaCount G : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
    linarith
  h_fal_le_two_theta := fun _ => by norm_num

private def samplePremiseV (g : ℕ) : PremiseVInput g Unit where
  hOmega := fun _ => 0
  hH0 := fun _ => 0
  hH0_lower := 0
  hH0_ge := fun _ => le_rfl
  τ₀ := 1
  τ₀_pos := zero_lt_one
  τ_a := fun a => slopeAux g 1 a
  degOverK0 := fun _ => 1
  dF := fun _ => 0
  N1F := fun _ => 0
  vojta_bound := fun _ _ _ _ _ _ _ => ⟨1, zero_lt_one, fun _ _ => by norm_num⟩

private def sampleArakelov (g : ℕ) (hg : 1 ≤ g) : ArakelovSlopeInput g (samplePremiseV g) where
  Res := Unit
  Class := ℝ × ℝ
  addClass := fun p q => (p.1 + q.1, p.2 + q.2)
  smulClass := fun w p => (w * p.1, w * p.2)
  Psef := fun _ p => p.1 * ((dimG g : ℝ) / 2) + p.2 ≤ 1
  psef_convex := fun _ w₁ w₂ D₁ D₂ hw₁ hw₂ hsum hD₁ hD₂ => by
    dsimp only
    nlinarith
  divLinComb := fun _ α β => (α, β)
  divLinComb_convex_eq := fun _ a w₁ w₂ _ hw1 hw2 => by
    ext
    · dsimp only
      linarith
    · dsimp only
      simpa using hw2
  bru20b_psef := fun _ => by
    dsimp only
    have hG_ne : (dimG g : ℝ) ≠ 0 := by
      unfold dimG
      have : 0 < 8 * g := by omega
      exact_mod_cast (ne_of_gt this)
    have : 2 / (dimG g : ℝ) * ((dimG g : ℝ) / 2) = 1 := by field_simp
    linarith
  tau0_psef := fun _ => by dsimp [samplePremiseV]; linarith
  le_tau_of_psef := fun a b ha _ hP => by
    have h1 := hP ()
    dsimp only [samplePremiseV] at h1 ⊢
    unfold slopeAux
    have hG_pos : (0 : ℝ) < (dimG g : ℝ) := by
      unfold dimG
      exact_mod_cast (show 0 < 8 * g by omega)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hden_pos : 0 < (a : ℝ) * (dimG g : ℝ) / 2 + 1 / 1 := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hden_pos]
    nlinarith

private def sampleStableCtx (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) : StableSzpiroContext g d where
  hg := hg
  hd := hd
  S_G := ∅
  S_G_ge_two := by intro p hp; simp at hp
  D_G := 1
  D_G_pos := le_rfl
  AV := Unit
  Point := Unit
  moduliPt := fun _ => ()
  hFal := fun _ => 0
  hodge := sampleHodgeInput (dimG g)
  hodgePoint := fun _ => ()
  zarhin_height := fun _ => by simp [sampleHodgeInput]
  premiseV := samplePremiseV g
  hOmega_compat := fun _ => rfl
  discData := fun _ => sampleDiscData g
  discData_SG := fun _ => rfl
  discData_DG := fun _ => rfl
  discData_dK_le := fun _ => hd
  discData_dK_nonneg := fun _ => le_rfl
  discData_dF_compat := fun _ => rfl
  discData_N1F_compat := fun _ => rfl
  discData_deg_compat := fun _ => by dsimp [samplePremiseV]; omega
  arakelov := sampleArakelov g hg

private def sampleGaoGu (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    GaoGuSemistableData (sampleStableCtx g d hg hd) 1 0 where
  hdK_pos := le_rfl
  hdK_le := hd
  hdK_nonneg := le_rfl
  isSemistableOverK := fun _ => True
  fixed_dK := fun _ _ => rfl
  fixed_dK_val := fun _ _ => rfl
  Bpg_empty := fun _ _ => rfl
  logCond := fun _ => 0
  hasBadPlace := fun _ => False
  Bmult_le_logCond := fun _ _ => by simp [sampleStableCtx, sampleDiscData]
  logCond_ge_log2 := fun _ _ h => False.elim h
  sRatio := fun _ => (1 : ℝ) / (g : ℝ)
  hBoundFin := fun _ => 0
  hBoundTotal := fun _ => (Real.sqrt 3 / 2) * (g : ℝ)
  sRatio_ge := fun _ _ => le_rfl
  sRatio_good := fun _ _ _ => rfl
  hBoundFin_eq := fun _ _ => by simp
  hBoundTotal_ge_fin := fun _ _ => by positivity
  hBoundTotal_ge_arch := fun _ _ => le_rfl
  djs_boundary := fun _ _ => by
    dsimp [sampleStableCtx]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlog : 0 ≤ Real.log (Real.pi * Real.sqrt 2) := Real.log_nonneg (by nlinarith)
    positivity

private def sampleEmptyExc (g : ℕ) : EmptyExcInput g where
  Point := Unit
  Subvariety := Unit
  isBoundary := fun _ => False
  subvarContainedInDelta := fun _ => False
  isPosDimIntegral := fun _ => True
  memSubvar := fun _ _ => True
  wholeVariety := ()
  whole_posDim := trivial
  whole_notInDelta := id
  canonicalBigC := fun _ => True
  logCanonicalBigC := fun _ => True
  logGeneralType := fun _ => True
  brunebarbe_strong_hyperbolicity := fun _ _ _ _ => trivial
  effective_boundary_preserves_big := fun _ _ => trivial
  flat_base_change_big := fun _ _ => trivial

private def sampleEllipticCtx (d : ℕ) (hd : 1 ≤ d) : EllipticSzpiroContext d where
  hd := hd
  EC := Bool
  d_K := fun _ => 1
  d_K_pos := fun _ => le_rfl
  d_K_le := fun _ => hd
  dK_val := fun _ => 0
  dK_nonneg := fun _ => le_rfl
  hFal := fun _ => 0
  hFalt := fun _ => 0
  hFal_le_hFalt := fun _ => le_rfl
  F_K := fun _ => 0
  F_K_nonneg := fun _ => le_rfl
  T_E := fun _ => 0
  M_E := fun _ => 0
  M_E_nonneg := fun _ => le_rfl
  hProj := fun _ => 0
  hProj_eq := fun _ => by norm_num
  C_arch := 1
  C_arch_pos := zero_lt_one
  twelve_hFalt_le := fun _ => by norm_num
  isC4C6Zero := fun b => b = true
  Place := fun _ => Fin 2
  placesDiv2 := fun _ => {0}
  placesDiv3 := fun _ => {1}
  placesNdiv6 := fun _ => ∅
  logNv := fun _ i => if i = 0 then Real.log 2 else Real.log 3
  logNv_nonneg := fun _ i => by
    split_ifs
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  e_vp := fun _ _ => 1
  f_vp := fun _ _ => 1
  e_vp_pos := fun _ _ => le_rfl
  logNv_div2 := fun _ v hv => by
    simp only [Finset.mem_singleton] at hv
    subst hv
    simp
  logNv_div3 := fun _ v hv => by
    simp only [Finset.mem_singleton] at hv
    subst hv
    simp
  local_deg_2 := fun _ => by simp
  local_deg_3 := fun _ => by simp
  m_v := fun _ _ => 0
  a_v := fun _ _ => 0
  M_E_le_sum := fun _ => by simp
  cond_ndiv6_le := fun _ => by simp
  mv_lt_12_ndiv6 := fun _ _ h => by simp at h
  mv_bound_div2 := fun _ _ _ => by simp
  mv_bound_div3 := fun _ _ _ => by simp
  case1_hProj_zero := fun _ _ => rfl
  case1_u_top := fun _ _ => 0
  case1_b_top := fun _ _ => 0
  case1_mv_eq := fun _ _ _ h => by simp at h
  case1_mv_pos_additive := fun _ _ _ h => by simp at h
  u_v := fun _ _ => 0
  b_v := fun _ _ => 0
  R_v := fun _ _ => 0
  case2_mv_eq := fun _ _ _ h => by simp at h
  case2_Rv_le_one := fun _ _ _ h => by simp at h
  case2_good := fun _ _ _ h => by simp at h
  case2_mult := fun _ _ _ h => by simp at h
  case2_prod_u := fun _ _ => by simp
  case2_prod_b := fun _ _ => by simp
  N1_P1 := fun _ => 0
  N1_P1_le := fun _ _ => by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.sum_empty, Finset.sum_singleton, ↓reduceIte, hne, zero_add, one_div,
      Nat.cast_one, inv_one, one_mul]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  oai26_cor11 := fun _ _ => ⟨1, zero_lt_one, fun _ _ => by norm_num⟩

private def sampleUnstableCtx (g d : ℕ) (hg2 : 2 ≤ g) (hd : 1 ≤ d) :
    UnstableJumpContext g d where
  toStableSzpiroContext := sampleStableCtx g d (by omega) hd
  hg2 := hg2
  hFalt := fun _ => 0
  F_K := fun _ => 0
  a_v := fun _ _ => 0
  elemDiv := fun _ _ _ => 0
  diffExp := fun _ _ => 0
  elemDiv_le_diff := fun _ _ _ => le_rfl
  tamePlaces := fun _ => ∅
  B_subset_tame := fun _ => by
    change (∅ : Finset Unit) ∪ ∅ ⊆ ∅
    simp
  bad_av_pos := fun _ v hv => by
    change v ∈ (∅ : Finset Unit) ∪ ∅ at hv
    rw [Finset.empty_union] at hv
    exact False.elim (Finset.notMem_empty v hv)
  tame_cond_le_FK := fun _ => by simp
  height_jump_eq := fun _ => by simp [sampleStableCtx]
  wild_diff_exp_le := fun _ p hp => by simp [sampleStableCtx] at hp
  tame_diff_exp_eq := fun _ v hv => by simp at hv
  inertiaRank := fun _ _ => 0
  tate_inj_rank := fun _ v hv => by simp at hv
  conductor_ge_codim := fun _ v hv => by simp at hv

theorem interfaces_nonvacuous_stable_proof (g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    (∃ I : EmptyExcInput g, Nonempty I.Point) ∧
    (∃ ctx : StableSzpiroContext g d, ∃ GG : GaoGuSemistableData ctx 1 0,
      ∃ A : ctx.AV, GG.isSemistableOverK A) ∧
    (∃ ctxE : EllipticSzpiroContext d,
      (∃ E₁ : ctxE.EC, ctxE.isC4C6Zero E₁) ∧
      (∃ E₂ : ctxE.EC, ¬ ctxE.isC4C6Zero E₂)) := by
  refine ⟨⟨sampleEmptyExc g, ⟨()⟩⟩,
    ⟨sampleStableCtx g d hg hd, sampleGaoGu g d hg hd, (), trivial⟩,
    ⟨sampleEllipticCtx d hd, ⟨true, rfl⟩, ⟨false, Bool.false_ne_true⟩⟩⟩

theorem interfaces_nonvacuous_unstable_proof (g d : ℕ) (hg : 2 ≤ g) (hd : 1 ≤ d) :
    ∃ ctx : UnstableJumpContext g d, Nonempty ctx.AV :=
  ⟨sampleUnstableCtx g d hg hd, ⟨()⟩⟩

end HindrySzpiro.Proofs
