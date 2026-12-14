/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import HindrySzpiro.Defs.Interfaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HindrySzpiro.Proofs

open scoped BigOperators Classical

/-!
# Elliptic Curves on `ℙ¹ \ {0, 1, ∞}` (`g = 1`, Section 5)

Standalone proofs of `elliptic_local_ineq_v_ndiv_6` (`eq:local-elliptic`),
`elliptic_places_div_6_bound` (`v | 6` uniform bound), and `thm_hindry_szpiro_g1`
(Theorem 1.1 for `g = 1`, handling both Case 1 `C_4 C_6 = 0` and Case 2 `C_4 C_6 ≠ 0`
using `[OAI26]` Corollary 1.1 at positive rational tolerance `η' : ℚ`).
-/

/-- Section 5 (`eq:local-elliptic`): For `u_v, b_v, a_v, R_v : ℕ` with `m_v = min(3 u_v, 2 b_v) < 12`,
`R_v ≤ 1`, good reduction (`a_v = 0 → m_v = 0 ∧ (R_v = 1 → 1 ≤ u_v + b_v)`), and
multiplicative reduction (`a_v = 1 → u_v = 0`), we have `R_v + m_v ≤ u_v + b_v + a_v`
(equivalently `(R_v : ℤ) + m_v - u_v - b_v ≤ a_v`). -/
theorem elliptic_local_ineq_v_ndiv_6 (u_v b_v a_v R_v : ℕ)
    (hm : min (3 * u_v) (2 * b_v) < 12)
    (hR : R_v ≤ 1)
    (hgood : a_v = 0 → min (3 * u_v) (2 * b_v) = 0 ∧ (R_v = 1 → 1 ≤ u_v + b_v))
    (hmult : a_v = 1 → u_v = 0) :
    (R_v : ℤ) + (min (3 * u_v) (2 * b_v) : ℤ) - (u_v : ℤ) - (b_v : ℤ) ≤ (a_v : ℤ) := by
  by_cases ha0 : a_v = 0
  · obtain ⟨hm0, hR1⟩ := hgood ha0
    omega
  · by_cases ha1 : a_v = 1
    · have hu0 := hmult ha1
      omega
    · omega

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
                       ∑ v ∈ S3, (1 + (m_v v : ℝ)) * logNv v) ≤ ellipticDivSixConst := by
  have hdK_pos : (0 : ℝ) < (d_K : ℝ) := by exact_mod_cast (by omega : 0 < d_K)
  have hlog2_pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_pos : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hS2 : ∑ v ∈ S2, (1 + (m_v v : ℝ)) * logNv v ≤ (d_K : ℝ) * (25 * Real.log 2) := by
    calc ∑ v ∈ S2, (1 + (m_v v : ℝ)) * logNv v
        ≤ ∑ v ∈ S2, ((e_vp v * f_vp v : ℕ) : ℝ) * (25 * Real.log 2) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hlog2 v hv]
          have hm2v : 1 + m_v v ≤ 25 * e_vp v := by
            have h1 := he v
            have h2 := hm2 v hv
            omega
          have hm2v_R : (1 : ℝ) + (m_v v : ℝ) ≤ 25 * (e_vp v : ℝ) := by
            exact_mod_cast hm2v
          have hflog : (0 : ℝ) ≤ (f_vp v : ℝ) * Real.log 2 :=
            mul_nonneg (Nat.cast_nonneg _) hlog2_pos
          calc (1 + (m_v v : ℝ)) * ((f_vp v : ℝ) * Real.log 2)
              ≤ (25 * (e_vp v : ℝ)) * ((f_vp v : ℝ) * Real.log 2) :=
                mul_le_mul_of_nonneg_right hm2v_R hflog
            _ = ((e_vp v * f_vp v : ℕ) : ℝ) * (25 * Real.log 2) := by
                rw [Nat.cast_mul]; ring
      _ = (∑ v ∈ S2, ((e_vp v * f_vp v : ℕ) : ℝ)) * (25 * Real.log 2) := by
          rw [← Finset.sum_mul]
      _ = (d_K : ℝ) * (25 * Real.log 2) := by
          congr 1; exact_mod_cast hdeg2
  have hS3 : ∑ v ∈ S3, (1 + (m_v v : ℝ)) * logNv v ≤ (d_K : ℝ) * (19 * Real.log 3) := by
    calc ∑ v ∈ S3, (1 + (m_v v : ℝ)) * logNv v
        ≤ ∑ v ∈ S3, ((e_vp v * f_vp v : ℕ) : ℝ) * (19 * Real.log 3) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hlog3 v hv]
          have hm3v : 1 + m_v v ≤ 19 * e_vp v := by
            have h1 := he v
            have h2 := hm3 v hv
            omega
          have hm3v_R : (1 : ℝ) + (m_v v : ℝ) ≤ 19 * (e_vp v : ℝ) := by
            exact_mod_cast hm3v
          have hflog : (0 : ℝ) ≤ (f_vp v : ℝ) * Real.log 3 :=
            mul_nonneg (Nat.cast_nonneg _) hlog3_pos
          calc (1 + (m_v v : ℝ)) * ((f_vp v : ℝ) * Real.log 3)
              ≤ (19 * (e_vp v : ℝ)) * ((f_vp v : ℝ) * Real.log 3) :=
                mul_le_mul_of_nonneg_right hm3v_R hflog
            _ = ((e_vp v * f_vp v : ℕ) : ℝ) * (19 * Real.log 3) := by
                rw [Nat.cast_mul]; ring
      _ = (∑ v ∈ S3, ((e_vp v * f_vp v : ℕ) : ℝ)) * (19 * Real.log 3) := by
          rw [← Finset.sum_mul]
      _ = (d_K : ℝ) * (19 * Real.log 3) := by
          congr 1; exact_mod_cast hdeg3
  unfold ellipticDivSixConst
  have hsum := add_le_add hS2 hS3
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (d_K : ℝ))
  calc (1 / (d_K : ℝ)) * (∑ v ∈ S2, (1 + (m_v v : ℝ)) * logNv v +
                          ∑ v ∈ S3, (1 + (m_v v : ℝ)) * logNv v)
      ≤ (1 / (d_K : ℝ)) * ((d_K : ℝ) * (25 * Real.log 2) + (d_K : ℝ) * (19 * Real.log 3)) := hscaled
    _ = 25 * Real.log 2 + 19 * Real.log 3 := by field_simp

/-- Internal helper: for any real `ε > 0`, pick a positive rational `η = 1 / n < 1/6`
such that `η' = η / (1 - η) > 0`, `(1 - η)(1 + η') = 1`, and `(2 - 12 η)⁻¹ ≤ 1/2 + ε`. -/
private theorem exists_elliptic_rational_eta_aux (ε : ℝ) (hε : 0 < ε) :
    ∃ (η : ℚ), 0 < (η : ℝ) ∧ (η : ℝ) < 1 / 6 ∧
      let η' : ℚ := η / (1 - η)
      0 < η' ∧ (1 - (η : ℝ)) * (1 + (η' : ℝ)) = 1 ∧
      (2 - 12 * (η : ℝ))⁻¹ ≤ 1 / 2 + ε := by
  obtain ⟨n0, hn0⟩ := exists_nat_gt (3 / ε + 7)
  let n : ℕ := max 7 n0
  have hn_ge7 : 7 ≤ n := le_max_left 7 n0
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge_ceil : 3 / ε + 7 ≤ (n : ℝ) :=
    le_trans (le_of_lt hn0) (by exact_mod_cast le_max_right 7 n0)
  refine ⟨1 / (n : ℚ), ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    exact one_div_pos.2 hn_pos
  · push_cast
    have hn_gt6 : (6 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 6 < n)
    rw [one_div_lt_one_div hn_pos (by norm_num : (0 : ℝ) < 6)]
    exact hn_gt6
  · have hn_q_gt1 : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    have hη_q_pos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    have hη_q_lt1 : (1 : ℚ) / (n : ℚ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℚ) < (n : ℚ))]
      exact hn_q_gt1
    exact div_pos hη_q_pos (sub_pos.2 hη_q_lt1)
  · have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn_sub_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have h1_sub_ne : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        exact_mod_cast (by omega : 1 < n)
      linarith
    push_cast
    field_simp
    ring
  · push_cast
    have hn_gt6 : (6 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 6 < n)
    have hdenom_pos : 0 < 2 - 12 * (1 / (n : ℝ)) := by
      have h12 : 12 * (1 / (n : ℝ)) < 2 := by
        rw [mul_one_div, div_lt_iff₀ hn_pos]
        linarith
      linarith
    rw [inv_le_iff_one_le_mul₀ hdenom_pos]
    have h3_le : 3 ≤ ((n : ℝ) - 6) * ε := by
      have h1 : 3 / ε ≤ (n : ℝ) - 6 := by linarith
      exact (div_le_iff₀ hε).1 h1
    have hmul : (n : ℝ) ≤ (2 * (n : ℝ) - 12) * (1 / 2 + ε) := by nlinarith
    have hrew : (1 / 2 + ε) * (2 - 12 * (1 / (n : ℝ))) =
        ((2 * (n : ℝ) - 12) * (1 / 2 + ε)) / (n : ℝ) := by
      field_simp
    rw [hrew, one_le_div hn_pos]
    exact hmul

/-- Theorem 1.1 for `g = 1` (Elliptic curves via `ℙ¹ \ {0, 1, ∞}`, Section 5):
Handles both Case 1 (`C_4 C_6 = 0`) and Case 2 (`C_4 C_6 ≠ 0`, using `[OAI26]` Corollary 1.1
at positive rational tolerance `η'`). -/
theorem thm_hindry_szpiro_g1 (d : ℕ) (ctx : EllipticSzpiroContext d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_HS : ℝ, 0 < C_HS ∧ ∀ E : ctx.EC,
      ctx.hFal E ≤ ctx.hFalt E ∧
      ctx.hFalt E ≤ ((1 : ℝ) / 2 + ε) * (ctx.dK_val E + ctx.F_K E) + C_HS := by
  obtain ⟨η, hη_pos, hη_lt, hη'_pos, hη_prod, hη_slope⟩ := exists_elliptic_rational_eta_aux ε hε
  set η' : ℚ := η / (1 - η)
  obtain ⟨C_oai, hC_oai_pos, hOAI⟩ := ctx.oai26_cor11 η' hη'_pos
  have h1_sub_η_pos : 0 < 1 - (η : ℝ) := by linarith
  have h2_sub_12η_pos : 0 < 2 - 12 * (η : ℝ) := by linarith
  have h16_sub_η_pos : 0 < (1 : ℝ) / 6 - (η : ℝ) := by linarith
  have hdiv6_pos : 0 < ellipticDivSixConst := by
    unfold ellipticDivSixConst
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  set C1 : ℝ := (ellipticDivSixConst + ctx.C_arch) / 12
  set C2 : ℝ :=
    (2 - 12 * (η : ℝ))⁻¹ * ((1 - (η : ℝ)) * C_oai + ellipticDivSixConst) + ctx.C_arch / 12
  have hC1_def : C1 = (ellipticDivSixConst + ctx.C_arch) / 12 := rfl
  have hC2_def : C2 =
      (2 - 12 * (η : ℝ))⁻¹ * ((1 - (η : ℝ)) * C_oai + ellipticDivSixConst) + ctx.C_arch / 12 := rfl
  have hC1_pos : 0 < C1 := by
    have := ctx.C_arch_pos
    linarith
  have hC2_pos : 0 < C2 := by
    have h1 : 0 < (2 - 12 * (η : ℝ))⁻¹ := inv_pos.2 h2_sub_12η_pos
    have h2 : 0 < (1 - (η : ℝ)) * C_oai + ellipticDivSixConst := by
      have := mul_pos h1_sub_η_pos hC_oai_pos
      linarith
    have h3 : 0 < (2 - 12 * (η : ℝ))⁻¹ * ((1 - (η : ℝ)) * C_oai + ellipticDivSixConst) :=
      mul_pos h1 h2
    have h4 := ctx.C_arch_pos
    linarith
  refine ⟨max C1 C2, lt_max_of_lt_left hC1_pos, fun E => ?_⟩
  refine ⟨ctx.hFal_le_hFalt E, ?_⟩
  have hdK_pos : (0 : ℝ) < (ctx.d_K E : ℝ) := by
    exact_mod_cast (by have := ctx.d_K_pos E; omega : 0 < ctx.d_K E)
  have hdiv6_E := elliptic_places_div_6_bound (ctx.d_K E) (ctx.d_K_pos E)
    (ctx.placesDiv2 E) (ctx.placesDiv3 E) (ctx.e_vp E) (ctx.f_vp E) (ctx.m_v E) (ctx.logNv E)
    (ctx.e_vp_pos E) (ctx.logNv_div2 E) (ctx.logNv_div3 E) (ctx.local_deg_2 E) (ctx.local_deg_3 E)
    (ctx.mv_bound_div2 E) (ctx.mv_bound_div3 E)
  have hM6_split :
      (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, ctx.logNv E v +
                               ∑ v ∈ ctx.placesDiv3 E, ctx.logNv E v) +
      (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, (ctx.m_v E v : ℝ) * ctx.logNv E v +
                               ∑ v ∈ ctx.placesDiv3 E, (ctx.m_v E v : ℝ) * ctx.logNv E v) ≤
      ellipticDivSixConst := by
    have heq :
        (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, ctx.logNv E v +
                                 ∑ v ∈ ctx.placesDiv3 E, ctx.logNv E v) +
        (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, (ctx.m_v E v : ℝ) * ctx.logNv E v +
                                 ∑ v ∈ ctx.placesDiv3 E, (ctx.m_v E v : ℝ) * ctx.logNv E v) =
        (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, (1 + (ctx.m_v E v : ℝ)) * ctx.logNv E v +
                                 ∑ v ∈ ctx.placesDiv3 E, (1 + (ctx.m_v E v : ℝ)) * ctx.logNv E v) := by
      have h2 : ∑ v ∈ ctx.placesDiv2 E, (1 + (ctx.m_v E v : ℝ)) * ctx.logNv E v =
          ∑ v ∈ ctx.placesDiv2 E, ctx.logNv E v +
          ∑ v ∈ ctx.placesDiv2 E, (ctx.m_v E v : ℝ) * ctx.logNv E v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      have h3 : ∑ v ∈ ctx.placesDiv3 E, (1 + (ctx.m_v E v : ℝ)) * ctx.logNv E v =
          ∑ v ∈ ctx.placesDiv3 E, ctx.logNv E v +
          ∑ v ∈ ctx.placesDiv3 E, (ctx.m_v E v : ℝ) * ctx.logNv E v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [h2, h3]; ring
    linarith
  by_cases hcase1 : ctx.isC4C6Zero E
  · -- Case 1: C_4 C_6 = 0
    have hTE_eq_ME : ctx.T_E E = ctx.M_E E := by
      have h0 := ctx.case1_hProj_zero E hcase1
      have h1 := ctx.hProj_eq E
      linarith
    have hndiv6_le :
        (1 / (ctx.d_K E : ℝ)) * ∑ v ∈ ctx.placesNdiv6 E, (ctx.m_v E v : ℝ) * ctx.logNv E v ≤
        6 * ctx.F_K E := by
      have hsum : ∑ v ∈ ctx.placesNdiv6 E, (ctx.m_v E v : ℝ) * ctx.logNv E v ≤
          6 * ∑ v ∈ ctx.placesNdiv6 E, (ctx.a_v E v : ℝ) * ctx.logNv E v := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv => ?_
        have hmv_le : (ctx.m_v E v : ℝ) ≤ 6 * (ctx.a_v E v : ℝ) := by
          by_cases hm0 : ctx.m_v E v = 0
          · rw [hm0]; simp only [Nat.cast_zero]; positivity
          · have hm_pos : 0 < ctx.m_v E v := Nat.pos_of_ne_zero hm0
            have ha2 := ctx.case1_mv_pos_additive E hcase1 v hv hm_pos
            have hm12 := ctx.mv_lt_12_ndiv6 E v hv
            have hnat : ctx.m_v E v ≤ 6 * ctx.a_v E v := by omega
            exact_mod_cast hnat
        have hlog := ctx.logNv_nonneg E v
        nlinarith
      have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (ctx.d_K E : ℝ))
      have hcond := ctx.cond_ndiv6_le E
      nlinarith
    have hD6_nonneg :
        0 ≤ (1 / (ctx.d_K E : ℝ)) * (∑ v ∈ ctx.placesDiv2 E, ctx.logNv E v +
                                     ∑ v ∈ ctx.placesDiv3 E, ctx.logNv E v) := by
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · exact Finset.sum_nonneg fun v _ => ctx.logNv_nonneg E v
      · exact Finset.sum_nonneg fun v _ => ctx.logNv_nonneg E v
    have hME_le : ctx.M_E E ≤ 6 * ctx.F_K E + ellipticDivSixConst := by
      have hmsum := ctx.M_E_le_sum E
      linarith
    have h12 := ctx.twelve_hFalt_le E
    have hdK_nonneg := ctx.dK_nonneg E
    have hFK_nonneg := ctx.F_K_nonneg E
    have hC1_le : C1 ≤ max C1 C2 := le_max_left C1 C2
    nlinarith
  · -- Case 2: C_4 C_6 ≠ 0
    have hOAI_E : ctx.hProj E ≤ (1 + (η' : ℝ)) * (ctx.N1_P1 E + ctx.dK_val E) + C_oai :=
      hOAI E hcase1
    have hOAI_scaled :
        (1 - (η : ℝ)) * (ctx.T_E E - ctx.M_E E) ≤
        ctx.N1_P1 E + ctx.dK_val E + (1 - (η : ℝ)) * C_oai := by
      have hmul := mul_le_mul_of_nonneg_left hOAI_E (le_of_lt h1_sub_η_pos)
      rw [ctx.hProj_eq E] at hmul
      calc (1 - (η : ℝ)) * (ctx.T_E E - ctx.M_E E)
          ≤ (1 - (η : ℝ)) * ((1 + (η' : ℝ)) * (ctx.N1_P1 E + ctx.dK_val E) + C_oai) := hmul
        _ = ((1 - (η : ℝ)) * (1 + (η' : ℝ))) * (ctx.N1_P1 E + ctx.dK_val E) +
              (1 - (η : ℝ)) * C_oai := by ring
        _ = ctx.N1_P1 E + ctx.dK_val E + (1 - (η : ℝ)) * C_oai := by
            rw [hη_prod]; ring
    have hlocal_sum :
        (1 / (ctx.d_K E : ℝ)) *
          (∑ v ∈ ctx.placesNdiv6 E, (ctx.R_v E v : ℝ) * ctx.logNv E v +
           ∑ v ∈ ctx.placesNdiv6 E, (ctx.m_v E v : ℝ) * ctx.logNv E v) ≤
        (5 / 6 : ℝ) * ctx.T_E E + ctx.F_K E := by
      have hsum :
          ∑ v ∈ ctx.placesNdiv6 E, (ctx.R_v E v : ℝ) * ctx.logNv E v +
          ∑ v ∈ ctx.placesNdiv6 E, (ctx.m_v E v : ℝ) * ctx.logNv E v ≤
          ∑ v ∈ ctx.placesNdiv6 E, (ctx.u_v E v : ℝ) * ctx.logNv E v +
          ∑ v ∈ ctx.placesNdiv6 E, (ctx.b_v E v : ℝ) * ctx.logNv E v +
          ∑ v ∈ ctx.placesNdiv6 E, (ctx.a_v E v : ℝ) * ctx.logNv E v := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv => ?_
        have hm_eq := ctx.case2_mv_eq E hcase1 v hv
        have hm12 : min (3 * ctx.u_v E v) (2 * ctx.b_v E v) < 12 := by
          rw [← hm_eq]; exact ctx.mv_lt_12_ndiv6 E v hv
        have hgood_v : ctx.a_v E v = 0 →
            min (3 * ctx.u_v E v) (2 * ctx.b_v E v) = 0 ∧
            (ctx.R_v E v = 1 → 1 ≤ ctx.u_v E v + ctx.b_v E v) := by
          rw [← hm_eq]; exact ctx.case2_good E hcase1 v hv
        have hineq_Z := elliptic_local_ineq_v_ndiv_6 (ctx.u_v E v) (ctx.b_v E v) (ctx.a_v E v)
          (ctx.R_v E v) hm12 (ctx.case2_Rv_le_one E hcase1 v hv) hgood_v
          (ctx.case2_mult E hcase1 v hv)
        have hm_eq_Z : (ctx.m_v E v : ℤ) = (min (3 * ctx.u_v E v) (2 * ctx.b_v E v) : ℤ) := by
          exact_mod_cast hm_eq
        have hineq_R : (ctx.R_v E v : ℝ) + (ctx.m_v E v : ℝ) ≤
            (ctx.u_v E v : ℝ) + (ctx.b_v E v : ℝ) + (ctx.a_v E v : ℝ) := by
          have hZ : (ctx.R_v E v : ℤ) + (ctx.m_v E v : ℤ) ≤
              (ctx.u_v E v : ℤ) + (ctx.b_v E v : ℤ) + (ctx.a_v E v : ℤ) := by omega
          exact_mod_cast hZ
        have hlog := ctx.logNv_nonneg E v
        nlinarith
      have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (ctx.d_K E : ℝ))
      have hu := ctx.case2_prod_u E hcase1
      have hb := ctx.case2_prod_b E hcase1
      have ha := ctx.cond_ndiv6_le E
      linarith
    have hN1_plus_ME :
        ctx.N1_P1 E + ctx.M_E E ≤ (5 / 6 : ℝ) * ctx.T_E E + ctx.F_K E + ellipticDivSixConst := by
      have hN1 := ctx.N1_P1_le E hcase1
      have hME := ctx.M_E_le_sum E
      linarith
    have hcombined :
        ((1 : ℝ) / 6 - (η : ℝ)) * ctx.T_E E + (η : ℝ) * ctx.M_E E ≤
        ctx.dK_val E + ctx.F_K E + (1 - (η : ℝ)) * C_oai + ellipticDivSixConst := by
      linarith
    have hηME_nonneg : 0 ≤ (η : ℝ) * ctx.M_E E :=
      mul_nonneg (le_of_lt hη_pos) (ctx.M_E_nonneg E)
    have h12TE :
        (2 - 12 * (η : ℝ)) * ctx.T_E E ≤
        12 * (ctx.dK_val E + ctx.F_K E + (1 - (η : ℝ)) * C_oai + ellipticDivSixConst) := by
      linarith
    have hTE_le :
        ctx.T_E E ≤ 12 * ((2 - 12 * (η : ℝ))⁻¹ *
          (ctx.dK_val E + ctx.F_K E + (1 - (η : ℝ)) * C_oai + ellipticDivSixConst)) := by
      have hinv := mul_le_mul_of_nonneg_left h12TE (inv_nonneg.2 (le_of_lt h2_sub_12η_pos))
      have hlhs : (2 - 12 * (η : ℝ))⁻¹ * ((2 - 12 * (η : ℝ)) * ctx.T_E E) = ctx.T_E E := by
        field_simp
      linarith
    have h12 := ctx.twelve_hFalt_le E
    have hFalt_le :
        ctx.hFalt E ≤ (2 - 12 * (η : ℝ))⁻¹ * (ctx.dK_val E + ctx.F_K E) + C2 := by
      linarith
    have hsum_nonneg : 0 ≤ ctx.dK_val E + ctx.F_K E :=
      add_nonneg (ctx.dK_nonneg E) (ctx.F_K_nonneg E)
    have hslope_mul := mul_le_mul_of_nonneg_right hη_slope hsum_nonneg
    have hC2_le : C2 ≤ max C1 C2 := le_max_right C1 C2
    linarith

end HindrySzpiro.Proofs
