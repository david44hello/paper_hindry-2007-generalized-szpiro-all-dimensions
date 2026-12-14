/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import HindrySzpiro.Defs.Interfaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HindrySzpiro.Proofs

open scoped BigOperators Classical

/-!
# Local Different Bounds, Discriminant Transitivity, and Exact Tame Cancellation

Standalone proofs of `wild_different_exponent_bound` (eq. `eq:wild-diff`) and
`lem_disc_boundary` (Lemma 3.2: field-enlargement monotonicity, tame/wild discriminant
bound `eq:disc-bound`, truncated boundary bound `eq:boundary-count`, and exact tame
cancellation `eq:tame-cancel`).
-/

/-- Section 3.1 (`eq:wild-diff`): For `p ≥ 2`, `1 ≤ e_w ≤ D_G`, `1 ≤ e_vp`,
`e_w - 1 + e_w · e_vp · v_p(e_w) ≤ e_w · e_vp · (1 + log D_G / log p)`. -/
theorem wild_different_exponent_bound (p e_w e_vp D_G : ℕ)
    (hp : 2 ≤ p) (hew : 1 ≤ e_w) (hevp : 1 ≤ e_vp) (hle : e_w ≤ D_G) :
    ((e_w - 1 + e_w * e_vp * Nat.factorization e_w p : ℕ) : ℝ) ≤
      ((e_w * e_vp : ℕ) : ℝ) * (1 + Real.log (D_G : ℝ) / Real.log (p : ℝ)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hDG_ge1 : (1 : ℝ) ≤ (D_G : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_G)
  have hlogDG_nonneg : 0 ≤ Real.log (D_G : ℝ) := Real.log_nonneg hDG_ge1
  have hfact_le : (Nat.factorization e_w p : ℝ) ≤ Real.log (D_G : ℝ) / Real.log (p : ℝ) := by
    by_cases hprime : Nat.Prime p
    · have hdvd : p ^ Nat.factorization e_w p ∣ e_w := Nat.ordProj_dvd e_w p
      have hpow_le : p ^ Nat.factorization e_w p ≤ D_G :=
        le_trans (Nat.le_of_dvd (by omega) hdvd) hle
      have hpow_pos : (0 : ℝ) < ((p ^ Nat.factorization e_w p : ℕ) : ℝ) := by
        have hpos_nat : 0 < p ^ Nat.factorization e_w p := pow_pos (by omega) _
        exact_mod_cast hpos_nat
      have hlog_pow : Real.log ((p ^ Nat.factorization e_w p : ℕ) : ℝ) ≤ Real.log (D_G : ℝ) :=
        Real.log_le_log hpow_pos (by exact_mod_cast hpow_le)
      rw [Nat.cast_pow, Real.log_pow] at hlog_pow
      exact (le_div_iff₀ hlogp_pos).2 hlog_pow
    · rw [Nat.factorization_eq_zero_of_not_prime e_w hprime]
      simp only [Nat.cast_zero]
      exact div_nonneg hlogDG_nonneg (le_of_lt hlogp_pos)
  have h1 : ((e_w - 1 : ℕ) : ℝ) ≤ ((e_w * e_vp : ℕ) : ℝ) := by
    have hnat : e_w - 1 ≤ e_w * e_vp := by
      calc e_w - 1 ≤ e_w := Nat.sub_le e_w 1
        _ = e_w * 1 := (Nat.mul_one e_w).symm
        _ ≤ e_w * e_vp := Nat.mul_le_mul_left e_w hevp
    exact_mod_cast hnat
  have hmul_nonneg : (0 : ℝ) ≤ ((e_w * e_vp : ℕ) : ℝ) := by positivity
  have h2 : ((e_w * e_vp : ℕ) : ℝ) * (Nat.factorization e_w p : ℝ) ≤
      ((e_w * e_vp : ℕ) : ℝ) * (Real.log (D_G : ℝ) / Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hfact_le hmul_nonneg
  rw [Nat.cast_add, Nat.cast_mul]
  linarith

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
    (D.dK'_val + D.N1_K' ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G) := by
  have hdK_pos : (0 : ℝ) < (D.d_K : ℝ) := by
    exact_mod_cast (by have := D.d_K_pos; omega : 0 < D.d_K)
  have hdegK'K_pos : (0 : ℝ) < (D.degK'K : ℝ) := by
    exact_mod_cast (by have := D.degK'K_pos; omega : 0 < D.degK'K)
  have hdegFQ_pos : (0 : ℝ) < (D.degFQ : ℝ) := by
    exact_mod_cast (by have := D.degFQ_pos; omega : 0 < D.degFQ)
  have hdegK'F_pos : (0 : ℝ) < (D.degK'F : ℝ) := by
    exact_mod_cast (by have := D.degK'F_pos; omega : 0 < D.degK'F)
  have hdeg_prod_pos : (0 : ℝ) < ((D.d_K * D.degK'K : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; positivity
  -- Part (1): Field-enlargement monotonicity
  have hpart1 : D.dF_val + D.N1_F ≤ D.dK'_val + D.N1_K' := by
    have hdeg_tower_R : (D.degFQ : ℝ) * (D.degK'F : ℝ) = ((D.d_K * D.degK'K : ℕ) : ℝ) := by
      exact_mod_cast D.deg_tower
    have hN1F_eq : D.N1_F = (1 / ((D.d_K * D.degK'K : ℕ) : ℝ)) *
        ∑ w ∈ D.placesF, ∑ u ∈ D.placesAboveF w, (D.e_u_w u : ℝ) * D.logNuF u := by
      rw [D.N1_F_eq]
      have hsum : ∑ w ∈ D.placesF, ∑ u ∈ D.placesAboveF w, (D.e_u_w u : ℝ) * D.logNuF u =
          (D.degK'F : ℝ) * ∑ w ∈ D.placesF, D.logNwF w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        exact (D.local_deg_K'F w hw).symm
      rw [hsum, ← hdeg_tower_R]
      field_simp
    have hsum_le :
        ∑ w ∈ D.placesF, ∑ u ∈ D.placesAboveF w, (D.e_u_w u : ℝ) * D.logNuF u ≤
        (∑ w ∈ D.placesF, ∑ u ∈ D.placesAboveF w, (D.diff_K'F u : ℝ) * D.logNuF u) +
        (∑ w ∈ D.placesF, ∑ u ∈ D.placesAboveF w, D.logNuF u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have heu : (D.e_u_w u : ℝ) ≤ (D.diff_K'F u : ℝ) + 1 := by
        have hnat : D.e_u_w u ≤ D.diff_K'F u + 1 := by
          have h1 := D.e_u_w_pos u
          have h2 := D.diff_K'F_ge u
          omega
        exact_mod_cast hnat
      have hlog := D.logNuF_nonneg u
      nlinarith
    have hcoeff_nonneg : (0 : ℝ) ≤ 1 / ((D.d_K * D.degK'K : ℕ) : ℝ) := by positivity
    have hN1F_le := mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
    rw [← hN1F_eq, mul_add] at hN1F_le
    linarith [D.disc_transitivity_K'F, D.N1_K'_ge_aboveF]
  -- Helper: residue-degree sum over `w | v` for tame places `v ∈ B_mult ∪ B_pg`
  have hfsum_tame : ∀ v ∈ D.B_mult ∪ D.B_pg,
      ∑ w ∈ D.placesAboveK v, (D.f_wv w : ℝ) = (D.degK'K : ℝ) / (D.e_v v : ℝ) := by
    intro v hv
    have hev_pos : (0 : ℝ) < (D.e_v v : ℝ) := by
      exact_mod_cast (by have := D.e_v_pos v; omega : 0 < D.e_v v)
    have hmul : (D.e_v v : ℝ) * ∑ w ∈ D.placesAboveK v, (D.f_wv w : ℝ) = (D.degK'K : ℝ) := by
      rw [Finset.mul_sum]
      have hloc : ∑ w ∈ D.placesAboveK v, (D.e_wv w : ℝ) * (D.f_wv w : ℝ) = (D.degK'K : ℝ) := by
        exact_mod_cast D.local_deg_K'K v
      rw [← hloc]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [D.galois_e_eq v hv w hw]
    exact eq_div_of_mul_eq (ne_of_gt hev_pos) (by linarith)
  -- Part (2): Tame and wild discriminant bound
  have hpart2 : D.dK'_val ≤ D.dK_val +
      (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
      (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_pg, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
      wildDiscConst D.S_G D.D_G := by
    have htame_eq :
        (1 / (D.d_K : ℝ)) *
          ∑ v ∈ D.B_mult ∪ D.B_pg,
            (1 / (D.degK'K : ℝ)) *
              ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v =
        (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
        (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_pg, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v := by
      rw [← mul_add, ← Finset.sum_union D.B_disj]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hev_pos : (0 : ℝ) < (D.e_v v : ℝ) := by
        exact_mod_cast (by have := D.e_v_pos v; omega : 0 < D.e_v v)
      have hsum_eq : ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v =
          ((D.e_v v : ℝ) - 1) * (∑ w ∈ D.placesAboveK v, (D.f_wv w : ℝ)) * D.logNv v := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [D.tame_diff_eq v hv w hw, Nat.cast_sub (D.e_v_pos v), Nat.cast_one]
      rw [hsum_eq, hfsum_tame v hv]
      field_simp
    have hwild_le :
        (1 / (D.d_K : ℝ)) *
          ∑ p ∈ D.S_G, ∑ v ∈ D.wildPlaces p,
            (1 / (D.degK'K : ℝ)) *
              ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v ≤
        wildDiscConst D.S_G D.D_G := by
      unfold wildDiscConst
      have hinner : ∀ p ∈ D.S_G,
          ∑ v ∈ D.wildPlaces p,
            (1 / (D.degK'K : ℝ)) *
              ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v ≤
          (D.d_K : ℝ) * ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
        intro p hp
        have hp2 := D.S_G_ge_two p hp
        have hv_bound : ∀ v ∈ D.wildPlaces p,
            (1 / (D.degK'K : ℝ)) *
              ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v ≤
            ((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
              ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
          intro v hv
          have hw_sum :
              ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v ≤
              (D.degK'K : ℝ) * (((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
                ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
            have hloc : (D.degK'K : ℝ) =
                ∑ w ∈ D.placesAboveK v, (D.e_wv w : ℝ) * (D.f_wv w : ℝ) := by
              exact_mod_cast (D.local_deg_K'K v).symm
            rw [hloc, Finset.sum_mul]
            refine Finset.sum_le_sum fun w hw => ?_
            have hdiff1 : (D.diff_K'K w : ℝ) ≤
                ((D.e_wv w - 1 + D.e_wv w * D.e_vp v * Nat.factorization (D.e_wv w) p : ℕ) : ℝ) := by
              exact_mod_cast D.wild_diff_le p hp v hv w hw
            have hdiff2 := wild_different_exponent_bound p (D.e_wv w) (D.e_vp v) D.D_G
              hp2 (D.e_wv_pos w) (D.e_vp_pos v) (D.e_wv_le_DG w)
            have hdiff := le_trans hdiff1 hdiff2
            have hflog_nonneg : (0 : ℝ) ≤ (D.f_wv w : ℝ) * D.logNv v :=
              mul_nonneg (Nat.cast_nonneg _) (D.logNv_nonneg v)
            have hmul := mul_le_mul_of_nonneg_right hdiff hflog_nonneg
            rw [D.logNv_above_p p hp v hv] at hmul ⊢
            calc (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * ((D.f_vp v : ℝ) * Real.log (p : ℝ))
                = (D.diff_K'K w : ℝ) * ((D.f_wv w : ℝ) * ((D.f_vp v : ℝ) * Real.log (p : ℝ))) := by ring
              _ ≤ ((D.e_wv w * D.e_vp v : ℕ) : ℝ) *
                    (1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) *
                    ((D.f_wv w : ℝ) * ((D.f_vp v : ℝ) * Real.log (p : ℝ))) := hmul
              _ = (D.e_wv w : ℝ) * (D.f_wv w : ℝ) *
                    (((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
                      ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ))) := by
                  rw [Nat.cast_mul, Nat.cast_mul]; ring
          have hinv_nonneg : (0 : ℝ) ≤ 1 / (D.degK'K : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hw_sum hinv_nonneg
          calc (1 / (D.degK'K : ℝ)) *
                ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v
              ≤ (1 / (D.degK'K : ℝ)) *
                ((D.degK'K : ℝ) * (((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
                  ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)))) := hmul
            _ = ((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
                  ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
                field_simp
        calc ∑ v ∈ D.wildPlaces p,
              (1 / (D.degK'K : ℝ)) *
                ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v
            ≤ ∑ v ∈ D.wildPlaces p,
                ((D.e_vp v * D.f_vp v : ℕ) : ℝ) *
                  ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) :=
              Finset.sum_le_sum hv_bound
          _ = (∑ v ∈ D.wildPlaces p, ((D.e_vp v * D.f_vp v : ℕ) : ℝ)) *
                ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              rw [← Finset.sum_mul]
          _ = (D.d_K : ℝ) *
                ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
              congr 1
              exact_mod_cast D.local_deg_K_Q p hp
      calc (1 / (D.d_K : ℝ)) *
            ∑ p ∈ D.S_G, ∑ v ∈ D.wildPlaces p,
              (1 / (D.degK'K : ℝ)) *
                ∑ w ∈ D.placesAboveK v, (D.diff_K'K w : ℝ) * (D.f_wv w : ℝ) * D.logNv v
          ≤ (1 / (D.d_K : ℝ)) *
              ∑ p ∈ D.S_G, (D.d_K : ℝ) *
                ((1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
        _ = (1 / (D.d_K : ℝ)) *
              ((D.d_K : ℝ) * ∑ p ∈ D.S_G,
                (1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = ∑ p ∈ D.S_G, (1 + Real.log (D.D_G : ℝ) / Real.log (p : ℝ)) * Real.log (p : ℝ) := by
            field_simp
    linarith [D.disc_transitivity_K'K]
  -- Part (3): Truncated boundary count
  have hpart3 : D.N1_K' ≤ (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v := by
    have hsum_eq :
        ∑ v ∈ D.B_mult, ∑ w ∈ D.placesAboveK v, (D.f_wv w : ℝ) * D.logNv v =
        (D.degK'K : ℝ) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_mul, hfsum_tame v (Finset.mem_union_left _ hv)]
      ring
    calc D.N1_K'
        ≤ (1 / ((D.d_K * D.degK'K : ℕ) : ℝ)) *
            ∑ v ∈ D.B_mult, ∑ w ∈ D.placesAboveK v, (D.f_wv w : ℝ) * D.logNv v :=
          D.boundary_above_Bmult
      _ = (1 / ((D.d_K * D.degK'K : ℕ) : ℝ)) *
            ((D.degK'K : ℝ) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v) := by
          rw [hsum_eq]
      _ = (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v := by
          rw [Nat.cast_mul]; field_simp
  -- Part (4): Exact tame cancellation `(1 - 1/e_v) + 1/e_v = 1` on `B_mult`, `< 1` on `B_pg`
  have hpart4 : D.dK'_val + D.N1_K' ≤ D.dK_val + badLogSum D + wildDiscConst D.S_G D.D_G := by
    have hcancel_mult :
        ∑ v ∈ D.B_mult, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
        ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v =
        ∑ v ∈ D.B_mult, D.logNv v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hpg_le :
        ∑ v ∈ D.B_pg, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v ≤ ∑ v ∈ D.B_pg, D.logNv v := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hev_nonneg : (0 : ℝ) ≤ 1 / (D.e_v v : ℝ) := by positivity
      have hlog_nonneg := D.logNv_nonneg v
      nlinarith
    have hmult_scaled :
        (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 - 1 / (D.e_v v : ℝ)) * D.logNv v +
        (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, (1 / (D.e_v v : ℝ)) * D.logNv v =
        (1 / (D.d_K : ℝ)) * ∑ v ∈ D.B_mult, D.logNv v := by
      rw [← mul_add, hcancel_mult]
    have hpg_scaled := mul_le_mul_of_nonneg_left hpg_le (by positivity : (0 : ℝ) ≤ 1 / (D.d_K : ℝ))
    unfold badLogSum
    rw [mul_add]
    linarith [hpart2, hpart3, hmult_scaled, hpg_scaled]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end HindrySzpiro.Proofs
