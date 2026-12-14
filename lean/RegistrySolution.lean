-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proof of trace-dual DVR lattice inclusion, tame inertia averaging, and Smith-normal-form conductor bounds

Self-contained pure-Mathlib proof (zero custom definitions, zero custom
interface structures, zero custom axioms) of
`TraceDualDVR.trace_dual_dvr_length_and_tame_conductor_bound`, formalizing the
pure commutative-algebra and representation-theoretic core of Section 4
(Proposition 4.1, equations (4.1)–(4.2), and the `g ≥ 2` tame conductor
absorption step; public `v1.01` TeX lines 671–708 and 895–903) of *Hindry's
(2007) Generalized Szpiro Conjecture Holds in All Dimensions*.
-/

@[expose] public section

namespace TraceDualDVR

open scoped BigOperators Pointwise Classical

private lemma dvr_length_quotient_uniformizer {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) :
    Module.length S (S ⧸ Ideal.span ({π} : Set S)) = 1 := by
  have hmax : (Ideal.span ({π} : Set S)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  have : IsSimpleModule S (S ⧸ Ideal.span ({π} : Set S)) :=
    isSimpleModule_iff_isCoatom.mpr hmax.out
  exact Module.length_eq_one S (S ⧸ Ideal.span ({π} : Set S))

private lemma dvr_length_quotient_pow_uniformizer {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) (k : ℕ) :
    Module.length S (S ⧸ Ideal.span ({π ^ k} : Set S)) = k := by
  induction k with
  | zero =>
    have htop : Ideal.span ({π ^ 0} : Set S) = ⊤ := by
      simp [Ideal.span_singleton_one]
    rw [htop]
    have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp
  | succ k ih =>
    let Ik : Ideal S := Ideal.span ({π ^ k} : Set S)
    let Ik1 : Ideal S := Ideal.span ({π ^ (k + 1)} : Set S)
    let I1 : Ideal S := Ideal.span ({π} : Set S)
    have hle : Ik1 ≤ I1 := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self π (Nat.succ_ne_zero k)
    let f_raw : S →ₗ[S] S ⧸ Ik1 :=
      (Submodule.mkQ Ik1).comp (LinearMap.lsmul S S π)
    have hf_ker : Ik ≤ LinearMap.ker f_raw := by
      intro x hx
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (π * x) = (0 : S ⧸ Ik1)
      rw [Submodule.Quotient.mk_eq_zero]
      rw [Ideal.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨c, by ring⟩
    let f : S ⧸ Ik →ₗ[S] S ⧸ Ik1 := Submodule.liftQ Ik f_raw hf_ker
    let g : S ⧸ Ik1 →ₗ[S] S ⧸ I1 := Submodule.factor hle
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Ik y
      rw [LinearMap.mem_ker] at hy
      change Submodule.Quotient.mk (π * x) = (0 : S ⧸ Ik1) at hy
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hy
      rcases hy with ⟨c, hc⟩
      have hdiv : π ^ k ∣ x := ⟨c, mul_left_cancel₀ hπ.ne_zero (by rw [hc]; ring)⟩
      exact (Submodule.Quotient.mk_eq_zero Ik).mpr (Ideal.mem_span_singleton.mpr hdiv)
    have hg_surj : Function.Surjective g := Submodule.factor_surjective hle
    have hexact : Function.Exact f g := by
      rw [LinearMap.exact_iff]
      ext y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Ik1 y
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hx
        change Submodule.Quotient.mk x = (0 : S ⧸ I1) at hx
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        exact ⟨Submodule.Quotient.mk c, rfl⟩
      · rintro ⟨z, hz⟩
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective Ik z
        have h1 : g (f (Submodule.Quotient.mk c)) = 0 := by
          change Submodule.Quotient.mk (π * c) = (0 : S ⧸ I1)
          rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
          exact dvd_mul_right π c
        rw [← hz]
        exact h1
    have hadd := Module.length_eq_add_of_exact f g hf_inj hg_surj hexact
    have h1 := dvr_length_quotient_uniformizer π hπ
    rw [hadd, ih, h1]
    push_cast
    rfl

private lemma length_quotient_of_snf {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {g : ℕ} (b' : Module.Basis (Fin g) S M) (a : Fin g → S) (N : Submodule S M)
    (ab' : Module.Basis (Fin g) S N) (hsnf : ∀ i, (ab' i : M) = a i • b' i) :
    Module.length S (M ⧸ N) = ∑ i : Fin g, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) := by
  let φ : M →ₗ[S] (∀ i : Fin g, S ⧸ Ideal.span ({a i} : Set S)) :=
    { toFun := fun x i => Submodule.Quotient.mk (b'.repr x i)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun r x => by
        ext i
        change Submodule.Quotient.mk (p := Ideal.span ({a i} : Set S)) (b'.repr (r • x) i) =
          r • Submodule.Quotient.mk (p := Ideal.span ({a i} : Set S)) (b'.repr x i)
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rfl }
  have hker : LinearMap.ker φ = N := by
    ext x
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · intro hdiv
      choose c hc using hdiv
      have hx : x = ∑ i : Fin g, (c i • (ab' i : M)) := by
        calc x = ∑ i : Fin g, b'.repr x i • b' i := (b'.sum_repr x).symm
          _ = ∑ i : Fin g, (c i * a i) • b' i := by
            congr 1; ext i; rw [hc i, mul_comm]
          _ = ∑ i : Fin g, c i • (ab' i : M) := by
            congr 1; ext i; rw [hsnf i, mul_smul]
      rw [hx]
      exact Submodule.sum_mem N fun i _ => N.smul_mem (c i) (ab' i).2
    · intro hx i
      let y : N := ⟨x, hx⟩
      have hy : x = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
        have h1 : y = ∑ j : Fin g, ab'.repr y j • ab' j := (ab'.sum_repr y).symm
        have h2 := congrArg (fun z : N => (z : M)) h1
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hsnf] at h2
        calc x = (y : M) := rfl
          _ = ∑ j : Fin g, ab'.repr y j • a j • b' j := h2
          _ = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
              congr 1; ext j; rw [mul_smul]
      have hcoord : b'.repr x i = ab'.repr y i * a i := by
        conv_lhs => rw [hy]
        rw [map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      exact ⟨ab'.repr y i, by rw [hcoord, mul_comm]⟩
  have hsurj : Function.Surjective φ := by
    intro q
    choose r hr using fun i => Submodule.Quotient.mk_surjective (Ideal.span ({a i} : Set S)) (q i)
    refine ⟨∑ i : Fin g, r i • b' i, ?_⟩
    ext i
    change Submodule.Quotient.mk (p := Ideal.span ({a i} : Set S))
      (b'.repr (∑ j : Fin g, r j • b' j) i) = q i
    have hcoord : b'.repr (∑ j : Fin g, r j • b' j) i = r i := by
      simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hcoord]
    exact hr i
  let e : (M ⧸ N) ≃ₗ[S] (∀ i : Fin g, S ⧸ Ideal.span ({a i} : Set S)) :=
    (Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [e.length_eq, Module.length_pi_of_fintype]

private lemma exists_fin_basis (S M : Type*) [CommRing S] [IsDomain S] [AddCommGroup M]
    [Module S M] [Module.Free S M] [Module.Finite S M] :
    Nonempty (Module.Basis (Fin (Module.finrank S M)) S M) := by
  let b0 := Module.Free.chooseBasis S M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex S M) = Module.finrank S M :=
    (Module.finrank_eq_card_basis b0).symm
  exact ⟨b0.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma dvr_quotient_length_le_finrank_mul_delta {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M]
    (π : S) (hπ : Irreducible π) (δ : ℕ) (N : Submodule S M) (hinc : ∀ z : M, (π ^ δ) • z ∈ N) :
    Module.length S (M ⧸ N) ≤ (Module.finrank S M * δ : ℕ) := by
  obtain ⟨b⟩ := exists_fin_basis S M
  set g := Module.finrank S M
  let I : Ideal S := Ideal.span ({π ^ δ} : Set S)
  let N0 : Submodule S M := Submodule.span S (Set.range fun i : Fin g => (π ^ δ) • b i)
  have hN0_le : N0 ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hinc (b i)
  have hle1 : Module.length S (M ⧸ N) ≤ Module.length S (M ⧸ N0) :=
    Module.length_le_of_surjective (Submodule.factor hN0_le) (Submodule.factor_surjective hN0_le)
  have hπδ_ne : π ^ δ ≠ 0 := pow_ne_zero δ hπ.ne_zero
  let f_emb : M →ₗ[S] M := LinearMap.lsmul S M (π ^ δ)
  have hf_inj : Function.Injective f_emb := by
    intro x y hxy
    apply b.repr.injective
    ext i
    have h1 := congrArg (fun z => b.repr z i) hxy
    simp only [f_emb, LinearMap.lsmul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h1
    exact mul_left_cancel₀ hπδ_ne h1
  have hrange : LinearMap.range f_emb = N0 := by
    ext x
    simp only [LinearMap.mem_range, f_emb, LinearMap.lsmul_apply, N0]
    constructor
    · rintro ⟨z, rfl⟩
      rw [← b.sum_repr z, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, smul_zero _⟩
        (fun y z _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by rw [smul_add, hu, hv]⟩)
        (fun r y _ ⟨u, hu⟩ => ⟨r • u, by rw [smul_comm, hu]⟩) hx
      rcases hy with ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  let ab0 : Module.Basis (Fin g) S N0 :=
    b.map ((LinearEquiv.ofInjective f_emb hf_inj).trans (LinearEquiv.ofEq _ _ hrange))
  have hsnf0 : ∀ i, (ab0 i : M) = (π ^ δ) • b i := fun i => by
    simp [ab0, f_emb]
  have hlen0 : Module.length S (M ⧸ N0) = ∑ _i : Fin g, Module.length S (S ⧸ I) :=
    length_quotient_of_snf b (fun _ => π ^ δ) N0 ab0 hsnf0
  have hlen_each := dvr_length_quotient_pow_uniformizer π hπ δ
  calc Module.length S (M ⧸ N)
      ≤ Module.length S (M ⧸ N0) := hle1
    _ = ∑ _i : Fin g, (δ : ℕ∞) := by rw [hlen0]; simp [I, hlen_each]
    _ = (g * δ : ℕ) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma quotSMulTop_smul_mk {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (π : S) (s : S) (w : QuotSMulTop π M) :
    Ideal.Quotient.mk (Ideal.span ({π} : Set S)) s • w = s • w := by
  exact IsScalarTower.algebraMap_smul (S ⧸ Ideal.span ({π} : Set S)) s w

private lemma smul_comm_quotSMulTop {S M I : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (π : S) [Group I] [DistribMulAction I (QuotSMulTop π M)]
    [SMulCommClass I S (QuotSMulTop π M)]
    (σ : I) (r : S ⧸ Ideal.span ({π} : Set S)) (w : QuotSMulTop π M) :
    σ • (r • w) = r • (σ • w) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [quotSMulTop_smul_mk, quotSMulTop_smul_mk, smul_comm]

/-- Unified coordinate-free pure-Mathlib core of Section 4 (Proposition 4.1,
equations (4.1)–(4.2), and `g ≥ 2` conductor absorption):
1. Trace-dual lattice inclusion `(π ^ δ) • M ⊆ Λ_S` and general DVR quotient
   length bound `Module.length S (M ⧸ Λ_S) ≤ g * δ` (`0 ≤ c_v ≤ g δ / e`);
2. Tame inertia averaging (`im(Λ_S → W) = W^I`), Smith-normal-form
   elementary-divisor bound `Module.length S (M ⧸ Λ_S) ≤ (g - dim_κ W^I) * δ`,
   tame conductor bound `c_v ≤ (1 - 1 / e) * q ≤ (1 - 1 / e) * (a_v / 2)` for
   `δ = |I| - 1` and `2q ≤ a_v`, and `g ≥ 2` conductor absorption. -/
theorem trace_dual_dvr_length_and_tame_conductor_bound :
    (∀ {R S M ι : Type*} [CommRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
      [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
      [Module.Free S M] [Module.Finite S M] [Fintype ι]
      (π : S) (_hπ : Irreducible π) (δ e : ℕ) (_he : 1 ≤ e)
      (Λ : Submodule R M) (Tr : M →ₗ[R] M)
      (_hTr : ∀ z : M, Tr z ∈ Λ)
      (b_S d_S : ι → S)
      (_hdual : ∀ z : M, (π ^ δ) • z = ∑ i : ι, b_S i • Tr (d_S i • z)),
      let Λ_S : Submodule S M := Submodule.span S (Λ : Set M)
      let c_v : ℝ := ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ)
      (∀ z : M, (π ^ δ) • z ∈ Λ_S) ∧
      Module.length S (M ⧸ Λ_S) ≤ (Module.finrank S M * δ : ℕ) ∧
      (0 ≤ c_v ∧ c_v ≤ (Module.finrank S M : ℝ) * (δ : ℝ) / (e : ℝ))) ∧
    (∀ {S M I : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
      [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M]
      (π : S) (hπ : Irreducible π)
      [Group I] [Fintype I]
      [DistribMulAction I (QuotSMulTop π M)]
      [SMulCommClass I S (QuotSMulTop π M)],
      letI : (Ideal.span ({π} : Set S)).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hπ
      letI : Field (S ⧸ Ideal.span ({π} : Set S)) :=
        Ideal.Quotient.field (Ideal.span ({π} : Set S))
      let πQ : M →ₗ[S] QuotSMulTop π M := Submodule.mkQ (π • (⊤ : Submodule S M))
      ∀ (δ : ℕ) (Λ_S : Submodule S M)
        (_hinc : ∀ z : M, (π ^ δ) • z ∈ Λ_S)
        (_hcard : (Fintype.card I : S ⧸ Ideal.span ({π} : Set S)) ≠ 0)
        (_hU_fix : ∀ z ∈ Λ_S, ∀ σ : I, σ • πQ z = πQ z)
        (_hU_avg : ∀ w : QuotSMulTop π M, (∑ σ : I, σ • w) ∈ Submodule.map πQ Λ_S),
        let WI : Submodule (S ⧸ Ideal.span ({π} : Set S)) (QuotSMulTop π M) :=
          Submodule.span (S ⧸ Ideal.span ({π} : Set S))
            {w : QuotSMulTop π M | ∀ σ : I, σ • w = w}
        let g : ℕ := Module.finrank S M
        let q : ℕ := g - Module.finrank (S ⧸ Ideal.span ({π} : Set S)) WI
        let e : ℕ := Fintype.card I
        let c_v : ℝ := ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ)
        (∀ w : QuotSMulTop π M, w ∈ Submodule.map πQ Λ_S ↔ ∀ σ : I, σ • w = w) ∧
        Module.length S (M ⧸ Λ_S) ≤ (q * δ : ℕ) ∧
        (δ = e - 1 →
          c_v ≤ (1 - 1 / (e : ℝ)) * (q : ℝ) ∧
          ∀ (a_v : ℕ), 2 * q ≤ a_v →
            c_v ≤ (1 - 1 / (e : ℝ)) * ((a_v : ℝ) / 2) ∧
            (2 ≤ g → ∀ (ε : ℝ), 0 < ε →
              (a_v ≤ 1 → q = 0 ∧ c_v = 0) ∧
              (2 ≤ a_v → c_v ≤ (a_v : ℝ) / 2 ∧
                (a_v : ℝ) / 2 ≤ ((g : ℝ) / 2) * ((a_v : ℝ) - 1)) ∧
              ((if a_v = 0 then (0 : ℝ) else (g : ℝ) / 2 + ε) + c_v ≤
                ((g : ℝ) / 2 + ε) * (a_v : ℝ))))) := by
  constructor
  · -- Part (1): Trace-dual inclusion and general DVR quotient length bound
    intro R S M ι _ _ _ _ _ _ _ _ _ _ _ _ π hπ δ e he Λ Tr hTr b_S d_S hdual
    dsimp only
    set Λ_S : Submodule S M := Submodule.span S (Λ : Set M)
    have hinc : ∀ z : M, (π ^ δ) • z ∈ Λ_S := by
      intro z
      rw [hdual z]
      refine Submodule.sum_mem Λ_S fun i _ => ?_
      exact Λ_S.smul_mem (b_S i) (Submodule.subset_span (hTr (d_S i • z)))
    have hlen : Module.length S (M ⧸ Λ_S) ≤ (Module.finrank S M * δ : ℕ) :=
      dvr_quotient_length_le_finrank_mul_delta π hπ δ Λ_S hinc
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
    have htoNat : (Module.length S (M ⧸ Λ_S)).toNat ≤ Module.finrank S M * δ :=
      ENat.toNat_le_of_le_natCast hlen
    have hcast : ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) ≤ (Module.finrank S M : ℝ) * (δ : ℝ) := by
      exact_mod_cast htoNat
    refine ⟨hinc, hlen, by positivity, ?_⟩
    rw [div_le_div_iff_of_pos_right he_pos]
    exact hcast
  · -- Part (2): Tame inertia averaging, Smith normal form, and conductor bounds
    intro S M I _ _ _ _ _ _ _ π hπ _ _ _ _
    dsimp only
    let _ : (Ideal.span ({π} : Set S)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (S ⧸ Ideal.span ({π} : Set S)) :=
      Ideal.Quotient.field (Ideal.span ({π} : Set S))
    let πQ : M →ₗ[S] QuotSMulTop π M := Submodule.mkQ (π • (⊤ : Submodule S M))
    intro δ Λ_S hinc hcard hU_fix hU_avg
    let 𝔪 : Ideal S := Ideal.span ({π} : Set S)
    let WI : Submodule (S ⧸ 𝔪) (QuotSMulTop π M) :=
      Submodule.span (S ⧸ 𝔪) {w : QuotSMulTop π M | ∀ σ : I, σ • w = w}
    set g : ℕ := Module.finrank S M
    set q : ℕ := g - Module.finrank (S ⧸ 𝔪) WI
    set e : ℕ := Fintype.card I
    -- Step 1: Tame group averaging identifies `im(Λ_S → W)` with the `I`-fixed points.
    have havg_iff : ∀ w : QuotSMulTop π M, w ∈ Submodule.map πQ Λ_S ↔ ∀ σ : I, σ • w = w := by
      intro w
      constructor
      · rintro ⟨z, hz, rfl⟩ σ
        exact hU_fix z hz σ
      · intro hfix
        have hsum : (∑ σ : I, σ • w) = (Fintype.card I : S ⧸ 𝔪) • w := by
          calc ∑ σ : I, σ • w = ∑ _σ : I, w := Finset.sum_congr rfl fun σ _ => hfix σ
            _ = (Fintype.card I) • w := by simp [Finset.sum_const]
            _ = (Fintype.card I : S ⧸ 𝔪) • w := by rw [Nat.cast_smul_eq_nsmul]
        have hmem : (Fintype.card I : S ⧸ 𝔪) • w ∈ Submodule.map πQ Λ_S := by
          rw [← hsum]
          exact hU_avg w
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((Fintype.card I : S ⧸ 𝔪)⁻¹)
        have hmem2 : s • ((Fintype.card I : S ⧸ 𝔪) • w) ∈ Submodule.map πQ Λ_S :=
          (Submodule.map πQ Λ_S).smul_mem s hmem
        have hEq : s • ((Fintype.card I : S ⧸ 𝔪) • w) = w := by
          rw [← quotSMulTop_smul_mk π s, hs, inv_smul_smul₀ hcard]
        rwa [hEq] at hmem2
    -- Identify `WI` membership with `I`-fixedness (hence with `Submodule.map πQ Λ_S`).
    have hWI_iff : ∀ w : QuotSMulTop π M, w ∈ WI ↔ ∀ σ : I, σ • w = w := by
      intro w
      constructor
      · intro hw
        refine Submodule.span_induction (fun y hy => hy) (fun σ => smul_zero σ)
          (fun y z _ _ hy hz σ => by rw [smul_add, hy σ, hz σ])
          (fun r y _ hy σ => by rw [smul_comm_quotSMulTop π σ r y, hy σ]) hw
      · intro hfix
        exact Submodule.subset_span hfix
    -- Step 2: Obtain a `Fin g`-basis and Smith Normal Form for `Λ_S ≤ M`.
    obtain ⟨b0⟩ := exists_fin_basis S M
    have hπδ_ne : π ^ δ ≠ 0 := pow_ne_zero δ hπ.ne_zero
    let f_in : M →ₗ[S] Λ_S :=
      { toFun := fun z => ⟨(π ^ δ) • z, hinc z⟩
        map_add' := fun x y => by ext; exact smul_add (π ^ δ) x y
        map_smul' := fun r x => by ext; exact smul_comm (π ^ δ) r x }
    have hf_inj : Function.Injective f_in := by
      intro x y hxy
      have h1 : (π ^ δ) • x = (π ^ δ) • y := congrArg Subtype.val hxy
      apply b0.repr.injective
      ext i
      have h2 := congrArg (fun z => b0.repr z i) h1
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      exact mul_left_cancel₀ hπδ_ne h2
    have hrank : Module.finrank S Λ_S = Module.finrank S M := by
      apply le_antisymm
      · exact LinearMap.finrank_le_finrank_of_injective Λ_S.subtype_injective
      · exact LinearMap.finrank_le_finrank_of_injective hf_inj
    obtain ⟨b', a, ab', hsnf⟩ := Submodule.exists_smith_normal_form_of_rank_eq b0 hrank
    -- Step 3: Exact quotient length decomposition and per-coordinate bounds.
    have hlen_snf : Module.length S (M ⧸ Λ_S) =
        ∑ i : Fin g, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) :=
      length_quotient_of_snf b' a Λ_S ab' hsnf
    have ha_dvd : ∀ i : Fin g, a i ∣ π ^ δ := by
      intro i
      let y : Λ_S := ⟨(π ^ δ) • b' i, hinc (b' i)⟩
      have hy : (π ^ δ) • b' i = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
        have h1 : y = ∑ j : Fin g, ab'.repr y j • ab' j := (ab'.sum_repr y).symm
        have h2 := congrArg (fun z : Λ_S => (z : M)) h1
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hsnf] at h2
        calc (π ^ δ) • b' i = (y : M) := rfl
          _ = ∑ j : Fin g, ab'.repr y j • a j • b' j := h2
          _ = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
              congr 1; ext j; rw [mul_smul]
      have hcoord := congrArg (fun z => b'.repr z i) hy
      simp only [map_smul, map_sum, Module.Basis.repr_self, Finsupp.coe_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hcoord
      exact ⟨ab'.repr y i, by rw [hcoord, mul_comm]⟩
    have ha_len_le : ∀ i : Fin g, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) ≤ (δ : ℕ∞) := by
      intro i
      have hne : a i ≠ 0 := fun h0 => by
        have := ha_dvd i
        rw [h0, zero_dvd_iff] at this
        exact hπδ_ne this
      obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hπ
      have hspan_eq : Ideal.span ({a i} : Set S) = Ideal.span ({π ^ k} : Set S) :=
        Ideal.span_singleton_eq_span_singleton.mpr hk
      rw [hspan_eq, dvr_length_quotient_pow_uniformizer π hπ k]
      have hpow_dvd : π ^ k ∣ π ^ δ := hk.symm.dvd.trans (ha_dvd i)
      have hk_le : k ≤ δ := by
        by_contra hlt
        push Not at hlt
        have h1 : π ^ (δ + 1) ∣ π ^ k := pow_dvd_pow π hlt
        have h2 : π ^ (δ + 1) ∣ π ^ δ := h1.trans hpow_dvd
        rcases h2 with ⟨c, hc⟩
        have h3 : π ^ δ * (π * c) = π ^ δ * 1 := by
          calc π ^ δ * (π * c) = π ^ (δ + 1) * c := by ring
            _ = π ^ δ := hc.symm
            _ = π ^ δ * 1 := (mul_one _).symm
        have h4 : π * c = 1 := mul_left_cancel₀ hπδ_ne h3
        exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, h4⟩)
      exact_mod_cast hk_le
    have ha_len_unit : ∀ i : Fin g, IsUnit (a i) →
        Module.length S (S ⧸ Ideal.span ({a i} : Set S)) = 0 := by
      intro i hu
      have htop : Ideal.span ({a i} : Set S) = ⊤ :=
        (Ideal.span_singleton_eq_top).mpr hu
      rw [htop]
      have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    -- Step 4: Canonical `(S ⧸ 𝔪)`-linear equivalence `Φ : QuotSMulTop π M ≃ₗ[S ⧸ 𝔪] (Fin g → S ⧸ 𝔪)`
    -- induced by the SNF basis `b'`, identifying `finrank (S ⧸ 𝔪) WI = #{i | IsUnit (a i)}`.
    let ψ : M →ₗ[S] (Fin g → (S ⧸ 𝔪)) :=
      { toFun := fun x i => Ideal.Quotient.mk 𝔪 (b'.repr x i)
        map_add' := fun x y => by ext i; simp [map_add]
        map_smul' := fun r x => by
          ext i
          change Ideal.Quotient.mk 𝔪 (b'.repr (r • x) i) =
            r • Ideal.Quotient.mk 𝔪 (b'.repr x i)
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
            Algebra.smul_def]
          rfl }
    have hψ_ker : LinearMap.ker ψ = π • (⊤ : Submodule S M) := by
      ext x
      simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, 𝔪]
      constructor
      · intro hdiv
        choose c hc using hdiv
        have hx : x = π • (∑ i : Fin g, c i • b' i) := by
          rw [Finset.smul_sum]
          calc x = ∑ i : Fin g, b'.repr x i • b' i := (b'.sum_repr x).symm
            _ = ∑ i : Fin g, (π * c i) • b' i := by
                congr 1; ext i; rw [hc i]
            _ = ∑ i : Fin g, π • (c i • b' i) := by
                congr 1; ext i; rw [mul_smul]
        rw [hx]
        exact Submodule.smul_mem_pointwise_smul _ π ⊤ Submodule.mem_top
      · intro hx i
        rcases Set.mem_smul_set.mp hx with ⟨y, _, rfl⟩
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact dvd_mul_right π (b'.repr y i)
    have hψ_surj : Function.Surjective ψ := by
      intro v
      choose r hr using fun i => Ideal.Quotient.mk_surjective (v i)
      refine ⟨∑ i : Fin g, r i • b' i, ?_⟩
      ext i
      change Ideal.Quotient.mk 𝔪 (b'.repr (∑ j : Fin g, r j • b' j) i) = v i
      have hcoord : b'.repr (∑ j : Fin g, r j • b' j) i = r i := by
        simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
      rw [hcoord]
      exact hr i
    let ΦS : QuotSMulTop π M ≃ₗ[S] (Fin g → (S ⧸ 𝔪)) :=
      (Submodule.quotEquivOfEq (π • (⊤ : Submodule S M)) (LinearMap.ker ψ) hψ_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
    let Φ : QuotSMulTop π M ≃ₗ[S ⧸ 𝔪] (Fin g → (S ⧸ 𝔪)) :=
      ΦS.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    have hΦ_mk : ∀ x : M, Φ (πQ x) = fun i => Ideal.Quotient.mk 𝔪 (b'.repr x i) := fun x => rfl
    let U : Finset (Fin g) := Finset.univ.filter (fun i => IsUnit (a i))
    have hmk_ne_iff : ∀ i : Fin g, Ideal.Quotient.mk 𝔪 (a i) ≠ 0 ↔ IsUnit (a i) := by
      intro i
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · intro hndvd
        have hne : a i ≠ 0 := fun h0 => hndvd (by rw [h0]; exact dvd_zero π)
        obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hπ
        cases k with
        | zero =>
          rw [pow_zero] at hk
          exact hk.isUnit_iff.mpr isUnit_one
        | succ k =>
          exfalso
          exact hndvd ((dvd_pow_self π (Nat.succ_ne_zero k)).trans hk.symm.dvd)
      · intro hu hdvd
        exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd hu)
    have hmap_WI : Submodule.map Φ.toLinearMap WI =
        Submodule.span (S ⧸ 𝔪)
          (Set.range fun i : U => (Pi.single (i : Fin g) (1 : S ⧸ 𝔪) : Fin g → (S ⧸ 𝔪))) := by
      apply le_antisymm
      · rintro v ⟨w, hw, rfl⟩
        have hw_mem : w ∈ Submodule.map πQ Λ_S := (havg_iff w).mpr ((hWI_iff w).mp hw)
        rcases hw_mem with ⟨x, hx, rfl⟩
        change Φ (πQ x) ∈ _
        rw [hΦ_mk x]
        let y : Λ_S := ⟨x, hx⟩
        have hred_x : (fun i => Ideal.Quotient.mk 𝔪 (b'.repr x i)) =
            ∑ i : Fin g, (Ideal.Quotient.mk 𝔪 (ab'.repr y i * a i)) •
              (Pi.single i (1 : S ⧸ 𝔪) : Fin g → (S ⧸ 𝔪)) := by
          have hy : x = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
            have h1 : y = ∑ j : Fin g, ab'.repr y j • ab' j := (ab'.sum_repr y).symm
            have h2 := congrArg (fun z : Λ_S => (z : M)) h1
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hsnf] at h2
            calc x = (y : M) := rfl
              _ = ∑ j : Fin g, ab'.repr y j • a j • b' j := h2
              _ = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
                  congr 1; ext j; rw [mul_smul]
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero]
          have hcoord : b'.repr x i = ab'.repr y i * a i := by
            conv_lhs => rw [hy, map_sum]
            simp [Module.Basis.repr_self, Finsupp.single_apply]
          rw [hcoord, Finset.sum_ite_eq]
          simp
        rw [hred_x]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : i ∈ U
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        · have hnotu : ¬ IsUnit (a i) := by simpa [U] using hi
          have hzero : Ideal.Quotient.mk 𝔪 (a i) = 0 := by
            by_contra hne
            exact hnotu ((hmk_ne_iff i).mp hne)
          rw [map_mul, hzero, mul_zero, zero_smul]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hu : IsUnit (a i) := (Finset.mem_filter.mp hi).2
        have hne : Ideal.Quotient.mk 𝔪 (a i) ≠ 0 := (hmk_ne_iff i).mpr hu
        have hvec : Φ (πQ (ab' i : M)) =
            (Ideal.Quotient.mk 𝔪 (a i)) • (Pi.single i (1 : S ⧸ 𝔪) : Fin g → (S ⧸ 𝔪)) := by
          rw [hΦ_mk]
          ext j
          simp only [hsnf i, map_smul, Module.Basis.repr_self, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Pi.single_apply, mul_ite, mul_one,
            mul_zero]
          by_cases hij : j = i
          · subst hij; simp
          · have hij' : i ≠ j := Ne.symm hij
            simp [hij, hij']
        have hmem_WI : πQ (ab' i : M) ∈ WI :=
          (hWI_iff _).mpr ((havg_iff _).mp ⟨ab' i, (ab' i).2, rfl⟩)
        have hmem_map : (Ideal.Quotient.mk 𝔪 (a i)) •
            (Pi.single i (1 : S ⧸ 𝔪) : Fin g → (S ⧸ 𝔪)) ∈ Submodule.map Φ.toLinearMap WI := by
          rw [← hvec]
          exact ⟨πQ (ab' i : M), hmem_WI, rfl⟩
        have hmem2 := (Submodule.map Φ.toLinearMap WI).smul_mem ((Ideal.Quotient.mk 𝔪 (a i))⁻¹)
          hmem_map
        rwa [inv_smul_smul₀ hne] at hmem2
    have hli : LinearIndependent (S ⧸ 𝔪)
        (fun i : U => (Pi.single (i : Fin g) (1 : S ⧸ 𝔪) : Fin g → (S ⧸ 𝔪))) := by
      convert (Pi.basisFun (S ⧸ 𝔪) (Fin g)).linearIndependent.comp (Subtype.val : U → Fin g)
        Subtype.val_injective using 1
      ext i j
      simp [Pi.basisFun_apply]
    have hfinrank_WI : Module.finrank (S ⧸ 𝔪) WI = U.card := by
      have h1 : Module.finrank (S ⧸ 𝔪) (Submodule.map Φ.toLinearMap WI) =
          Module.finrank (S ⧸ 𝔪) WI := (Φ.submoduleMap WI).finrank_eq.symm
      rw [← h1, hmap_WI, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_coe]
    have hU_le : U.card ≤ g := by
      calc U.card ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_univ U
        _ = g := Fintype.card_fin g
    have hcompl_card : (Finset.univ \ U).card = q := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ← hfinrank_WI]
    have hlen_tame : Module.length S (M ⧸ Λ_S) ≤ (q * δ : ℕ) := by
      rw [hlen_snf]
      calc ∑ i : Fin g, Module.length S (S ⧸ Ideal.span ({a i} : Set S))
          = ∑ i ∈ U, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) +
            ∑ i ∈ Finset.univ \ U, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) := by
              rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U)]
        _ = 0 + ∑ i ∈ Finset.univ \ U, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) := by
              congr 1
              apply Finset.sum_eq_zero
              intro i hi
              exact ha_len_unit i (Finset.mem_filter.mp hi).2
        _ = ∑ i ∈ Finset.univ \ U, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) := zero_add _
        _ ≤ ∑ _i ∈ Finset.univ \ U, (δ : ℕ∞) := Finset.sum_le_sum fun i _ => ha_len_le i
        _ = (q * δ : ℕ) := by
              simp [Finset.sum_const, hcompl_card, nsmul_eq_mul]
    -- Step 5: Tame conductor bound and `g ≥ 2` absorption.
    refine ⟨havg_iff, hlen_tame, ?_⟩
    intro hδ
    have he1 : 1 ≤ e := Fintype.card_pos
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
    have htoNat : (Module.length S (M ⧸ Λ_S)).toNat ≤ q * δ :=
      ENat.toNat_le_of_le_natCast hlen_tame
    have hcast : ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) ≤ (q : ℝ) * (δ : ℝ) := by
      exact_mod_cast htoNat
    have hδ_cast : (δ : ℝ) = (e : ℝ) - 1 := by
      rw [hδ, Nat.cast_sub he1, Nat.cast_one]
    have hcv_q : ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ) ≤
        (1 - 1 / (e : ℝ)) * (q : ℝ) := by
      calc ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ)
          ≤ ((q : ℝ) * (δ : ℝ)) / (e : ℝ) :=
            (div_le_div_iff_of_pos_right he_pos).mpr hcast
        _ = (1 - 1 / (e : ℝ)) * (q : ℝ) := by
            rw [hδ_cast]
            field_simp
    refine ⟨hcv_q, ?_⟩
    intro a_v hqa
    have hqaR : (q : ℝ) ≤ (a_v : ℝ) / 2 := by
      have : 2 * (q : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast hqa
      linarith
    have h1m : 0 ≤ 1 - 1 / (e : ℝ) := by
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have : 1 / (e : ℝ) ≤ 1 := div_le_one_of_le₀ he1R (le_of_lt he_pos)
      linarith
    have hcv_av : ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ) ≤
        (1 - 1 / (e : ℝ)) * ((a_v : ℝ) / 2) :=
      le_trans hcv_q (mul_le_mul_of_nonneg_left hqaR h1m)
    refine ⟨hcv_av, ?_⟩
    intro hg ε hε
    set c_v : ℝ := ((Module.length S (M ⧸ Λ_S)).toNat : ℝ) / (e : ℝ)
    have hc0 : 0 ≤ c_v := by positivity
    have h1_sub : 1 - 1 / (e : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (e : ℝ) := by positivity
      linarith
    have hcv_le_q : c_v ≤ (q : ℝ) := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have h1 : a_v ≤ 1 → q = 0 ∧ c_v = 0 := by
      intro ha1
      have hq0 : q = 0 := by omega
      refine ⟨hq0, ?_⟩
      rw [hq0] at hcv_le_q
      simp at hcv_le_q
      linarith
    have h2 : 2 ≤ a_v → c_v ≤ (a_v : ℝ) / 2 ∧
        (a_v : ℝ) / 2 ≤ ((g : ℝ) / 2) * ((a_v : ℝ) - 1) := by
      intro ha2
      have hqaR2 : 2 * (q : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast hqa
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have haR : (2 : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast ha2
      constructor
      · linarith
      · nlinarith
    refine ⟨h1, h2, ?_⟩
    by_cases ha0 : a_v = 0
    · subst ha0
      have ⟨_, hc_zero⟩ := h1 (by omega)
      simp [hc_zero]
    · simp only [ha0, ↓reduceIte]
      by_cases ha1 : a_v = 1
      · subst ha1
        have ⟨_, hc_zero⟩ := h1 (by omega)
        simp [hc_zero]
      · have ha2 : 2 ≤ a_v := by omega
        have ⟨hcv_half, hhalf_g⟩ := h2 ha2
        have haR : (2 : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast ha2
        nlinarith

end TraceDualDVR
