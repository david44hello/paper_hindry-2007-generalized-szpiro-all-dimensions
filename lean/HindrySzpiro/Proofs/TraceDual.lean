/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import HindrySzpiro.Defs.Parameters
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace HindrySzpiro.Proofs

open scoped BigOperators Classical

/-!
# Pure-Mathlib Algebraic Core of Proposition 4.1 (Trace-Dual & DVR Length)
-/

theorem trace_dual_lattice_inclusion_proof {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Fintype ι]
    (Λ : Submodule R M) (Λ' : Submodule S M) (Tr : M →ₗ[R] M)
    (hTr : ∀ z ∈ Λ', Tr z ∈ Λ)
    (b d : ι → S) (t : S)
    (hdual : ∀ z ∈ Λ', t • z = ∑ i : ι, b i • Tr (d i • z)) :
    ∀ z ∈ Λ', t • z ∈ Submodule.span S (Λ : Set M) := by
  intro z hz
  rw [hdual z hz]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact hTr (d i • z) (Λ'.smul_mem (d i) hz)

theorem trace_dual_coord_inclusion_proof {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] (g : ℕ) (Tr_S : S →ₗ[R] R)
    (b d : ι → S) (t : S)
    (hbasis : ∀ s : S, ∑ i : ι, b i * algebraMap R S (Tr_S (d i * s)) = t * s)
    (Λ : Submodule R (Fin g → S)) (Λ' : Submodule S (Fin g → S))
    (hTr : ∀ z ∈ Λ', (fun j => algebraMap R S (Tr_S (z j))) ∈ Λ) :
    ∀ z ∈ Λ', t • z ∈ Submodule.span S (Λ : Set (Fin g → S)) := by
  let TrM : (Fin g → S) →ₗ[R] (Fin g → S) :=
    { toFun := fun z j => algebraMap R S (Tr_S (z j))
      map_add' := fun x y => by ext j; simp [map_add]
      map_smul' := fun r x => by
        ext j
        change algebraMap R S (Tr_S (r • x j)) = r • algebraMap R S (Tr_S (x j))
        rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def] }
  refine trace_dual_lattice_inclusion_proof Λ Λ' TrM hTr b d t ?_
  intro z _
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, TrM, LinearMap.coe_mk, AddHom.coe_mk]
  exact (hbasis (z j)).symm

/-- For an irreducible element `π` of a DVR `S`, the residue ring `S ⧸ Ideal.span {π}` is a
simple `S`-module, hence has `Module.length = 1`. -/
private lemma dvr_length_quotient_uniformizer {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) :
    Module.length S (S ⧸ Ideal.span ({π} : Set S)) = 1 := by
  have hmax : (Ideal.span ({π} : Set S)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hsimple : IsSimpleModule S (S ⧸ Ideal.span ({π} : Set S)) :=
    isSimpleModule_iff_isCoatom.mpr hmax.out
  exact Module.length_eq_one S (S ⧸ Ideal.span ({π} : Set S))

theorem dvr_length_quotient_pow_uniformizer_proof {S : Type*} [CommRing S] [IsDomain S]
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
      have hπ_ne : π ≠ 0 := hπ.ne_zero
      have hdiv : π ^ k ∣ x := ⟨c, mul_left_cancel₀ hπ_ne (by rw [hc]; ring)⟩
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

/-- Canonical quotient equivalence for a diagonal Smith Normal Form submodule `N ≤ M`:
`M ⧸ N ≃ₗ[S] (∀ i : Fin g, S ⧸ Ideal.span {a i})`. -/
private noncomputable def snfQuotientEquiv {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {g : ℕ} (b' : Module.Basis (Fin g) S M) (a : Fin g → S) (N : Submodule S M)
    (ab' : Module.Basis (Fin g) S N) (hsnf : ∀ i, (ab' i : M) = a i • b' i) :
    (M ⧸ N) ≃ₗ[S] (∀ i : Fin g, S ⧸ Ideal.span ({a i} : Set S)) := by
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
  exact (Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)

theorem dvr_quotient_length_le_rank_mul_delta_proof {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M]
    (π : S) (hπ : Irreducible π) (g δ : ℕ) (b : Module.Basis (Fin g) S M)
    (N : Submodule S M) (hinc : ∀ z : M, (π ^ δ) • z ∈ N) :
    Module.length S (M ⧸ N) ≤ (g * δ : ℕ) := by
  let I : Ideal S := Ideal.span ({π ^ δ} : Set S)
  let N0 : Submodule S M := Submodule.span S (Set.range fun i : Fin g => (π ^ δ) • b i)
  have hN0_le : N0 ≤ N := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hinc (b i)
  have hsurj : Function.Surjective (Submodule.factor hN0_le) :=
    Submodule.factor_surjective hN0_le
  have hle1 : Module.length S (M ⧸ N) ≤ Module.length S (M ⧸ N0) :=
    Module.length_le_of_surjective (Submodule.factor hN0_le) hsurj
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
  let ab0 : Module.Basis (Fin g) S N0 := by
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
    exact (b.map ((LinearEquiv.ofInjective f_emb hf_inj).trans (LinearEquiv.ofEq _ _ hrange)))
  have hsnf0 : ∀ i, (ab0 i : M) = (π ^ δ) • b i := fun i => by
    simp [ab0, f_emb]
  let e := snfQuotientEquiv b (fun _ => π ^ δ) N0 ab0 hsnf0
  have hlen0 : Module.length S (M ⧸ N0) = ∑ _i : Fin g, Module.length S (S ⧸ I) := by
    rw [e.length_eq, Module.length_pi_of_fintype]
  have hlen_each := dvr_length_quotient_pow_uniformizer_proof π hπ δ
  calc Module.length S (M ⧸ N)
      ≤ Module.length S (M ⧸ N0) := hle1
    _ = ∑ _i : Fin g, (δ : ℕ∞) := by rw [hlen0]; simp [I, hlen_each]
    _ = (g * δ : ℕ) := by simp [Finset.sum_const, nsmul_eq_mul]

theorem tame_group_averaging_eq_fixedPoints_proof {κ W I : Type*} [Field κ] [AddCommGroup W]
    [Module κ W] [Group I] [Fintype I] [DistribMulAction I W] [SMulCommClass I κ W]
    (hcard : (Fintype.card I : κ) ≠ 0)
    (U : Submodule κ W)
    (hU_le : ∀ u ∈ U, ∀ σ : I, σ • u = u)
    (hTr : ∀ w : W, (∑ σ : I, σ • w) ∈ U) :
    ∀ w : W, w ∈ U ↔ ∀ σ : I, σ • w = w := by
  intro w
  constructor
  · exact hU_le w
  · intro hfix
    have hsum : (∑ σ : I, σ • w) = (Fintype.card I : κ) • w := by
      calc ∑ σ : I, σ • w = ∑ _σ : I, w := Finset.sum_congr rfl fun σ _ => hfix σ
        _ = (Fintype.card I) • w := by simp [Finset.sum_const]
        _ = (Fintype.card I : κ) • w := by rw [Nat.cast_smul_eq_nsmul]
    have hmem : (Fintype.card I : κ) • w ∈ U := by
      rw [← hsum]
      exact hTr w
    have hmem2 : ((Fintype.card I : κ)⁻¹) • ((Fintype.card I : κ) • w) ∈ U :=
      U.smul_mem _ hmem
    rwa [inv_smul_smul₀ hcard] at hmem2

/-- Change of basis on a free rank-`g` `S`-module induces a `κ`-linear equivalence on
`Fin g → κ` intertwining `redMod π b'` with `redMod π b`. -/
private lemma finrank_redModImage_basis_indep {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M]
    (π : S) (hπ : Irreducible π) {g : ℕ}
    (b b' : Module.Basis (Fin g) S M) (N : Submodule S M) :
    Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b N) =
      Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b' N) := by
  let I : Ideal S := Ideal.span ({π} : Set S)
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (S ⧸ I) := Ideal.Quotient.field I
  let mk : S →+* (S ⧸ I) := Ideal.Quotient.mk I
  let toFun : (Fin g → (S ⧸ I)) →ₗ[S ⧸ I] (Fin g → (S ⧸ I)) :=
    { toFun := fun v i => ∑ j : Fin g, mk (b.repr (b' j) i) * v j
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        change ∑ j : Fin g, mk (b.repr (b' j) i) * (c * v j) =
          c * ∑ j : Fin g, mk (b.repr (b' j) i) * v j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  let invFun : (Fin g → (S ⧸ I)) →ₗ[S ⧸ I] (Fin g → (S ⧸ I)) :=
    { toFun := fun v j => ∑ i : Fin g, mk (b'.repr (b i) j) * v i
      map_add' := fun u v => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext j
        change ∑ i : Fin g, mk (b'.repr (b i) j) * (c * v i) =
          c * ∑ i : Fin g, mk (b'.repr (b i) j) * v i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  have hcomp1 : ∀ x : M, toFun (redMod π b' x) = redMod π b x := by
    intro x
    ext i
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, redMod, mk]
    have hx : x = ∑ j : Fin g, b'.repr x j • b' j := (b'.sum_repr x).symm
    conv_rhs => rw [hx, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcomp2 : ∀ x : M, invFun (redMod π b x) = redMod π b' x := by
    intro x
    ext j
    simp only [invFun, LinearMap.coe_mk, AddHom.coe_mk, redMod, mk]
    have hx : x = ∑ i : Fin g, b.repr x i • b i := (b.sum_repr x).symm
    conv_rhs => rw [hx, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    choose r hr using fun j => Ideal.Quotient.mk_surjective (v j)
    let x : M := ∑ j : Fin g, r j • b' j
    have hv : redMod π b' x = v := by
      ext j
      simp only [redMod, x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hr j
    rw [← hv, hcomp1 x, hcomp2 x]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    choose r hr using fun i => Ideal.Quotient.mk_surjective (v i)
    let x : M := ∑ i : Fin g, r i • b i
    have hv : redMod π b x = v := by
      ext i
      simp only [redMod, x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hr i
    rw [← hv, hcomp2 x, hcomp1 x]
  let Φ : (Fin g → (S ⧸ I)) ≃ₗ[S ⧸ I] (Fin g → (S ⧸ I)) :=
    LinearEquiv.ofLinearMap toFun invFun
      (LinearMap.ext fun v => hright v) (LinearMap.ext fun v => hleft v)
  have hmap : Submodule.map Φ.toLinearMap (redModImage π b' N) = redModImage π b N := by
    unfold redModImage
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    ext w
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hcomp1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hcomp1 x⟩
  rw [← hmap]
  exact (Φ.submoduleMap (redModImage π b' N)).finrank_eq.symm

theorem dvr_tame_quotient_length_le_q_mul_delta_proof {S M : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M]
    (π : S) (hπ : Irreducible π) (g δ q : ℕ) (hq : q ≤ g)
    (b : Module.Basis (Fin g) S M) (N : Submodule S M)
    (hinc : ∀ z : M, (π ^ δ) • z ∈ N)
    (hdim : Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b N) = g - q) :
    Module.length S (M ⧸ N) ≤ (q * δ : ℕ) := by
  let I : Ideal S := Ideal.span ({π} : Set S)
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (S ⧸ I) := Ideal.Quotient.field I
  -- Step 1: `N` has full rank `g` since `z ↦ π^δ • z` embeds `M` into `N`.
  have hπδ_ne : π ^ δ ≠ 0 := pow_ne_zero δ hπ.ne_zero
  let f_in : M →ₗ[S] N :=
    { toFun := fun z => ⟨(π ^ δ) • z, hinc z⟩
      map_add' := fun x y => by ext; exact smul_add (π ^ δ) x y
      map_smul' := fun r x => by ext; exact smul_comm (π ^ δ) r x }
  have hf_inj : Function.Injective f_in := by
    intro x y hxy
    have h1 : (π ^ δ) • x = (π ^ δ) • y := congrArg Subtype.val hxy
    apply b.repr.injective
    ext i
    have h2 := congrArg (fun z => b.repr z i) h1
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    exact mul_left_cancel₀ hπδ_ne h2
  have : Module.Free S M := Module.Free.of_basis b
  have : Module.Finite S M := Module.Finite.of_basis b
  have hrank : Module.finrank S N = Module.finrank S M := by
    apply le_antisymm
    · exact LinearMap.finrank_le_finrank_of_injective N.subtype_injective
    · exact LinearMap.finrank_le_finrank_of_injective hf_inj
  -- Step 2: Apply Smith Normal Form `Submodule.exists_smith_normal_form_of_rank_eq`.
  obtain ⟨b', a, ab', hsnf⟩ := Submodule.exists_smith_normal_form_of_rank_eq b hrank
  -- Step 3: Exact quotient length decomposition via `snfQuotientEquiv`.
  let e := snfQuotientEquiv b' a N ab' hsnf
  have hlen : Module.length S (M ⧸ N) =
      ∑ i : Fin g, Module.length S (S ⧸ Ideal.span ({a i} : Set S)) := by
    rw [e.length_eq, Module.length_pi_of_fintype]
  -- Step 4: Every `a i` divides `π ^ δ`, hence is associate to `π ^ k_i` with `k_i ≤ δ`.
  have ha_dvd : ∀ i : Fin g, a i ∣ π ^ δ := by
    intro i
    let y : N := ⟨(π ^ δ) • b' i, hinc (b' i)⟩
    have hy : (π ^ δ) • b' i = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
      have h1 : y = ∑ j : Fin g, ab'.repr y j • ab' j := (ab'.sum_repr y).symm
      have h2 := congrArg (fun z : N => (z : M)) h1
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
    rw [hspan_eq, dvr_length_quotient_pow_uniformizer_proof π hπ k]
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
  -- Step 5: Compute `Module.finrank (S ⧸ I) (redModImage π b' N) = #{i | IsUnit (a i)}`.
  let U : Finset (Fin g) := Finset.univ.filter (fun i => IsUnit (a i))
  have hmk_ne_iff : ∀ i : Fin g, Ideal.Quotient.mk I (a i) ≠ 0 ↔ IsUnit (a i) := by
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
  have hred_eq : redModImage π b' N =
      Submodule.span (S ⧸ I)
        (Set.range fun i : U => (Pi.single (i : Fin g) (1 : S ⧸ I) : Fin g → (S ⧸ I))) := by
    unfold redModImage
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      let y : N := ⟨x, hx⟩
      have hred_x : redMod π b' x =
          ∑ i : Fin g, (Ideal.Quotient.mk I (ab'.repr y i * a i)) •
            (Pi.single i (1 : S ⧸ I) : Fin g → (S ⧸ I)) := by
        have hy : x = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
          have h1 : y = ∑ j : Fin g, ab'.repr y j • ab' j := (ab'.sum_repr y).symm
          have h2 := congrArg (fun z : N => (z : M)) h1
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hsnf] at h2
          calc x = (y : M) := rfl
            _ = ∑ j : Fin g, ab'.repr y j • a j • b' j := h2
            _ = ∑ j : Fin g, (ab'.repr y j * a j) • b' j := by
                congr 1; ext j; rw [mul_smul]
        ext i
        simp only [redMod, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
        have hcoord : b'.repr x i = ab'.repr y i * a i := by
          conv_lhs => rw [hy, map_sum]
          simp [Module.Basis.repr_self, Finsupp.single_apply]
        rw [hcoord, Finset.sum_ite_eq]
        simp [I]
      rw [hred_x]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ U
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have hnotu : ¬ IsUnit (a i) := by simpa [U] using hi
        have hzero : Ideal.Quotient.mk I (a i) = 0 := by
          by_contra hne
          exact hnotu ((hmk_ne_iff i).mp hne)
        rw [map_mul, hzero, mul_zero, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hu : IsUnit (a i) := (Finset.mem_filter.mp hi).2
      have hne : Ideal.Quotient.mk I (a i) ≠ 0 := (hmk_ne_iff i).mpr hu
      have hvec : redMod π b' (ab' i : M) =
          (Ideal.Quotient.mk I (a i)) • (Pi.single i (1 : S ⧸ I) : Fin g → (S ⧸ I)) := by
        ext j
        simp only [redMod, hsnf i, map_smul, Module.Basis.repr_self, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Pi.single_apply, mul_ite, mul_one,
          mul_zero]
        by_cases hij : j = i
        · subst hij; simp [I]
        · have hij' : i ≠ j := Ne.symm hij
          simp [hij, hij']
      have hmem : (Ideal.Quotient.mk I (a i)) • (Pi.single i (1 : S ⧸ I) : Fin g → (S ⧸ I)) ∈
          Submodule.span (S ⧸ I) (redMod π b' '' (N : Set M)) := by
        rw [← hvec]
        exact Submodule.subset_span ⟨ab' i, (ab' i).2, rfl⟩
      have hmem2 := Submodule.smul_mem _ ((Ideal.Quotient.mk I (a i))⁻¹) hmem
      rwa [inv_smul_smul₀ hne] at hmem2
  have hli : LinearIndependent (S ⧸ I)
      (fun i : U => (Pi.single (i : Fin g) (1 : S ⧸ I) : Fin g → (S ⧸ I))) := by
    convert (Pi.basisFun (S ⧸ I) (Fin g)).linearIndependent.comp (Subtype.val : U → Fin g)
      Subtype.val_injective using 1
    ext i j
    simp [Pi.basisFun_apply]
  have hfinrank_U : Module.finrank (S ⧸ I) (redModImage π b' N) = U.card := by
    rw [hred_eq, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_coe]
  have hU_card : U.card = g - q := by
    rw [← hfinrank_U, ← finrank_redModImage_basis_indep π hπ b b' N, hdim]
  -- Step 6: Sum lengths over `Fin g \ U` (cardinality `q`).
  have hcompl_card : (Finset.univ \ U).card = q := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
    omega
  rw [hlen]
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

theorem tame_conductor_budget_ge2_proof (g e q a_v : ℕ) (c_v ε : ℝ)
    (hg : 2 ≤ g) (he : 1 ≤ e) (hc0 : 0 ≤ c_v) (hε : 0 < ε)
    (hqa : 2 * q ≤ a_v) (hcv : c_v ≤ (1 - 1 / (e : ℝ)) * (q : ℝ)) :
    (a_v ≤ 1 → q = 0 ∧ c_v = 0) ∧
    (2 ≤ a_v → c_v ≤ (a_v : ℝ) / 2 ∧ (a_v : ℝ) / 2 ≤ ((g : ℝ) / 2) * ((a_v : ℝ) - 1)) ∧
    ((if a_v = 0 then (0 : ℝ) else (g : ℝ) / 2 + ε) + c_v ≤ ((g : ℝ) / 2 + ε) * (a_v : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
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
  have h2 : 2 ≤ a_v → c_v ≤ (a_v : ℝ) / 2 ∧ (a_v : ℝ) / 2 ≤ ((g : ℝ) / 2) * ((a_v : ℝ) - 1) := by
    intro ha2
    have hqaR : 2 * (q : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast hqa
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

theorem g1_crossover_fails_proof :
    ((2 : ℝ) / 2) > ((1 : ℝ) / 2) * ((2 : ℝ) - 1) := by
  norm_num

theorem prop_trace_dual_proof {S M : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [AddCommGroup M] [Module S M] (π : S) (hπ : Irreducible π)
    (g δ e : ℕ) (he : 1 ≤ e) (b : Module.Basis (Fin g) S M)
    (N : Submodule S M) (hinc : ∀ z : M, (π ^ δ) • z ∈ N) :
    let c_v : ℝ := ((Module.length S (M ⧸ N)).toNat : ℝ) / (e : ℝ)
    (0 ≤ c_v ∧ c_v ≤ (g : ℝ) * (δ : ℝ) / (e : ℝ)) ∧
    (∀ (q a_v : ℕ), δ = e - 1 → q ≤ g → 2 * q ≤ a_v →
      Module.finrank (S ⧸ Ideal.span ({π} : Set S)) (redModImage π b N) = g - q →
      c_v ≤ (1 - 1 / (e : ℝ)) * ((a_v : ℝ) / 2)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have hlen1 : Module.length S (M ⧸ N) ≤ (g * δ : ℕ) :=
    dvr_quotient_length_le_rank_mul_delta_proof π hπ g δ b N hinc
  have htoNat1 : (Module.length S (M ⧸ N)).toNat ≤ g * δ :=
    ENat.toNat_le_of_le_natCast hlen1
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · have hcast : ((Module.length S (M ⧸ N)).toNat : ℝ) ≤ (g : ℝ) * (δ : ℝ) := by
      exact_mod_cast htoNat1
    rw [div_le_div_iff_of_pos_right he_pos]
    exact hcast
  · intro q a_v hδ hq hqa hdim
    have hlen2 : Module.length S (M ⧸ N) ≤ (q * δ : ℕ) :=
      dvr_tame_quotient_length_le_q_mul_delta_proof π hπ g δ q hq b N hinc hdim
    have htoNat2 : (Module.length S (M ⧸ N)).toNat ≤ q * δ :=
      ENat.toNat_le_of_le_natCast hlen2
    have hcast2 : ((Module.length S (M ⧸ N)).toNat : ℝ) ≤ (q : ℝ) * (δ : ℝ) := by
      exact_mod_cast htoNat2
    have hδ_cast : (δ : ℝ) = (e : ℝ) - 1 := by
      rw [hδ, Nat.cast_sub he, Nat.cast_one]
    have hqaR : (q : ℝ) ≤ (a_v : ℝ) / 2 := by
      have : 2 * (q : ℝ) ≤ (a_v : ℝ) := by exact_mod_cast hqa
      linarith
    have h1m : 0 ≤ 1 - 1 / (e : ℝ) := by
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have : 1 / (e : ℝ) ≤ 1 := div_le_one_of_le₀ he1 (le_of_lt he_pos)
      linarith
    calc ((Module.length S (M ⧸ N)).toNat : ℝ) / (e : ℝ)
        ≤ ((q : ℝ) * (δ : ℝ)) / (e : ℝ) := by
          exact (div_le_div_iff_of_pos_right he_pos).mpr hcast2
      _ = (1 - 1 / (e : ℝ)) * (q : ℝ) := by
          rw [hδ_cast]
          field_simp
      _ ≤ (1 - 1 / (e : ℝ)) * ((a_v : ℝ) / 2) := by
          exact mul_le_mul_of_nonneg_left hqaR h1m

end HindrySzpiro.Proofs
