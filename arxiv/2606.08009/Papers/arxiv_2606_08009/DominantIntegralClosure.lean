module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure
public import Papers.arxiv_2606_08009.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Castelnuovo–Mumford Regularity of the Integral Closure of Dominant Monomial Ideals

Over a field `k` and a finite variable index type `V`, this module proves the Castelnuovo–Mumford
regularity upper bound for the integral closure `I.integralClosureIdeal` of any dominant monomial
ideal `I : Ideal (MvPolynomial V k)`:
`reg (k[V] / Ī) ≤ deg (lcm G(I)) - |G(I)|`
(`polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal`).

The proof proceeds in two stages rather than using the paper's incomplete generator-omission
argument:
1. A colon-plus reduction on `J(γ, Z) = (Ī : x^γ) + (x_z : z ∈ Z)` reaches boundary pairs `(γ₀, Z)`
   satisfying `γ₀ = cap` outside `Z`.
2. At each boundary pair `(γ₀, Z)`, Fourier–Motzkin / Farkas duality identifies `J(γ₀, Z)` with
   the ideal of the nerve of open convex subsets inside an affine simplex of dimension `|Z| - 1`,
   and an ambient-dimension hyperplane-sweep Mayer–Vietoris induction bounds its regularity by
   `|Z|`.

## Main declarations

- `Papers.arxiv_2606_08009.polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal`:
  Castelnuovo–Mumford regularity upper bound for the quotient by the integral closure of any
  dominant monomial ideal.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Theorem
`\label{conjecture for Dominant}`, lines 349–362): the statement formalizes lines 349–351 via a
self-contained colon-plus, Farkas duality, and hyperplane-sweep Mayer–Vietoris proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

universe u

section IdealHelpers
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma span_X_set_eq {V k : Type*} [CommRing k] (S : Set V) :
    (fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' S =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        ((fun z : V ↦ Finsupp.single z 1) '' S) := by ext p; simp [MvPolynomial.X]

private lemma isMonomialIdeal_span_X_set {V k : Type*} [CommRing k] (S : Set V) :
    MvPolynomial.IsMonomialIdeal
      (Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' S)) := by
  rw [span_X_set_eq]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma monomial_one_mem_span_X_set_iff {V k : Type*} [CommRing k] [Nontrivial k]
    (S : Set V) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : k) ∈
        Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' S) ↔
      ∃ z ∈ S, 1 ≤ β z := by
  classical
  rw [span_X_set_eq, MvPolynomial.mem_ideal_span_monomial_image, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and,
    Finsupp.single_le_iff]

private noncomputable def quotientIdealObjEqIso {V k : Type u} [Field k]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.quotientIdealObj V k I hI ≅ TauCeti.quotientIdealObj V k J hJ :=
  TauCeti.GradedModuleCat.isoMk (Submodule.quotEquivOfEq I J h) fun q y ↦ by
    induction y using Submodule.Quotient.induction_on with | H a =>
      simp only [Submodule.quotEquivOfEq_mk, TauCeti.mem_quotientIdealGrading_piece_iff]
      subst h; rfl

private noncomputable def quotientIdealObjBotIsoRegular {V k : Type u} [Field k]
    {I : Ideal (MvPolynomial V k)} (hbot : I = ⊥)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.quotientIdealObj V k I hI ≅
      TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.isoMk (Submodule.quotEquivOfEqBot I hbot) fun q y ↦ by
    induction y using Submodule.Quotient.induction_on with | H a =>
      rw [TauCeti.mem_quotientIdealGrading_piece_iff]
      change (∃ b ∈ TauCeti.mvPolynomialGrade V k q,
        Ideal.Quotient.mk I b = Ideal.Quotient.mk I a) ↔
        a ∈ (TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade V k)).piece q
      rw [TauCeti.InternalGrading.ofDecomposition_piece]
      refine ⟨fun ⟨b, hb, hba⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
      have hsub : b - a ∈ (⊥ : Ideal (MvPolynomial V k)) := hbot ▸ (Ideal.Quotient.eq).mp hba
      rw [Ideal.mem_bot, sub_eq_zero] at hsub; exact hsub ▸ hb

private noncomputable def ofIdealObjTopIsoRegular {V k : Type u} [Field k]
    {I : Ideal (MvPolynomial V k)} (htop : I = ⊤)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.ofIdealObj V k I hI ≅
      TauCeti.GradedModuleCat.regular (𝒜 := TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.isoMk ((LinearEquiv.ofEq I ⊤ htop).trans Submodule.topEquiv) fun q y ↦ by
    rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff,
      TauCeti.InternalGrading.ofDecomposition_piece]; rfl

private theorem polyReg_quotientIdealObj_eq_zero_of_eq_bot {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hbot : I = ⊥)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) = 0 := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  rw [TauCeti.polyReg_of_iso (quotientIdealObjBotIsoRegular hbot hI), TauCeti.polyReg_regular]

private theorem polyReg_quotientIdealObj_eq_bot_of_eq_top {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (htop : I = ⊤)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) = ⊥ := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  rw [TauCeti.polyReg_eq_bot_iff]
  exact Submodule.Quotient.subsingleton_iff.mpr htop

private theorem polyReg_of_ideal_eq {V k : Type u} [Field k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
      TauCeti.polyReg (TauCeti.quotientIdealObj V k J hJ) := by
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k I hI) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I))
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k J hJ) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ J))
  exact TauCeti.polyReg_of_iso (quotientIdealObjEqIso h hI hJ)

private theorem polyReg_quotientIdealObj_span_X_finset {V k : Type u} [Field k] [Finite V]
    (S : Finset V)
    (hS : (Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) ''
        (S : Set V))).IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg
      (TauCeti.quotientIdealObj V k
        (Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (S : Set V))) hS) =
      0 := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let v : Fin S.card → V := fun i ↦ (e.symm i).1
  let exp : Fin S.card → V →₀ ℕ := fun i ↦ Finsupp.single (v i) 1
  let u : Fin S.card → MvPolynomial V k := fun i ↦ MvPolynomial.X (v i)
  have hv_inj : Function.Injective v := fun _ _ hij ↦ e.symm.injective (Subtype.ext hij)
  have hu_eq : Ideal.span (Set.range u) =
      Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (S : Set V)) := by
    congr 1; ext p; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, u]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨v i, (e.symm i).2, hi⟩,
      fun ⟨z, hz, hz'⟩ ↦ ⟨e ⟨z, hz⟩, by simpa [v] using hz'⟩⟩
  have hu_hom : (Ideal.span (Set.range u)).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
    hu_eq ▸ hS
  have hu_deg : ∀ i, u i ∈ TauCeti.mvPolynomialGrade V k (1 : ℕ) := fun i ↦
    TauCeti.X_mem_mvPolynomialGrade_one V k (v i)
  have hlist : (List.ofFn u) =
      List.ofFn fun i : Fin S.card ↦ MvPolynomial.monomial (exp i) (1 : k) := by
    simp [u, exp, MvPolynomial.X]
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial V k) (List.ofFn u) := by
    rw [hlist, isWeaklyRegular_monomial_ofFn_iff fun i h0 ↦ by
      simpa [exp] using congrArg (· (v i)) h0]
    intro i j hij
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    simpa [Finset.disjoint_singleton] using fun heq ↦ hij (hv_inj heq)
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k _ hu_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ _))
  rw [polyReg_of_ideal_eq hu_eq.symm hS hu_hom,
    TauCeti.polyReg_quotientIdealObj_of_isWeaklyRegular (fun _ ↦ le_rfl) hu_deg hreg hu_hom]
  simp

end IdealHelpers

section MayerVietoris
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem polyReg_quotientIdealObj_inf_le {V k : Type u} [Field k] [Finite V]
    {A B : Ideal (MvPolynomial V k)}
    (hA : A.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hB : B.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {r : ℤ} (hr : 0 ≤ r)
    (hrA : TauCeti.polyReg (TauCeti.quotientIdealObj V k A hA) ≤ (r : WithBot ℤ))
    (hrB : TauCeti.polyReg (TauCeti.quotientIdealObj V k B hB) ≤ (r : WithBot ℤ))
    (hrSup : TauCeti.polyReg (TauCeti.quotientIdealObj V k (A ⊔ B) (hA.sup hB)) + 1 ≤
      (r : WithBot ℤ)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k (A ⊓ B) (hA.inf hB)) ≤ (r : WithBot ℤ) := by
  by_cases hAB_bot : A ⊓ B = ⊥
  · rw [polyReg_quotientIdealObj_eq_zero_of_eq_bot hAB_bot (hA.inf hB)]
    exact WithBot.coe_le_coe.mpr hr
  by_cases hAB_top : A ⊓ B = ⊤
  · rw [polyReg_quotientIdealObj_eq_bot_of_eq_top hAB_top (hA.inf hB)]; exact bot_le
  by_cases hA_top : A = ⊤
  · rw [polyReg_of_ideal_eq (by rw [hA_top, top_inf_eq]) (hA.inf hB) hB]; exact hrB
  by_cases hB_top : B = ⊤
  · rw [polyReg_of_ideal_eq (by rw [hB_top, inf_top_eq]) (hA.inf hB) hA]; exact hrA
  have hA_bot : A ≠ ⊥ := fun h ↦ hAB_bot (by rw [h, bot_inf_eq])
  have hB_bot : B ≠ ⊥ := fun h ↦ hAB_bot (by rw [h, inf_bot_eq])
  have hSup_bot : A ⊔ B ≠ ⊥ := fun h ↦ hA_bot (le_antisymm (h ▸ le_sup_left) bot_le)
  let S := TauCeti.mayerVietorisIdealShortComplex hA hB
  let _ : Module.Finite (MvPolynomial V k) S.X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(A ⊓ B))
  let _ : Module.Finite (MvPolynomial V k) S.X₂ :=
    TauCeti.instModuleFiniteBiprod (TauCeti.ofIdealObj V k A hA) (TauCeti.ofIdealObj V k B hB)
  let _ : Module.Finite (MvPolynomial V k) S.X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(A ⊔ B))
  have hX1_le := TauCeti.polyReg_X₁_le (TauCeti.mayerVietorisIdealShortComplex_shortExact hA hB)
  have hregA : TauCeti.polyReg (TauCeti.ofIdealObj V k A hA) ≤ ((r + 1 : ℤ) : WithBot ℤ) := by
    rw [← TauCeti.polyReg_quotientIdealObj_add_one hA hA_bot hA_top]
    simpa [WithBot.coe_add] using add_le_add hrA le_rfl
  have hregB : TauCeti.polyReg (TauCeti.ofIdealObj V k B hB) ≤ ((r + 1 : ℤ) : WithBot ℤ) := by
    rw [← TauCeti.polyReg_quotientIdealObj_add_one hB hB_bot hB_top]
    simpa [WithBot.coe_add] using add_le_add hrB le_rfl
  have hX2_le : TauCeti.polyReg S.X₂ ≤ ((r + 1 : ℤ) : WithBot ℤ) := by
    change TauCeti.polyReg (TauCeti.ofIdealObj V k A hA ⊞ TauCeti.ofIdealObj V k B hB) ≤ _
    rw [TauCeti.polyReg_biprod]; exact max_le hregA hregB
  have hX3_le : TauCeti.polyReg S.X₃ + 1 ≤ ((r + 1 : ℤ) : WithBot ℤ) := by
    change TauCeti.polyReg (TauCeti.ofIdealObj V k (A ⊔ B) (hA.sup hB)) + 1 ≤ _
    by_cases hSup_top : A ⊔ B = ⊤
    · let _ : Module.Finite (MvPolynomial V k) (TauCeti.ofIdealObj V k (A ⊔ B) (hA.sup hB)) :=
        inferInstanceAs (Module.Finite (MvPolynomial V k) ↥(A ⊔ B))
      rw [TauCeti.polyReg_of_iso (ofIdealObjTopIsoRegular hSup_top (hA.sup hB)),
        TauCeti.polyReg_regular]
      simpa [WithBot.coe_add] using WithBot.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ r + 1)
    · rw [← TauCeti.polyReg_quotientIdealObj_add_one (hA.sup hB) hSup_bot hSup_top]
      simpa [WithBot.coe_add, add_assoc] using add_le_add hrSup le_rfl
  have hinf_le := hX1_le.trans (max_le hX2_le hX3_le)
  rw [← TauCeti.polyReg_quotientIdealObj_add_one (hA.inf hB) hAB_bot hAB_top] at hinf_le
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj V k (A ⊓ B) (hA.inf hB)) with
  | bot => exact bot_le
  | coe a =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at hinf_le
      exact WithBot.coe_le_coe.mpr (by omega)

end MayerVietoris

section HyperplaneSweep
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma prod_X_eq_monomial {V k : Type*} [CommRing k] {W : Type*}
    (φ : W → V) (T : Finset W) :
    (∏ i ∈ T, (MvPolynomial.X (φ i) : MvPolynomial V k)) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single (φ i) 1) 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.one_def]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]

private lemma image_prod_X_eq {V k W : Type*} [CommRing k] (φ : W → V) (S : Set (Finset W)) :
    (fun T : Finset W ↦ ∏ i ∈ T, (MvPolynomial.X (φ i) : MvPolynomial V k)) '' S =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        ((fun T : Finset W ↦ ∑ i ∈ T, Finsupp.single (φ i) 1) '' S) := by
  ext p; simp only [Set.mem_image, prod_X_eq_monomial]
  exact ⟨fun ⟨T, hT, hp⟩ ↦ ⟨_, ⟨T, hT, rfl⟩, hp⟩, fun ⟨_, ⟨T, hT, rfl⟩, hp⟩ ↦ ⟨T, hT, hp⟩⟩

private noncomputable def idealOfComplex (V k : Type u) [CommRing k] (Z : Finset V)
    {W : Type*} (φ : W → V) (Γ : LowerSet (Finset W)) : Ideal (MvPolynomial V k) :=
  Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (Z : Set V)) ⊔
    Ideal.span ((fun T : Finset W ↦ ∏ i ∈ T, (MvPolynomial.X (φ i) : MvPolynomial V k)) ''
      {T : Finset W | T ∉ Γ})

private lemma isMonomialIdeal_idealOfComplex (V k : Type u) [CommRing k] (Z : Finset V)
    {W : Type*} (φ : W → V) (Γ : LowerSet (Finset W)) :
    MvPolynomial.IsMonomialIdeal (idealOfComplex V k Z φ Γ) := by
  refine (isMonomialIdeal_span_X_set (Z : Set V)).sup ?_
  rw [image_prod_X_eq]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma isHomogeneous_idealOfComplex (V k : Type u) [CommRing k] (Z : Finset V)
    {W : Type*} (φ : W → V) (Γ : LowerSet (Finset W)) :
    (idealOfComplex V k Z φ Γ).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_idealOfComplex V k Z φ Γ)

private lemma single_sum_le_iff_of_injective {V W : Type*} {φ : W → V}
    (hφ : Function.Injective φ) (T : Finset W) (β : V →₀ ℕ) :
    (∑ i ∈ T, Finsupp.single (φ i) 1) ≤ β ↔ ∀ i ∈ T, 1 ≤ β (φ i) := by
  classical
  have happly : ∀ v, (∑ j ∈ T, Finsupp.single (φ j) 1 : V →₀ ℕ) v =
      ∑ j ∈ T, (Finsupp.single (φ j) 1 : V →₀ ℕ) v := fun v ↦
    map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ T
  refine ⟨fun h i hi ↦ ?_, fun h v ↦ ?_⟩
  · have := h (φ i); rw [happly] at this
    simpa [Finsupp.single_apply, hφ.eq_iff, hi] using this
  · rw [happly]; by_cases hv : ∃ i ∈ T, φ i = v
    · obtain ⟨i, hi, rfl⟩ := hv; simpa [Finsupp.single_apply, hφ.eq_iff, hi] using h i hi
    · rw [Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne fun heq ↦ hv ⟨j, hj, heq.symm⟩]
      exact Nat.zero_le _

private lemma monomial_one_mem_idealOfComplex_iff {V k : Type u} [CommRing k] [Nontrivial k]
    (Z : Finset V) {W : Type*} [Fintype W] (φ : W → V) (hφ : Function.Injective φ)
    (Γ : LowerSet (Finset W)) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : k) ∈ idealOfComplex V k Z φ Γ ↔
      (∃ z ∈ Z, 1 ≤ β z) ∨ (Finset.univ.filter fun i : W ↦ 1 ≤ β (φ i)) ∉ Γ := by
  have hmon₂ : MvPolynomial.IsMonomialIdeal (Ideal.span ((fun T : Finset W ↦
      ∏ i ∈ T, (MvPolynomial.X (φ i) : MvPolynomial V k)) '' {T : Finset W | T ∉ Γ})) := by
    rw [image_prod_X_eq]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  rw [idealOfComplex, (isMonomialIdeal_span_X_set (Z : Set V)).monomial_mem_sup_iff hmon₂,
    monomial_one_mem_span_X_set_iff]
  simp only [Finset.mem_coe]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [image_prod_X_eq, MvPolynomial.mem_ideal_span_monomial_image] at h
    have hsupp : β ∈ (MvPolynomial.monomial β (1 : k)).support := by
      classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
    obtain ⟨_, ⟨T, hT, rfl⟩, hle⟩ := h β hsupp
    rw [single_sum_le_iff_of_injective hφ] at hle
    exact fun hmem ↦ hT (Γ.lower (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle i hi⟩)
      hmem)
  · let S := Finset.univ.filter fun i : W ↦ 1 ≤ β (φ i)
    exact MvPolynomial.monomial_one_mem_of_le
      ((single_sum_le_iff_of_injective hφ S β).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (Ideal.subset_span ⟨S, h, prod_X_eq_monomial φ S⟩)

private lemma idealOfComplex_inf {V k : Type u} [CommRing k] (Z : Finset V) {W : Type*}
    (φ : W → V) (Γ₁ Γ₂ : LowerSet (Finset W)) :
    idealOfComplex V k Z φ (Γ₁ ⊓ Γ₂) =
      idealOfComplex V k Z φ Γ₁ ⊔ idealOfComplex V k Z φ Γ₂ := by
  have hunion : {T : Finset W | T ∉ Γ₁ ⊓ Γ₂} =
      {T : Finset W | T ∉ Γ₁} ∪ {T : Finset W | T ∉ Γ₂} := by
    ext T; simp only [Set.mem_ofPred_eq, LowerSet.mem_inf_iff, not_and_or, Set.mem_union]
  simp only [idealOfComplex, hunion, Set.image_union, Ideal.span_union]; ac_rfl

private lemma idealOfComplex_sup {V k : Type u} [CommRing k] [Nontrivial k] (Z : Finset V)
    {W : Type*} [Finite W] (φ : W → V) (hφ : Function.Injective φ)
    (Γ₁ Γ₂ : LowerSet (Finset W)) :
    idealOfComplex V k Z φ (Γ₁ ⊔ Γ₂) =
      idealOfComplex V k Z φ Γ₁ ⊓ idealOfComplex V k Z φ Γ₂ := by
  let _ := Fintype.ofFinite W
  refine ((isMonomialIdeal_idealOfComplex V k Z φ (Γ₁ ⊔ Γ₂)).ext_iff
    ((isMonomialIdeal_idealOfComplex V k Z φ Γ₁).inf
      (isMonomialIdeal_idealOfComplex V k Z φ Γ₂))).mpr fun β ↦ ?_
  simp only [Submodule.mem_inf, monomial_one_mem_idealOfComplex_iff Z φ hφ,
    LowerSet.mem_sup_iff, not_or]
  exact or_and_left

private def nerveComplex {E W : Type*} (Λ : Set E) (U : W → Set E) : LowerSet (Finset W) where
  carrier := {T : Finset W | ∃ v ∈ Λ, ∀ i ∈ T, v ∈ U i}
  lower' := fun _ _ hST ⟨v, hvΛ, hvT⟩ ↦ ⟨v, hvΛ, fun i hi ↦ hvT i (hST hi)⟩

private lemma mem_nerveComplex_iff {E W : Type*} {Λ : Set E} {U : W → Set E} {T : Finset W} :
    T ∈ nerveComplex Λ U ↔ ∃ v ∈ Λ, ∀ i ∈ T, v ∈ U i := Iff.rfl

private def prefixComplex {E W : Type*} (Λ : Set E) (U : W → Set E) (ℓ : E → ℝ) (c : ℝ) :
    LowerSet (Finset W) where
  carrier := {T : Finset W | ∃ v ∈ Λ, ℓ v ≤ c ∧ ∀ i ∈ T, v ∈ U i}
  lower' := fun _ _ hST ⟨v, hvΛ, hvc, hvT⟩ ↦ ⟨v, hvΛ, hvc, fun i hi ↦ hvT i (hST hi)⟩

private lemma mem_prefixComplex_iff {E W : Type*} {Λ : Set E} {U : W → Set E}
    {ℓ : E → ℝ} {c : ℝ} {T : Finset W} :
    T ∈ prefixComplex Λ U ℓ c ↔ ∃ v ∈ Λ, ℓ v ≤ c ∧ ∀ i ∈ T, v ∈ U i := Iff.rfl

private def slabComplex {E W : Type*} (Λ : Set E) (U : W → Set E) (ℓ : E → ℝ) (a b : ℝ) :
    LowerSet (Finset W) where
  carrier := {T : Finset W | ∃ v ∈ Λ, a ≤ ℓ v ∧ ℓ v ≤ b ∧ ∀ i ∈ T, v ∈ U i}
  lower' := fun _ _ hST ⟨v, hvΛ, hva, hvb, hvT⟩ ↦ ⟨v, hvΛ, hva, hvb, fun i hi ↦ hvT i (hST hi)⟩

private lemma mem_slabComplex_iff {E W : Type*} {Λ : Set E} {U : W → Set E}
    {ℓ : E → ℝ} {a b : ℝ} {T : Finset W} :
    T ∈ slabComplex Λ U ℓ a b ↔ ∃ v ∈ Λ, a ≤ ℓ v ∧ ℓ v ≤ b ∧ ∀ i ∈ T, v ∈ U i := Iff.rfl

private def sliceComplex {E W : Type*} (Λ : Set E) (U : W → Set E) (ℓ : E → ℝ) (t : ℝ) :
    LowerSet (Finset W) where
  carrier := {T : Finset W | ∃ v ∈ Λ, ℓ v = t ∧ ∀ i ∈ T, v ∈ U i}
  lower' := fun _ _ hST ⟨v, hvΛ, hvt, hvT⟩ ↦ ⟨v, hvΛ, hvt, fun i hi ↦ hvT i (hST hi)⟩

private lemma mem_sliceComplex_iff {E W : Type*} {Λ : Set E} {U : W → Set E}
    {ℓ : E → ℝ} {t : ℝ} {T : Finset W} :
    T ∈ sliceComplex Λ U ℓ t ↔ ∃ v ∈ Λ, ℓ v = t ∧ ∀ i ∈ T, v ∈ U i := Iff.rfl

private lemma isOpen_linear_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {S : Set E} (hS : IsOpen S) : IsOpen (ℓ '' S) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, ℓ v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (LinearMap.ext h)
  let u₀ : E := (ℓ v₀)⁻¹ • v₀
  have hu₀ : ℓ u₀ = 1 := by simp [u₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  rw [Metric.isOpen_iff]; rintro y ⟨x, hxS, rfl⟩
  let g : ℝ → E := fun t ↦ x + t • u₀
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp (hS.preimage hg) 0 (by simpa [g] using hxS)
  refine ⟨ε, hεpos, fun y' hy' ↦ ⟨g (y' - ℓ x),
    hε (by simpa [Metric.mem_ball, dist_eq_norm] using hy'), by simp [g, hu₀]⟩⟩

private lemma set_real_eq_Ioo_sInf_sSup {I : Set ℝ} (hne : I.Nonempty)
    (hbdd : Bornology.IsBounded I) (hconv : Convex ℝ I) (hopen : IsOpen I) :
    I = Set.Ioo (sInf I) (sSup I) ∧ sInf I < sSup I := by
  have hsub : I ⊆ Set.Ioo (sInf I) (sSup I) := fun x hx ↦ by
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.mp hopen x hx
    have hxm : x - ε / 2 ∈ I := hε (by simp [Metric.mem_ball, abs_of_pos hεpos]; linarith)
    have hxp : x + ε / 2 ∈ I := hε (by simp [Metric.mem_ball, abs_of_pos hεpos]; linarith)
    exact ⟨by linarith [csInf_le hbdd.bddBelow hxm], by linarith [le_csSup hbdd.bddAbove hxp]⟩
  have hlt : sInf I < sSup I := by obtain ⟨x, hx⟩ := hne; linarith [(hsub hx).1, (hsub hx).2]
  refine ⟨Set.Subset.antisymm hsub fun y hy ↦ ?_, hlt⟩
  obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy.1
  obtain ⟨b, hb, hyb⟩ := exists_lt_of_lt_csSup hne hy.2
  exact hconv.ordConnected.out ha hb ⟨hay.le, hyb.le⟩

private lemma polyReg_idealOfComplex_nerve_le_of_finrank_zero {V k : Type u} [Field k] [Finite V]
    (Z : Finset V) {W : Type*} [Finite W] (φ : W → V) (W₁ : Submodule ℝ (↥Z → ℝ))
    (h0 : Module.finrank ℝ W₁ = 0) (Λ : Set W₁) (U : W → Set W₁) (hΛ_ne : Λ.Nonempty) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k (idealOfComplex V k Z φ (nerveComplex Λ U))
      (isHomogeneous_idealOfComplex V k Z φ (nerveComplex Λ U))) ≤ 0 := by
  classical
  let _ := Fintype.ofFinite W
  have hsub : Subsingleton W₁ := Module.finrank_zero_iff.mp h0
  let T₀ : Finset W := Finset.univ.filter fun i : W ↦ (0 : W₁) ∈ U i
  have hnerve : ∀ T : Finset W, T ∈ nerveComplex Λ U ↔ T ⊆ T₀ := fun T ↦
    ⟨fun ⟨v, _, hvT⟩ i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, Subsingleton.elim (0 : W₁) v ▸ hvT i hi⟩,
     fun hsubT ↦ let ⟨v, hvΛ⟩ := hΛ_ne; ⟨v, hvΛ, fun i hi ↦
       Subsingleton.elim v (0 : W₁) ▸ (Finset.mem_filter.mp (hsubT hi)).2⟩⟩
  let S : Finset V := Z ∪ (Finset.univ \ T₀).image φ
  have hid : idealOfComplex V k Z φ (nerveComplex Λ U) =
      Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (S : Set V)) := by
    refine le_antisymm (sup_le (Ideal.span_le.mpr fun _ ⟨z, hz, hp⟩ ↦
        hp ▸ Ideal.subset_span ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left _ hz), rfl⟩)
      (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨i, hiT, hiT₀⟩ := Finset.not_subset.mp fun hsubT ↦ hT ((hnerve T).mpr hsubT)
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
        (fun j : W ↦ (MvPolynomial.X (φ j) : MvPolynomial V k)) hiT
      dsimp only; rw [hq]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨φ i, Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem φ
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT₀⟩))), rfl⟩)
    · rintro _ ⟨v, hvS, rfl⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hvS) with hvZ | hvimg
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨v, Finset.mem_coe.mpr hvZ, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvimg
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨{i}, fun hmem ↦ (Finset.mem_sdiff.mp hi).2
          ((hnerve {i}).mp hmem (Finset.mem_singleton_self i)), by simp⟩)
  have hShom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_span_X_set (V := V) (k := k) (S : Set V))
  rw [polyReg_of_ideal_eq hid (isHomogeneous_idealOfComplex V k Z φ (nerveComplex Λ U)) hShom,
    polyReg_quotientIdealObj_span_X_finset S hShom]

private theorem polyReg_idealOfComplex_nerve_le {V k : Type u} [Field k] [Finite V]
    (Z : Finset V) {W : Type*} [Finite W] (φ : W → V) (hφ : Function.Injective φ) :
    ∀ (D : ℕ) (W₁ : Submodule ℝ (↥Z → ℝ)), Module.finrank ℝ W₁ ≤ D →
      ∀ (Λ : Set W₁) (U : W → Set W₁),
        Λ.Nonempty → Bornology.IsBounded Λ → Convex ℝ Λ → IsOpen Λ →
        (∀ i : W, U i ⊆ Λ ∧ Convex ℝ (U i) ∧ IsOpen (U i)) →
        TauCeti.polyReg (TauCeti.quotientIdealObj V k (idealOfComplex V k Z φ (nerveComplex Λ U))
          (isHomogeneous_idealOfComplex V k Z φ (nerveComplex Λ U))) ≤ (D : ℤ) := by
  classical
  let _ := Fintype.ofFinite W
  intro D; induction D with
  | zero =>
      intro W₁ hdim Λ U hΛ_ne _ _ _ _
      exact polyReg_idealOfComplex_nerve_le_of_finrank_zero Z φ W₁ (Nat.le_zero.mp hdim) Λ U hΛ_ne
  | succ D' ih =>
      intro W₁ hdim Λ U hΛ_ne hΛ_bdd hΛ_conv hΛ_open hU
      by_cases hdim0 : Module.finrank ℝ W₁ = 0
      · exact (polyReg_idealOfComplex_nerve_le_of_finrank_zero Z φ W₁ hdim0 Λ U hΛ_ne).trans
          (WithBot.coe_le_coe.mpr (by omega))
      have hdim_pos : 0 < Module.finrank ℝ W₁ := Nat.pos_of_ne_zero hdim0
      let bas := Module.finBasis ℝ W₁
      let ℓ : W₁ →ₗ[ℝ] ℝ := bas.coord ⟨0, hdim_pos⟩
      have hℓ_ne : ℓ ≠ 0 := fun h ↦ by
        have hv := LinearMap.congr_fun h (bas ⟨0, hdim_pos⟩); simp [ℓ] at hv
      let Uset : Finset W → Set W₁ := fun T ↦ Λ ∩ ⋂ i ∈ T, U i
      have hUset_conv : ∀ T : Finset W, Convex ℝ (Uset T) := fun T ↦
        hΛ_conv.inter (convex_iInter fun i ↦ convex_iInter fun _ ↦ (hU i).2.1)
      have hUset_open : ∀ T : Finset W, IsOpen (Uset T) := fun T ↦
        hΛ_open.inter (isOpen_biInter_finset fun i _ ↦ (hU i).2.2)
      let ℱ : Finset (Finset W) := Finset.univ.filter fun T ↦ (Uset T).Nonempty
      have hUset_empty : Uset ∅ = Λ := by simp [Uset]
      have hℱ_empty : ∅ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUset_empty ▸ hΛ_ne⟩
      let aEnd : Finset W → ℝ := fun T ↦ sInf (ℓ '' Uset T)
      let bEnd : Finset W → ℝ := fun T ↦ sSup (ℓ '' Uset T)
      have hIoo : ∀ T ∈ ℱ, ℓ '' Uset T = Set.Ioo (aEnd T) (bEnd T) ∧ aEnd T < bEnd T :=
        fun T hT ↦ set_real_eq_Ioo_sInf_sSup ((Finset.mem_filter.mp hT).2.image ℓ)
          (ℓ.toContinuousLinearMap.lipschitzWith.isBounded_image
            (hΛ_bdd.subset Set.inter_subset_left))
          ((hUset_conv T).linear_image ℓ) (isOpen_linear_image ℓ hℓ_ne (hUset_open T))
      let P : Finset ℝ := ℱ.image aEnd ∪ ℱ.image bEnd
      have ha_mem_P : aEnd ∅ ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℱ_empty)
      have hb_mem_P : bEnd ∅ ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hℱ_empty)
      have hP_card2 : 2 ≤ P.card := (Finset.card_pair (hIoo ∅ hℱ_empty).2.ne) ▸
        Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨ha_mem_P, Finset.singleton_subset_iff.mpr hb_mem_P⟩)
      let m : ℕ := P.card - 1; have hm_pos : 1 ≤ m := by omega
      have hP_eq : P.card = m + 1 := by omega
      let c : Fin (m + 1) ↪o ℝ := P.orderEmbOfFin hP_eq
      have hc_range : Set.range c = (P : Set ℝ) := P.range_orderEmbOfFin hP_eq
      have hP_bounds : ∀ x ∈ P, aEnd ∅ ≤ x ∧ x ≤ bEnd ∅ := fun x hx ↦ by
        have hbd0 := ℓ.toContinuousLinearMap.lipschitzWith.isBounded_image
          (hΛ_bdd.subset (Set.inter_subset_left : Uset ∅ ⊆ Λ))
        have aux : ∀ T ∈ ℱ, aEnd ∅ ≤ aEnd T ∧ bEnd T ≤ bEnd ∅ ∧ aEnd T ≤ bEnd T := fun T hT ↦
          let hneT := (Finset.mem_filter.mp hT).2.image ℓ
          let hsubT := Set.image_mono (Set.inter_subset_left.trans hUset_empty.symm.le)
          ⟨csInf_le_csInf hbd0.bddBelow hneT hsubT, csSup_le_csSup hbd0.bddAbove hneT hsubT,
            (hIoo T hT).2.le⟩
        rcases Finset.mem_union.mp hx with hxA | hxB <;>
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp (by assumption) <;>
          obtain ⟨_, _, _⟩ := aux T hT <;> exact ⟨by linarith, by linarith⟩
      have hc0 : c 0 = aEnd ∅ := by
        obtain ⟨j, hj⟩ := show aEnd ∅ ∈ Set.range c from hc_range ▸ ha_mem_P
        exact le_antisymm ((c.le_iff_le.mpr (Fin.zero_le j)).trans hj.le)
          (hP_bounds (c 0) (by rw [← Finset.mem_coe, ← hc_range]; exact Set.mem_range_self 0)).1
      have hcm : c ⟨m, Nat.lt_succ_self m⟩ = bEnd ∅ := by
        obtain ⟨j, hj⟩ := show bEnd ∅ ∈ Set.range c from hc_range ▸ hb_mem_P
        exact le_antisymm
          (hP_bounds _ (by rw [← Finset.mem_coe, ← hc_range]; exact Set.mem_range_self _)).2
          (hj.symm ▸ c.le_iff_le.mpr (Nat.lt_succ_iff.mp j.2))
      have hslice : ∀ t : ℝ, c 0 < t → t < c ⟨m, Nat.lt_succ_self m⟩ →
          TauCeti.polyReg (TauCeti.quotientIdealObj V k (idealOfComplex V k Z φ
            (sliceComplex Λ U ℓ t)) (isHomogeneous_idealOfComplex V k Z φ _)) ≤ (D' : ℤ) := by
        intro t ht0 htm
        obtain ⟨v_t, hv_tΛ, hv_tℓ⟩ : t ∈ ℓ '' Λ := by
          rw [← hUset_empty, (hIoo ∅ hℱ_empty).1]; exact ⟨hc0 ▸ ht0, hcm ▸ htm⟩
        let W₂ : Submodule ℝ (↥Z → ℝ) := (LinearMap.ker ℓ).map W₁.subtype
        have hW₂_le : W₂ ≤ W₁ := by rintro _ ⟨y, _, rfl⟩; exact y.2
        have hℓ_surj : Function.Surjective ℓ := fun r ↦ by
          obtain ⟨v₀, hv₀⟩ : ∃ v₀ : W₁, ℓ v₀ ≠ 0 := by
            by_contra h; push Not at h; exact hℓ_ne (LinearMap.ext h)
          exact ⟨(r / ℓ v₀) • v₀, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
        have hfin_ker := LinearMap.finrank_range_add_finrank_ker ℓ
        rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self] at hfin_ker
        have hfin₂ : Module.finrank ℝ W₂ ≤ D' := by rw [Submodule.finrank_map_subtype_eq]; omega
        let shiftι : W₂ → W₁ := fun w ↦ v_t + Submodule.inclusion hW₂_le w
        have hshift_cont : Continuous shiftι :=
          continuous_const.add (Submodule.inclusion hW₂_le).continuous_of_finiteDimensional
        have hshift_aff : ∀ (a b : ℝ) (w₁ w₂ : W₂),
            a + b = 1 → shiftι (a • w₁ + b • w₂) = a • shiftι w₁ + b • shiftι w₂ := by
          intro a b w₁ w₂ hab; ext z
          simp only [shiftι, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_inclusion, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc v_t.1 z + (a * w₁.1 z + b * w₂.1 z)
                = (a + b) * v_t.1 z + (a * w₁.1 z + b * w₂.1 z) := by rw [hab, one_mul]
            _ = a * (v_t.1 z + w₁.1 z) + b * (v_t.1 z + w₂.1 z) := by ring
        let Λ' : Set W₂ := shiftι ⁻¹' Λ
        let U' : W → Set W₂ := fun i ↦ shiftι ⁻¹' U i
        have hΛ'_bdd : Bornology.IsBounded Λ' := by
          obtain ⟨R, hR⟩ := hΛ_bdd.subset_closedBall 0
          refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R + ‖v_t‖, fun w hw ↦ ?_⟩
          have hnorm_s : ‖shiftι w‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖w‖ = ‖(shiftι w : ↥Z → ℝ) - (v_t : ↥Z → ℝ)‖ := by
                  rw [← Submodule.norm_coe]; congr 1; ext z; simp [shiftι]
            _ ≤ ‖(shiftι w : ↥Z → ℝ)‖ + ‖(v_t : ↥Z → ℝ)‖ := norm_sub_le _ _
            _ ≤ R + ‖v_t‖ := by rw [Submodule.norm_coe, Submodule.norm_coe]; linarith
        have hconv_pre : ∀ {S : Set W₁}, Convex ℝ S → Convex ℝ (shiftι ⁻¹' S) :=
          fun {S} hS w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
            change shiftι (a • w₁ + b • w₂) ∈ S; rw [hshift_aff a b w₁ w₂ hab]
            exact hS hw₁ hw₂ ha hb hab
        have hnerve_slice : nerveComplex Λ' U' = sliceComplex Λ U ℓ t := by
          refine SetLike.ext fun T ↦ ?_
          rw [mem_nerveComplex_iff, mem_sliceComplex_iff]
          constructor
          · rintro ⟨w, hwΛ, hwT⟩
            obtain ⟨y, hy, hy_eq⟩ := w.2
            have hw_ker : Submodule.inclusion hW₂_le w ∈ LinearMap.ker ℓ := by
              simpa [show Submodule.inclusion hW₂_le w = y from Subtype.ext hy_eq.symm] using hy
            exact ⟨shiftι w, hwΛ, by simp [shiftι, LinearMap.mem_ker.mp hw_ker, hv_tℓ], hwT⟩
          · rintro ⟨v, hvΛ, hvℓ, hvT⟩
            have hmemW₂ : (v : ↥Z → ℝ) - (v_t : ↥Z → ℝ) ∈ W₂ :=
              ⟨v - v_t, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hvℓ, hv_tℓ, sub_self],
                rfl⟩
            have heq : shiftι ⟨(v : ↥Z → ℝ) - (v_t : ↥Z → ℝ), hmemW₂⟩ = v := by ext z; simp [shiftι]
            refine ⟨⟨(v : ↥Z → ℝ) - (v_t : ↥Z → ℝ), hmemW₂⟩, by simpa [Λ', heq] using hvΛ,
              fun i hi ↦ by simpa [U', heq] using hvT i hi⟩
        rw [← polyReg_of_ideal_eq (congrArg (idealOfComplex V k Z φ) hnerve_slice)
          (isHomogeneous_idealOfComplex V k Z φ _) (isHomogeneous_idealOfComplex V k Z φ _)]
        exact ih W₂ hfin₂ Λ' U' ⟨0, by simpa [Λ', shiftι] using hv_tΛ⟩ hΛ'_bdd
          (hconv_pre hΛ_conv) (hΛ_open.preimage hshift_cont)
          fun i ↦ ⟨fun _ hw ↦ (hU i).1 hw, hconv_pre (hU i).2.1, (hU i).2.2.preimage hshift_cont⟩
      have hprefix_zero : prefixComplex Λ U ℓ (c 0) = ⊥ := by
        refine SetLike.ext fun T ↦ ?_; rw [mem_prefixComplex_iff]; constructor
        · rintro ⟨v, hvΛ, hvc, _⟩
          have hmem : ℓ v ∈ Set.Ioo (aEnd ∅) (bEnd ∅) := by
            rw [← (hIoo ∅ hℱ_empty).1, hUset_empty]; exact ⟨v, hvΛ, rfl⟩
          linarith [hc0 ▸ hmem.1]
        · exact fun h ↦ False.elim (LowerSet.notMem_bot h)
      have hprefix_m : prefixComplex Λ U ℓ (c ⟨m, Nat.lt_succ_self m⟩) = nerveComplex Λ U := by
        refine SetLike.ext fun T ↦ ?_; rw [mem_prefixComplex_iff, mem_nerveComplex_iff]; constructor
        · rintro ⟨v, hvΛ, _, hvT⟩; exact ⟨v, hvΛ, hvT⟩
        · rintro ⟨v, hvΛ, hvT⟩
          have hmem : ℓ v ∈ Set.Ioo (aEnd ∅) (bEnd ∅) := by
            rw [← (hIoo ∅ hℱ_empty).1, hUset_empty]; exact ⟨v, hvΛ, rfl⟩
          exact ⟨v, hvΛ, (hcm ▸ hmem.2).le, hvT⟩
      have hslab_eq_slice : ∀ (idx : ℕ) (hidx : idx < m),
          slabComplex Λ U ℓ (c ⟨idx, by omega⟩) (c ⟨idx + 1, by omega⟩) =
            sliceComplex Λ U ℓ ((c ⟨idx, by omega⟩ + c ⟨idx + 1, by omega⟩) / 2) := by
        intro idx hidx
        let k₀ : Fin (m + 1) := ⟨idx, by omega⟩; let k₁ : Fin (m + 1) := ⟨idx + 1, by omega⟩
        have hlt : c k₀ < c k₁ := c.lt_iff_lt.mpr (by simp [k₀, k₁])
        refine SetLike.ext fun T ↦ ?_; rw [mem_slabComplex_iff, mem_sliceComplex_iff]; constructor
        · rintro ⟨v, hvΛ, hlo, hhi, hvT⟩
          have hvU : v ∈ Uset T := ⟨hvΛ, Set.mem_iInter₂.mpr hvT⟩
          have hTℱ : T ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ T, ⟨v, hvU⟩⟩
          have hv_mem : ℓ v ∈ Set.Ioo (aEnd T) (bEnd T) := by
            rw [← (hIoo T hTℱ).1]; exact ⟨v, hvU, rfl⟩
          obtain ⟨ia, hia⟩ : aEnd T ∈ Set.range c :=
            hc_range ▸ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hTℱ))
          obtain ⟨ib, hib⟩ : bEnd T ∈ Set.range c :=
            hc_range ▸ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hTℱ))
          have ha_le : aEnd T ≤ c k₀ := hia ▸ c.le_iff_le.mpr
            (Nat.lt_succ_iff.mp (c.lt_iff_lt.mp (hia.symm ▸ hv_mem.1.trans_le hhi)))
          have hb_ge : c k₁ ≤ bEnd T := hib ▸ c.le_iff_le.mpr
            (Nat.succ_le_of_lt (c.lt_iff_lt.mp (hib.symm ▸ hlo.trans_lt hv_mem.2)))
          obtain ⟨w, hwU, hwℓ⟩ : (c k₀ + c k₁) / 2 ∈ ℓ '' Uset T := by
            rw [(hIoo T hTℱ).1]; exact ⟨by linarith, by linarith⟩
          exact ⟨w, hwU.1, hwℓ, fun i hi ↦ Set.mem_iInter₂.mp hwU.2 i hi⟩
        · rintro ⟨v, hvΛ, hmid, hvT⟩; exact ⟨v, hvΛ, by linarith, by linarith, hvT⟩
      have hprefix_succ : ∀ (idx : ℕ) (hidx : idx < m),
          prefixComplex Λ U ℓ (c ⟨idx + 1, by omega⟩) =
            prefixComplex Λ U ℓ (c ⟨idx, by omega⟩) ⊔
              slabComplex Λ U ℓ (c ⟨idx, by omega⟩) (c ⟨idx + 1, by omega⟩) := by
        intro idx hidx
        have hle : c ⟨idx, by omega⟩ ≤ c ⟨idx + 1, by omega⟩ := c.le_iff_le.mpr (by simp)
        refine SetLike.ext fun T ↦ ?_
        rw [mem_prefixComplex_iff, LowerSet.mem_sup_iff, mem_prefixComplex_iff, mem_slabComplex_iff]
        constructor
        · rintro ⟨v, hvΛ, hhi, hvT⟩
          exact if hle0 : ℓ v ≤ c ⟨idx, by omega⟩ then Or.inl ⟨v, hvΛ, hle0, hvT⟩
            else Or.inr ⟨v, hvΛ, (lt_of_not_ge hle0).le, hhi, hvT⟩
        · rintro (⟨v, hvΛ, hlo, hvT⟩ | ⟨v, hvΛ, _, hhi, hvT⟩)
          · exact ⟨v, hvΛ, hlo.trans hle, hvT⟩
          · exact ⟨v, hvΛ, hhi, hvT⟩
      have hprefix_inf_slab : ∀ (idx : ℕ) (hidx : idx < m),
          prefixComplex Λ U ℓ (c ⟨idx, by omega⟩) ⊓
              slabComplex Λ U ℓ (c ⟨idx, by omega⟩) (c ⟨idx + 1, by omega⟩) =
            sliceComplex Λ U ℓ (c ⟨idx, by omega⟩) := by
        intro idx hidx
        let k₀ : Fin (m + 1) := ⟨idx, by omega⟩; let k₁ : Fin (m + 1) := ⟨idx + 1, by omega⟩
        have hle : c k₀ ≤ c k₁ := c.le_iff_le.mpr (by simp [k₀, k₁])
        refine SetLike.ext fun T ↦ ?_
        rw [LowerSet.mem_inf_iff, mem_prefixComplex_iff, mem_slabComplex_iff, mem_sliceComplex_iff]
        constructor
        · rintro ⟨⟨v₁, hv₁Λ, hv₁le, hv₁T⟩, ⟨v₂, hv₂Λ, hv₂ge, _, hv₂T⟩⟩
          by_cases heq1 : ℓ v₁ = c k₀
          · exact ⟨v₁, hv₁Λ, heq1, hv₁T⟩
          by_cases heq2 : ℓ v₂ = c k₀
          · exact ⟨v₂, hv₂Λ, heq2, hv₂T⟩
          have hlt1 : ℓ v₁ < c k₀ := lt_of_le_of_ne hv₁le heq1
          have hlt2 : c k₀ < ℓ v₂ := lt_of_le_of_ne hv₂ge (Ne.symm heq2)
          let θ : ℝ := (c k₀ - ℓ v₁) / (ℓ v₂ - ℓ v₁)
          have hden : 0 < ℓ v₂ - ℓ v₁ := sub_pos.mpr (hlt1.trans hlt2)
          have hv_conv : (1 - θ) • v₁ + θ • v₂ ∈ Uset T :=
            (hUset_conv T) ⟨hv₁Λ, Set.mem_iInter₂.mpr hv₁T⟩ ⟨hv₂Λ, Set.mem_iInter₂.mpr hv₂T⟩
              (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
              (div_nonneg (sub_nonneg.mpr hlt1.le) hden.le) (by ring)
          have hv_ℓ : ℓ ((1 - θ) • v₁ + θ • v₂) = c k₀ := by
            simp only [map_add, map_smul, smul_eq_mul, θ]; field_simp [hden.ne']; ring
          exact ⟨_, hv_conv.1, hv_ℓ, fun i hi ↦ Set.mem_iInter₂.mp hv_conv.2 i hi⟩
        · rintro ⟨v, hvΛ, hveq, hvT⟩
          exact ⟨⟨v, hvΛ, hveq.le, hvT⟩, ⟨v, hvΛ, hveq.ge, hveq.le.trans hle, hvT⟩⟩
      have hsweep : ∀ (idx : ℕ), 1 ≤ idx → (hidx : idx ≤ m) →
          TauCeti.polyReg (TauCeti.quotientIdealObj V k
            (idealOfComplex V k Z φ (prefixComplex Λ U ℓ (c ⟨idx, by omega⟩)))
            (isHomogeneous_idealOfComplex V k Z φ _)) ≤ ((D' + 1 : ℕ) : ℤ) := by
        intro idx; induction idx with
        | zero => intro h1; omega
        | succ n ihn =>
            intro _ hn
            rcases eq_or_ne n 0 with rfl | hn0
            · have h_eq : prefixComplex Λ U ℓ (c ⟨1, by omega⟩) =
                  sliceComplex Λ U ℓ ((c 0 + c ⟨1, by omega⟩) / 2) := by
                have hs := hprefix_succ 0 hm_pos
                rw [show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl, hprefix_zero, bot_sup_eq] at hs
                exact hs.trans (hslab_eq_slice 0 hm_pos)
              have hlt1 : c 0 < c ⟨1, by omega⟩ := c.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr zero_lt_one)
              have hle_m : c ⟨1, by omega⟩ ≤ c ⟨m, Nat.lt_succ_self m⟩ :=
                c.le_iff_le.mpr (by simpa using hn)
              rw [polyReg_of_ideal_eq (congrArg (idealOfComplex V k Z φ) h_eq)
                (isHomogeneous_idealOfComplex V k Z φ _) (isHomogeneous_idealOfComplex V k Z φ _)]
              exact (hslice ((c 0 + c ⟨1, by omega⟩) / 2) (by linarith) (by linarith)).trans
                (WithBot.coe_le_coe.mpr (by omega))
            · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0; have hnm : n < m := by omega
              let n₀ : Fin (m + 1) := ⟨n, by omega⟩; let n₁ : Fin (m + 1) := ⟨n + 1, by omega⟩
              let A := idealOfComplex V k Z φ (prefixComplex Λ U ℓ (c n₀))
              let B := idealOfComplex V k Z φ (slabComplex Λ U ℓ (c n₀) (c n₁))
              have hA_hom := isHomogeneous_idealOfComplex V k Z φ (prefixComplex Λ U ℓ (c n₀))
              have hB_hom := isHomogeneous_idealOfComplex V k Z φ (slabComplex Λ U ℓ (c n₀) (c n₁))
              have h0n : c 0 < c n₀ := c.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hn1)
              have hnn1 : c n₀ < c n₁ := c.lt_iff_lt.mpr (by simp [n₀, n₁])
              have hn1m : c n₁ ≤ c ⟨m, Nat.lt_succ_self m⟩ :=
                c.le_iff_le.mpr (by simpa [n₁] using hn)
              have hrB : TauCeti.polyReg (TauCeti.quotientIdealObj V k B hB_hom) ≤
                  ((D' + 1 : ℕ) : ℤ) := by
                rw [polyReg_of_ideal_eq (congrArg (idealOfComplex V k Z φ) (hslab_eq_slice n hnm))
                  hB_hom (isHomogeneous_idealOfComplex V k Z φ _)]
                exact (hslice ((c n₀ + c n₁) / 2) (by linarith) (by linarith)).trans
                  (WithBot.coe_le_coe.mpr (by omega))
              have hrSup : TauCeti.polyReg (TauCeti.quotientIdealObj V k (A ⊔ B)
                  (hA_hom.sup hB_hom)) + 1 ≤ (((D' + 1 : ℕ) : ℤ) : WithBot ℤ) := by
                rw [polyReg_of_ideal_eq (show A ⊔ B = idealOfComplex V k Z φ
                    (sliceComplex Λ U ℓ (c n₀)) by
                      rw [← idealOfComplex_inf, hprefix_inf_slab n hnm])
                  (hA_hom.sup hB_hom) (isHomogeneous_idealOfComplex V k Z φ _)]
                simpa [WithBot.coe_add, Nat.cast_add] using add_le_add
                  (hslice (c n₀) h0n (c.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hnm))) le_rfl
              rw [polyReg_of_ideal_eq (show idealOfComplex V k Z φ (prefixComplex Λ U ℓ (c n₁)) =
                  A ⊓ B by rw [← idealOfComplex_sup Z φ hφ, hprefix_succ n hnm])
                (isHomogeneous_idealOfComplex V k Z φ _) (hA_hom.inf hB_hom)]
              exact polyReg_quotientIdealObj_inf_le hA_hom hB_hom
                (by positivity : (0 : ℤ) ≤ (D' + 1 : ℕ)) (ihn hn1 hnm.le) hrB hrSup
      rw [polyReg_of_ideal_eq (congrArg (idealOfComplex V k Z φ) hprefix_m.symm)
        (isHomogeneous_idealOfComplex V k Z φ _) (isHomogeneous_idealOfComplex V k Z φ _)]
      exact hsweep m hm_pos le_rfl

end HyperplaneSweep

section DominantRegularity
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private noncomputable def colonPlusIdeal {V k : Type*} [CommRing k]
    (I : Ideal (MvPolynomial V k)) (γ : V →₀ ℕ) (Z : Finset V) : Ideal (MvPolynomial V k) :=
  I.integralClosureIdeal.colon ({MvPolynomial.monomial γ (1 : k)} : Set (MvPolynomial V k)) ⊔
    Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (Z : Set V))

private lemma isMonomialIdeal_colonPlusIdeal {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (γ : V →₀ ℕ) (Z : Finset V) :
    MvPolynomial.IsMonomialIdeal (colonPlusIdeal I γ Z) :=
  (hI.isMonomialIdeal_integralClosureIdeal.isMonomialIdeal_colon_singleton_monomial γ).sup
    (isMonomialIdeal_span_X_set (Z : Set V))

private lemma isHomogeneous_colonPlusIdeal {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (γ : V →₀ ℕ) (Z : Finset V) :
    (colonPlusIdeal I γ Z).IsHomogeneous (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k (isMonomialIdeal_colonPlusIdeal hI γ Z)

private lemma colonPlusIdeal_zero_empty {V k : Type u} [CommRing k] (I : Ideal (MvPolynomial V k)) :
    colonPlusIdeal I 0 ∅ = I.integralClosureIdeal := by
  have hcol : I.integralClosureIdeal.colon ({MvPolynomial.monomial (0 : V →₀ ℕ) (1 : k)} :
      Set (MvPolynomial V k)) = I.integralClosureIdeal := by
    rw [← MvPolynomial.one_def]; ext f; simp [Submodule.mem_colon_singleton]
  rw [colonPlusIdeal, hcol, Finset.coe_empty, Set.image_empty, Ideal.span_empty, sup_bot_eq]

private lemma monomial_one_mem_colonPlusIdeal_iff {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (γ : V →₀ ℕ) (Z : Finset V) (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : k) ∈ colonPlusIdeal I γ Z ↔
      MvPolynomial.monomial (γ + β) (1 : k) ∈ I.integralClosureIdeal ∨ ∃ z ∈ Z, 1 ≤ β z := by
  have hA := hI.isMonomialIdeal_integralClosureIdeal.isMonomialIdeal_colon_singleton_monomial γ
  rw [colonPlusIdeal, hA.monomial_mem_sup_iff (isMonomialIdeal_span_X_set (Z : Set V)),
    monomial_one_mem_span_X_set_iff]
  simp only [Finset.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
  exact or_congr_left (by rw [mul_comm, MvPolynomial.monomial_mul_monomial, one_mul])

private lemma colonPlusIdeal_sup_X {V k : Type u} [CommRing k] [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) (γ : V →₀ ℕ) (Z : Finset V) (y : V) :
    colonPlusIdeal I γ Z ⊔ Ideal.span {(MvPolynomial.X y : MvPolynomial V k)} =
      colonPlusIdeal I γ (insert y Z) := by
  rw [colonPlusIdeal, colonPlusIdeal, sup_assoc]
  congr 1; rw [← Ideal.span_union, Finset.coe_insert, Set.image_insert_eq, Set.union_comm]; rfl

private lemma colonPlusIdeal_colon_X {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (γ : V →₀ ℕ) {Z : Finset V} {y : V} (hy : y ∉ Z) :
    (colonPlusIdeal I γ Z).colon ({(MvPolynomial.X y : MvPolynomial V k)} :
        Set (MvPolynomial V k)) =
      colonPlusIdeal I (γ + Finsupp.single y 1) Z := by
  have hX : (MvPolynomial.X y : MvPolynomial V k) = MvPolynomial.monomial (Finsupp.single y 1) 1 :=
    rfl
  have hLHS : MvPolynomial.IsMonomialIdeal ((colonPlusIdeal I γ Z).colon
      ({(MvPolynomial.X y : MvPolynomial V k)} : Set (MvPolynomial V k))) := by
    rw [hX]
    exact (isMonomialIdeal_colonPlusIdeal hI γ Z).isMonomialIdeal_colon_singleton_monomial _
  refine (hLHS.ext_iff
      (isMonomialIdeal_colonPlusIdeal hI (γ + Finsupp.single y 1) Z)).mpr fun β ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, hX, mul_comm, MvPolynomial.monomial_mul_monomial,
    one_mul, monomial_one_mem_colonPlusIdeal_iff hI γ Z,
    monomial_one_mem_colonPlusIdeal_iff hI (γ + Finsupp.single y 1) Z, add_assoc]
  exact or_congr_right (exists_congr fun z ↦ and_congr_right fun hz ↦ by
    simp [Finsupp.single_eq_of_ne (fun heq : z = y ↦ hy (heq ▸ hz))])

private theorem polyReg_colonPlusIdeal_stage1 {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) (cap : V →₀ ℕ)
    (hleaf : ∀ (γ₀ : V →₀ ℕ) (Z : Finset V),
      γ₀ ≤ cap → (∀ z ∈ Z, γ₀ z < cap z) → (∀ v, v ∉ Z → γ₀ v = cap v) →
      TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ₀ Z)
        (isHomogeneous_colonPlusIdeal hI γ₀ Z)) ≤ ((cap.degree : ℤ) - (γ₀.degree : ℤ))) :
    ∀ (γ : V →₀ ℕ) (Z : Finset V), γ ≤ cap → (∀ z ∈ Z, γ z < cap z) →
      TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ Z)
        (isHomogeneous_colonPlusIdeal hI γ Z)) ≤ ((cap.degree : ℤ) - (γ.degree : ℤ)) := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (N : ℕ) (γ : V →₀ ℕ) (Z : Finset V),
      (cap.degree - γ.degree) + (Fintype.card V - Z.card) = N → γ ≤ cap → (∀ z ∈ Z, γ z < cap z) →
      TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ Z)
        (isHomogeneous_colonPlusIdeal hI γ Z)) ≤ ((cap.degree : ℤ) - (γ.degree : ℤ)) from
    fun γ Z hγ hZ ↦ h _ γ Z rfl hγ hZ
  intro N; induction N using Nat.strong_induction_on with | _ N ih =>
  intro γ Z hN hγ hZ
  by_cases hbranch : ∃ y : V, y ∉ Z ∧ γ y < cap y
  · obtain ⟨y, hyZ, hy_lt⟩ := hbranch
    let γ' : V →₀ ℕ := γ + Finsupp.single y 1
    have hγ'_le : γ' ≤ cap := fun v ↦ if hv : v = y then
      hv ▸ by simpa [γ', Finsupp.single_eq_same] using Nat.succ_le_of_lt hy_lt
      else by simpa [γ', Finsupp.single_eq_of_ne hv] using hγ v
    have hZ'_lt : ∀ z ∈ Z, γ' z < cap z := fun z hz ↦ by
      simpa [γ', Finsupp.single_eq_of_ne (fun h : z = y ↦ hyZ (h ▸ hz))] using hZ z hz
    have hdeg_γ' : γ'.degree = γ.degree + 1 := by
      dsimp only [γ']
      rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one,
        Finsupp.degree_single]
    have hdeg_le : γ'.degree ≤ cap.degree := Finsupp.degree_mono hγ'_le
    have hZ_card_lt : Z.card < Fintype.card V := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Z, fun h ↦ hyZ (h ▸ Finset.mem_univ y)⟩)
    have hr₁ := ih ((cap.degree - γ'.degree) + (Fintype.card V - Z.card)) (by omega)
      γ' Z rfl hγ'_le hZ'_lt
    let Z' := insert y Z
    have hZ'_card : Z'.card = Z.card + 1 := Finset.card_insert_of_notMem hyZ
    have hZ'_all : ∀ z ∈ Z', γ z < cap z := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hy_lt) (hZ z)
    have hr₂ := ih ((cap.degree - γ.degree) + (Fintype.card V - Z'.card)) (by omega)
      γ Z' rfl hγ hZ'_all
    have hX := TauCeti.X_mem_mvPolynomialGrade_one V k y
    have hcs := TauCeti.polyReg_quotientIdealObj_le_colon_sup hX
      (isHomogeneous_colonPlusIdeal hI γ Z)
    have h_left : TauCeti.polyReg (TauCeti.quotientIdealObj V k
        ((colonPlusIdeal I γ Z).colon {(MvPolynomial.X y : MvPolynomial V k)})
        ((isHomogeneous_colonPlusIdeal hI γ Z).colon_singleton ⟨1, hX⟩)) + (1 : WithBot ℤ) ≤
        ((cap.degree : ℤ) - (γ.degree : ℤ)) := by
      rw [polyReg_of_ideal_eq (colonPlusIdeal_colon_X hI γ hyZ)
        ((isHomogeneous_colonPlusIdeal hI γ Z).colon_singleton ⟨1, hX⟩)
        (isHomogeneous_colonPlusIdeal hI γ' Z)]
      have ha : TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ' Z)
          (isHomogeneous_colonPlusIdeal hI γ' Z)) + (1 : ℤ) ≤
          (((cap.degree : ℤ) - (γ'.degree : ℤ) + 1 : ℤ) : WithBot ℤ) := add_le_add hr₁ le_rfl
      have hcast : ((cap.degree : ℤ) - (γ'.degree : ℤ) + 1 : ℤ) =
          (cap.degree : ℤ) - (γ.degree : ℤ) := by omega
      rwa [hcast] at ha
    have h_right : TauCeti.polyReg (TauCeti.quotientIdealObj V k
        (colonPlusIdeal I γ Z ⊔ Ideal.span {(MvPolynomial.X y : MvPolynomial V k)})
        ((isHomogeneous_colonPlusIdeal hI γ Z).sup
          (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hX⟩)))) ≤
        ((cap.degree : ℤ) - (γ.degree : ℤ)) := by
      rwa [polyReg_of_ideal_eq (colonPlusIdeal_sup_X I γ Z y) _
        (isHomogeneous_colonPlusIdeal hI γ Z')]
    exact hcs.trans (max_le h_left h_right)
  · push Not at hbranch
    exact hleaf γ Z hγ hZ fun v hv ↦ le_antisymm (hγ v) (hbranch v hv)

private lemma exists_simplex_weights_of_monomial_mem_integralClosureIdeal
    {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {q : ℕ}
    (eG : MvPolynomial.minimalMonomialFinset I ≃ Fin q)
    (u : Fin q → V →₀ ℕ) (hu : ∀ j, u j = (eG.symm j).1)
    {a : V →₀ ℕ} (ha : MvPolynomial.monomial a (1 : k) ∈ I.integralClosureIdeal) :
    ∃ w : Fin q → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∀ v, ∑ j, w j * (u j v : ℝ) ≤ (a v : ℝ) := by
  rw [← pow_one I, hI.monomial_mem_integralClosureIdeal_pow_iff] at ha
  obtain ⟨y, hy0, hyle, hysum⟩ := ha
  set sumY := ∑ g : MvPolynomial.minimalMonomialFinset I, y g
  have hsumY_pos : 0 < sumY := lt_of_lt_of_le zero_lt_one (by simpa using hysum)
  refine ⟨fun j ↦ y (eG.symm j) / sumY, fun j ↦ div_nonneg (hy0 _) hsumY_pos.le, ?_, fun v ↦ ?_⟩
  · rw [← Finset.sum_div, Fintype.sum_equiv eG.symm _ y (fun _ ↦ rfl), div_self hsumY_pos.ne']
  · have hnn : 0 ≤ ∑ g : MvPolynomial.minimalMonomialFinset I, (g.1 v : ℝ) * y g :=
      Finset.sum_nonneg fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy0 g)
    have hrew : (∑ j : Fin q, (y (eG.symm j) / sumY) * (u j v : ℝ)) =
        (∑ g : MvPolynomial.minimalMonomialFinset I, (g.1 v : ℝ) * y g) / sumY := by
      rw [Fintype.sum_equiv eG _ (fun j ↦ (u j v : ℝ) * y (eG.symm j)) (fun g ↦ by simp [hu]),
        Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hrew ▸ (div_le_self hnn (by simpa [sumY] using hysum)).trans (hyle v)

private lemma monomial_mem_integralClosureIdeal_of_simplex_weights
    {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {q : ℕ}
    (eG : MvPolynomial.minimalMonomialFinset I ≃ Fin q)
    (u : Fin q → V →₀ ℕ) (hu : ∀ j, u j = (eG.symm j).1) {a : V →₀ ℕ}
    (w : Fin q → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hwle : ∀ v, ∑ j, w j * (u j v : ℝ) ≤ (a v : ℝ)) :
    MvPolynomial.monomial a (1 : k) ∈ I.integralClosureIdeal := by
  rw [← pow_one I, hI.monomial_mem_integralClosureIdeal_pow_iff]
  refine ⟨fun g ↦ w (eG g), fun g ↦ hw0 _, fun v ↦ ?_, ?_⟩
  · rw [Fintype.sum_equiv eG _ (fun j ↦ w j * (u j v : ℝ)) (fun g ↦ by simp [hu, mul_comm])]
    exact hwle v
  · rw [Fintype.sum_equiv eG _ w (fun _ ↦ rfl)]; simpa using hw1.ge

private lemma polyReg_colonPlusIdeal_boundary_Z_empty {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {q : ℕ}
    (eG : MvPolynomial.minimalMonomialFinset I ≃ Fin q)
    (u : Fin q → V →₀ ℕ) (hu : ∀ j, u j = (eG.symm j).1) (xDom : Fin q → V) (cap : V →₀ ℕ)
    (hcap_dom : ∀ i j, i ≠ j → u i (xDom j) ≤ cap (xDom j))
    (hcap_dom_succ : ∀ j, u j (xDom j) ≤ cap (xDom j) + 1)
    (hcap_off : ∀ j v, (∀ i, xDom i ≠ v) → u j v ≤ cap v)
    (γ₀ : V →₀ ℕ) (hγ₀ : ∀ v, v ∉ (∅ : Finset V) → γ₀ v = cap v) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ₀ ∅)
      (isHomogeneous_colonPlusIdeal hI γ₀ ∅)) ≤ 0 := by
  classical
  have hγ₀_eq : γ₀ = cap := Finsupp.ext fun v ↦ hγ₀ v (Finset.notMem_empty v)
  rw [polyReg_of_ideal_eq (congrArg (fun γ ↦ colonPlusIdeal I γ ∅) hγ₀_eq)
    (isHomogeneous_colonPlusIdeal hI γ₀ ∅) (isHomogeneous_colonPlusIdeal hI cap ∅)]
  by_cases htop : colonPlusIdeal I cap ∅ = ⊤
  · rw [polyReg_quotientIdealObj_eq_bot_of_eq_top htop (isHomogeneous_colonPlusIdeal hI cap ∅)]
    exact bot_le
  have hnot_mem : MvPolynomial.monomial cap (1 : k) ∉ I.integralClosureIdeal := fun hmem ↦ by
    apply htop
    rw [Ideal.eq_top_iff_one, MvPolynomial.one_def, monomial_one_mem_colonPlusIdeal_iff hI]
    exact Or.inl (by simpa using hmem)
  let S : Finset V := Finset.univ.image xDom
  have hid : colonPlusIdeal I cap ∅ =
      Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (S : Set V)) := by
    refine ((isMonomialIdeal_colonPlusIdeal hI cap ∅).ext_iff
      (isMonomialIdeal_span_X_set (V := V) (k := k) (S : Set V))).mpr fun β ↦ ?_
    rw [monomial_one_mem_colonPlusIdeal_iff hI, monomial_one_mem_span_X_set_iff]
    simp only [Finset.notMem_empty, false_and, exists_false, or_false, Finset.mem_coe, S,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · by_contra hno; push Not at hno; apply hnot_mem
      obtain ⟨w, hw0, hw1, hwle⟩ :=
        exists_simplex_weights_of_monomial_mem_integralClosureIdeal hI eG u hu hmem
      refine monomial_mem_integralClosureIdeal_of_simplex_weights hI eG u hu w hw0 hw1 fun v ↦ ?_
      by_cases hv_dom : ∃ i : Fin q, xDom i = v
      · obtain ⟨i, rfl⟩ := hv_dom
        simpa [Nat.lt_one_iff.mp (hno (xDom i) ⟨i, rfl⟩)] using hwle (xDom i)
      · calc ∑ j, w j * (u j v : ℝ) ≤ ∑ j, w j * (cap v : ℝ) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcap_off j v fun i hi ↦ hv_dom ⟨i, hi⟩))
                (hw0 j)
          _ = (cap v : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
    · rintro ⟨_, ⟨j, rfl⟩, hβj⟩
      have hu_le : u j ≤ cap + β := fun v ↦ by
        by_cases hv : v = xDom j
        · subst hv; exact (hcap_dom_succ j).trans (Nat.add_le_add_left hβj _)
        · by_cases hv_dom : ∃ i, xDom i = v
          · obtain ⟨i, rfl⟩ := hv_dom
            exact (hcap_dom j i fun heq ↦ hv (congrArg xDom heq.symm)).trans (Nat.le_add_right _ _)
          · exact (hcap_off j v fun i hi ↦ hv_dom ⟨i, hi⟩).trans (Nat.le_add_right _ _)
      have humem : MvPolynomial.monomial (u j) (1 : k) ∈ I.integralClosureIdeal := by
        refine Ideal.le_integralClosureIdeal I ?_
        rw [← MvPolynomial.mem_monomialUpperSet_iff, hu]
        exact (MvPolynomial.mem_minimalMonomialExponents_iff.mp
          (MvPolynomial.mem_minimalMonomialFinset_iff.mp (eG.symm j).2)).prop
      exact MvPolynomial.monomial_one_mem_of_le hu_le humem
  have hShom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_span_X_set (V := V) (k := k) (S : Set V))
  rw [polyReg_of_ideal_eq hid (isHomogeneous_colonPlusIdeal hI cap ∅) hShom,
    polyReg_quotientIdealObj_span_X_finset S hShom]

private lemma farkas_dual_simplex_step {q : ℕ} {Z : Type*} [Fintype Z] [Nonempty Z]
    {W : Type*} [Fintype W] (idx : W → Fin q) (hidx : Function.Injective idx)
    (b : Z → Fin q → ℝ) (f : W → Fin q → ℝ) (T : Finset W) (hT : T.Nonempty)
    (hf_nonpos : ∀ (s : W) (j : Fin q), idx s ≠ j → f s j ≤ 0)
    (hΓ : ¬ ∃ w : Fin q → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ z, ∑ j, w j * b z j ≤ 0) ∧ (∀ r ∉ T, ∑ j, w j * f r j ≤ 0)) :
    ∃ (lam : Z → ℝ) (ν : W → ℝ),
      (∀ z, 0 < lam z) ∧ (∑ z, lam z = 1) ∧ (∀ s, 0 ≤ ν s) ∧ (∀ r ∈ T, ν r = 0) ∧
        (∀ j, 0 < ∑ z, lam z * b z j + ∑ s, ν s * f s j) := by
  classical
  let Rnot := {r : W // r ∉ T}
  let Idx := Z ⊕ Rnot
  let c : Idx → Fin q → ℝ := Sum.elim b (fun r ↦ f r.1)
  let D : Matrix (Idx ⊕ Fin q) Idx ℝ := Matrix.of fun row col ↦
    Sum.elim (fun i₁ i₂ ↦ if i₁ = i₂ then -1 else 0) (fun j i ↦ -c i j) row col
  let d : Idx ⊕ Fin q → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
  have hprimal : ∃ x : Idx → ℝ, D.mulVec x ≤ d := by
    rw [D.exists_mulVec_le_iff_not_exists_dual d]
    rintro ⟨μ, hμ0, hDμ, hμd⟩
    let w : Fin q → ℝ := fun j ↦ μ (Sum.inr j)
    have hμd_eq : μ ⬝ᵥ d = -(∑ j : Fin q, w j) := by simp [dotProduct, d, w, Fintype.sum_sum_type]
    have hsum_pos : 0 < ∑ j : Fin q, w j := by linarith [hμd_eq ▸ hμd]
    let S := ∑ j : Fin q, w j
    have hwc : ∀ i : Idx, ∑ j : Fin q, w j * c i j ≤ 0 := fun i ↦ by
      have hi := congrFun hDμ i
      simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
      have hμi : 0 ≤ μ (Sum.inl i) := hμ0 (Sum.inl i)
      have heq : (∑ j : Fin q, -(c i j * w j)) = -(∑ j : Fin q, w j * c i j) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hdiv : ∀ (i : Idx), ∑ j, (w j / S) * c i j ≤ 0 := fun i ↦ by
      rw [show (∑ j, (w j / S) * c i j) = (∑ j, w j * c i j) / S by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact div_nonpos_of_nonpos_of_nonneg (hwc i) hsum_pos.le
    exact hΓ ⟨fun j ↦ w j / S, fun j ↦ div_nonneg (hμ0 _) hsum_pos.le,
      by rw [← Finset.sum_div, div_self hsum_pos.ne'],
      fun z ↦ hdiv (Sum.inl z), fun r hr ↦ hdiv (Sum.inr ⟨r, hr⟩)⟩
  obtain ⟨x, hx⟩ := hprimal
  have hx0 : ∀ i : Idx, 0 ≤ x i := fun i ↦ by
    have hi := hx (Sum.inl i)
    simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul, neg_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    linarith
  let lam₁ : Z → ℝ := fun z ↦ x (Sum.inl z)
  let ν₁ : W → ℝ := fun s ↦ if hs : s ∈ T then 0 else x (Sum.inr ⟨s, hs⟩)
  have hν₁0 : ∀ s, 0 ≤ ν₁ s := fun s ↦ by by_cases hs : s ∈ T <;> simp [ν₁, hs, hx0]
  have hν₁_T : ∀ r ∈ T, ν₁ r = 0 := fun r hr ↦ by simp [ν₁, hr]
  have hineq₁ : ∀ j : Fin q, 1 ≤ ∑ z, lam₁ z * b z j + ∑ s, ν₁ s * f s j := fun j ↦ by
    have hj := hx (Sum.inr j)
    simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, neg_mul, c] at hj
    dsimp only [Idx] at hj; rw [Fintype.sum_sum_type] at hj
    simp only [Sum.elim_inl, Sum.elim_inr] at hj
    have hsplit : (∑ s : W, ν₁ s * f s j) = ∑ r : Rnot, x (Sum.inr r) * f r.1 j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ s ∉ T) (fun s ↦ ν₁ s * f s j)]
      have hT0 : ∑ s ∈ Finset.univ with ¬ s ∉ T, ν₁ s * f s j = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hsT : s ∈ T := by simpa using (Finset.mem_filter.mp hs).2
          simp [ν₁, hsT]
      rw [hT0, add_zero, Finset.sum_subtype (Finset.univ.filter fun s ↦ s ∉ T) (p := fun s ↦ s ∉ T)
        (fun _ ↦ by simp) (fun s ↦ ν₁ s * f s j)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [ν₁, r.2]
    have hrew1 : (∑ z, -(b z j * lam₁ z)) = -(∑ z, lam₁ z * b z j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrew2 : (∑ r : Rnot, -(f r.1 j * x (Sum.inr r))) = -(∑ s, ν₁ s * f s j) := by
      rw [hsplit, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨r₀, hr₀T⟩ := hT
  have hS_pos : 0 < ∑ z : Z, lam₁ z := by
    by_contra hle
    have hlam0 : ∀ z : Z, lam₁ z = 0 := fun z ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ hx0 (Sum.inl z')).mp
        (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun z _ ↦ hx0 (Sum.inl z))) z
        (Finset.mem_univ z)
    have hnonpos : ∑ s : W, ν₁ s * f s (idx r₀) ≤ 0 := Finset.sum_nonpos fun s _ ↦
      if hsr : s = r₀ then by rw [hsr, hν₁_T r₀ hr₀T, zero_mul]
      else mul_nonpos_of_nonneg_of_nonpos (hν₁0 s) (hf_nonpos s (idx r₀) fun heq ↦ hsr (hidx heq))
    have h1 := hineq₁ (idx r₀)
    simp only [hlam0, zero_mul, Finset.sum_const_zero, zero_add] at h1; linarith
  let Slam := ∑ z : Z, lam₁ z
  let δ : ℝ := 1 / Slam
  have hδ_pos : 0 < δ := one_div_pos.mpr hS_pos
  let lam₂ : Z → ℝ := fun z ↦ lam₁ z / Slam
  let ν₂ : W → ℝ := fun s ↦ ν₁ s / Slam
  let lam₀ : Z → ℝ := fun _ ↦ 1 / (Fintype.card Z : ℝ)
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam₀_pos : ∀ z, 0 < lam₀ z := fun _ ↦ one_div_pos.mpr hZ_pos
  have hlam₀_sum : ∑ z : Z, lam₀ z = 1 := by simp [lam₀]
  let M : ℝ := 1 + ∑ j : Fin q, ∑ z : Z, lam₀ z * |b z j|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hlam₀_pos z).le (abs_nonneg _)))
  let ε : ℝ := min (1 / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_M : ε * M ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
    (by field_simp [hM_pos.ne'])
  refine ⟨fun z ↦ (1 - ε) * lam₂ z + ε * lam₀ z, fun s ↦ (1 - ε) * ν₂ s,
    fun z ↦ add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (div_nonneg (hx0 _) hS_pos.le))
      (mul_pos hε_pos (hlam₀_pos z)), ?_,
    fun s ↦ mul_nonneg (by linarith) (div_nonneg (hν₁0 s) hS_pos.le),
    fun r hr ↦ by simp [ν₂, hν₁_T r hr], fun j ↦ ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam₀_sum,
      show ∑ z : Z, lam₂ z = 1 by rw [← Finset.sum_div, div_self hS_pos.ne']]; ring
  · have hrew : (∑ z : Z, ((1 - ε) * lam₂ z + ε * lam₀ z) * b z j) +
        (∑ s : W, ((1 - ε) * ν₂ s) * f s j) =
        (1 - ε) * ((∑ z : Z, lam₁ z * b z j + ∑ s : W, ν₁ s * f s j) / Slam) +
          ε * ∑ z : Z, lam₀ z * b z j := by
      simp only [add_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib, lam₂, ν₂,
        div_mul_eq_mul_div, ← Finset.sum_div]; ring
    have h1_part : δ / 2 ≤
        (1 - ε) * ((∑ z : Z, lam₁ z * b z j + ∑ s : W, ν₁ s * f s j) / Slam) := calc
      δ / 2 = (1 / 2) * δ := by ring
      _ ≤ (1 - ε) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ ≤ (1 - ε) * ((∑ z : Z, lam₁ z * b z j + ∑ s : W, ν₁ s * f s j) / Slam) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hineq₁ j) hS_pos.le) (by linarith)
    have h2_abs : |∑ z : Z, lam₀ z * b z j| < M := calc
      |∑ z : Z, lam₀ z * b z j| ≤ ∑ z : Z, |lam₀ z * b z j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Z, lam₀ z * |b z j| :=
          Finset.sum_congr rfl fun z _ ↦ by rw [abs_mul, abs_of_pos (hlam₀_pos z)]
      _ ≤ ∑ j' : Fin q, ∑ z : Z, lam₀ z * |b z j'| :=
          Finset.single_le_sum (f := fun j' : Fin q ↦ ∑ z : Z, lam₀ z * |b z j'|)
            (fun j' _ ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (hlam₀_pos z).le (abs_nonneg _))
            (Finset.mem_univ j)
      _ < M := by simp only [M]; linarith
    have h2_part : -(δ / 2) < ε * ∑ z : Z, lam₀ z * b z j := by
      have := mul_lt_mul_of_pos_left (abs_lt.mp h2_abs).1 hε_pos; linarith
    rw [hrew]; linarith

private lemma polyReg_colonPlusIdeal_boundary_Z_nonempty {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {q : ℕ}
    (eG : MvPolynomial.minimalMonomialFinset I ≃ Fin q)
    (u : Fin q → V →₀ ℕ) (hu : ∀ j, u j = (eG.symm j).1)
    (xDom : Fin q → V) (hxDom_inj : Function.Injective xDom) (cap : V →₀ ℕ)
    (hcap_dom : ∀ i j, i ≠ j → u i (xDom j) ≤ cap (xDom j))
    (hcap_dom_succ : ∀ j, u j (xDom j) ≤ cap (xDom j) + 1)
    (hcap_off : ∀ j v, (∀ i, xDom i ≠ v) → u j v ≤ cap v)
    (γ₀ : V →₀ ℕ) (Z : Finset V) (hZ_ne : Z.Nonempty) (hγ₀_off : ∀ v, v ∉ Z → γ₀ v = cap v) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k (colonPlusIdeal I γ₀ Z)
      (isHomogeneous_colonPlusIdeal hI γ₀ Z)) ≤ (Z.card : ℤ) := by
  classical
  by_cases htop : colonPlusIdeal I γ₀ Z = ⊤
  · rw [polyReg_quotientIdealObj_eq_bot_of_eq_top htop (isHomogeneous_colonPlusIdeal hI γ₀ Z)]
    exact bot_le
  have hnot_mem : MvPolynomial.monomial γ₀ (1 : k) ∉ I.integralClosureIdeal := fun hmem ↦ by
    apply htop
    rw [Ideal.eq_top_iff_one, MvPolynomial.one_def, monomial_one_mem_colonPlusIdeal_iff hI]
    exact Or.inl (by simpa using hmem)
  let W_fin : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ xDom j ∉ Z
  by_cases hW : W_fin = ∅
  · have hxZ : ∀ i : Fin q, xDom i ∈ Z := fun i ↦ by
      by_contra hi
      exact hW ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩ |> Finset.notMem_empty i
    have hid : colonPlusIdeal I γ₀ Z =
        Ideal.span ((fun z : V ↦ (MvPolynomial.X z : MvPolynomial V k)) '' (Z : Set V)) := by
      refine ((isMonomialIdeal_colonPlusIdeal hI γ₀ Z).ext_iff
        (isMonomialIdeal_span_X_set (V := V) (k := k) (Z : Set V))).mpr fun β ↦ ?_
      rw [monomial_one_mem_colonPlusIdeal_iff hI, monomial_one_mem_span_X_set_iff]
      simp only [Finset.mem_coe]
      refine ⟨fun h ↦ h.elim (fun hmem ↦ by
        by_contra hno; push Not at hno; exfalso; apply hnot_mem
        obtain ⟨w, hw0, hw1, hwle⟩ :=
          exists_simplex_weights_of_monomial_mem_integralClosureIdeal hI eG u hu hmem
        refine monomial_mem_integralClosureIdeal_of_simplex_weights hI eG u hu w hw0 hw1 fun v ↦ ?_
        by_cases hv : v ∈ Z
        · simpa [Nat.lt_one_iff.mp (hno v hv)] using hwle v
        · calc ∑ j, w j * (u j v : ℝ) ≤ ∑ j, w j * (cap v : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                  (Nat.cast_le.mpr (hcap_off j v fun i hi ↦ hv (hi ▸ hxZ i))) (hw0 j)
            _ = (γ₀ v : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul, hγ₀_off v hv]) id, Or.inr⟩
    have hZhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (isMonomialIdeal_span_X_set (V := V) (k := k) (Z : Set V))
    rw [polyReg_of_ideal_eq hid (isHomogeneous_colonPlusIdeal hI γ₀ Z) hZhom,
      polyReg_quotientIdealObj_span_X_finset Z hZhom]
    exact WithBot.coe_le_coe.mpr (Int.natCast_nonneg _)
  have hW_ne : W_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  let W := ↥W_fin
  have : Nonempty W := ⟨⟨hW_ne.choose, hW_ne.choose_spec⟩⟩
  let φ : W → V := fun r ↦ xDom r.1
  have hφ : Function.Injective φ := fun _ _ heq ↦ Subtype.ext (hxDom_inj heq)
  have hφ_notZ : ∀ r : W, φ r ∉ Z := fun r ↦ (Finset.mem_filter.mp r.2).2
  let b : ↥Z → Fin q → ℝ := fun z j ↦ (u j z.1 : ℝ) - (γ₀ z.1 : ℝ)
  let f : W → Fin q → ℝ := fun r j ↦ (u j (φ r) : ℝ) - (cap (φ r) : ℝ)
  have hf_nonpos : ∀ (s : W) (j : Fin q), s.1 ≠ j → f s j ≤ 0 := fun s j hsj ↦
    sub_nonpos.mpr (Nat.cast_le.mpr (hcap_dom j s.1 hsj.symm))
  let Γ : LowerSet (Finset W) :=
    { carrier := {T : Finset W | ¬ ∃ w : Fin q → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ z, ∑ j, w j * b z j ≤ 0) ∧ (∀ r ∉ T, ∑ j, w j * f r j ≤ 0)}
      lower' := fun _ _ hST hT ⟨w, hw0, hw1, hwb, hwf⟩ ↦
        hT ⟨w, hw0, hw1, hwb, fun r hr ↦ hwf r fun hrS ↦ hr (hST hrS)⟩ }
  have hmemΓ : ∀ T : Finset W, T ∈ Γ ↔ ¬ ∃ w : Fin q → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ z, ∑ j, w j * b z j ≤ 0) ∧ (∀ r ∉ T, ∑ j, w j * f r j ≤ 0) := fun _ ↦ Iff.rfl
  have hw_imp_γ₀ : ∀ w : Fin q → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      (∀ z, ∑ j, w j * b z j ≤ 0) →
      ∀ v : V, (v ∈ Z ∨ ∀ r : W, φ r = v → ∑ j, w j * f r j ≤ 0) →
      ∑ j, w j * (u j v : ℝ) ≤ (γ₀ v : ℝ) := fun w hw0 hw1 hwb v hv ↦ by
    by_cases hvZ : v ∈ Z
    · have hle := hwb ⟨v, hvZ⟩
      have heq : ∑ j, w j * b ⟨v, hvZ⟩ j = (∑ j, w j * (u j v : ℝ)) - (γ₀ v : ℝ) := by
        simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      linarith
    · rw [hγ₀_off v hvZ]
      by_cases hv_dom : ∃ i : Fin q, xDom i = v
      · obtain ⟨i, rfl⟩ := hv_dom
        have hiW : i ∈ W_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvZ⟩
        have hfr := (hv.resolve_left hvZ) ⟨i, hiW⟩ rfl
        have heq : ∑ j, w j * f ⟨i, hiW⟩ j =
            (∑ j, w j * (u j (xDom i) : ℝ)) - (cap (xDom i) : ℝ) := by
          simp only [f, φ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        linarith
      · calc ∑ j, w j * (u j v : ℝ) ≤ ∑ j, w j * (cap v : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (hcap_off j v fun i hi ↦ hv_dom ⟨i, hi⟩)) (hw0 j)
          _ = (cap v : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
  have h_empty_Γ : (∅ : Finset W) ∈ Γ := by
    rw [hmemΓ]; rintro ⟨w, hw0, hw1, hwb, hwf⟩; apply hnot_mem
    exact monomial_mem_integralClosureIdeal_of_simplex_weights hI eG u hu w hw0 hw1 fun v ↦
      hw_imp_γ₀ w hw0 hw1 hwb v (Or.inr fun r _ ↦ hwf r (Finset.notMem_empty r))
  have hid_complex : colonPlusIdeal I γ₀ Z = idealOfComplex V k Z φ Γ := by
    refine ((isMonomialIdeal_colonPlusIdeal hI γ₀ Z).ext_iff
      (isMonomialIdeal_idealOfComplex V k Z φ Γ)).mpr fun β ↦ ?_
    rw [monomial_one_mem_colonPlusIdeal_iff hI, monomial_one_mem_idealOfComplex_iff Z φ hφ]
    by_cases hβZ : ∃ z ∈ Z, 1 ≤ β z
    · simp [hβZ]
    have hβZ0 : ∀ z ∈ Z, β z = 0 := fun z hz ↦ Nat.eq_zero_of_not_pos fun hp ↦ hβZ ⟨z, hz, hp⟩
    simp only [hβZ, false_or, or_false, hmemΓ, not_not]
    let S := Finset.univ.filter fun r : W ↦ 1 ≤ β (φ r)
    refine ⟨fun hmem ↦ ?_, fun ⟨w, hw0, hw1, hwb, hwf⟩ ↦ ?_⟩
    · obtain ⟨w, hw0, hw1, hwle⟩ :=
        exists_simplex_weights_of_monomial_mem_integralClosureIdeal hI eG u hu hmem
      refine ⟨w, hw0, hw1, fun z ↦ ?_, fun r hrS ↦ ?_⟩
      · have heq : ∑ j, w j * b z j = (∑ j, w j * (u j z.1 : ℝ)) - (γ₀ z.1 : ℝ) := by
          simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        have hle := hwle z.1; simp only [Finsupp.add_apply, hβZ0 z.1 z.2, add_zero] at hle; linarith
      · have hβr : β (φ r) = 0 :=
          Nat.eq_zero_of_not_pos fun hp ↦ hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩)
        have heq : ∑ j, w j * f r j = (∑ j, w j * (u j (φ r) : ℝ)) - (cap (φ r) : ℝ) := by
          simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        have hle := hwle (φ r)
        simp only [Finsupp.add_apply, hγ₀_off (φ r) (hφ_notZ r), hβr, add_zero] at hle; linarith
    · refine monomial_mem_integralClosureIdeal_of_simplex_weights hI eG u hu w hw0 hw1 fun v ↦ ?_
      by_cases hvS : ∃ r ∈ S, φ r = v
      · obtain ⟨r, hrS, rfl⟩ := hvS
        have h1 : 1 ≤ β (φ r) := (Finset.mem_filter.mp hrS).2
        calc ∑ j, w j * (u j (φ r) : ℝ) ≤ ∑ j, w j * ((cap (φ r) + 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (if hjr :
                j = r.1 then hjr ▸ hcap_dom_succ r.1 else
                (hcap_dom j r.1 hjr).trans (Nat.le_succ _))) (hw0 j)
          _ = (cap (φ r) + 1 : ℕ) := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ((γ₀ + β) (φ r) : ℝ) := by exact_mod_cast (show cap (φ r) + 1 ≤ (γ₀ + β) (φ r) by
              rw [Finsupp.add_apply, hγ₀_off (φ r) (hφ_notZ r)]; omega)
      · exact (hw_imp_γ₀ w hw0 hw1 hwb v (Or.inr fun r hr ↦ hwf r fun hrS ↦ hvS ⟨r, hrS, hr⟩)).trans
          (Nat.cast_le.mpr (by simp))
  let sumLin : (↥Z → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ z : ↥Z, v z
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let W₀ : Submodule ℝ (↥Z → ℝ) := LinearMap.ker sumLin
  have hcard_pos : 0 < Z.card := Finset.Nonempty.card_pos hZ_ne
  have hfin_le : Module.finrank ℝ W₀ ≤ Z.card - 1 := by
    obtain ⟨z₀, hz₀⟩ := hZ_ne
    have hsurj : Function.Surjective sumLin := fun r ↦ ⟨Pi.single ⟨z₀, hz₀⟩ r, by simp [sumLin]⟩
    have hrange : Module.finrank ℝ ↥(LinearMap.range sumLin) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hker := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hker
    change 1 + Module.finrank ℝ W₀ = Z.card at hker; omega
  let lam₀ : ↥Z → ℝ := fun _ ↦ 1 / (Z.card : ℝ)
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hlam₀_pos : ∀ z : ↥Z, 0 < lam₀ z := fun _ ↦ one_div_pos.mpr hZ_pos
  have hlam₀_sum : ∑ z : ↥Z, lam₀ z = 1 := by simp [lam₀, mul_inv_cancel₀ hZ_pos.ne']
  let Λ₀ : Set W₀ := {v : W₀ | ∀ z : ↥Z, 0 < lam₀ z + v.1 z}
  have hΛ₀_ne : Λ₀.Nonempty := ⟨0, fun z ↦ by simp [hlam₀_pos z]⟩
  have hΛ₀_bdd : Bornology.IsBounded Λ₀ := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : W₀)).mpr ⟨1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro z
    have hpos : ∀ y : ↥Z, 0 < lam₀ y + v.1 y := hv
    have hle1 := Finset.single_le_sum (fun y _ ↦ (hpos y).le) (Finset.mem_univ z)
    have hsum1 : ∑ y : ↥Z, (lam₀ y + v.1 y) = 1 := by
      rw [Finset.sum_add_distrib, hlam₀_sum, show ∑ y : ↥Z, v.1 y = 0 from LinearMap.mem_ker.mp v.2,
        add_zero]
    have hlam₀_le1 :=
      (Finset.single_le_sum (f := lam₀) (fun y _ ↦ (hlam₀_pos y).le) (Finset.mem_univ z)).trans_eq
        hlam₀_sum
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hpos z, hlam₀_le1], by linarith [hpos z, hle1, hsum1, hlam₀_pos z]⟩
  have haff : ∀ (v₁ v₂ : W₀) (t₁ t₂ : ℝ), t₁ + t₂ = 1 → ∀ z : ↥Z,
      lam₀ z + (t₁ • v₁ + t₂ • v₂).1 z = t₁ * (lam₀ z + v₁.1 z) + t₂ * (lam₀ z + v₂.1 z) := by
    intro v₁ v₂ t₁ t₂ hsum z
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    calc lam₀ z + (t₁ * v₁.1 z + t₂ * v₂.1 z) = (t₁ + t₂) * lam₀ z + (t₁ * v₁.1 z + t₂ * v₂.1 z) :=
          by rw [hsum, one_mul]
      _ = t₁ * (lam₀ z + v₁.1 z) + t₂ * (lam₀ z + v₂.1 z) := by ring
  have hcomb_pos : ∀ {a b t₁ t₂ : ℝ}, 0 < a → 0 < b → 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 →
      0 < t₁ * a + t₂ * b := fun ha hb ht₁ ht₂ hsum ↦ by
    rcases lt_or_eq_of_le ht₁ with ht₁' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ht₁' ha) (mul_nonneg ht₂ hb.le)
    · simp only [zero_add] at hsum; simpa [hsum] using hb
  have hΛ₀_conv : Convex ℝ Λ₀ := fun v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ hsum z ↦ by
    change 0 < lam₀ z + (t₁ • v₁ + t₂ • v₂).1 z; rw [haff v₁ v₂ t₁ t₂ hsum z]
    exact hcomb_pos (hv₁ z) (hv₂ z) ht₁ ht₂ hsum
  have hΛ₀_open : IsOpen Λ₀ := by
    rw [show Λ₀ = ⋂ z : ↥Z, (fun v : W₀ ↦ lam₀ z + v.1 z) ⁻¹' Set.Ioi 0 by ext v; simp [Λ₀]]
    exact isOpen_iInter_of_finite fun z ↦
      isOpen_Ioi.preimage (continuous_const.add ((continuous_apply z).comp continuous_subtype_val))
  let U₀ : W → Set W₀ := fun r ↦
    {v ∈ Λ₀ | ∃ ν : W → ℝ, (∀ s, 0 ≤ ν s) ∧ ν r = 0 ∧
      ∀ j, 0 < ∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν s * f s j}
  have hU₀ : ∀ r : W, U₀ r ⊆ Λ₀ ∧ Convex ℝ (U₀ r) ∧ IsOpen (U₀ r) := fun r ↦ by
    refine ⟨fun _ hv ↦ hv.1, ?_, ?_⟩
    · rintro v₁ ⟨hv₁Λ, ν₁, hν₁0, hν₁r, h1⟩ v₂ ⟨hv₂Λ, ν₂, hν₂0, hν₂r, h2⟩ t₁ t₂ ht₁ ht₂ hsum
      refine ⟨hΛ₀_conv hv₁Λ hv₂Λ ht₁ ht₂ hsum, fun s ↦ t₁ * ν₁ s + t₂ * ν₂ s,
        fun s ↦ add_nonneg (mul_nonneg ht₁ (hν₁0 s)) (mul_nonneg ht₂ (hν₂0 s)),
        by simp [hν₁r, hν₂r], fun j ↦ ?_⟩
      have heq : (∑ z : ↥Z, (lam₀ z + (t₁ • v₁ + t₂ • v₂).1 z) * b z j) +
          (∑ s : W, (t₁ * ν₁ s + t₂ * ν₂ s) * f s j) =
          t₁ * (∑ z : ↥Z, (lam₀ z + v₁.1 z) * b z j + ∑ s : W, ν₁ s * f s j) +
          t₂ * (∑ z : ↥Z, (lam₀ z + v₂.1 z) * b z j + ∑ s : W, ν₂ s * f s j) := by
        simp_rw [haff v₁ v₂ t₁ t₂ hsum]
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [heq]; exact hcomb_pos (h1 j) (h2 j) ht₁ ht₂ hsum
    · let posNu := {ν : W → ℝ // (∀ s, 0 ≤ ν s) ∧ ν r = 0}
      have heq : U₀ r = Λ₀ ∩ ⋃ (ν : posNu), ⋂ (j : Fin q),
          (fun v : W₀ ↦ ∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν.1 s * f s j) ⁻¹'
            Set.Ioi 0 := by
        ext v; simp only [U₀, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
          Set.mem_preimage, Set.mem_Ioi, Subtype.exists, posNu]
        exact ⟨fun ⟨a, ν, h0, hr, hj⟩ ↦ ⟨a, ν, ⟨h0, hr⟩, hj⟩,
          fun ⟨a, ν, ⟨h0, hr⟩, hj⟩ ↦ ⟨a, ν, h0, hr, hj⟩⟩
      rw [heq]; refine hΛ₀_open.inter (isOpen_iUnion fun ν ↦ isOpen_iInter_of_finite fun j ↦ ?_)
      let ℓj : W₀ →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ ∑ z : ↥Z, v.1 z * b z j
          map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
      have heq_fn : (fun v : W₀ ↦ ∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν.1 s * f s j) =
          fun v ↦ ℓj v + (∑ z : ↥Z, lam₀ z * b z j + ∑ s : W, ν.1 s * f s j) := by
        ext v; simp [ℓj, add_mul, Finset.sum_add_distrib]; ring
      rw [heq_fn]
      exact isOpen_Ioi.preimage (ℓj.continuous_of_finiteDimensional.add continuous_const)
  have hΓ_eq_nerve : Γ = nerveComplex Λ₀ U₀ := by
    have : Nonempty ↥Z := hZ_ne.to_subtype
    refine SetLike.ext fun T ↦ ?_
    rw [hmemΓ, mem_nerveComplex_iff]
    by_cases hT : T = ∅
    · subst hT; obtain ⟨v₀, hv₀⟩ := hΛ₀_ne
      exact ⟨fun _ ↦ ⟨v₀, hv₀, fun _ hr ↦ False.elim (Finset.notMem_empty _ hr)⟩,
        fun _ ↦ h_empty_Γ⟩
    have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    refine ⟨fun hTΓ ↦ ?_, fun ⟨v, hvΛ, hvT⟩ ⟨w, hw0, hw1, hwb, hwf⟩ ↦ ?_⟩
    · obtain ⟨lam, ν, hlam_pos, hlam_sum, hν0, hνT, hineq⟩ :=
        farkas_dual_simplex_step Subtype.val Subtype.val_injective b f T hT_ne hf_nonpos hTΓ
      have hv_ker : (fun z : ↥Z ↦ lam z - lam₀ z) ∈ W₀ := by
        change ∑ z : ↥Z, (lam z - lam₀ z) = 0
        rw [Finset.sum_sub_distrib, hlam_sum, hlam₀_sum, sub_self]
      exact ⟨⟨fun z ↦ lam z - lam₀ z, hv_ker⟩, fun z ↦ by simpa using hlam_pos z,
        fun r hrT ↦ ⟨fun z ↦ by simpa using hlam_pos z, ν, hν0, hνT r hrT,
          fun j ↦ by simpa only [add_sub_cancel] using hineq j⟩⟩
    · choose ν_r hν_r0 hν_rr hν_rj using fun r (hr : r ∈ T) ↦ (hvT r hr).2
      let ν : W → ℝ := fun s ↦ T.inf' hT_ne fun r ↦ if hr : r ∈ T then ν_r r hr s else 0
      have hν0 : ∀ s, 0 ≤ ν s := fun s ↦
        (Finset.le_inf'_iff hT_ne _).mpr fun r hr ↦ by simpa [hr] using hν_r0 r hr s
      have hνT : ∀ s ∈ T, ν s = 0 := fun s hsT ↦ le_antisymm
        ((Finset.inf'_le _ hsT).trans (by simp [hsT, hν_rr s hsT])) (hν0 s)
      have hν_strict : ∀ j : Fin q,
          0 < ∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν s * f s j := fun j ↦ by
        by_cases hjW : j ∈ W_fin
        · let s₀ : W := ⟨j, hjW⟩
          obtain ⟨r₁, hr₁T, hr₁_min⟩ := Finset.exists_mem_eq_inf' hT_ne
            fun r ↦ if hr : r ∈ T then ν_r r hr s₀ else 0
          have hsum_le : ∑ s : W, ν_r r₁ hr₁T s * f s j ≤ ∑ s : W, ν s * f s j :=
            Finset.sum_le_sum fun s _ ↦ by
              by_cases hss₀ : s = s₀
              · subst hss₀
                rw [show ν s₀ = ν_r r₁ hr₁T s₀ by simpa [ν, hr₁T] using hr₁_min]
              · exact mul_le_mul_of_nonpos_right ((Finset.inf'_le _ hr₁T).trans (by simp [hr₁T]))
                  (hf_nonpos s j fun hne ↦ hss₀ (Subtype.ext hne))
          exact lt_of_lt_of_le (hν_rj r₁ hr₁T j) (by linarith)
        · obtain ⟨r₀, hr₀T⟩ := hT_ne
          have hsum_le : ∑ s : W, ν_r r₀ hr₀T s * f s j ≤ ∑ s : W, ν s * f s j :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonpos_right
              ((Finset.inf'_le _ hr₀T).trans (by simp [hr₀T]))
              (hf_nonpos s j fun hne ↦ hjW (hne ▸ s.2))
          exact lt_of_lt_of_le (hν_rj r₀ hr₀T j) (by linarith)
      have huniv_ne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨hW_ne.choose, Finset.mem_univ _⟩
      let minTerm := Finset.univ.inf' huniv_ne fun j : Fin q ↦
        ∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν s * f s j
      have hpos_sum : 0 < ∑ j : Fin q,
          w j * (∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν s * f s j) := calc
        0 < minTerm := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hν_strict j
        _ = ∑ j : Fin q, w j * minTerm := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) (hw0 j)
      have hrew : (∑ j : Fin q,
            w j * (∑ z : ↥Z, (lam₀ z + v.1 z) * b z j + ∑ s : W, ν s * f s j)) =
          (∑ z : ↥Z, (lam₀ z + v.1 z) * ∑ j : Fin q, w j * b z j) +
            ∑ s : W, ν s * ∑ j : Fin q, w j * f s j := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_ <;> rw [Finset.sum_comm] <;>
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hle0 : (∑ z : ↥Z, (lam₀ z + v.1 z) * ∑ j : Fin q, w j * b z j) +
          ∑ s : W, ν s * ∑ j : Fin q, w j * f s j ≤ 0 :=
        add_nonpos (Finset.sum_nonpos fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos (hvΛ z).le (hwb z))
          (Finset.sum_nonpos fun s _ ↦ if hsT : s ∈ T then by simp [hνT s hsT]
            else mul_nonpos_of_nonneg_of_nonpos (hν0 s) (hwf s hsT))
      linarith
  have hnerve := polyReg_idealOfComplex_nerve_le (k := k) Z φ hφ (Z.card - 1) W₀ hfin_le Λ₀ U₀
    hΛ₀_ne hΛ₀_bdd hΛ₀_conv hΛ₀_open hU₀
  rw [polyReg_of_ideal_eq (show colonPlusIdeal I γ₀ Z =
      idealOfComplex V k Z φ (nerveComplex Λ₀ U₀) by rw [hid_complex, hΓ_eq_nerve])
    (isHomogeneous_colonPlusIdeal hI γ₀ Z)
    (isHomogeneous_idealOfComplex V k Z φ (nerveComplex Λ₀ U₀))]
  exact hnerve.trans (WithBot.coe_le_coe.mpr (by omega))

/-- Castelnuovo–Mumford regularity upper bound for the integral closure of any dominant monomial
ideal `I`: `reg (k[V] / Ī) ≤ deg (lcm G(I)) - |G(I)|`. -/
theorem polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal
    {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hdom : IsDominantMonomialIdeal I) :
    TauCeti.polyReg
      (TauCeti.quotientIdealObj V k I.integralClosureIdeal
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          hdom.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal)) ≤
      (((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) -
        ((MvPolynomial.minimalMonomialFinset I).card : ℤ)) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hbot : I = ⊥
  · subst hbot
    have hmin_empty : MvPolynomial.minimalMonomialFinset (⊥ : Ideal (MvPolynomial V k)) = ∅ := by
      ext α; simp only [MvPolynomial.mem_minimalMonomialFinset_iff,
        MvPolynomial.mem_minimalMonomialExponents_iff, Finset.notMem_empty, iff_false]
      intro hmin; have hmem := hmin.prop; rw [MvPolynomial.monomialUpperSet_bot] at hmem
      exact UpperSet.notMem_top hmem
    have hIC_bot : (⊥ : Ideal (MvPolynomial V k)).integralClosureIdeal = ⊥ := le_antisymm
      ((Ideal.integralClosureIdeal_le_radical ⊥).trans Ideal.isRadical_bot.radical.le) bot_le
    rw [hmin_empty, monomialLcm_empty, Finset.card_empty]
    simp only [Finsupp.degree_eq_weight_one, map_zero, Nat.cast_zero, sub_self]
    rw [polyReg_quotientIdealObj_eq_zero_of_eq_bot hIC_bot
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        hdom.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal)]
    rfl
  let G := MvPolynomial.minimalMonomialFinset I
  have hG_ne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hG_empty ↦ hbot <| by
    rw [hdom.isMonomialIdeal.eq_span_minimalMonomialFinset]
    change Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' (G : Set (V →₀ ℕ))) =
      ⊥
    rw [hG_empty, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  let q : ℕ := G.card
  let eG : G ≃ Fin q := G.equivFin
  let u : Fin q → V →₀ ℕ := fun j ↦ (eG.symm j).1
  have hu_inj : Function.Injective u := fun i j hij ↦ eG.symm.injective (Subtype.ext hij)
  have hx_exists : ∀ j : Fin q,
      ∃ v ∈ (u j).support, ∀ w ∈ (G : Set (V →₀ ℕ)), w ≠ u j → w v < u j v := fun j ↦
    (isDominantMonomialIdeal_iff_minimalMonomialFinset.mp hdom).2 (u j) (eG.symm j).2
  let xDom : Fin q → V := fun j ↦ (hx_exists j).choose
  have hxDom_pos : ∀ j : Fin q, 1 ≤ u j (xDom j) := fun j ↦
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hx_exists j).choose_spec.1)
  have hxDom_lt : ∀ i j : Fin q, i ≠ j → u i (xDom j) < u j (xDom j) := fun i j hij ↦
    (hx_exists j).choose_spec.2 (u i) (eG.symm i).2 (hu_inj.ne hij)
  have hxDom_inj : Function.Injective xDom := fun i j hij ↦ by
    by_contra hne
    have h1 := hxDom_lt i j hne; have h2 := hxDom_lt j i (Ne.symm hne); rw [← hij] at h1; omega
  let L : V →₀ ℕ := monomialLcm G
  have hL_dom : ∀ j : Fin q, L (xDom j) = u j (xDom j) := fun j ↦ by
    rw [show L (xDom j) = G.sup (· (xDom j)) from monomialLcm_apply G (xDom j)]
    exact le_antisymm (Finset.sup_le fun w hw ↦ if h : w = u j then h ▸ le_rfl else
      ((hx_exists j).choose_spec.2 w hw h).le)
      (Finset.le_sup (f := fun α : V →₀ ℕ ↦ α (xDom j)) (eG.symm j).2)
  let Sdom : V →₀ ℕ := ∑ j : Fin q, Finsupp.single (xDom j) 1
  have hSdom_dom : ∀ j : Fin q, Sdom (xDom j) = 1 := fun j ↦ by
    rw [show Sdom (xDom j) = ∑ r, (Finsupp.single (xDom r) 1 : V →₀ ℕ) (xDom j) from
      map_sum (Finsupp.lapply (xDom j) : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ _]
    simp [Finsupp.single_apply, hxDom_inj.eq_iff]
  have hSdom_off : ∀ v : V, (∀ i : Fin q, xDom i ≠ v) → Sdom v = 0 := fun v hv ↦ by
    rw [show Sdom v = ∑ r, (Finsupp.single (xDom r) 1 : V →₀ ℕ) v from
      map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ _]
    exact Finset.sum_eq_zero fun r _ ↦ Finsupp.single_eq_of_ne (hv r).symm
  have hSdom_le : Sdom ≤ L := fun v ↦ by
    by_cases hv : ∃ j : Fin q, xDom j = v
    · obtain ⟨j, rfl⟩ := hv; rw [hSdom_dom j, hL_dom j]; exact hxDom_pos j
    · rw [hSdom_off v fun j hj ↦ hv ⟨j, hj⟩]; exact Nat.zero_le _
  let cap : V →₀ ℕ := L - Sdom
  have hcap_add : cap + Sdom = L := tsub_add_cancel_of_le hSdom_le
  have hSdom_deg : Sdom.degree = q := by
    dsimp only [Sdom]; rw [Finsupp.degree_eq_weight_one, map_sum]
    simp [← Finsupp.degree_eq_weight_one, Finsupp.degree_single]
  have hcap_deg : (cap.degree : ℤ) = (L.degree : ℤ) - (q : ℤ) := by
    have hdeg_sum : cap.degree + Sdom.degree = L.degree := by
      simpa [Finsupp.degree_eq_sum, Finsupp.add_apply, Finset.sum_add_distrib] using
        congrArg Finsupp.degree hcap_add
    omega
  have hcap_dom : ∀ i j : Fin q, i ≠ j → u i (xDom j) ≤ cap (xDom j) := fun i j hij ↦ by
    have hlt := hxDom_lt i j hij; have hL := hL_dom j; have hS := hSdom_dom j
    have hcap_j : cap (xDom j) = L (xDom j) - Sdom (xDom j) := rfl; omega
  have hcap_dom_succ : ∀ j : Fin q, u j (xDom j) ≤ cap (xDom j) + 1 := fun j ↦ by
    have hL := hL_dom j; have hS := hSdom_dom j
    have hcap_j : cap (xDom j) = L (xDom j) - Sdom (xDom j) := rfl; omega
  have hcap_off : ∀ (j : Fin q) (v : V), (∀ i : Fin q, xDom i ≠ v) → u j v ≤ cap v :=
    fun j v hv ↦ by
      have hS0 := hSdom_off v hv; have hcap_v : cap v = L v - Sdom v := rfl
      have hu_L : u j v ≤ L v := (le_monomialLcm (eG.symm j).2) v; omega
  have hstage1 := polyReg_colonPlusIdeal_stage1 hdom.isMonomialIdeal cap (fun γ₀ Z hγ₀ hZ hγ₀_off ↦
    by
      have hcard_le : (Z.card : ℤ) ≤ (cap.degree : ℤ) - (γ₀.degree : ℤ) := by
        have h1 : Z.card ≤ ∑ v ∈ Z, (cap v - γ₀ v) := calc
          Z.card = ∑ _ ∈ Z, 1 := by simp
          _ ≤ ∑ v ∈ Z, (cap v - γ₀ v) := Finset.sum_le_sum fun z hz ↦ Nat.sub_pos_of_lt (hZ z hz)
        have h2 : ∑ v : V, (cap v - γ₀ v) + γ₀.degree = cap.degree := by
          simp only [Finsupp.degree_eq_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ tsub_add_cancel_of_le (hγ₀ v)
        have h3 := Finset.sum_le_sum_of_subset (f := fun v ↦ cap v - γ₀ v) (Finset.subset_univ Z)
        have h4 := Finsupp.degree_mono hγ₀; omega
      by_cases hZe : Z = ∅
      · subst hZe
        exact (polyReg_colonPlusIdeal_boundary_Z_empty hdom.isMonomialIdeal eG u (fun _ ↦ rfl)
          xDom cap hcap_dom hcap_dom_succ hcap_off γ₀ hγ₀_off).trans
          (WithBot.coe_le_coe.mpr (by simpa using hcard_le))
      · exact (polyReg_colonPlusIdeal_boundary_Z_nonempty hdom.isMonomialIdeal eG u (fun _ ↦ rfl)
          xDom hxDom_inj cap hcap_dom hcap_dom_succ hcap_off γ₀ Z
          (Finset.nonempty_iff_ne_empty.mpr hZe) hγ₀_off).trans
          (WithBot.coe_le_coe.mpr hcard_le)) 0 ∅ (bot_le : (0 : V →₀ ℕ) ≤ cap)
    (fun z hz ↦ False.elim (Finset.notMem_empty z hz))
  rw [polyReg_of_ideal_eq (colonPlusIdeal_zero_empty I)
    (isHomogeneous_colonPlusIdeal hdom.isMonomialIdeal 0 ∅)
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      hdom.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal)] at hstage1
  simpa [show (0 : V →₀ ℕ).degree = 0 by simp [Finsupp.degree_eq_sum], hcap_deg] using hstage1

end DominantRegularity

end Papers.arxiv_2606_08009
