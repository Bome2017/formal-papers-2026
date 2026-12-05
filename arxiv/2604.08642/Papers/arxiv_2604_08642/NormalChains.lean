module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2604_08642.GaloisFoundations

/-!
# Nested Chains of Normal Field Extensions and Solvability

Formalization of nested chains of finite normal field extensions and their associated chains of
Galois subgroups from Askold Khovanskii's "A necessary condition for solvability by radicals"
(`arXiv:2604.08642`).

## Main declarations
- `Papers.arxiv_2604_08642.NestedNormalExt`: increasing chains
  `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n` of intermediate fields of `L / K` in which each `E_{i+1}` is
  finite normal over `K`, together with `NestedNormalExt.top`,
  `NestedNormalExt.isNormalExt_field`, `NestedNormalExt.isNormalExt_top`,
  `NestedNormalExt.isNormalExt_step`, `NestedNormalExt.stepAlgebra`,
  `NestedNormalExt.isScalarTower_step`, and `NestedNormalExt.subIntermediateField`.
- `Papers.arxiv_2604_08642.associatedSubgroup`: the decreasing chain
  `G = G_0 ≥ G_1 ≥ ... ≥ G_n = ⊥` of subgroups of `C.top ≃ₐ[K] C.top` fixing `E_i` pointwise,
  with `mem_associatedSubgroup_iff`, `associatedSubgroup_zero`, `associatedSubgroup_last`, and
  `associatedSubgroup_antitone`.
- `Papers.arxiv_2604_08642.associatedSubgroup_normal_step` and
  `Papers.arxiv_2604_08642.associatedQuotientMulEquiv`: normality of each step `G_{i+1} ≤ G_i`
  and natural quotient isomorphism `G_i ⧸ G_{i+1} ≃* (E_{i+1} ≃ₐ[E_i] E_{i+1})`.
- `Papers.arxiv_2604_08642.isSolvable_top_of_isMulCommutative_step`: commutativity of every step
  Galois group `E_{i+1} ≃ₐ[E_i] E_{i+1}` implies solvability of `C.top ≃ₐ[K] C.top`.

## Source correspondence
Formalizes the nested normal extension section of `Some_results_of_Galois_theory.tex`
(`arXiv:2604.08642`), covering:
- Nested chains of finite normal extensions `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n`;
- Associated decreasing chains of fixing subgroups `G = G_0 ≥ G_1 ≥ ... ≥ G_n = ⊥`;
- Normality of `G_{i+1}` in `G_i` and the quotient isomorphism
  `G_i ⧸ G_{i+1} ≃* G(E_{i+1}, E_i)`;
- Solvability of `G(E_n, K)` when each step Galois group `G(E_{i+1}, E_i)` is commutative.

## Formalization Notes
None.
-/

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Private helpers for transferring normality and Galois groups along isomorphisms -/

private theorem isNormalExt_of_eq_bot {K L : Type*} [Field K] [Field L] [Algebra K L]
    {B : IntermediateField K L} (hB : B = ⊥) : IsNormalExt K B := by
  rw [isNormalExt_def]
  have hfin : FiniteDimensional K B :=
    (IntermediateField.equivOfEq hB.symm).toLinearEquiv.finiteDimensional
  refine ⟨hfin, X, Polynomial.separable_X, ?_⟩
  refine ⟨by rw [Polynomial.map_X]; exact Splits.X, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : (x : L) ∈ (⊥ : IntermediateField K L) := hB ▸ x.2
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hx
  have hxk : algebraMap K B k = x := Subtype.ext hk
  rw [← hxk]
  exact Subalgebra.algebraMap_mem _ k

private theorem ringEquiv_symm_comm {R₁ S₁ R₂ S₂ : Type*} [Field R₁] [Field S₁] [Algebra R₁ S₁]
    [Field R₂] [Field S₂] [Algebra R₂ S₂] (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hcomm : ∀ r : R₁, eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r)) (r₂ : R₂) :
    eS.symm (algebraMap R₂ S₂ r₂) = algebraMap R₁ S₁ (eR.symm r₂) := by
  apply eS.injective
  rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]

private def galoisGroupCongr {R₁ S₁ R₂ S₂ : Type*} [Field R₁] [Field S₁] [Algebra R₁ S₁]
    [Field R₂] [Field S₂] [Algebra R₂ S₂] (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hcomm : ∀ r : R₁, eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r)) :
    (S₁ ≃ₐ[R₁] S₁) ≃* (S₂ ≃ₐ[R₂] S₂) where
  toFun σ :=
    { eS.symm.trans (σ.toRingEquiv.trans eS) with
      commutes' := fun r₂ ↦ by
        change eS (σ (eS.symm (algebraMap R₂ S₂ r₂))) = algebraMap R₂ S₂ r₂
        rw [ringEquiv_symm_comm eR eS hcomm r₂, σ.commutes, hcomm, eR.apply_symm_apply] }
  invFun τ :=
    { eS.trans (τ.toRingEquiv.trans eS.symm) with
      commutes' := fun r₁ ↦ by
        change eS.symm (τ (eS (algebraMap R₁ S₁ r₁))) = algebraMap R₁ S₁ r₁
        rw [hcomm, τ.commutes, ringEquiv_symm_comm eR eS hcomm, eR.symm_apply_apply] }
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; simp

private theorem isNormalExt_of_ringEquiv {R₁ S₁ R₂ S₂ : Type*} [Field R₁] [Field S₁]
    [Algebra R₁ S₁] [Field R₂] [Field S₂] [Algebra R₂ S₂]
    (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hcomm : ∀ r : R₁, eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r))
    (h₁ : IsNormalExt R₁ S₁) : IsNormalExt R₂ S₂ := by
  classical
  rw [isNormalExt_def] at h₁ ⊢
  obtain ⟨hfin₁, P, hP_sep, hP_split⟩ := h₁
  have hfin₂ : FiniteDimensional R₂ S₂ := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₁) (M := S₁)
    refine ⟨⟨s.image eS, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
    have hx : eS.symm y ∈ Submodule.span R₁ (s : Set S₁) := hs ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, _, hf⟩ := hx
    have hy : y = ∑ a ∈ s, eR (f a) • eS a := by
      calc
        y = eS (eS.symm y) := (eS.apply_symm_apply y).symm
        _ = eS (∑ a ∈ s, algebraMap R₁ S₁ (f a) * a) := by
          simp only [Algebra.smul_def] at hf
          rw [hf]
        _ = ∑ a ∈ s, eS (algebraMap R₁ S₁ (f a)) * eS a := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ map_mul eS _ _
        _ = ∑ a ∈ s, eR (f a) • eS a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hcomm, Algebra.smul_def]
    rw [hy]
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eS ha))
  refine ⟨hfin₂, P.map eR.toRingHom, hP_sep.map, ?_⟩
  have hcomp : (algebraMap R₂ S₂).comp eR.toRingHom = eS.toRingHom.comp (algebraMap R₁ S₁) :=
    RingHom.ext fun r ↦ (hcomm r).symm
  have hQ_ne : P.map eR.toRingHom ≠ 0 := Polynomial.map_ne_zero hP_sep.ne_zero
  have hP_ne : P ≠ 0 := hP_sep.ne_zero
  have hadj_mem : ∀ x ∈ Algebra.adjoin R₁ (P.rootSet S₁),
      eS x ∈ Algebra.adjoin R₂ ((P.map eR.toRingHom).rootSet S₂) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem r hr =>
      refine Algebra.subset_adjoin ?_
      rw [Polynomial.mem_rootSet_of_ne hP_ne] at hr
      have h0 : eS.toRingHom (Polynomial.eval₂ (algebraMap R₁ S₁) r P) = 0 := by
        rw [← Polynomial.aeval_def, hr, map_zero]
      rw [Polynomial.hom_eval₂] at h0
      rw [Polynomial.mem_rootSet_of_ne hQ_ne, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact h0
    | algebraMap r =>
      rw [hcomm]
      exact Subalgebra.algebraMap_mem _ (eR r)
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ ih₁ ih₂
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ ih₁ ih₂
  refine ⟨?_, eq_top_iff.mpr fun y _ ↦ ?_⟩
  · rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    exact hP_split.splits.map eS.toRingHom
  · rw [← eS.apply_symm_apply y]
    exact hadj_mem (eS.symm y) (hP_split.adjoin_rootSet ▸ Algebra.mem_top)

/-! ### Nested chains of normal field extensions -/

@[expose] public section

/-- A nested set of normal extensions `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n` inside a field extension
`L / K`, where each positive stage `E_{i+1}` is a finite normal extension of `K`. -/
@[ext]
structure NestedNormalExt (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) where
  /-- The intermediate field `E_i` at index `i`. -/
  field : Fin (n + 1) → IntermediateField K L
  /-- The base condition `E_0 = ⊥` (`K` embedded in `L`). -/
  base_eq : field 0 = ⊥
  /-- Monotonicity `E_i ≤ E_j` for `i ≤ j`. -/
  monotone : Monotone field
  /-- Each positive step `E_{i+1}` is finite normal over `K`. -/
  normal_step : ∀ i : Fin n, IsNormalExt K (field i.succ)

/-- The top intermediate field `E_n` of a nested set of normal extensions `C`. -/
def NestedNormalExt.top {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) : IntermediateField K L :=
  C.field ⟨n, Nat.lt_succ_self n⟩

/-- Defining formula for `NestedNormalExt.top`. -/
theorem NestedNormalExt.top_def {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    C.top = C.field ⟨n, Nat.lt_succ_self n⟩ :=
  rfl

/-- The initial field `C.field 0` of a nested set of normal extensions is `⊥`. -/
@[simp]
theorem NestedNormalExt.field_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    C.field 0 = ⊥ :=
  C.base_eq

/-- Every stage `C.field i` (`0 ≤ i ≤ n`) of a nested set of normal extensions is finite normal
over the ground field `K`. -/
theorem NestedNormalExt.isNormalExt_field {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin (n + 1)) :
    IsNormalExt K (C.field i) := by
  refine Fin.cases ?_ (fun j ↦ C.normal_step j) i
  exact isNormalExt_of_eq_bot C.base_eq

/-- The top field `C.top` of a nested set of normal extensions is finite normal over `K`. -/
theorem NestedNormalExt.isNormalExt_top {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    IsNormalExt K C.top :=
  C.isNormalExt_field ⟨n, Nat.lt_succ_self n⟩

/-- The canonical `C.field i.castSucc`-algebra structure on `C.field i.succ` induced by the
inclusion `E_i ≤ E_{i+1}`. -/
@[reducible]
def NestedNormalExt.stepAlgebra {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    Algebra (C.field i.castSucc) (C.field i.succ) :=
  (IntermediateField.inclusion (C.monotone (Nat.le_succ i.val))).toRingHom.toAlgebra

/-- The scalar tower `K → C.field i.castSucc → C.field i.succ` for `C.stepAlgebra i`. -/
theorem NestedNormalExt.isScalarTower_step {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin n) :
    let _ := C.stepAlgebra i
    IsScalarTower K (C.field i.castSucc) (C.field i.succ) := by
  let _ := C.stepAlgebra i
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The copy of `C.field i` viewed as an intermediate field of `C.top / K`. -/
def NestedNormalExt.subIntermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin (n + 1)) :
    IntermediateField K C.top :=
  IntermediateField.restrict (C.monotone (Fin.is_le i))

/-- Membership in `C.subIntermediateField i` coincides with membership in `C.field i`. -/
@[simp]
theorem NestedNormalExt.mem_subIntermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin (n + 1)) (x : C.top) :
    x ∈ C.subIntermediateField i ↔ (x : L) ∈ C.field i :=
  IntermediateField.mem_restrict (C.monotone (Fin.is_le i)) x

/-! ### Associated decreasing chain of Galois subgroups -/

/-- The `i`-th subgroup `G_i` in the decreasing chain associated with `C`, consisting of all
`K`-automorphisms of `C.top` that fix `C.field i` pointwise. -/
def associatedSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin (n + 1)) :
    Subgroup (C.top ≃ₐ[K] C.top) :=
  (C.subIntermediateField i).fixingSubgroup

/-- An automorphism `g : C.top ≃ₐ[K] C.top` lies in `associatedSubgroup C i` if and only if
it fixes every element of `C.field i` pointwise. -/
@[simp]
theorem mem_associatedSubgroup_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin (n + 1)) (g : C.top ≃ₐ[K] C.top) :
    g ∈ associatedSubgroup C i ↔
      ∀ (x : L) (hx : x ∈ C.field i), (g ⟨x, C.monotone (Fin.is_le i) hx⟩ : L) = x := by
  rw [associatedSubgroup, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy : (⟨x, C.monotone (Fin.is_le i) hx⟩ : C.top) ∈ C.subIntermediateField i :=
      (C.mem_subIntermediateField i _).mpr hx
    exact congrArg Subtype.val (h ⟨x, C.monotone (Fin.is_le i) hx⟩ hy)
  · have hy' : (y : L) ∈ C.field i := (C.mem_subIntermediateField i y).mp hy
    exact Subtype.ext (h (y : L) hy')

/-- The initial associated subgroup `associatedSubgroup C 0` is the whole Galois group `⊤`. -/
@[simp]
theorem associatedSubgroup_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    associatedSubgroup C 0 = ⊤ := by
  ext g
  simp only [mem_associatedSubgroup_iff, Subgroup.mem_top, iff_true]
  intro x hx
  rw [C.base_eq, IntermediateField.mem_bot] at hx
  obtain ⟨k, rfl⟩ := hx
  exact congrArg Subtype.val (g.commutes k)

/-- The terminal associated subgroup `associatedSubgroup C ⟨n, Nat.lt_succ_self n⟩` is the
trivial subgroup `⊥`. -/
@[simp]
theorem associatedSubgroup_last {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    associatedSubgroup C ⟨n, Nat.lt_succ_self n⟩ = ⊥ := by
  ext g
  rw [mem_associatedSubgroup_iff, Subgroup.mem_bot, AlgEquiv.ext_iff]
  refine ⟨fun h y ↦ Subtype.ext (h (y : L) y.2), fun h x hx ↦ ?_⟩
  rw [h ⟨x, hx⟩, AlgEquiv.one_apply]

/-- The sequence `associatedSubgroup C` is antitone: `i ≤ j` implies
`associatedSubgroup C j ≤ associatedSubgroup C i`. -/
theorem associatedSubgroup_antitone {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) :
    Antitone (associatedSubgroup C) := by
  intro i j hij g hg
  rw [mem_associatedSubgroup_iff] at hg ⊢
  intro x hx
  exact hg x (C.monotone hij hx)

end

/-! ### Normal subgroup steps, quotient isomorphisms, and solvability -/

private theorem subIntermediateField_le_succ {K L : Type*} [Field K] [Field L]
    [Algebra K L] {n : ℕ} (C : NestedNormalExt K L n) (i : Fin n) :
    C.subIntermediateField i.castSucc ≤ C.subIntermediateField i.succ := by
  intro x hx
  rw [NestedNormalExt.mem_subIntermediateField] at hx ⊢
  exact C.monotone (Fin.castSucc_le_succ i) hx

private def stepBaseRingEquiv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    IntermediateField.restrict (C.monotone (Fin.castSucc_le_succ i)) ≃+*
      C.subIntermediateField i.castSucc where
  toFun x := ⟨⟨(x : L), C.monotone (Fin.is_le i.castSucc)
    ((IntermediateField.mem_restrict _ x.1).mp x.2)⟩,
    (C.mem_subIntermediateField i.castSucc _).mpr
      ((IntermediateField.mem_restrict _ x.1).mp x.2)⟩
  invFun y := ⟨⟨(y : L), C.monotone (Fin.castSucc_le_succ i)
    ((C.mem_subIntermediateField i.castSucc y).mp y.2)⟩,
    (IntermediateField.mem_restrict _ _).mpr
      ((C.mem_subIntermediateField i.castSucc y).mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def stepCastSuccRingEquiv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    C.subIntermediateField i.castSucc ≃+* C.field i.castSucc where
  toFun y := ⟨(y : L), (C.mem_subIntermediateField i.castSucc y).mp y.2⟩
  invFun x := ⟨⟨(x : L), C.monotone (Fin.is_le i.castSucc) x.2⟩,
    (C.mem_subIntermediateField i.castSucc _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def stepTopRingEquiv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    C.field i.succ ≃+*
      IntermediateField.extendScalars (subIntermediateField_le_succ C i) where
  toFun z := ⟨⟨(z : L), C.monotone (Fin.is_le i.succ) z.2⟩,
    (IntermediateField.mem_extendScalars _).mpr ((C.mem_subIntermediateField i.succ _).mpr z.2)⟩
  invFun w := ⟨(w : L), (C.mem_subIntermediateField i.succ _).mp
    ((IntermediateField.mem_extendScalars _).mp w.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem coe_stepTopRingEquiv_symm {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin n)
    (y : IntermediateField.extendScalars (subIntermediateField_le_succ C i)) :
    (((stepTopRingEquiv C i).symm y : C.field i.succ) : L) = ((y : C.top) : L) :=
  rfl

private theorem stepRingEquiv_comm {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    let _ := C.stepAlgebra i
    ∀ r : C.subIntermediateField i.castSucc,
      (stepTopRingEquiv C i).symm
        (algebraMap (C.subIntermediateField i.castSucc)
          (IntermediateField.extendScalars (subIntermediateField_le_succ C i)) r) =
        algebraMap (C.field i.castSucc) (C.field i.succ) (stepCastSuccRingEquiv C i r) := by
  intro _ _
  rfl

private theorem isNormalExt_stepTop {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    IsNormalExt (C.subIntermediateField i.castSucc)
      (IntermediateField.extendScalars (subIntermediateField_le_succ C i)) := by
  have h_step : C.field i.castSucc ≤ C.field i.succ := C.monotone (Fin.castSucc_le_succ i)
  let F : IntermediateField K (C.field i.succ) := IntermediateField.restrict h_step
  have hF : IsNormalExt F (C.field i.succ) :=
    isNormalExt_intermediateField K (C.field i.succ) (C.normal_step i) F
  exact isNormalExt_of_ringEquiv (stepBaseRingEquiv C i) (stepTopRingEquiv C i)
    (fun _ ↦ rfl) hF

private theorem subgroupOf_eq_comap_fixingSubgroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin n) :
    (associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc) =
      (IntermediateField.extendScalars
        (subIntermediateField_le_succ C i)).fixingSubgroup.comap
        (fixingSubgroupMulEquiv K C.top (C.subIntermediateField i.castSucc)).toMonoidHom := by
  dsimp only [associatedSubgroup]
  ext σ
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap]
  change (σ : C.top ≃ₐ[K] C.top) ∈ (C.subIntermediateField i.succ).fixingSubgroup ↔
    fixingSubgroupMulEquiv K C.top (C.subIntermediateField i.castSucc) σ ∈
      (IntermediateField.extendScalars (subIntermediateField_le_succ C i)).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [coe_fixingSubgroupMulEquiv_apply]
    exact h x ((IntermediateField.mem_extendScalars _).mp hx)
  · have h' := h x ((IntermediateField.mem_extendScalars _).mpr hx)
    rwa [coe_fixingSubgroupMulEquiv_apply] at h'

public section

/-- For each `i : Fin n`, the consecutive step extension `C.field i.castSucc ⊆ C.field i.succ`
is a finite normal extension. -/
theorem NestedNormalExt.isNormalExt_step {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    let _ := C.stepAlgebra i
    IsNormalExt (C.field i.castSucc) (C.field i.succ) := by
  let _ := C.stepAlgebra i
  have h_step : C.field i.castSucc ≤ C.field i.succ := C.monotone (Fin.castSucc_le_succ i)
  let F : IntermediateField K (C.field i.succ) := IntermediateField.restrict h_step
  have hF : IsNormalExt F (C.field i.succ) :=
    isNormalExt_intermediateField K (C.field i.succ) (C.normal_step i) F
  exact isNormalExt_of_ringEquiv ((stepBaseRingEquiv C i).trans (stepCastSuccRingEquiv C i))
    (RingEquiv.refl _) (fun _ ↦ rfl) hF

/-- For each `i : Fin n`, `associatedSubgroup C i.succ` viewed as a subgroup of
`associatedSubgroup C i.castSucc` is normal. -/
theorem associatedSubgroup_normal_step {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) :
    ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)).Normal := by
  let B₀ := C.subIntermediateField i.castSucc
  let B₁' : IntermediateField B₀ C.top :=
    IntermediateField.extendScalars (subIntermediateField_le_succ C i)
  have h_top_B₀ : IsNormalExt B₀ C.top :=
    isNormalExt_intermediateField K C.top C.isNormalExt_top B₀
  have h_B₀_B₁' : IsNormalExt B₀ B₁' := isNormalExt_stepTop C i
  have : B₁'.fixingSubgroup.Normal :=
    fixingSubgroup_normal_of_isNormalExt B₀ C.top h_top_B₀ B₁' h_B₀_B₁'
  rw [subgroupOf_eq_comap_fixingSubgroup C i]
  exact @Subgroup.normal_comap _ _ _ _ B₁'.fixingSubgroup ‹_›
    (fixingSubgroupMulEquiv K C.top B₀).toMonoidHom

/-- For each `i : Fin n`, the quotient `G_i ⧸ G_{i+1}` of consecutive subgroups in the
associated chain is canonically isomorphic to the relative Galois group
`C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ`. -/
noncomputable def associatedQuotientMulEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n) (i : Fin n) :
    let _ := C.stepAlgebra i
    let _ := associatedSubgroup_normal_step C i
    (associatedSubgroup C i.castSucc) ⧸
      ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)) ≃*
      (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ) :=
  let _ := C.stepAlgebra i
  let _ := associatedSubgroup_normal_step C i
  let B₀ := C.subIntermediateField i.castSucc
  let B₁' : IntermediateField B₀ C.top :=
    IntermediateField.extendScalars (subIntermediateField_le_succ C i)
  let φ := fixingSubgroupMulEquiv K C.top B₀
  have h_top_B₀ : IsNormalExt B₀ C.top :=
    isNormalExt_intermediateField K C.top C.isNormalExt_top B₀
  have h_B₀_B₁' : IsNormalExt B₀ B₁' := isNormalExt_stepTop C i
  have : B₁'.fixingSubgroup.Normal :=
    fixingSubgroup_normal_of_isNormalExt B₀ C.top h_top_B₀ B₁' h_B₀_B₁'
  have hmap : ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)).map
      φ.toMonoidHom = B₁'.fixingSubgroup := by
    rw [subgroupOf_eq_comap_fixingSubgroup C i]
    exact Subgroup.map_comap_eq_self_of_surjective φ.surjective _
  let e₁ := QuotientGroup.congr
    ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc))
    B₁'.fixingSubgroup φ hmap
  let e₂ := quotientFixingSubgroupMulEquiv B₀ C.top h_top_B₀ B₁' h_B₀_B₁'
  let e₃ := galoisGroupCongr (stepCastSuccRingEquiv C i) (stepTopRingEquiv C i).symm
    (stepRingEquiv_comm C i)
  (e₁.trans e₂).trans e₃

/-- Evaluation of `associatedQuotientMulEquiv` on the coset of `g : associatedSubgroup C i.castSucc`
agrees with the action of `g` on `C.field i.succ`. -/
@[simp]
theorem associatedQuotientMulEquiv_mk {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (C : NestedNormalExt K L n) (i : Fin n) (g : associatedSubgroup C i.castSucc)
    (x : C.field i.succ) :
    let _ := C.stepAlgebra i
    let _ := associatedSubgroup_normal_step C i
    ((associatedQuotientMulEquiv C i (QuotientGroup.mk g) x : C.field i.succ) : L) =
      (g.1 ⟨x.1, C.monotone (Fin.is_le i.succ) x.2⟩ : L) := by
  have h1 : ((associatedQuotientMulEquiv C i (QuotientGroup.mk g) x : C.field i.succ) : L) =
      ((quotientFixingSubgroupMulEquiv (C.subIntermediateField i.castSucc) C.top
        (isNormalExt_intermediateField K C.top C.isNormalExt_top
          (C.subIntermediateField i.castSucc))
        (IntermediateField.extendScalars (subIntermediateField_le_succ C i))
        (isNormalExt_stepTop C i)
        (QuotientGroup.mk
          (fixingSubgroupMulEquiv K C.top (C.subIntermediateField i.castSucc) g))
        (stepTopRingEquiv C i x) :
        IntermediateField.extendScalars (subIntermediateField_le_succ C i)) : L) :=
    rfl
  have hq := quotientFixingSubgroupMulEquiv_mk (C.subIntermediateField i.castSucc) C.top
    (isNormalExt_intermediateField K C.top C.isNormalExt_top (C.subIntermediateField i.castSucc))
    (IntermediateField.extendScalars (subIntermediateField_le_succ C i))
    (isNormalExt_stepTop C i)
    (fixingSubgroupMulEquiv K C.top (C.subIntermediateField i.castSucc) g)
    (stepTopRingEquiv C i x)
  have hf := coe_fixingSubgroupMulEquiv_apply K C.top (C.subIntermediateField i.castSucc) g
  rw [h1, congrArg Subtype.val hq, congrFun hf]
  rfl

/-- If each step Galois group `C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ` of a nested
set of normal extensions `C` is commutative, then the Galois group `C.top ≃ₐ[K] C.top` is
solvable. -/
theorem isSolvable_top_of_isMulCommutative_step {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (C : NestedNormalExt K L n)
    (hcomm : ∀ i : Fin n,
      let _ := C.stepAlgebra i
      IsMulCommutative (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ)) :
    Group.IsSolvable (C.top ≃ₐ[K] C.top) := by
  have hdown : ∀ (m k : ℕ) (hk : k ≤ n), n - k = m →
      Group.IsSolvable (associatedSubgroup C ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro m
    induction m with
    | zero =>
      intro k hk hm
      obtain rfl : n = k := by omega
      have hlast : associatedSubgroup C ⟨n, Nat.lt_succ_self n⟩ = ⊥ := associatedSubgroup_last C
      have : Subsingleton (associatedSubgroup C ⟨n, Nat.lt_succ_self n⟩) := by
        refine ⟨fun x y ↦ Subtype.ext ?_⟩
        have hx : (x : C.top ≃ₐ[K] C.top) = 1 := Subgroup.mem_bot.mp (hlast ▸ x.2)
        have hy : (y : C.top ≃ₐ[K] C.top) = 1 := Subgroup.mem_bot.mp (hlast ▸ y.2)
        exact hx.trans hy.symm
      exact inferInstance
    | succ m ih =>
      intro k hk hm
      have hk_lt : k < n := by omega
      have hk1 : k + 1 ≤ n := by omega
      let i : Fin n := ⟨k, hk_lt⟩
      have : Group.IsSolvable (associatedSubgroup C i.succ) :=
        ih (k + 1) hk1 (by omega)
      have hle : associatedSubgroup C i.succ ≤ associatedSubgroup C i.castSucc :=
        associatedSubgroup_antitone C (Fin.castSucc_le_succ i)
      let e_sub : ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)) ≃*
          associatedSubgroup C i.succ :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have hsub : Group.IsSolvable
          ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)) :=
        Group.isSolvable_of_isSolvable_injective (f := e_sub.toMonoidHom) e_sub.injective
      let _ := C.stepAlgebra i
      let _ := associatedSubgroup_normal_step C i
      let e_quot : (associatedSubgroup C i.castSucc) ⧸
          ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc)) ≃*
          (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ) :=
        associatedQuotientMulEquiv C i
      have : IsMulCommutative (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ) := hcomm i
      have : Group.IsSolvable (C.field i.succ ≃ₐ[C.field i.castSucc] C.field i.succ) :=
        inferInstance
      have hquot : Group.IsSolvable ((associatedSubgroup C i.castSucc) ⧸
          ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc))) :=
        Group.isSolvable_of_isSolvable_injective (f := e_quot.toMonoidHom) e_quot.injective
      exact @Group.isSolvable_of_subgroup_quotient _ _
        ((associatedSubgroup C i.succ).subgroupOf (associatedSubgroup C i.castSucc))
        ‹_› hsub hquot
  have hsol_zero : Group.IsSolvable (associatedSubgroup C 0) :=
    hdown n 0 (Nat.zero_le n) (Nat.sub_zero n)
  let f : (C.top ≃ₐ[K] C.top) →* associatedSubgroup C 0 :=
    { toFun := fun g ↦ ⟨g, (associatedSubgroup_zero C).symm ▸ Subgroup.mem_top g⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext_iff.mp h
  exact Group.isSolvable_of_isSolvable_injective hf

end

end Papers.arxiv_2604_08642
