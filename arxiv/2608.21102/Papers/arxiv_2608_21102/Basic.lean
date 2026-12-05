/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Regular Denominators and the Algebraic Mayer–Vietoris Short Exact Sequence

This module defines the foundational objects for Caviglia and Goswami, *A Mayer-Vietoris calculus
for regular denominators* (`arXiv:2608.21102`): multiplication by `a` on a quotient `A ⧸ I`
(`mulModMap`), its kernel (`regDenomKer`), its cokernel (`regDenomCoker`) with the canonical
identification `A ⧸ (I ⊔ Ideal.span {a})`, the submonoid `regDenomSet` of regular denominators
`S_I`, and the algebraic Mayer–Vietoris short exact sequence
`0 → A ⧸ (I ⊓ J) → (A ⧸ I) × (A ⧸ J) → A ⧸ (I ⊔ J) → 0`.

## Main declarations

* `Papers.arxiv_2608_21102.mulModMap`: multiplication by `a` on `A ⧸ I`.
* `Papers.arxiv_2608_21102.regDenomKer`, `Papers.arxiv_2608_21102.regDenomCoker`: kernel and
  cokernel of multiplication by `a` on `A ⧸ I`, together with `regDenomCokerEquivQuot`.
* `Papers.arxiv_2608_21102.regDenomSet`: the submonoid `S_I` of regular denominators for `I`.
* `Papers.arxiv_2608_21102.mvIncl`, `Papers.arxiv_2608_21102.mvProj`,
  `Papers.arxiv_2608_21102.exact_mvIncl_mvProj`: the Mayer–Vietoris short exact sequence
  `0 → A ⧸ (I ⊓ J) → (A ⧸ I) × (A ⧸ J) → A ⧸ (I ⊔ J) → 0`.

## Source correspondence

* Section 2 (`sec:mv`), introductory definitions: `mulModMap`, `regDenomKer`,
  `regDenomKer_eq_map_colon`, `regDenomCoker`, `regDenomCokerEquivQuot`, `regDenomSet`.
* Section 2 (`thmMayerVietsequence`), Section 3 (`propass`), and Section 4 (`detthm`) shared
  short exact sequence: `mvIncl`, `mvProj`, `mvIncl_injective`, `mvProj_surjective`,
  `exact_mvIncl_mvProj`.
-/

namespace Papers.arxiv_2608_21102

section RegularDenominators

public section

variable {A : Type*} [CommRing A]

/-- Multiplication by `a : A` as an `A`-linear endomorphism of `A ⧸ I`. -/
def mulModMap (I : Ideal A) (a : A) : (A ⧸ I) →ₗ[A] (A ⧸ I) where
  toFun x := a • x
  map_add' x y := smul_add a x y
  map_smul' r x := smul_comm a r x

theorem mulModMap_def (I : Ideal A) (a : A) :
    mulModMap I a = LinearMap.lsmul A (A ⧸ I) a :=
  (rfl)

@[simp]
theorem mulModMap_apply (I : Ideal A) (a : A) (x : A ⧸ I) :
    mulModMap I a x = a • x :=
  (rfl)

theorem mulModMap_mk (I : Ideal A) (a x : A) :
    mulModMap I a (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a * x) :=
  (rfl)

/-- The kernel `K_a^I = ker(μ_a^I)` of multiplication by `a` on `A ⧸ I`. -/
def regDenomKer (I : Ideal A) (a : A) : Submodule A (A ⧸ I) :=
  LinearMap.ker (mulModMap I a)

theorem regDenomKer_def (I : Ideal A) (a : A) :
    regDenomKer I a = LinearMap.ker (mulModMap I a) :=
  (rfl)

@[simp]
theorem mem_regDenomKer_iff (I : Ideal A) (a : A) (x : A ⧸ I) :
    x ∈ regDenomKer I a ↔ a • x = 0 := by
  rw [regDenomKer_def, LinearMap.mem_ker, mulModMap_apply]

theorem mk_mem_regDenomKer_iff (I : Ideal A) (a x : A) :
    (Submodule.Quotient.mk x : A ⧸ I) ∈ regDenomKer I a ↔ x ∈ I.colon {a} := by
  rw [mem_regDenomKer_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_colon_singleton, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Identification `K_a^I = (I : a) / I` inside `A ⧸ I`. -/
theorem regDenomKer_eq_map_colon (I : Ideal A) (a : A) :
    regDenomKer I a = Submodule.map (Submodule.mkQ I) (I.colon {a}) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [mk_mem_regDenomKer_iff, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hxy : x - y ∈ I := (Submodule.Quotient.eq _).mp hyx.symm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hy ⊢
    have h1 : a * (x - y) ∈ I := I.mul_mem_left a hxy
    have h2 : a * x - a * y ∈ I := by simpa [mul_sub] using h1
    simpa using I.add_mem h2 hy

/-- The cokernel `C_a^I = (A ⧸ I) ⧸ im(μ_a^I)` of multiplication by `a` on `A ⧸ I`. -/
abbrev regDenomCoker (I : Ideal A) (a : A) : Type _ :=
  (A ⧸ I) ⧸ LinearMap.range (mulModMap I a)

/-- Canonical `A`-linear isomorphism `C_a^I ≃ₗ[A] A ⧸ (I ⊔ Ideal.span {a})`. -/
def regDenomCokerEquivQuot (I : Ideal A) (a : A) :
    regDenomCoker I a ≃ₗ[A] A ⧸ (I ⊔ Ideal.span {a}) where
  toFun :=
    Submodule.liftQ (LinearMap.range (mulModMap I a)) (Submodule.factor le_sup_left) (by
      rintro _ ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with
      | H r =>
        rw [LinearMap.mem_ker, mulModMap_mk]
        change Submodule.factor le_sup_left (Submodule.mkQ I (a * r)) = 0
        rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
  invFun :=
    Submodule.liftQ (I ⊔ Ideal.span {a})
      ((Submodule.mkQ (LinearMap.range (mulModMap I a))).comp (Submodule.mkQ I)) (by
      intro x hx
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨i, hi, s, hs, rfl⟩
      rw [Ideal.mem_span_singleton] at hs
      rcases hs with ⟨r, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨Submodule.Quotient.mk r, ?_⟩
      rw [mulModMap_mk, Submodule.Quotient.eq]
      have : a * r - (i + a * r) = -i := by ring
      rw [this]
      exact I.neg_mem hi)
  left_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      induction y using Submodule.Quotient.induction_on with
      | H x => rfl
  right_inv z := by
    induction z using Submodule.Quotient.induction_on with
    | H x => rfl
  map_add' x y := map_add _ x y
  map_smul' r x := map_smul _ r x

@[simp]
theorem regDenomCokerEquivQuot_mk_mk (I : Ideal A) (a x : A) :
    regDenomCokerEquivQuot I a (Submodule.Quotient.mk (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (I ⊔ Ideal.span {a}) x :=
  (rfl)

@[simp]
theorem regDenomCokerEquivQuot_symm_mk (I : Ideal A) (a x : A) :
    (regDenomCokerEquivQuot I a).symm (Ideal.Quotient.mk (I ⊔ Ideal.span {a}) x) =
      Submodule.Quotient.mk (Ideal.Quotient.mk I x) :=
  (rfl)

/-- The submonoid `S_I` of regular denominators for an ideal `I : Ideal A`, consisting of those
`a : A` for which multiplication by `a` on `A ⧸ I` is injective. -/
def regDenomSet (I : Ideal A) : Submonoid A where
  carrier := {a : A | Function.Injective (mulModMap I a)}
  one_mem' x y h := by simpa using h
  mul_mem' {a b} ha hb x y h := by
    apply hb
    apply ha
    simpa [mul_smul, mul_comm a b] using h

theorem regDenomSet_def (I : Ideal A) :
    (regDenomSet I : Set A) = {a : A | Function.Injective (mulModMap I a)} :=
  (rfl)

@[simp]
theorem mem_regDenomSet_iff (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ Function.Injective (mulModMap I a) :=
  (Iff.rfl)

theorem mem_regDenomSet_iff_isSMulRegular (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ IsSMulRegular (A ⧸ I) a :=
  (Iff.rfl)

theorem mem_regDenomSet_iff_ker_eq_bot (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ regDenomKer I a = ⊥ := by
  rw [mem_regDenomSet_iff, regDenomKer_def]
  exact LinearMap.ker_eq_bot.symm

theorem mem_regDenomSet_iff_colon_eq (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ I.colon {a} = I := by
  rw [mem_regDenomSet_iff_ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h
    refine le_antisymm (fun x hx ↦ ?_)
      (fun x hx ↦ Submodule.mem_colon_singleton.mpr (I.mul_mem_right a hx))
    have hmk : (Submodule.Quotient.mk x : A ⧸ I) ∈ regDenomKer I a :=
      (mk_mem_regDenomKer_iff I a x).mpr hx
    exact (Submodule.Quotient.mk_eq_zero _).mp (h _ hmk)
  · intro h x hx
    induction x using Submodule.Quotient.induction_on with
    | H r =>
      rw [mk_mem_regDenomKer_iff, h] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem mem_regDenomSet_iff_mem_nonZeroDivisors (I : Ideal A) (a : A) :
    a ∈ regDenomSet I ↔ Ideal.Quotient.mk I a ∈ nonZeroDivisors (A ⧸ I) := by
  rw [mem_regDenomSet_iff, mem_nonZeroDivisors_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ h ?_, fun x hx ↦ h ?_⟩, fun ⟨h1, _⟩ x y hxy ↦ ?_⟩
  · simpa [mulModMap_apply, Algebra.smul_def] using hx
  · simpa [mulModMap_apply, Algebra.smul_def, mul_comm] using hx
  · rw [← sub_eq_zero]
    apply h1
    rw [← sub_eq_zero, ← map_sub, mulModMap_apply] at hxy
    simpa [Algebra.smul_def] using hxy

@[simp]
theorem regDenomSet_top : regDenomSet (⊤ : Ideal A) = ⊤ := by
  ext a
  simp only [Submonoid.mem_top, iff_true, mem_regDenomSet_iff]
  intro x y _
  exact Subsingleton.elim x y

end

end RegularDenominators

section MayerVietorisSES

public section

variable {A : Type*} [CommRing A]

/-- The injection `δ : A ⧸ (I ⊓ J) →ₗ[A] (A ⧸ I) × (A ⧸ J)` sending `x + (I ⊓ J)` to
`(x + I, x + J)`. -/
def mvIncl (I J : Ideal A) : (A ⧸ (I ⊓ J)) →ₗ[A] (A ⧸ I) × (A ⧸ J) :=
  (Submodule.factor (inf_le_left : I ⊓ J ≤ I)).prod
    (Submodule.factor (inf_le_right : I ⊓ J ≤ J))

theorem mvIncl_def (I J : Ideal A) :
    mvIncl I J =
      (Submodule.factor (inf_le_left : I ⊓ J ≤ I)).prod
        (Submodule.factor (inf_le_right : I ⊓ J ≤ J)) :=
  (rfl)

theorem mvIncl_mk (I J : Ideal A) (x : A) :
    mvIncl I J (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x, Submodule.Quotient.mk x) :=
  (rfl)

/-- The surjection `σ : (A ⧸ I) × (A ⧸ J) →ₗ[A] A ⧸ (I ⊔ J)` sending `(y + I, z + J)` to
`(y - z) + (I ⊔ J)`. -/
def mvProj (I J : Ideal A) : (A ⧸ I) × (A ⧸ J) →ₗ[A] (A ⧸ (I ⊔ J)) :=
  (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst A _ _) -
    (Submodule.factor (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd A _ _)

theorem mvProj_def (I J : Ideal A) :
    mvProj I J =
      (Submodule.factor (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst A _ _) -
        (Submodule.factor (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd A _ _) :=
  (rfl)

theorem mvProj_mk (I J : Ideal A) (y z : A) :
    mvProj I J (Submodule.Quotient.mk y, Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (y - z) :=
  (rfl)

/-- The diagonal quotient map `mvIncl I J` is injective. -/
theorem mvIncl_injective (I J : Ideal A) : Function.Injective (mvIncl I J) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    rw [mvIncl_mk, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_inf.mpr hx)

/-- The difference quotient map `mvProj I J` is surjective. -/
theorem mvProj_surjective (I J : Ideal A) : Function.Surjective (mvProj I J) := by
  intro w
  induction w using Submodule.Quotient.induction_on with
  | H x =>
    exact ⟨(Submodule.Quotient.mk x, 0), by
      change mvProj I J (Submodule.Quotient.mk x, Submodule.Quotient.mk 0) = _
      rw [mvProj_mk, sub_zero]⟩

/-- The image of `mvIncl I J` equals the kernel of `mvProj I J`. -/
theorem range_mvIncl_eq_ker_mvProj (I J : Ideal A) :
    LinearMap.range (mvIncl I J) = LinearMap.ker (mvProj I J) := by
  ext ⟨y, z⟩
  induction y using Submodule.Quotient.induction_on with
  | H a =>
    induction z using Submodule.Quotient.induction_on with
    | H b =>
      rw [LinearMap.mem_range, LinearMap.mem_ker, mvProj_mk, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_sup]
      constructor
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with
        | H c =>
          rw [mvIncl_mk, Prod.mk.injEq, Submodule.Quotient.eq, Submodule.Quotient.eq] at hx
          refine ⟨a - c, I.neg_mem_iff.mp (by simpa using hx.1), c - b, hx.2, by ring⟩
      · rintro ⟨i, hi, j, hj, hab⟩
        refine ⟨Submodule.Quotient.mk (a - i), ?_⟩
        rw [mvIncl_mk, Prod.mk.injEq, Submodule.Quotient.eq, Submodule.Quotient.eq]
        refine ⟨by simpa using I.neg_mem hi, ?_⟩
        have hsub : a - i - b = j := by
          calc
            a - i - b = (a - b) - i := by ring
            _ = (i + j) - i := by rw [hab]
            _ = j := by ring
        rwa [hsub]

/-- Exactness of `0 → A ⧸ (I ⊓ J) → (A ⧸ I) × (A ⧸ J) → A ⧸ (I ⊔ J) → 0` at the middle term. -/
theorem exact_mvIncl_mvProj (I J : Ideal A) :
    Function.Exact (mvIncl I J) (mvProj I J) :=
  LinearMap.exact_iff.mpr (range_mvIncl_eq_ker_mvProj I J).symm

/-- Multiplication by `a` commutes with `mvIncl I J`. -/
theorem mvIncl_comp_mulModMap (I J : Ideal A) (a : A) :
    ((mulModMap I a).prodMap (mulModMap J a)).comp (mvIncl I J) =
      (mvIncl I J).comp (mulModMap (I ⊓ J) a) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H r =>
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, mvIncl_mk, mulModMap_mk]

/-- Multiplication by `a` commutes with `mvProj I J`. -/
theorem mvProj_comp_mulModMap (I J : Ideal A) (a : A) :
    (mvProj I J).comp ((mulModMap I a).prodMap (mulModMap J a)) =
      (mulModMap (I ⊔ J) a).comp (mvProj I J) := by
  refine LinearMap.ext fun p ↦ ?_
  rcases p with ⟨x, y⟩
  induction x using Submodule.Quotient.induction_on with
  | H r =>
    induction y using Submodule.Quotient.induction_on with
    | H s =>
      simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, mulModMap_mk, mvProj_mk, mul_sub]

end

end MayerVietorisSES

end Papers.arxiv_2608_21102
