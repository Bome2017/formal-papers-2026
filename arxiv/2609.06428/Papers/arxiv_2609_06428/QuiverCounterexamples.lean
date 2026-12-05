module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_06428.AbelianCategories

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Asymmetric 5-Dimensional Quiver-Algebra Counterexamples

Formalizes the concrete 5-dimensional quiver algebra `quiverAlgR5` (`𝔽₂ Q / (α β)` on `1 ⇄ 2`
embedded in `3 × 3` matrices over `ULift.{u} (ZMod 2)`) from Sections 8.2, 8.5, and 9.6 of
Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

- **Asymmetry of saturation (`\label{P:AbCatNotDPN}`, `\label{P:AbCatFails}`)**:
  `serreSaturation quiverClassS quiverClassK = ⊤` is a Serre class whereas
  `serreSaturation quiverClassK quiverClassS` is not closed under extensions, refuting both
  `IsSaturatedAbelian` and `(DPN)` symmetry on `FGModuleCat quiverAlgR5` and its small model.
- **Refutation of condition `(AS)` (`\label{Rem WhereNot}`)**:
  every nonzero subobject of the 3-dimensional uniserial column module `quiverColMod` contains a
  nonzero subobject in `quiverClassK` (namely its 1-dimensional socle), while `quiverColMod` itself
  does not lie in `quiverClassK`.

## Main declarations

- `isSerreClass_of_isIdempotentElem`, `quiverAlgR5`, `quiverClassK`, `quiverClassS`
- `serreSaturation_quiverClassS_quiverClassK_eq_top`,
  `isSerreClass_serreSaturation_quiverClassS_quiverClassK`,
  `not_isSerreClass_serreSaturation_quiverClassK_quiverClassS`
- `not_isSaturatedAbelian_quiverAlgR5`, `not_isSaturatedAbelian_smallModel_quiverAlgR5`
- `exists_quiverClassK_subobject_of_quiverColMod`,
  `not_isSerreDetectedBySubobjects_quiverAlgR5`,
  `not_isSerreDetectedBySubobjects_smallModel_quiverAlgR5`
- `quiverSmallClassK`, `quiverSmallClassS`,
  `isSerreClass_serreSaturation_quiverSmallClassS_quiverSmallClassK`,
  `not_isSerreClass_serreSaturation_quiverSmallClassK_quiverSmallClassS`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
  _root_.FGModuleCat

section QuiverCounterexample

private lemma moduleFinite_of_finite {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Finite V] : Module.Finite R V := by
  cases nonempty_fintype V
  exact ⟨⟨Finset.univ, eq_top_iff.mpr fun v _ ↦ Submodule.subset_span (Finset.mem_univ v)⟩⟩

/-- Over a left Noetherian ring `R`, the full subcategory of `FGModuleCat R` annihilated on the
left by an idempotent `e * e = e` is a Serre class. -/
theorem isSerreClass_of_isIdempotentElem {R : Type u} [Ring R] [IsNoetherianRing R] {e : R}
    (he : IsIdempotentElem e) :
    ObjectProperty.IsSerreClass (C := FGModuleCat.{v} R) (fun V ↦ ∀ v : V, e • v = 0) where
  exists_zero := ⟨0, isZero_zero _, fun v ↦
    Subsingleton.elim _ _ (h := FGModuleCat.isZero_iff_subsingleton.mp (isZero_zero _))⟩
  prop_of_mono {U V} f _ hV u :=
    injective_of_mono_fg f (by rw [map_smul, hV (f.hom.hom u), map_zero])
  prop_of_epi {U V} f _ hU v := by
    obtain ⟨u, rfl⟩ := surjective_of_epi_fg f v; rw [← map_smul, hU u, map_zero]
  prop_X₂_of_shortExact {C} hC h₁ h₃ v := by
    obtain ⟨x, hx⟩ := (exact_of_exact_fg hC.exact (e • v)).mp
      (by rw [map_smul, h₃ (C.g.hom.hom v)])
    calc e • v = e • (e • v) := by rw [← mul_smul, he.eq]
      _ = C.f.hom.hom (e • x) := by rw [← hx, map_smul]
      _ = 0 := by rw [h₁ x, map_zero]

/-- Concrete realization of the 5-dimensional quiver algebra `𝔽₂ Q / (α β)` on `1 ⇄ 2` as a subring
of `3 × 3` matrices over `ULift.{u} (ZMod 2)`. -/
def quiverAlgR5 : Subring (Matrix (Fin 3) (Fin 3) (ULift.{u} (ZMod 2))) where
  carrier := {A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 0 0 = A 2 2}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA01, hA02, hA12, hA00⟩; rcases hB with ⟨hB01, hB02, hB12, hB00⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02, hA12, hA00, hB01, hB02, hB12, hB00]
  one_mem' := by simp
  add_mem' {A B} hA hB :=
    ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2.1, hB.2.2.1],
      by simp [hA.2.2.2, hB.2.2.2]⟩
  zero_mem' := by simp
  neg_mem' {A} hA :=
    ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1], by simp [hA.2.2.2]⟩

theorem quiverAlgR5_def :
    (quiverAlgR5.{u} : Set (Matrix (Fin 3) (Fin 3) (ULift.{u} (ZMod 2)))) =
      {A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 0 0 = A 2 2} := rfl

@[simp, grind =]
theorem mem_quiverAlgR5_iff
    {A : Matrix (Fin 3) (Fin 3) (ULift.{u} (ZMod 2))} :
    A ∈ quiverAlgR5.{u} ↔ A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 0 0 = A 2 2 := Iff.rfl

/-- Explicit coordinate bijection between `quiverAlgR5.{u}` and `Fin 5 → ULift.{u} (ZMod 2)`. -/
def quiverAlgEquivFin5 : quiverAlgR5.{u} ≃ (Fin 5 → ULift.{u} (ZMod 2)) where
  toFun A := ![A.1 0 0, A.1 1 0, A.1 1 1, A.1 2 0, A.1 2 1]
  invFun v := ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v 0 | 1, 0 => v 1 | 1, 1 => v 2 | 2, 0 => v 3 | 2, 1 => v 4 | 2, 2 => v 0
    | _, _ => 0, by simp⟩
  left_inv A := by
    rcases A with ⟨A, h01, h02, h12, h00⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h00]
  right_inv v := by ext k; fin_cases k <;> rfl

/-- `quiverAlgR5.{u}` is finite (`2^5 = 32` elements). -/
instance instFiniteQuiverAlgR5 : Finite quiverAlgR5.{u} :=
  Finite.of_equiv _ quiverAlgEquivFin5.{u}.symm

/-- `quiverAlgR5.{u}` has cardinality `32 = 2^5`. -/
theorem card_quiverAlgR5 : Nat.card quiverAlgR5.{u} = 32 := by
  rw [Nat.card_congr quiverAlgEquivFin5.{u}, Nat.card_fun, Nat.card_ulift]
  simp [Nat.card_eq_fintype_card]

/-- Being finite, `quiverAlgR5.{u}` is left Noetherian. -/
instance instIsNoetherianRingQuiverAlgR5 : IsNoetherianRing quiverAlgR5.{u} := by
  have : Finite (Ideal quiverAlgR5.{u}) :=
    Finite.of_injective (fun I : Ideal quiverAlgR5.{u} ↦ (I : Set quiverAlgR5.{u}))
      SetLike.coe_injective
  rw [isNoetherianRing_iff, isNoetherian_iff]; infer_instance

/-- First vertex idempotent `e₁ = E₀₀ + E₂₂` in `quiverAlgR5.{u}`. -/
def quiverIdemE1 : quiverAlgR5.{u} :=
  ⟨Matrix.single 0 0 1 + Matrix.single 2 2 1, by simp [Matrix.single]⟩

/-- Second vertex idempotent `e₂ = E₁₁` in `quiverAlgR5.{u}`. -/
def quiverIdemE2 : quiverAlgR5.{u} := ⟨Matrix.single 1 1 1, by simp [Matrix.single]⟩

/-- Arrow `α = E₁₀ : 1 → 2` in `quiverAlgR5.{u}`. -/
def quiverArrowAlpha : quiverAlgR5.{u} := ⟨Matrix.single 1 0 1, by simp [Matrix.single]⟩

/-- Arrow `β = E₂₁ : 2 → 1` in `quiverAlgR5.{u}`. -/
def quiverArrowBeta : quiverAlgR5.{u} := ⟨Matrix.single 2 1 1, by simp [Matrix.single]⟩

private lemma quiverAlgR5_ext_fin5 {x y : quiverAlgR5.{u}}
    (h : quiverAlgEquivFin5 x = quiverAlgEquivFin5 y) : x = y := quiverAlgEquivFin5.injective h

theorem isIdempotentElem_quiverIdemE1 : IsIdempotentElem quiverIdemE1.{u} :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverIdemE1, Matrix.mul_apply, Matrix.single]

theorem isIdempotentElem_quiverIdemE2 : IsIdempotentElem quiverIdemE2.{u} :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverIdemE2, Matrix.mul_apply, Matrix.single]

@[simp, grind =]
theorem quiverIdemE1_mul_quiverIdemE2 : quiverIdemE1.{u} * quiverIdemE2.{u} = 0 :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverIdemE1, quiverIdemE2, Matrix.mul_apply, Matrix.single]

@[simp, grind =]
theorem quiverIdemE2_mul_quiverIdemE1 : quiverIdemE2.{u} * quiverIdemE1.{u} = 0 :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverIdemE1, quiverIdemE2, Matrix.mul_apply, Matrix.single]

@[simp, grind =]
theorem quiverIdemE1_add_quiverIdemE2 : quiverIdemE1.{u} + quiverIdemE2.{u} = 1 :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverIdemE1, quiverIdemE2, Matrix.single]

@[simp, grind =]
theorem quiverArrowAlpha_mul_quiverArrowBeta :
    quiverArrowAlpha.{u} * quiverArrowBeta.{u} = 0 :=
  quiverAlgR5_ext_fin5 <| by ext k; fin_cases k <;>
    simp [quiverAlgEquivFin5, quiverArrowAlpha, quiverArrowBeta, Matrix.mul_apply, Matrix.single]

theorem quiverArrowBeta_mul_quiverArrowAlpha_ne_zero :
    quiverArrowBeta.{u} * quiverArrowAlpha.{u} ≠ 0 := fun h ↦
  one_ne_zero <| (by simp [quiverArrowBeta, quiverArrowAlpha, Matrix.mul_apply, Matrix.single] :
    (quiverArrowBeta.{u} * quiverArrowAlpha.{u}).1 2 0 = 1).symm.trans (by rw [h]; rfl)

private lemma ulift_zmod2_eq_zero_or_one (c : ULift.{u} (ZMod 2)) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c⟩; fin_cases c; exacts [Or.inl rfl, Or.inr rfl]

private lemma quiverArrowAlpha_mul_eq (A : quiverAlgR5.{u}) :
    quiverArrowAlpha.{u} * A = if A.1 0 0 = 0 then 0 else quiverArrowAlpha.{u} := by
  rcases A with ⟨A, h01, h02, h12, h00⟩
  rcases ulift_zmod2_eq_zero_or_one (A 0 0) with hc | hc <;>
    exact quiverAlgR5_ext_fin5 (by ext k; fin_cases k <;>
      simp [quiverAlgEquivFin5, quiverArrowAlpha, Subring.coe_mul, Matrix.mul_apply,
        Matrix.single, hc, h01])

private lemma quiverIdemE2_mul_eq (A : quiverAlgR5.{u}) :
    quiverIdemE2.{u} * A = (if A.1 1 0 = 0 then 0 else quiverArrowAlpha.{u}) +
        (if A.1 1 1 = 0 then 0 else quiverIdemE2.{u}) := by
  rcases A with ⟨A, h01, h02, h12, h00⟩
  rcases ulift_zmod2_eq_zero_or_one (A 1 0) with h10 | h10 <;>
    rcases ulift_zmod2_eq_zero_or_one (A 1 1) with h11 | h11 <;>
    exact quiverAlgR5_ext_fin5 (by ext k; fin_cases k <;>
      simp [quiverAlgEquivFin5, quiverIdemE2, quiverArrowAlpha, Subring.coe_mul, Matrix.mul_apply,
        Matrix.single, h10, h11])

private lemma quiverArrowAlpha_mul_quiverIdemE1 :
    quiverArrowAlpha.{u} * quiverIdemE1.{u} = quiverArrowAlpha.{u} := by
  rw [quiverArrowAlpha_mul_eq]; simp [quiverIdemE1, Matrix.single]

private lemma quiverArrowAlpha_mul_quiverIdemE2 :
    quiverArrowAlpha.{u} * quiverIdemE2.{u} = 0 := by
  rw [quiverArrowAlpha_mul_eq]; simp [quiverIdemE2, Matrix.single]

/-- The Serre class `K = {V | e₂ • V = 0}` (`V₂ = 0`) in `FGModuleCat.{u} quiverAlgR5.{u}`. -/
def quiverClassK : ObjectProperty (FGModuleCat.{u} quiverAlgR5.{u}) :=
  fun V ↦ ∀ v : V, quiverIdemE2.{u} • v = 0

/-- The Serre class `S = {V | e₁ • V = 0}` (`V₁ = 0`) in `FGModuleCat.{u} quiverAlgR5.{u}`. -/
def quiverClassS : ObjectProperty (FGModuleCat.{u} quiverAlgR5.{u}) :=
  fun V ↦ ∀ v : V, quiverIdemE1.{u} • v = 0

theorem quiverClassK_def (V : FGModuleCat.{u} quiverAlgR5.{u}) :
    quiverClassK.{u} V ↔ ∀ v : V, quiverIdemE2.{u} • v = 0 := Iff.rfl

theorem quiverClassS_def (V : FGModuleCat.{u} quiverAlgR5.{u}) :
    quiverClassS.{u} V ↔ ∀ v : V, quiverIdemE1.{u} • v = 0 := Iff.rfl

/-- `quiverClassK` is a Serre class. -/
instance instIsSerreClassQuiverClassK : quiverClassK.{u}.IsSerreClass :=
  isSerreClass_of_isIdempotentElem isIdempotentElem_quiverIdemE2

/-- `quiverClassS` is a Serre class. -/
instance instIsSerreClassQuiverClassS : quiverClassS.{u}.IsSerreClass :=
  isSerreClass_of_isIdempotentElem isIdempotentElem_quiverIdemE1

/-- **First half of the `(DPN)` asymmetry**: `serreSaturation quiverClassS quiverClassK = ⊤`. -/
theorem serreSaturation_quiverClassS_quiverClassK_eq_top :
    serreSaturation quiverClassS.{u} quiverClassK.{u} = ⊤ := by
  refine top_unique fun V _ ↦ ?_
  let L : Submodule quiverAlgR5.{u} V :=
    { carrier := {v : V | quiverArrowAlpha.{u} • v = 0}
      add_mem' := fun {x y} hx hy ↦ by
        change quiverArrowAlpha.{u} • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
      zero_mem' := smul_zero _
      smul_mem' := fun A v hv ↦ by
        change quiverArrowAlpha.{u} • (A • v) = 0
        rw [← mul_smul, quiverArrowAlpha_mul_eq]; split_ifs; exacts [zero_smul _ v, hv] }
  let N : Submodule quiverAlgR5.{u} V :=
    { carrier := {v : V | quiverIdemE2.{u} • v = 0 ∧ quiverArrowAlpha.{u} • v = 0}
      add_mem' := fun {x y} hx hy ↦
        ⟨by change quiverIdemE2.{u} • (x + y) = 0; rw [smul_add, hx.1, hy.1, add_zero],
         by change quiverArrowAlpha.{u} • (x + y) = 0; rw [smul_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨smul_zero _, smul_zero _⟩
      smul_mem' := fun A v hv ↦ ⟨by
          change quiverIdemE2.{u} • (A • v) = 0; rw [← mul_smul, quiverIdemE2_mul_eq, add_smul]
          have h1 : (if A.1 1 0 = 0 then (0 : quiverAlgR5.{u}) else quiverArrowAlpha.{u}) • v = 0 :=
            by split_ifs; exacts [zero_smul _ v, hv.2]
          have h2 : (if A.1 1 1 = 0 then (0 : quiverAlgR5.{u}) else quiverIdemE2.{u}) • v = 0 :=
            by split_ifs; exacts [zero_smul _ v, hv.1]
          rw [h1, h2, add_zero], L.smul_mem A hv.2⟩ }
  let QN := FGModuleCat.of quiverAlgR5.{u} (V ⧸ N); let Lbar := L.map N.mkQ
  have := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Lbar)
  let Y := FGModuleCat.of quiverAlgR5.{u} Lbar
  have hSY : quiverClassS.{u} Y := by
    rintro ⟨_, ⟨v, hvL, rfl⟩⟩; ext; change quiverIdemE1.{u} • N.mkQ v = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨by rw [← mul_smul, quiverIdemE2_mul_quiverIdemE1, zero_smul],
      by rw [← mul_smul, quiverArrowAlpha_mul_quiverIdemE1]; exact hvL⟩
  let g : V ⟶ QN := FGModuleCat.ofHom N.mkQ; have : Epi g := epi_of_surjective_fg g N.mkQ_surjective
  have hg : quiverClassK.{u}.isoModSerre g := by
    rw [quiverClassK.{u}.isoModSerre_iff_of_epi]; intro k
    have hex := exact_of_exact_fg (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (kernel.ι g) g (kernel.condition g)) (kernelIsKernel g))
    exact injective_of_mono_fg (kernel.ι g)
      (by rw [map_smul, ((Submodule.Quotient.mk_eq_zero N).mp ((hex _).mpr ⟨k, rfl⟩)).1, map_zero])
  let f : Y ⟶ QN := FGModuleCat.ofHom Lbar.subtype
  have : Mono f := mono_of_injective_fg f Lbar.injective_subtype
  have hf : quiverClassK.{u}.isoModSerre f := by
    rw [quiverClassK.{u}.isoModSerre_iff_of_mono]; intro c
    obtain ⟨q, rfl⟩ := surjective_of_epi_fg (cokernel.π f) c; obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    have hex := exact_of_exact_fg (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)) (cokernelIsCokernel f))
    have he2L : quiverIdemE2.{u} • v ∈ L := by
      change quiverArrowAlpha.{u} • (quiverIdemE2.{u} • v) = 0
      rw [← mul_smul, quiverArrowAlpha_mul_quiverIdemE2, zero_smul]
    rw [← map_smul]
    exact (hex _).mpr ⟨⟨N.mkQ (quiverIdemE2.{u} • v), ⟨quiverIdemE2.{u} • v, he2L, rfl⟩⟩, rfl⟩
  have := Localization.inverts quiverClassK.{u}.isoModSerre.Q quiverClassK.{u}.isoModSerre g hg
  have := Localization.inverts quiverClassK.{u}.isoModSerre.Q quiverClassK.{u}.isoModSerre f hf
  exact ⟨Y, hSY, ⟨asIso (quiverClassK.{u}.isoModSerre.Q.map f) ≪≫
    (asIso (quiverClassK.{u}.isoModSerre.Q.map g)).symm⟩⟩

theorem isSerreClass_serreSaturation_quiverClassS_quiverClassK :
    (serreSaturation quiverClassS.{u} quiverClassK.{u}).IsSerreClass := by
  rw [serreSaturation_quiverClassS_quiverClassK_eq_top]; infer_instance

/-- Left `quiverAlgR5`-module action on column vectors `Fin 3 → ULift.{u} (ZMod 2)`. -/
instance instModuleQuiverAlgR5Col : Module quiverAlgR5.{u} (Fin 3 → ULift.{u} (ZMod 2)) where
  smul A v := Matrix.mulVec A.1 v; one_smul := Matrix.one_mulVec
  mul_smul A B v := (Matrix.mulVec_mulVec v A.1 B.1).symm
  smul_zero A := Matrix.mulVec_zero A.1; smul_add A := Matrix.mulVec_add A.1
  add_smul A B := Matrix.add_mulVec A.1 B.1; zero_smul := Matrix.zero_mulVec

private lemma quiverCol_smul_def (A : quiverAlgR5.{u}) (v : Fin 3 → ULift.{u} (ZMod 2)) :
    A • v = Matrix.mulVec A.1 v := rfl

/-- Finite generation of the column module `Fin 3 → ULift.{u} (ZMod 2)` over `quiverAlgR5`. -/
instance instModuleFiniteQuiverAlgR5Col :
    Module.Finite quiverAlgR5.{u} (Fin 3 → ULift.{u} (ZMod 2)) := moduleFinite_of_finite

/-- The 3-dimensional uniserial projective column module `M` in
`FGModuleCat.{u} quiverAlgR5.{u}`. -/
def quiverColMod : FGModuleCat.{u} quiverAlgR5.{u} :=
  FGModuleCat.of quiverAlgR5.{u} (Fin 3 → ULift.{u} (ZMod 2))

/-- The 2-dimensional submodule `U = {v | v 0 = 0}` of `quiverColMod`. -/
def quiverSubmodU : Submodule quiverAlgR5.{u} (Fin 3 → ULift.{u} (ZMod 2)) where
  carrier := {v | v 0 = 0}
  add_mem' {v w} hv hw := by
    have hv' : v 0 = 0 := hv; have hw' : w 0 = 0 := hw
    change v 0 + w 0 = 0; rw [hv', hw', add_zero]
  zero_mem' := rfl
  smul_mem' A v hv := by
    have hv' : v 0 = 0 := hv; change Matrix.mulVec A.1 v 0 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv', A.2.1, A.2.2.1]

/-- The 1-dimensional socle submodule `W₁ = {v | v 0 = 0 ∧ v 1 = 0}` of `quiverColMod`. -/
def quiverSocleSubmod : Submodule quiverAlgR5.{u} (Fin 3 → ULift.{u} (ZMod 2)) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' {v w} hv hw := ⟨by change v 0 + w 0 = 0; rw [hv.1, hw.1, add_zero],
    by change v 1 + w 1 = 0; rw [hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' A v hv := ⟨quiverSubmodU.smul_mem A hv.1, by
    change Matrix.mulVec A.1 v 1 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv.1, hv.2, A.2.2.2.1]⟩

private lemma quiverCol_smul_idem_or_arrow (v : Fin 3 → ULift.{u} (ZMod 2)) :
    quiverIdemE1.{u} • v = ![v 0, 0, v 2] ∧ quiverIdemE2.{u} • v = ![0, v 1, 0] ∧
      quiverArrowAlpha.{u} • v = ![0, v 0, 0] ∧ quiverArrowBeta.{u} • v = ![0, 0, v 1] := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    fin_cases i <;> simp [quiverCol_smul_def, quiverIdemE1, quiverIdemE2, quiverArrowAlpha,
      quiverArrowBeta, Matrix.mulVec, dotProduct, Matrix.single]

private lemma quiverIdemE1_smul_col (v : Fin 3 → ULift.{u} (ZMod 2)) :
    quiverIdemE1.{u} • v = ![v 0, 0, v 2] := (quiverCol_smul_idem_or_arrow v).1

private lemma quiverIdemE2_smul_col (v : Fin 3 → ULift.{u} (ZMod 2)) :
    quiverIdemE2.{u} • v = ![0, v 1, 0] := (quiverCol_smul_idem_or_arrow v).2.1

private lemma quiverArrowAlpha_smul_col (v : Fin 3 → ULift.{u} (ZMod 2)) :
    quiverArrowAlpha.{u} • v = ![0, v 0, 0] := (quiverCol_smul_idem_or_arrow v).2.2.1

private lemma quiverArrowBeta_smul_col (v : Fin 3 → ULift.{u} (ZMod 2)) :
    quiverArrowBeta.{u} • v = ![0, 0, v 1] := (quiverCol_smul_idem_or_arrow v).2.2.2

/-- `quiverSubmodU` lies in `serreSaturation quiverClassK quiverClassS`. -/
theorem quiverSubmodU_mem_serreSaturation :
    serreSaturation quiverClassK.{u} quiverClassS.{u}
      (FGModuleCat.of quiverAlgR5.{u} quiverSubmodU.{u}) := by
  have hle : quiverSocleSubmod.{u} ≤ quiverSubmodU.{u} := fun _ hv ↦ hv.1
  have := moduleFinite_of_finite (R := quiverAlgR5.{u}) (V := quiverSocleSubmod.{u})
  have := moduleFinite_of_finite (R := quiverAlgR5.{u}) (V := quiverSubmodU.{u})
  let W₁ := FGModuleCat.of quiverAlgR5.{u} quiverSocleSubmod.{u}
  have hKW₁ : quiverClassK.{u} W₁ := fun ⟨v, _, hv1⟩ ↦ Subtype.ext <| by
    change quiverIdemE2.{u} • v = 0; rw [quiverIdemE2_smul_col, hv1]; ext i; fin_cases i <;> rfl
  let inc : W₁ ⟶ FGModuleCat.of quiverAlgR5.{u} quiverSubmodU.{u} :=
    FGModuleCat.ofHom (Submodule.inclusion hle)
  have : Mono inc := mono_of_injective_fg inc (Submodule.inclusion_injective hle)
  have hSinc : quiverClassS.{u}.isoModSerre inc := by
    rw [quiverClassS.{u}.isoModSerre_iff_of_mono]; intro c
    obtain ⟨⟨u, hu0⟩, rfl⟩ := surjective_of_epi_fg (cokernel.π inc) c
    have hex := exact_of_exact_fg (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk inc (cokernel.π inc) (cokernel.condition inc)) (cokernelIsCokernel inc))
    let w : quiverSocleSubmod.{u} := ⟨quiverIdemE1.{u} • u,
      ⟨by rw [quiverIdemE1_smul_col]; exact hu0, by rw [quiverIdemE1_smul_col]; rfl⟩⟩
    rw [← map_smul]; exact (hex _).mpr ⟨w, rfl⟩
  have := Localization.inverts quiverClassS.{u}.isoModSerre.Q quiverClassS.{u}.isoModSerre inc hSinc
  exact ⟨W₁, hKW₁, ⟨asIso (quiverClassS.{u}.isoModSerre.Q.map inc)⟩⟩

/-- The quotient `M ⧸ U` lies in `quiverClassK`. -/
theorem quiverQuotMod_mem_quiverClassK :
    quiverClassK.{u}
      (FGModuleCat.of quiverAlgR5.{u} ((Fin 3 → ULift.{u} (ZMod 2)) ⧸ quiverSubmodU.{u})) := by
  intro q; obtain ⟨v, rfl⟩ := quiverSubmodU.{u}.mkQ_surjective q
  change quiverIdemE2.{u} • quiverSubmodU.{u}.mkQ v = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (quiverIdemE2.{u} • v) 0 = 0; rw [quiverIdemE2_smul_col]; rfl

/-- `quiverColMod` does not belong to `serreSaturation quiverClassK quiverClassS`. -/
theorem quiverColMod_notMem_serreSaturation :
    ¬ serreSaturation quiverClassK.{u} quiverClassS.{u} quiverColMod.{u} := by
  intro hSat
  obtain ⟨Y, D, g, f, hKY, hg, hf⟩ := mem_serreSaturation_iff_exists_span.mp hSat
  let δ₀ : Fin 3 → ULift.{u} (ZMod 2) := ![1, 0, 0]
  let δ₁ : Fin 3 → ULift.{u} (ZMod 2) := ![0, 1, 0]
  let δ₂ : Fin 3 → ULift.{u} (ZMod 2) := ![0, 0, 1]
  let Cg : FGModuleCat.{u} quiverAlgR5.{u} := cokernel g
  let πg : (Fin 3 → ULift.{u} (ZMod 2)) →ₗ[quiverAlgR5.{u}] Cg := (cokernel.π g).hom.hom
  let gL : D →ₗ[quiverAlgR5.{u}] (Fin 3 → ULift.{u} (ZMod 2)) := g.hom.hom
  have he1_δ₀ : quiverIdemE1.{u} • δ₀ = δ₀ := by rw [quiverIdemE1_smul_col]; rfl
  have hex_g : Function.Exact gL πg := exact_of_exact_fg (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk g (cokernel.π g) (cokernel.condition g)) (cokernelIsCokernel g))
  obtain ⟨d₀, hd₀⟩ := (hex_g δ₀).mp (by rw [← he1_δ₀, map_smul, hg.2 (πg δ₀)])
  let d₁ : D := quiverArrowAlpha.{u} • d₀
  have hgd₁ : gL d₁ = δ₁ := by rw [map_smul, hd₀, quiverArrowAlpha_smul_col]; rfl
  have hex_f := exact_of_exact_fg (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f))
  obtain ⟨k₁, hk₁⟩ := (hex_f (quiverIdemE2.{u} • d₁)).mp (by rw [map_smul, hKY (f.hom.hom d₁)])
  have hδ₂_zero : δ₂ = 0 := calc
    δ₂ = quiverIdemE1.{u} • (quiverArrowBeta.{u} • (quiverIdemE2.{u} • gL d₁)) := by
          rw [hgd₁, quiverIdemE2_smul_col, quiverArrowBeta_smul_col, quiverIdemE1_smul_col]; rfl
    _ = gL ((kernel.ι f).hom.hom (quiverIdemE1.{u} • (quiverArrowBeta.{u} • k₁))) := by simp [hk₁]
    _ = 0 := by rw [hf.1 (quiverArrowBeta.{u} • k₁), map_zero, map_zero]
  exact (one_ne_zero : (1 : ULift.{u} (ZMod 2)) ≠ 0)
    (by simpa [δ₂] using congrFun hδ₂_zero (2 : Fin 3))

/-- **Second half of the `(DPN)` asymmetry & failure of saturation**:
`serreSaturation quiverClassK quiverClassS` is not a Serre class. -/
theorem not_isSerreClass_serreSaturation_quiverClassK_quiverClassS :
    ¬ (serreSaturation quiverClassK.{u} quiverClassS.{u}).IsSerreClass := by
  intro hSerre
  have := moduleFinite_of_finite (R := quiverAlgR5.{u}) (V := quiverSubmodU.{u})
  let Qobj := FGModuleCat.of quiverAlgR5.{u} ((Fin 3 → ULift.{u} (ZMod 2)) ⧸ quiverSubmodU.{u})
  have hSE := shortExact_of_exact_fg (M := FGModuleCat.of quiverAlgR5.{u} quiverSubmodU.{u})
    (N := quiverColMod.{u}) (P := Qobj) quiverSubmodU.{u}.subtype quiverSubmodU.{u}.mkQ
    quiverSubmodU.{u}.injective_subtype quiverSubmodU.{u}.mkQ_surjective
    (LinearMap.exact_subtype_mkQ quiverSubmodU.{u})
  exact quiverColMod_notMem_serreSaturation (hSerre.prop_X₂_of_shortExact hSE
    quiverSubmodU_mem_serreSaturation
    (le_serreSaturation_left _ _ Qobj quiverQuotMod_mem_quiverClassK))

theorem not_isSaturatedAbelian_quiverAlgR5 :
    ¬ IsSaturatedAbelian (FGModuleCat.{u} quiverAlgR5.{u}) := fun h ↦
  not_isSerreClass_serreSaturation_quiverClassK_quiverClassS
    (h.isSerreClass_serreSaturation quiverClassK.{u} quiverClassS.{u})

theorem not_isSaturatedAbelian_smallModel_quiverAlgR5 :
    ¬ IsSaturatedAbelian (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})) := fun h ↦
  not_isSaturatedAbelian_quiverAlgR5
    ((Equivalence.isSaturatedAbelian_iff
      (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u}))).mpr h)

/-- Explicit witness refuting `(AS)` on `FGModuleCat.{u} quiverAlgR5.{u}`. -/
theorem exists_quiverClassK_subobject_of_quiverColMod :
    (∀ ⦃U : FGModuleCat.{u} quiverAlgR5.{u}⦄ (i : U ⟶ quiverColMod.{u}) [Mono i], ¬ IsZero U →
      ∃ (V : FGModuleCat.{u} quiverAlgR5.{u}) (j : V ⟶ U) (_ : Mono j),
        ¬ IsZero V ∧ quiverClassK.{u} V) ∧
      ¬ quiverClassK.{u} quiverColMod.{u} := by
  refine ⟨fun U i _ hUZ ↦ ?_, fun hKM ↦ ?_⟩
  · have : Nontrivial U := by
      rwa [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hUZ
    obtain ⟨u, hu0⟩ := exists_ne (0 : U)
    let iL : U →ₗ[quiverAlgR5.{u}] (Fin 3 → ULift.{u} (ZMod 2)) := i.hom.hom
    have hi_inj := injective_of_mono_fg i
    have hw0 : iL u ≠ 0 := fun h0 ↦ hu0 (hi_inj (by dsimp [iL] at h0; rwa [map_zero]))
    let w := iL u; let δ₂ : Fin 3 → ULift.{u} (ZMod 2) := ![0, 0, 1]
    have hex_u' : ∃ u' : U, iL u' = δ₂ := by
      by_cases hw0_0 : w 0 = 0
      · by_cases hw1_0 : w 1 = 0
        · have hw2 : w 2 = 1 := (ulift_zmod2_eq_zero_or_one (w 2)).resolve_left fun h2 ↦
            hw0 (funext fun k ↦ by fin_cases k; exacts [hw0_0, hw1_0, h2])
          exact ⟨u, funext fun k ↦ by fin_cases k; exacts [hw0_0, hw1_0, hw2]⟩
        · have hw1 := (ulift_zmod2_eq_zero_or_one (w 1)).resolve_left hw1_0
          refine ⟨quiverArrowBeta.{u} • u, ?_⟩
          rw [map_smul]; change quiverArrowBeta.{u} • w = δ₂
          rw [quiverArrowBeta_smul_col, hw1]
      · have hw0_1 := (ulift_zmod2_eq_zero_or_one (w 0)).resolve_left hw0_0
        refine ⟨quiverArrowBeta.{u} • (quiverArrowAlpha.{u} • u), ?_⟩
        rw [map_smul, map_smul]; change quiverArrowBeta.{u} • (quiverArrowAlpha.{u} • w) = δ₂
        rw [quiverArrowAlpha_smul_col, quiverArrowBeta_smul_col, hw0_1]; ext k; fin_cases k <;> rfl
    obtain ⟨u', hu'⟩ := hex_u'; have := Module.Finite.span_singleton quiverAlgR5.{u} u'
    let V := FGModuleCat.of quiverAlgR5.{u} (Submodule.span quiverAlgR5.{u} {u'})
    let j : V ⟶ U := FGModuleCat.ofHom (Submodule.span quiverAlgR5.{u} {u'}).subtype
    have : Mono j := mono_of_injective_fg j (Submodule.span quiverAlgR5.{u} {u'}).injective_subtype
    have hu'0 : u' ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ULift.{u} (ZMod 2)) ≠ 0) <| by
      have hδ₂ : δ₂ 2 = 0 := by rw [← hu', h0, map_zero]; rfl
      simpa [δ₂] using hδ₂.symm
    have hVZ : ¬ IsZero V := by
      rw [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
      exact ⟨⟨⟨u', Submodule.subset_span rfl⟩, 0, fun h ↦ hu'0 (congrArg Subtype.val h)⟩⟩
    have hSocle : ∀ v ∈ Submodule.span quiverAlgR5.{u} {u'}, iL v ∈ quiverSocleSubmod.{u} :=
      fun v hv ↦ Submodule.span_induction (p := fun v _ ↦ iL v ∈ quiverSocleSubmod.{u})
        (fun x hx ↦ by rcases Set.mem_singleton_iff.mp hx with rfl; rw [hu']; exact ⟨rfl, rfl⟩)
        (by rw [map_zero]; exact quiverSocleSubmod.{u}.zero_mem)
        (fun x y _ _ ihx ihy ↦ by rw [map_add]; exact quiverSocleSubmod.{u}.add_mem ihx ihy)
        (fun A x _ ihx ↦ by rw [map_smul]; exact quiverSocleSubmod.{u}.smul_mem A ihx) hv
    exact ⟨V, j, inferInstance, hVZ, fun ⟨v, hv⟩ ↦ Subtype.ext (hi_inj <| by
      change iL (quiverIdemE2.{u} • v) = iL 0
      rw [map_smul, map_zero, quiverIdemE2_smul_col, (hSocle v hv).2]
      ext k; fin_cases k <;> rfl)⟩
  · have hδ₁ : (quiverIdemE2.{u} • ![0, (1 : ULift.{u} (ZMod 2)), 0]) 1 = 0 :=
      congrFun (hKM ![0, 1, 0]) 1
    rw [quiverIdemE2_smul_col] at hδ₁; exact one_ne_zero hδ₁

theorem not_isSerreDetectedBySubobjects_quiverAlgR5 :
    ¬ IsSerreDetectedBySubobjects (FGModuleCat.{u} quiverAlgR5.{u}) := fun hAS ↦
  let ⟨hSub, hNotK⟩ := exists_quiverClassK_subobject_of_quiverColMod.{u}
  hNotK (((isSerreDetectedBySubobjects_iff_mono _).mp hAS) quiverClassK.{u} quiverColMod.{u} hSub)

theorem not_isSerreDetectedBySubobjects_smallModel_quiverAlgR5 :
    ¬ IsSerreDetectedBySubobjects (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})) := fun h ↦
  not_isSerreDetectedBySubobjects_quiverAlgR5
    ((Equivalence.isSerreDetectedBySubobjects_iff
      (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u}))).mpr h)

/-- Transported Serre class `K` on `SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})`. -/
noncomputable def quiverSmallClassK :
    ObjectProperty (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})) :=
  quiverClassK.{u}.inverseImage (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})).inverse

/-- Transported Serre class `S` on `SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})`. -/
noncomputable def quiverSmallClassS :
    ObjectProperty (SmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})) :=
  quiverClassS.{u}.inverseImage (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})).inverse

/-- `quiverSmallClassK` is a Serre class on the small model. -/
instance instIsSerreClassQuiverSmallClassK : quiverSmallClassK.{u}.IsSerreClass :=
  inferInstanceAs (quiverClassK.{u}.inverseImage _).IsSerreClass

/-- `quiverSmallClassS` is a Serre class on the small model. -/
instance instIsSerreClassQuiverSmallClassS : quiverSmallClassS.{u}.IsSerreClass :=
  inferInstanceAs (quiverClassS.{u}.inverseImage _).IsSerreClass

theorem isSerreClass_serreSaturation_quiverSmallClassS_quiverSmallClassK :
    (serreSaturation quiverSmallClassS.{u} quiverSmallClassK.{u}).IsSerreClass :=
  (Equivalence.isSerreClass_serreSaturation_iff
    (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})).symm
    quiverClassS.{u} quiverClassK.{u}).mp isSerreClass_serreSaturation_quiverClassS_quiverClassK

theorem not_isSerreClass_serreSaturation_quiverSmallClassK_quiverSmallClassS :
    ¬ (serreSaturation quiverSmallClassK.{u} quiverSmallClassS.{u}).IsSerreClass :=
  fun h ↦ not_isSerreClass_serreSaturation_quiverClassK_quiverClassS
    ((Equivalence.isSerreClass_serreSaturation_iff
      (equivSmallModel.{u} (FGModuleCat.{u} quiverAlgR5.{u})).symm
      quiverClassK.{u} quiverClassS.{u}).mpr h)

end QuiverCounterexample

end Papers.arxiv_2609_06428
