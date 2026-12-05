module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12713.Defs
public import Papers.arxiv_2602_12713.JacobianAndDirect
public import Papers.arxiv_2602_12713.MatrixFunctionalEq.ScalingAndSeparation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Symmetric Gradients and Partial Derivatives for Matrix GIG Functional Equations

This module formalizes Section 2.5 (`\eqref{r1}`–`\eqref{Dy}`, lines 458–501) and the shared
Fréchet derivative / symmetric-gradient infrastructure used across Sections 2.6–2.9 of Letac,
Piccioni, and Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Symmetric gradient API (`symGrad`, `fderiv_eq_trace_symGrad_mul`, `coe_symGrad_apply`,
   `eq_symGrad_of_fderiv_eq_trace`)**: inner-product dual representation of `fderiv ℝ f x` on
   `SymMat r`.
2. **Cone constancy & homogeneity (`is_const_on_posDefCone_of_fderiv_eq_zero`,
   `symGrad_smul`, `symGrad_homog_one`, `fderiv_symGrad_smul`, `fderiv_symGrad_inv_smul`,
   `symMat_eq_trace_of_symGrad_const`)**: mean-value constancy on the convex cone `posDefCone r`
   and Euler/scaling relations for `symGrad`.
3. **Partial Fréchet derivatives (`hasFDerivAt_symPsi_fst_inv_left`,
   `hasFDerivAt_symPsi_snd_inv_right`, `hasFDerivAt_symPsi_fst_inv_right`,
   `hasFDerivAt_symPsi_snd_inv_left`, `\eqref{dux}`–`\eqref{dvx}`)**: explicit derivatives of
   `u⁻¹(x, y)` and `v⁻¹(x, y)` along `x` and `y`, plus differentiated functional equations
   (`eq_symGrad_add_of_symPsi_inv_eq`) and sandwich derivatives (`hasFDerivAt_conj_sandwich`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2602_12713

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

section SymmetricGradientAndConeCalculus

/-- The symmetric gradient `∇f(x) ∈ SymMat r` characterized by `Df(x)[h] = tr(∇f(x) h)`. -/
@[expose] def symGrad {r : ℕ} (f : SymMat r → ℝ) (x : SymMat r) : SymMat r :=
  (InnerProductSpace.toDual ℝ (SymMat r)).symm (fderiv ℝ f x)

/-- Definitional unfolding of `symGrad`. -/
theorem symGrad_def {r : ℕ} (f : SymMat r → ℝ) (x : SymMat r) :
    symGrad f x = (InnerProductSpace.toDual ℝ (SymMat r)).symm (fderiv ℝ f x) :=
  rfl

/-- Trace representation `fderiv ℝ f x h = ((symGrad f x : Matrix) * h).trace`. -/
theorem fderiv_eq_trace_symGrad_mul {r : ℕ} (f : SymMat r → ℝ) (x h : SymMat r) :
    fderiv ℝ f x h =
      ((symGrad f x : Matrix (Fin r) (Fin r) ℝ) * (h : Matrix (Fin r) (Fin r) ℝ)).trace := by
  have h1 : inner ℝ (symGrad f x) h = fderiv ℝ f x h := by
    rw [symGrad_def]
    exact InnerProductSpace.toDual_symm_apply
  rw [← h1, real_inner_comm, selfAdjoint.inner_eq_trace_mul]

/-- Entrywise representation `(symGrad f x) i j = fderiv ℝ f x (TauCeti.symmetricEntry i j)`. -/
theorem coe_symGrad_apply {r : ℕ} (f : SymMat r → ℝ) (x : SymMat r) (i j : Fin r) :
    (symGrad f x : Matrix (Fin r) (Fin r) ℝ) i j = fderiv ℝ f x (TauCeti.symmetricEntry i j) := by
  rw [fderiv_eq_trace_symGrad_mul, Matrix.trace_mul_comm]
  exact (TauCeti.trace_symmetricEntry_mul_coe i j (symGrad f x)).symm

/-- Uniqueness of `symGrad f x` from its trace pairing against all `h : SymMat r`. -/
theorem eq_symGrad_of_fderiv_eq_trace {r : ℕ} {f : SymMat r → ℝ} {x G : SymMat r}
    (hG : ∀ h : SymMat r,
      fderiv ℝ f x h = ((G : Matrix (Fin r) (Fin r) ℝ) * (h : Matrix (Fin r) (Fin r) ℝ)).trace) :
    G = symGrad f x := by
  refine (InnerProductSpace.toDual ℝ (SymMat r)).injective ?_
  ext h
  rw [symGrad_def, LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_comm, selfAdjoint.inner_eq_trace_mul, hG h]

/-- If `f` is `ContDiffOn ℝ 2` on `posDefCone r`, then `symGrad f` is `ContDiffOn ℝ 1`. -/
theorem contDiffOn_symGrad {r : ℕ} {f : SymMat r → ℝ} (hf : ContDiffOn ℝ 2 f (posDefCone r)) :
    ContDiffOn ℝ 1 (symGrad f) (posDefCone r) :=
  (InnerProductSpace.toDual ℝ (SymMat r)).symm.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (TauCeti.isOpen_posDefMatrix r) (by norm_num))

/-- If `f` is `ContDiffOn ℝ 2` on `posDefCone r`, then `symGrad f` is `DifferentiableOn` it. -/
theorem differentiableOn_symGrad {r : ℕ} {f : SymMat r → ℝ}
    (hf : ContDiffOn ℝ 2 f (posDefCone r)) : DifferentiableOn ℝ (symGrad f) (posDefCone r) :=
  (contDiffOn_symGrad hf).differentiableOn (by norm_num)

private lemma convex_posDefCone (r : ℕ) : Convex ℝ (posDefCone r) := by
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add] at hab
    subst hab
    simpa using hy
  · by_cases hb0 : b = 0
    · subst hb0
      rw [add_zero] at hab
      subst hab
      simpa using hx
    · exact mem_posDefCone_iff.mpr ((hx.smul (lt_of_le_of_ne ha (Ne.symm ha0))).add_posSemidef
        (hy.smul (lt_of_le_of_ne hb (Ne.symm hb0))).posSemidef)

/-- A differentiable function with vanishing `fderiv` on `posDefCone r` is constant there. -/
theorem is_const_on_posDefCone_of_fderiv_eq_zero {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : SymMat r → E}
    (hg_diff : DifferentiableOn ℝ g (posDefCone r))
    (hg_zero : ∀ x ∈ posDefCone r, fderiv ℝ g x = 0) :
    ∀ x ∈ posDefCone r, g x = g (symOne r) := fun x hx ↦
  (convex_posDefCone r).is_const_of_fderivWithin_eq_zero hg_diff (fun z hz ↦ by
    have h1 : fderivWithin ℝ g (posDefCone r) z = fderiv ℝ g z :=
      fderivWithin_of_isOpen (TauCeti.isOpen_posDefMatrix r) hz
    rw [h1, hg_zero z hz])
    hx (symOne_mem_posDefCone r)

end SymmetricGradientAndConeCalculus

section SymPsiPartialDerivatives

private lemma mat_smul_inv {r : ℕ} {M : Mat r} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit]

private lemma coe_symCongrCLM_apply {r : ℕ} (M : Mat r) (A : SymMat r) :
    ((Matrix.symmetricCongruenceLinearMap M).toContinuousLinearMap A : Mat r) =
      M * (A : Mat r) * Mᵀ :=
  Matrix.coe_symmetricCongruenceLinearMap_apply M A

/-- Partial-fraction representation of `(symPsi α β x y).1⁻¹` on `posDefCone r`. -/
theorem coe_symPsi_fst_inv_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : SymMat r} (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    (TauCeti.symmetricInv (symPsi α β x y).1 : Matrix (Fin r) (Fin r) ℝ) =
      (α / β) • (y : Matrix (Fin r) (Fin r) ℝ) -
        ((α - β) / β) • ((y : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
          (y : Matrix (Fin r) (Fin r) ℝ)) := by
  have hβxy : (β • x + y ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx hy hβ.le)
  have hαxy : (α • (x : Mat r) + y).PosDef := posDef_smul_add hx hy hα.le
  rw [TauCeti.coe_symmetricInv, coe_symPsi_fst hx hy hα.le hβ.le, psiMap_fst,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hαxy.det_pos.ne'.isUnit,
    Matrix.nonsing_inv_nonsing_inv _ hy.det_pos.ne'.isUnit]
  have hlin : α • (x : Mat r) + y =
      (α / β) • ((β • x + y : SymMat r) : Mat r) - ((α - β) / β) • (y : Mat r) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add, smul_smul,
      div_mul_cancel₀ _ hβ.ne']
    have hcoeff : α / β - (α - β) / β = 1 := by field_simp [hβ.ne']; ring
    calc α • (x : Mat r) + (y : Mat r)
        = α • (x : Mat r) + (α / β - (α - β) / β) • (y : Mat r) := by rw [hcoeff, one_smul]
      _ = α • (x : Mat r) + (α / β) • (y : Mat r) - ((α - β) / β) • (y : Mat r) := by
          rw [sub_smul, add_sub_assoc]
  have hinv_cancel : ((β • x + y : SymMat r) : Mat r)⁻¹ *
      ((β • x + y : SymMat r) : Mat r) = 1 := Matrix.nonsing_inv_mul _ hβxy.det_pos.ne'.isUnit
  rw [hlin, Submodule.coe_add, Submodule.coe_smul_of_tower]
  have hmul1 : (β • (x : Mat r) + (y : Mat r))⁻¹ *
      ((α / β) • (β • (x : Mat r) + (y : Mat r)) - ((α - β) / β) • (y : Mat r)) =
      (α / β) • 1 - ((α - β) / β) • ((β • (x : Mat r) + (y : Mat r))⁻¹ * (y : Mat r)) := by
    rw [Matrix.mul_sub, mul_smul_comm, mul_smul_comm]
    have hinv' : (β • (x : Mat r) + (y : Mat r))⁻¹ * (β • (x : Mat r) + (y : Mat r)) = 1 := by
      simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower] using hinv_cancel
    rw [hinv']
  rw [Matrix.mul_assoc (y : Mat r), hmul1, Matrix.mul_sub, mul_smul_comm, mul_smul_comm,
    Matrix.mul_one]

/-- Partial-fraction representation of `(symPsi α β x y).2⁻¹` on `posDefCone r`. -/
theorem coe_symPsi_snd_inv_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : SymMat r} (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    (TauCeti.symmetricInv (symPsi α β x y).2 : Matrix (Fin r) (Fin r) ℝ) =
      (x : Matrix (Fin r) (Fin r) ℝ) +
        (α - β) • ((x : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
          (x : Matrix (Fin r) (Fin r) ℝ)) := by
  have hβxy : (β • x + y ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx hy hβ.le)
  have hαxy : (α • (x : Mat r) + y).PosDef := posDef_smul_add hx hy hα.le
  rw [TauCeti.coe_symmetricInv, coe_symPsi_snd hx hy hα.le hβ.le, psiMap_snd,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hαxy.det_pos.ne'.isUnit,
    Matrix.nonsing_inv_nonsing_inv _ hx.det_pos.ne'.isUnit]
  have hlin : α • (x : Mat r) + y =
      ((β • x + y : SymMat r) : Mat r) + (α - β) • (x : Mat r) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, sub_smul]
    abel
  have hinv_cancel : ((β • x + y : SymMat r) : Mat r)⁻¹ *
      ((β • x + y : SymMat r) : Mat r) = 1 := Matrix.nonsing_inv_mul _ hβxy.det_pos.ne'.isUnit
  rw [hlin, Submodule.coe_add, Submodule.coe_smul_of_tower]
  have hmul1 : (β • (x : Mat r) + (y : Mat r))⁻¹ *
      (β • (x : Mat r) + (y : Mat r) + (α - β) • (x : Mat r)) =
      1 + (α - β) • ((β • (x : Mat r) + (y : Mat r))⁻¹ * (x : Mat r)) := by
    rw [Matrix.mul_add, mul_smul_comm]
    have hinv' : (β • (x : Mat r) + (y : Mat r))⁻¹ * (β • (x : Mat r) + (y : Mat r)) = 1 := by
      simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower] using hinv_cancel
    rw [hinv']
  rw [Matrix.mul_assoc (x : Mat r), hmul1, Matrix.mul_add, mul_smul_comm, Matrix.mul_one]

/-- Partial Fréchet derivative of `x ↦ (symPsi α β x y).1⁻¹`: `D_x(u⁻¹)(h) = (α - β) y z h z y`. -/
theorem hasFDerivAt_symPsi_fst_inv_left {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x₀ y : SymMat r} (hx₀ : x₀ ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    HasFDerivAt (fun x : SymMat r ↦ TauCeti.symmetricInv (symPsi α β x y).1)
      ((α - β) • (Matrix.symmetricCongruenceLinearMap
        ((y : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x₀ + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)
      x₀ := by
  have hβx₀y : (β • x₀ + y ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx₀ hy hβ.le)
  have hlin1 : HasFDerivAt (fun x : SymMat r ↦ β • x + y)
      (β • ContinuousLinearMap.id ℝ (SymMat r)) x₀ := by
    simpa using ((hasFDerivAt_id x₀).const_smul β).add_const y
  have hinv := (TauCeti.hasFDerivAt_symmetricInv hβx₀y.det_pos.ne'.isUnit).comp x₀ hlin1
  let L : SymMat r →L[ℝ] SymMat r :=
    (-((α - β) / β)) • (Matrix.symmetricCongruenceLinearMap (y : Mat r)).toContinuousLinearMap
  refine (((L.hasFDerivAt.comp x₀ hinv).const_add ((α / β) • y)).congr_of_eventuallyEq
      ?_).congr_fderiv ?_
  · filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hx₀] with x hx
    apply Subtype.ext
    rw [coe_symPsi_fst_inv_eq hα hβ hx hy]
    dsimp only [Function.comp_apply, L]
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower]
    change (α / β) • (y : Mat r) - ((α - β) / β) • ((y : Mat r) *
        ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)) = (α / β) • (y : Mat r) +
      ((-((α - β) / β)) • ((Matrix.symmetricCongruenceLinearMap (y : Mat r)).toContinuousLinearMap
        (TauCeti.symmetricInv (β • x + y)) : SymMat r) : Mat r)
    rw [coe_symCongrCLM_apply, symMat_transpose, TauCeti.coe_symmetricInv, neg_smul, sub_eq_add_neg]
  · ext h : 1
    apply Subtype.ext
    dsimp only [ContinuousLinearMap.comp_apply, L]
    simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
      Submodule.coe_smul_of_tower, Submodule.coe_neg, coe_symCongrCLM_apply, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, symMat_transpose, mul_neg, neg_mul, smul_neg, neg_smul,
      neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    field_simp [hβ.ne']

/-- Partial Fréchet derivative of `y ↦ (symPsi α β x y).2⁻¹`: `D_y(v⁻¹)(h) = -(α - β) x z h z x`. -/
theorem hasFDerivAt_symPsi_snd_inv_right {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r) :
    HasFDerivAt (fun y : SymMat r ↦ TauCeti.symmetricInv (symPsi α β x y).2)
      (-(α - β) • (Matrix.symmetricCongruenceLinearMap
        ((x : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)
      y₀ := by
  have hβxy₀ : (β • x + y₀ ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx hy₀ hβ.le)
  have hlin1 : HasFDerivAt (fun y : SymMat r ↦ β • x + y)
      (ContinuousLinearMap.id ℝ (SymMat r)) y₀ := by
    simpa using (hasFDerivAt_id y₀).const_add (β • x)
  have hinv := (TauCeti.hasFDerivAt_symmetricInv hβxy₀.det_pos.ne'.isUnit).comp y₀ hlin1
  let L : SymMat r →L[ℝ] SymMat r :=
    (α - β) • (Matrix.symmetricCongruenceLinearMap (x : Mat r)).toContinuousLinearMap
  refine (((L.hasFDerivAt.comp y₀ hinv).const_add x).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hy₀] with y hy
    apply Subtype.ext
    rw [coe_symPsi_snd_inv_eq hα hβ hx hy]
    dsimp only [Function.comp_apply, L]
    simp only [Submodule.coe_add, FunLike.coe_smul, Pi.smul_apply, Submodule.coe_smul_of_tower,
      coe_symCongrCLM_apply, symMat_transpose, TauCeti.coe_symmetricInv]
  · ext h : 1
    apply Subtype.ext
    dsimp only [ContinuousLinearMap.comp_apply, L]
    simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
      Submodule.coe_smul_of_tower, Submodule.coe_neg, coe_symCongrCLM_apply, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, symMat_transpose, mul_neg, neg_mul, smul_neg, neg_smul,
      mul_assoc]

/-- Partial Fréchet derivative of `y ↦ (symPsi α β x y).1⁻¹`:
`D_y(u⁻¹)(h) = h + β (α - β) x z h z x`. -/
theorem hasFDerivAt_symPsi_fst_inv_right {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r) :
    HasFDerivAt (fun y : SymMat r ↦ TauCeti.symmetricInv (symPsi α β x y).1)
      (ContinuousLinearMap.id ℝ (SymMat r) +
        (β * (α - β)) • (Matrix.symmetricCongruenceLinearMap
          ((x : Matrix (Fin r) (Fin r) ℝ) *
            ((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)
      y₀ := by
  have hd_v := (hasFDerivAt_symPsi_snd_inv_right hα hβ hx hy₀).const_smul β
  have hd_rhs : HasFDerivAt (fun y : SymMat r ↦ α • x + y)
      (ContinuousLinearMap.id ℝ (SymMat r)) y₀ := by
    simpa using (hasFDerivAt_id y₀).const_add (α • x)
  refine ((hd_rhs.sub hd_v).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hy₀] with y hy
    apply Subtype.ext
    have hid := psiMap_inv_add_smul_inv (r := r) (α := α) (β := β) hx.isUnit hy.isUnit
      (isUnit_smul_add hx hy hα.le) (isUnit_smul_add hx hy hβ.le)
    simp only [Pi.sub_apply, Pi.smul_apply, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_smul_of_tower, TauCeti.coe_symmetricInv,
      coe_symPsi_fst hx hy hα.le hβ.le, coe_symPsi_snd hx hy hα.le hβ.le, ← hid]
    abel
  · ext h : 1
    apply Subtype.ext
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id',
      id_eq, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower]
    module

/-- Partial Fréchet derivative of `x ↦ (symPsi α β x y).2⁻¹`:
`D_x(v⁻¹)(h) = (α / β) h - ((α - β) / β) y z h z y`. -/
theorem hasFDerivAt_symPsi_snd_inv_left {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x₀ y : SymMat r} (hx₀ : x₀ ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    HasFDerivAt (fun x : SymMat r ↦ TauCeti.symmetricInv (symPsi α β x y).2)
      ((α / β) • ContinuousLinearMap.id ℝ (SymMat r) -
        ((α - β) / β) • (Matrix.symmetricCongruenceLinearMap
          ((y : Matrix (Fin r) (Fin r) ℝ) *
            ((β • x₀ + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)
      x₀ := by
  have hd_u := hasFDerivAt_symPsi_fst_inv_left hα hβ hx₀ hy
  have hd_rhs : HasFDerivAt (fun x : SymMat r ↦ α • x + y)
      (α • ContinuousLinearMap.id ℝ (SymMat r)) x₀ := by
    simpa using ((hasFDerivAt_id x₀).const_smul α).add_const y
  refine (((hd_rhs.sub hd_u).const_smul β⁻¹).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hx₀] with x hx
    apply Subtype.ext
    have hid := psiMap_inv_add_smul_inv (r := r) (α := α) (β := β) hx.isUnit hy.isUnit
      (isUnit_smul_add hx hy hα.le) (isUnit_smul_add hx hy hβ.le)
    simp only [Pi.smul_apply, Pi.sub_apply, Submodule.coe_smul_of_tower, Submodule.coe_sub,
      Submodule.coe_add, TauCeti.coe_symmetricInv, coe_symPsi_fst hx hy hα.le hβ.le,
      coe_symPsi_snd hx hy hα.le hβ.le, ← hid, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hβ.ne', one_smul]
  · ext h : 1
    apply Subtype.ext
    simp only [FunLike.coe_smul, Pi.smul_apply, sub_apply, ContinuousLinearMap.coe_id', id_eq,
      Submodule.coe_smul_of_tower, Submodule.coe_sub, smul_sub, smul_smul, inv_mul_eq_div]

section MatrixNormsFrobenius
open scoped Matrix.Norms.Frobenius

/-- Fréchet derivative of `y ↦ (β • x + y)⁻¹ * y`:
`D_y((β x + y)⁻¹ y)[h] = β (β x + y)⁻¹ h (β x + y)⁻¹ x`. -/
theorem hasFDerivAt_inv_add_mul_right {r : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r) :
    ∃ Dφ : SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ,
      HasFDerivAt (fun y : SymMat r ↦
        ((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ * (y : Matrix (Fin r) (Fin r) ℝ))
        Dφ y₀ ∧
      ∀ h : SymMat r, Dφ h = β • (((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
        (h : Matrix (Fin r) (Fin r) ℝ) *
        ((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
        (x : Matrix (Fin r) (Fin r) ℝ)) := by
  have hβxy₀ : (β • x + y₀ ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx hy₀ hβ.le)
  have hlin1 : HasFDerivAt (fun y : SymMat r ↦ β • x + y)
      (ContinuousLinearMap.id ℝ (SymMat r)) y₀ := by
    simpa using (hasFDerivAt_id y₀).const_add (β • x)
  have hinv := (TauCeti.hasFDerivAt_symmetricInv hβxy₀.det_pos.ne'.isUnit).comp y₀ hlin1
  let L2 : SymMat r →L[ℝ] Mat r :=
    { toFun := fun M : SymMat r ↦ (-β) • ((M : Mat r) * x)
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, Matrix.add_mul, smul_add]
      map_smul' := fun (c : ℝ) _ ↦ by
        simp only [Submodule.coe_smul_of_tower, smul_mul_assoc, smul_smul, mul_comm c (-β),
          RingHom.id_apply]
      cont := ((continuous_subtype_val.mul continuous_const).const_smul (-β)) }
  refine ⟨_, ((L2.hasFDerivAt.comp y₀ hinv).const_add (1 : Mat r)).congr_of_eventuallyEq ?_,
      fun h ↦ ?_⟩
  · filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hy₀] with y hy
    have hβxy : (β • x + y ∈ posDefCone r) := mem_posDefCone_iff.mpr (posDef_smul_add hx hy hβ.le)
    dsimp only [Function.comp_apply, L2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [TauCeti.coe_symmetricInv]
    have hid : ((β • x + y : SymMat r) : Mat r)⁻¹ * ((β • x + y : SymMat r) : Mat r) = 1 :=
      Matrix.nonsing_inv_mul _ hβxy.det_pos.ne'.isUnit
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.mul_add, mul_smul_comm] at hid
    calc ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r)
        = ((β • x + y : SymMat r) : Mat r)⁻¹ * (y : Mat r) +
          (β • (((β • x + y : SymMat r) : Mat r)⁻¹ * (x : Mat r)) +
            (-β) • (((β • x + y : SymMat r) : Mat r)⁻¹ * (x : Mat r))) := by
              rw [neg_smul, add_neg_cancel, add_zero]
      _ = 1 + (-β) • (((β • x + y : SymMat r) : Mat r)⁻¹ * (x : Mat r)) := by
            rw [Submodule.coe_add, Submodule.coe_smul_of_tower, ← add_assoc,
              add_comm _ (β • _), hid]
  · dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, L2]
    rw [neg_apply, ContinuousLinearMap.coe_id', id_eq, Submodule.coe_neg, coe_symCongrCLM_apply,
      Matrix.transpose_nonsing_inv, symMat_transpose, neg_mul, smul_neg, neg_smul,
      neg_neg, mul_assoc]

/-- Product-rule derivative of a congruence sandwich `y ↦ φ y * G y * (φ y)ᵀ`. -/
theorem hasFDerivAt_conj_sandwich {r : ℕ}
    {φ : SymMat r → Matrix (Fin r) (Fin r) ℝ} {Dφ : SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ}
    {G : SymMat r → Matrix (Fin r) (Fin r) ℝ} {DG : SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ}
    {y₀ : SymMat r} (hφ : HasFDerivAt φ Dφ y₀) (hG : HasFDerivAt G DG y₀) :
    ∃ L : SymMat r →L[ℝ] Matrix (Fin r) (Fin r) ℝ,
      HasFDerivAt (fun y : SymMat r ↦ φ y * G y * (φ y)ᵀ) L y₀ ∧
      ∀ h : SymMat r, L h = (Dφ h * G y₀ + φ y₀ * DG h) * (φ y₀)ᵀ + φ y₀ * G y₀ * (Dφ h)ᵀ := by
  let transL : Mat r →L[ℝ] Mat r :=
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul,
      cont := continuous_matrix fun i j ↦ continuous_apply_apply j i }
  refine ⟨_, (hφ.mul' hG).mul' (transL.hasFDerivAt.comp y₀ hφ), fun h ↦ ?_⟩
  dsimp only [transL]
  change (φ y₀ * G y₀) * (Dφ h)ᵀ + (φ y₀ * DG h + Dφ h * G y₀) * (φ y₀)ᵀ =
    (Dφ h * G y₀ + φ y₀ * DG h) * (φ y₀)ᵀ + φ y₀ * G y₀ * (Dφ h)ᵀ
  simp only [Matrix.add_mul, mul_assoc]
  abel

end MatrixNormsFrobenius

/-- Gradient scaling under `0`-homogeneity `f (ρ • z) = f z`. -/
theorem symGrad_smul {r : ℕ} {f : SymMat r → ℝ} {w : SymMat r} {ρ : ℝ}
    (hscale : ∀ z ∈ posDefCone r, f (ρ • z) = f z) (hw : w ∈ posDefCone r) (hρ : ρ ≠ 0) :
    symGrad f (ρ • w) = ρ⁻¹ • symGrad f w := by
  have hev : (fun z : SymMat r ↦ f (ρ • z)) =ᶠ[𝓝 w] f := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz using hscale z hz
  have hd_eq : fderiv ℝ (fun z : SymMat r ↦ f (ρ • z)) w = fderiv ℝ f w := hev.fderiv_eq
  rw [show (fun z : SymMat r ↦ f (ρ • z)) = (f <| ρ • ·) from rfl,
    fderiv_comp_smul (f := f) (x := w) ρ] at hd_eq
  refine (eq_symGrad_of_fderiv_eq_trace fun h ↦ ?_).symm
  have h1 : fderiv ℝ f (ρ • w) h = ρ⁻¹ * (ρ • fderiv ℝ f (ρ • w)) h := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hρ]
  rw [h1, hd_eq, fderiv_eq_trace_symGrad_mul, Submodule.coe_smul_of_tower, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul]

/-- Gradient invariance under `1`-homogeneity `f (ρ • z) = ρ * f z`. -/
theorem symGrad_homog_one {r : ℕ} {f : SymMat r → ℝ} {w : SymMat r} {ρ : ℝ}
    (hscale : ∀ z ∈ posDefCone r, f (ρ • z) = ρ * f z) (hw : w ∈ posDefCone r) (hρ : ρ ≠ 0)
    (hf : DifferentiableOn ℝ f (posDefCone r)) : symGrad f (ρ • w) = symGrad f w := by
  have hρpos := (TauCeti.isOpen_posDefMatrix r).mem_nhds hw
  have hev : (fun z : SymMat r ↦ f (ρ • z)) =ᶠ[𝓝 w] fun z ↦ ρ * f z := by
    filter_upwards [hρpos] with z hz using hscale z hz
  have hd_eq : fderiv ℝ (fun z : SymMat r ↦ f (ρ • z)) w = fderiv ℝ (fun z ↦ ρ * f z) w :=
    hev.fderiv_eq
  rw [show (fun z : SymMat r ↦ f (ρ • z)) = (f <| ρ • ·) from rfl,
    fderiv_comp_smul (f := f) (x := w) ρ, fderiv_const_mul (hf.differentiableAt hρpos)] at hd_eq
  refine (eq_symGrad_of_fderiv_eq_trace fun h ↦ ?_).symm
  have h1 : fderiv ℝ f (ρ • w) h = ρ⁻¹ * (ρ • fderiv ℝ f (ρ • w)) h := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hρ]
  rw [h1, DFunLike.congr_fun hd_eq h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hρ, fderiv_eq_trace_symGrad_mul]

/-- Hessian scaling when `symGrad f` is `0`-homogeneous. -/
theorem fderiv_symGrad_smul {r : ℕ} {f : SymMat r → ℝ} {w : SymMat r} {ρ : ℝ}
    (hscale : ∀ z ∈ posDefCone r, symGrad f (ρ • z) = symGrad f z)
    (hw : w ∈ posDefCone r) (hρ : ρ ≠ 0) :
    fderiv ℝ (symGrad f) (ρ • w) = ρ⁻¹ • fderiv ℝ (symGrad f) w := by
  have hev : (fun z : SymMat r ↦ symGrad f (ρ • z)) =ᶠ[𝓝 w] symGrad f := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz using hscale z hz
  have hd_eq : fderiv ℝ (fun z : SymMat r ↦ symGrad f (ρ • z)) w =
      fderiv ℝ (symGrad f) w := hev.fderiv_eq
  rw [show (fun z : SymMat r ↦ symGrad f (ρ • z)) = (symGrad f <| ρ • ·) from rfl,
    fderiv_comp_smul (f := symGrad f) (x := w) ρ] at hd_eq
  ext h : 1
  have h1 : fderiv ℝ (symGrad f) (ρ • w) h = ρ⁻¹ • (ρ • fderiv ℝ (symGrad f) (ρ • w)) h := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  rw [h1, hd_eq]
  rfl

/-- Hessian scaling when `symGrad f` is `(-1)`-homogeneous. -/
theorem fderiv_symGrad_inv_smul {r : ℕ} {f : SymMat r → ℝ} {w : SymMat r} {ρ : ℝ}
    (hscale : ∀ z ∈ posDefCone r, symGrad f (ρ • z) = ρ⁻¹ • symGrad f z)
    (hw : w ∈ posDefCone r) (hρ : ρ ≠ 0) (hf_cd : ContDiffOn ℝ 2 f (posDefCone r)) :
    fderiv ℝ (symGrad f) (ρ • w) = (ρ ^ 2)⁻¹ • fderiv ℝ (symGrad f) w := by
  have hev : (fun z : SymMat r ↦ symGrad f (ρ • z)) =ᶠ[𝓝 w] fun z ↦ ρ⁻¹ • symGrad f z := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hw] with z hz using hscale z hz
  have hd_eq : fderiv ℝ (fun z : SymMat r ↦ symGrad f (ρ • z)) w =
      fderiv ℝ (fun z ↦ ρ⁻¹ • symGrad f z) w := hev.fderiv_eq
  have hdiff := (differentiableOn_symGrad hf_cd).differentiableAt
    ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)
  have hd_s : fderiv ℝ (fun z ↦ ρ⁻¹ • symGrad f z) w = ρ⁻¹ • fderiv ℝ (symGrad f) w :=
    fderiv_const_smul (c := ρ⁻¹) hdiff
  rw [show (fun z : SymMat r ↦ symGrad f (ρ • z)) = (symGrad f <| ρ • ·) from rfl,
    fderiv_comp_smul (f := symGrad f) (x := w) ρ, hd_s] at hd_eq
  ext h : 1
  have h1 : fderiv ℝ (symGrad f) (ρ • w) h = ρ⁻¹ • (ρ • fderiv ℝ (symGrad f) (ρ • w)) h := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  rw [h1, hd_eq, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← mul_inv, sq]
  rfl

/-- Ray evaluation `u(x, ρ x)⁻¹ = (ρ (α + ρ) / (β + ρ)) • x`. -/
theorem symPsi_fst_inv_smul {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : SymMat r} (hx : x ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.symmetricInv (symPsi α β x (ρ • x)).1 = (ρ * (α + ρ) / (β + ρ)) • x := by
  have hβρ : β + ρ ≠ 0 := (add_pos hβ hρ).ne'
  apply Subtype.ext
  rw [coe_symPsi_fst_inv_eq hα hβ hx (posDefCone_smul hx hρ), Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower]
  have hsum : ((β • x + ρ • x : SymMat r) : Mat r) = (β + ρ) • (x : Mat r) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, ← add_smul]
  rw [hsum, mat_smul_inv hx hβρ]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit, Matrix.mul_one, smul_smul, ← sub_smul]
  congr 1
  field_simp [hβ.ne', hβρ]
  ring

/-- Ray evaluation `v(x, ρ x)⁻¹ = ((α + ρ) / (β + ρ)) • x`. -/
theorem symPsi_snd_inv_smul {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : SymMat r} (hx : x ∈ posDefCone r) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.symmetricInv (symPsi α β x (ρ • x)).2 = ((α + ρ) / (β + ρ)) • x := by
  have hβρ : β + ρ ≠ 0 := (add_pos hβ hρ).ne'
  apply Subtype.ext
  rw [coe_symPsi_snd_inv_eq hα hβ hx (posDefCone_smul hx hρ), Submodule.coe_smul_of_tower]
  have hsum : ((β • x + ρ • x : SymMat r) : Mat r) = (β + ρ) • (x : Mat r) := by
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, ← add_smul]
  rw [hsum, mat_smul_inv hx hβρ, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc (x : Mat r),
    Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit, Matrix.mul_one, smul_smul]
  conv_lhs => lhs; rw [← one_smul ℝ (x : Mat r)]
  rw [← add_smul]
  congr 1
  field_simp [hβρ]
  ring

private lemma symMat_eq_symGrad_add_of_comp_hasFDerivAt {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : SymMat r → ℝ} (hf : DifferentiableOn ℝ f (posDefCone r))
    (hg : DifferentiableOn ℝ g (posDefCone r))
    {x₀ y : SymMat r} (hx₀ : x₀ ∈ posDefCone r) (hy : y ∈ posDefCone r) (c₁ c₂ : ℝ) :
    HasFDerivAt (fun x : SymMat r ↦ c₁ * f (TauCeti.symmetricInv (symPsi α β x y).1) +
        c₂ * g (TauCeti.symmetricInv (symPsi α β x y).2))
      ((c₁ • ((InnerProductSpace.toDual ℝ (SymMat r)
          (symGrad f (TauCeti.symmetricInv (symPsi α β x₀ y).1))).comp
          ((α - β) • (Matrix.symmetricCongruenceLinearMap
            ((y : Mat r) * ((β • x₀ + y : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap))) +
       (c₂ • ((InnerProductSpace.toDual ℝ (SymMat r)
          (symGrad g (TauCeti.symmetricInv (symPsi α β x₀ y).2))).comp
        ((α / β) • ContinuousLinearMap.id ℝ (SymMat r) -
          ((α - β) / β) • (Matrix.symmetricCongruenceLinearMap
            ((y : Mat r) * ((β • x₀ + y : SymMat r) : Mat r)⁻¹)).toContinuousLinearMap))))
      x₀ := by
  have huv := symPsi_mem_posDefCone hx₀ hy hα.le hβ.le
  have hfu := hf.differentiableAt
    ((TauCeti.isOpen_posDefMatrix r).mem_nhds (symmetricInv_mem_posDefCone huv.1))
  have hgv := hg.differentiableAt
    ((TauCeti.isOpen_posDefMatrix r).mem_nhds (symmetricInv_mem_posDefCone huv.2))
  have h1 := (hfu.hasFDerivAt.comp x₀ (hasFDerivAt_symPsi_fst_inv_left hα hβ hx₀ hy)).const_mul c₁
  have h2 := (hgv.hasFDerivAt.comp x₀ (hasFDerivAt_symPsi_snd_inv_left hα hβ hx₀ hy)).const_mul c₂
  have hd_f : fderiv ℝ f (TauCeti.symmetricInv (symPsi α β x₀ y).1) =
      (InnerProductSpace.toDual ℝ (SymMat r)
        (symGrad f (TauCeti.symmetricInv (symPsi α β x₀ y).1)) : SymMat r →L[ℝ] ℝ) := by
    rw [symGrad_def, LinearIsometryEquiv.apply_symm_apply]
  have hd_g : fderiv ℝ g (TauCeti.symmetricInv (symPsi α β x₀ y).2) =
      (InnerProductSpace.toDual ℝ (SymMat r)
        (symGrad g (TauCeti.symmetricInv (symPsi α β x₀ y).2)) : SymMat r →L[ℝ] ℝ) := by
    rw [symGrad_def, LinearIsometryEquiv.apply_symm_apply]
  rw [hd_f] at h1
  rw [hd_g] at h2
  exact h1.add h2

/-- A `1`-homogeneous function on `posDefCone r` with constant `symGrad` `A` equals `tr(A * w)`. -/
theorem symMat_eq_trace_of_symGrad_const {r : ℕ} {f : SymMat r → ℝ} {A : SymMat r}
    (hf : DifferentiableOn ℝ f (posDefCone r)) (hgrad : ∀ w ∈ posDefCone r, symGrad f w = A)
    (hscale : ∀ w ∈ posDefCone r, ∀ ρ : ℝ, 0 < ρ → f (ρ • w) = ρ * f w) :
    ∀ w ∈ posDefCone r, f w = ((A : Matrix (Fin r) (Fin r) ℝ) *
      (w : Matrix (Fin r) (Fin r) ℝ)).trace := by
  let hg_lin : SymMat r →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (SymMat r) A : SymMat r →L[ℝ] ℝ)
  let g : SymMat r → ℝ := fun w ↦ f w - hg_lin w
  have hlin_val (z : SymMat r) : hg_lin z = ((A : Mat r) * (z : Mat r)).trace := by
    dsimp only [hg_lin]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, selfAdjoint.inner_eq_trace_mul]
  have hg_zero : ∀ w ∈ posDefCone r, fderiv ℝ g w = 0 := fun w hw ↦ by
    have hfw := hf.differentiableAt ((TauCeti.isOpen_posDefMatrix r).mem_nhds hw)
    have hdg : HasFDerivAt g (fderiv ℝ f w - hg_lin) w := hfw.hasFDerivAt.sub hg_lin.hasFDerivAt
    rw [hdg.fderiv]
    ext h
    rw [zero_apply, sub_apply, fderiv_eq_trace_symGrad_mul, hgrad w hw, hlin_val, sub_self]
  have hg_const := is_const_on_posDefCone_of_fderiv_eq_zero
    (hf.sub hg_lin.differentiable.differentiableOn) hg_zero
  intro w hw
  have h2 : g ((2 : ℝ) • w) = g (symOne r) :=
    hg_const ((2 : ℝ) • w) (posDefCone_smul hw (by norm_num))
  have h1 : g w = g (symOne r) := hg_const w hw
  have h2w : g ((2 : ℝ) • w) = 2 * g w := by
    dsimp only [g]
    rw [hscale w hw 2 (by norm_num), hlin_val, hlin_val, Submodule.coe_smul_of_tower,
      mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    ring
  have hg0 : g w = 0 := by linarith
  dsimp only [g] at hg0
  rw [hlin_val] at hg0
  linarith

/-- Differentiating `c₁ f(u⁻¹) + c₂ g(v⁻¹) = c₃ p(x) + q(y)` with respect to `x`. -/
theorem eq_symGrad_add_of_symPsi_inv_eq {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g p q : SymMat r → ℝ} (hf : DifferentiableOn ℝ f (posDefCone r))
    (hg : DifferentiableOn ℝ g (posDefCone r)) (hp : DifferentiableOn ℝ p (posDefCone r))
    (c₁ c₂ c₃ : ℝ)
    (heq : ∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
      c₁ * f (TauCeti.symmetricInv (symPsi α β x y).1) +
        c₂ * g (TauCeti.symmetricInv (symPsi α β x y).2) = c₃ * p x + q y)
    {x y : SymMat r} (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    (α - β) • (c₁ • ((((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
          (y : Matrix (Fin r) (Fin r) ℝ)) *
        (symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Matrix (Fin r) (Fin r) ℝ) *
        ((y : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹))) +
      (c₂ * (α / β)) •
        (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Matrix (Fin r) (Fin r) ℝ) -
      (c₂ * ((α - β) / β)) • ((((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹ *
          (y : Matrix (Fin r) (Fin r) ℝ)) *
        (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Matrix (Fin r) (Fin r) ℝ) *
        ((y : Matrix (Fin r) (Fin r) ℝ) *
          ((β • x + y : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)) =
      c₃ • (symGrad p x : Matrix (Fin r) (Fin r) ℝ) := by
  have hlhs := symMat_eq_symGrad_add_of_comp_hasFDerivAt hα hβ hf hg hx hy c₁ c₂
  have hrhs : HasFDerivAt (fun x' : SymMat r ↦ c₃ * p x' + q y)
      (c₃ • (InnerProductSpace.toDual ℝ (SymMat r) (symGrad p x) : SymMat r →L[ℝ] ℝ)) x := by
    have hdp : fderiv ℝ p x =
        (InnerProductSpace.toDual ℝ (SymMat r) (symGrad p x) : SymMat r →L[ℝ] ℝ) := by
      rw [symGrad_def, LinearIsometryEquiv.apply_symm_apply]
    have hpx := (hp.differentiableAt ((TauCeti.isOpen_posDefMatrix r).mem_nhds hx)).hasFDerivAt
    have := (hpx.const_mul c₃).add_const (q y)
    rwa [hdp] at this
  have hev : (fun x' : SymMat r ↦ c₁ * f (TauCeti.symmetricInv (symPsi α β x' y).1) +
      c₂ * g (TauCeti.symmetricInv (symPsi α β x' y).2)) =ᶠ[𝓝 x] fun x' ↦ c₃ * p x' + q y := by
    filter_upwards [(TauCeti.isOpen_posDefMatrix r).mem_nhds hx] with x' hx' using heq x' hx' y hy
  have hfd_eq := (hlhs.congr_of_eventuallyEq hev.symm).fderiv.symm.trans hrhs.fderiv
  let Z : Mat r := ((β • x + y : SymMat r) : Mat r)⁻¹
  let Y : Mat r := (y : Mat r)
  have hZ_symm : Zᵀ = Z := by dsimp only [Z]; rw [Matrix.transpose_nonsing_inv, symMat_transpose]
  have hYZ_t : (Y * Z)ᵀ = Z * Y := by
    dsimp only [Y]; rw [Matrix.transpose_mul, hZ_symm, symMat_transpose]
  let Gu := symGrad f (TauCeti.symmetricInv (symPsi α β x y).1)
  let Gv := symGrad g (TauCeti.symmetricInv (symPsi α β x y).2)
  have hL : c₁ • ((α - β) • Matrix.symmetricCongruenceLinearMap (Z * Y) Gu) +
      c₂ • ((α / β) • Gv - ((α - β) / β) • Matrix.symmetricCongruenceLinearMap (Z * Y) Gv) =
      c₃ • symGrad p x := by
    refine (InnerProductSpace.toDual ℝ (SymMat r)).injective ?_
    ext h
    have hev_h := DFunLike.congr_fun hfd_eq h
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.coe_id', id_eq] at hev_h
    have hC (G : SymMat r) : (InnerProductSpace.toDual ℝ (SymMat r) G)
        ((Matrix.symmetricCongruenceLinearMap (Y * Z)).toContinuousLinearMap h) =
        (InnerProductSpace.toDual ℝ (SymMat r)
          (Matrix.symmetricCongruenceLinearMap (Z * Y) G)) h := by
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm]
      change inner ℝ (Matrix.symmetricCongruenceLinearMap (Y * Z) h) G = _
      rw [Matrix.inner_symmetricCongruenceLinearMap (Y * Z) h G, hYZ_t, real_inner_comm]
    rw [map_add, map_smul, map_smul, map_smul, map_sub, map_smul, map_smul, map_smul]
    simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [← hC Gu, ← hC Gv]
    simp only [smul_eq_mul] at hev_h ⊢
    rw [← hev_h]
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hcoe := congrArg (Subtype.val : SymMat r → Mat r) hL
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    Matrix.coe_symmetricCongruenceLinearMap_apply] at hcoe
  have hYZ_t' : ((Z * Y)ᵀ : Mat r) = Y * Z := by
    rw [Matrix.transpose_mul, symMat_transpose, hZ_symm]
  simp only [hYZ_t'] at hcoe
  rw [← hcoe]
  simp only [smul_sub, smul_smul, mul_comm (α - β) c₁]
  abel

section MatrixNormsFrobenius2
open scoped Matrix.Norms.Frobenius

/-- Derivative with respect to `y` of `y ↦ symGrad f (symPsi α β x y).1⁻¹`. -/
theorem hasFDerivAt_symGrad_comp_fst_right {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : SymMat r → ℝ} (hf_cd : ContDiffOn ℝ 2 f (posDefCone r))
    {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r) :
    HasFDerivAt (fun y : SymMat r ↦
        (symGrad f (TauCeti.symmetricInv (symPsi α β x y).1) : Matrix (Fin r) (Fin r) ℝ))
      ((SymMat r).subtypeL.comp
        ((fderiv ℝ (symGrad f) (TauCeti.symmetricInv (symPsi α β x y₀).1)).comp
          (ContinuousLinearMap.id ℝ (SymMat r) +
            (β * (α - β)) • (Matrix.symmetricCongruenceLinearMap
              ((x : Matrix (Fin r) (Fin r) ℝ) *
                ((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)))
      y₀ := by
  have huv := symPsi_mem_posDefCone hx hy₀ hα.le hβ.le
  have hdiff := (differentiableOn_symGrad hf_cd).differentiableAt
    ((TauCeti.isOpen_posDefMatrix r).mem_nhds (symmetricInv_mem_posDefCone huv.1))
  have hc := hdiff.hasFDerivAt.comp y₀ (hasFDerivAt_symPsi_fst_inv_right hα hβ hx hy₀)
  exact (SymMat r).subtypeL.hasFDerivAt.comp y₀ hc

/-- Derivative with respect to `y` of `y ↦ symGrad g (symPsi α β x y).2⁻¹`. -/
theorem hasFDerivAt_symGrad_comp_snd_right {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {g : SymMat r → ℝ} (hg_cd : ContDiffOn ℝ 2 g (posDefCone r))
    {x y₀ : SymMat r} (hx : x ∈ posDefCone r) (hy₀ : y₀ ∈ posDefCone r) :
    HasFDerivAt (fun y : SymMat r ↦
        (symGrad g (TauCeti.symmetricInv (symPsi α β x y).2) : Matrix (Fin r) (Fin r) ℝ))
      ((SymMat r).subtypeL.comp
        ((fderiv ℝ (symGrad g) (TauCeti.symmetricInv (symPsi α β x y₀).2)).comp
          (-(α - β) • (Matrix.symmetricCongruenceLinearMap
            ((x : Matrix (Fin r) (Fin r) ℝ) *
              ((β • x + y₀ : SymMat r) : Matrix (Fin r) (Fin r) ℝ)⁻¹)).toContinuousLinearMap)))
      y₀ := by
  have huv := symPsi_mem_posDefCone hx hy₀ hα.le hβ.le
  have hdiff := (differentiableOn_symGrad hg_cd).differentiableAt
    ((TauCeti.isOpen_posDefMatrix r).mem_nhds (symmetricInv_mem_posDefCone huv.2))
  have hc := hdiff.hasFDerivAt.comp y₀ (hasFDerivAt_symPsi_snd_inv_right hα hβ hx hy₀)
  exact (SymMat r).subtypeL.hasFDerivAt.comp y₀ hc

end MatrixNormsFrobenius2

end SymPsiPartialDerivatives

end Papers.arxiv_2602_12713
