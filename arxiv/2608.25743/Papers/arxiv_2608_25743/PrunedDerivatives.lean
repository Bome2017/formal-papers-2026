module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Pruned Neural Network Derivatives and Uniform Layer-Wise Bounds

This module develops the pruned neural network evaluations, exact coordinate partial derivatives,
and uniform layer-wise `L²`/Lipschitz majorants supporting Section 5.3 of Kohler, Krzyżak, and
Molinero Römer (`arXiv:2608.25743v1`):

- Pruned network evaluations `prunedEvalLayerNet` (`(se5eq2)`–`(se5eq3)`) and `prunedEvalNet`
  (`(se5eq1)`), together with smoothness and gradient identities `gradient_prunedEvalNet_eq` and
  `gradient_prunedEmpiricalRisk_eq_sum`.
- Exact coordinate partial derivatives `layerPartial` and `netPartial`, proven via
  `hasGradientAt_prunedEvalLayerNet` and `hasGradientAt_prunedEvalNet`.
- Sigmoid Lipschitz estimates, `WeightIdx` coordinate sum decompositions, and uniform layer-wise
  gradient energy and Lipschitz bounds `sum_sq_layerPartial_le`, `abs_prunedEvalLayerNet_sub_le`,
  and `sum_sq_layerPartial_sub_le`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- –: `prunedEvalLayerNet`, `prunedEvalNet`.
-  (backpropagation and layer-wise chain-rule infrastructure): `layerPartial`,
  `netPartial`, `sum_sq_layerPartial_le`, `abs_prunedEvalLayerNet_sub_le`,
  `sum_sq_layerPartial_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25743

/-! ### Pruned Network Evaluations and Basic Gradients -/

section PrunedEvalAndGrad

/-- Hidden layer activation `f_{w,i}^{(l+1)}(x)` evaluated on pruned weights `pruneProj mask w`
(`(se5eq2)`–`(se5eq3)`). -/
noncomputable def prunedEvalLayerNet {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (l : ℕ) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalLayerNet (pruneProj mask w) l i x

lemma prunedEvalLayerNet_def {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (l : ℕ) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w l i x = evalLayerNet (pruneProj mask w) l i x := rfl

lemma prunedEvalLayerNet_zero {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w 0 i x =
      Real.sigmoid ((∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i)) := by
  rw [prunedEvalLayerNet_def, evalLayerNet_zero]
  simp only [pruneProj_apply, isActiveIdx_inputW, isActiveIdx_inputB, ↓reduceIte]

lemma prunedEvalLayerNet_succ {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    {l : ℕ} (hl : l < L - 1) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w (l + 1) i x =
      Real.sigmoid
        ((∑ k ∈ mask ⟨l, hl⟩ i,
          w (.hiddenW ⟨l, hl⟩ i k) * prunedEvalLayerNet mask w l k x) +
          w (.hiddenB ⟨l, hl⟩ i)) := by
  rw [prunedEvalLayerNet_def, evalLayerNet_succ _ hl]
  simp only [pruneProj_apply, isActiveIdx_hiddenW, isActiveIdx_hiddenB, ↓reduceIte,
    decide_eq_true_eq]
  congr 2
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp) fun k _ ↦ rfl

lemma prunedEvalLayerNet_nonneg {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (l : ℕ) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ prunedEvalLayerNet mask w l i x :=
  evalLayerNet_nonneg (pruneProj mask w) l i x

lemma prunedEvalLayerNet_le_one {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (l : ℕ) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w l i x ≤ 1 :=
  evalLayerNet_le_one (pruneProj mask w) l i x

lemma abs_prunedEvalLayerNet_le_one {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (l : ℕ) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    |prunedEvalLayerNet mask w l i x| ≤ 1 :=
  abs_evalLayerNet_le_one (pruneProj mask w) l i x

/-- Pruned scalar neural network realization `f_w(x)` evaluated via `pruneProj mask w`
(`(se5eq1)`–`(se5eq3)`). -/
noncomputable def prunedEvalNet {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  evalNet (pruneProj mask w) x

lemma prunedEvalNet_def {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalNet mask w x = evalNet (pruneProj mask w) x := rfl

lemma prunedEvalNet_eq_sum {d L r_n : ℕ} (hL : 1 ≤ L) (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalNet mask w x =
      ∑ k : Fin r_n, w (.outputW k) * prunedEvalLayerNet mask w (L - 1) k x := by
  rw [prunedEvalNet_def, evalNet_eq_sum hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pruneProj_apply, isActiveIdx_outputW, ↓reduceIte, prunedEvalLayerNet_def]

lemma prunedEvalNet_eq_of_respectsMask {d L r_n : ℕ} {mask : PruneMask L r_n}
    {w : WeightVec d L r_n} (h : RespectsMask mask w) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalNet mask w x = evalNet w x := by
  rw [prunedEvalNet_def, pruneProj_eq_self h]

lemma abs_prunedEvalNet_le {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    |prunedEvalNet mask w x| ≤ ∑ k : Fin r_n, |w (.outputW k)| := by
  simpa only [prunedEvalNet_def, pruneProj_apply, isActiveIdx_outputW, ↓reduceIte] using
    abs_evalNet_le (pruneProj mask w) x

theorem contDiff_prunedEvalNet_w {d L r_n : ℕ} (mask : PruneMask L r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun w : WeightVec d L r_n ↦ prunedEvalNet mask w x) :=
  (contDiff_evalNet_w (L := L) (r := r_n) x).comp (pruneProjCLM mask).contDiff

lemma differentiable_prunedEvalNet_w {d L r_n : ℕ} (mask : PruneMask L r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w : WeightVec d L r_n ↦ prunedEvalNet mask w x) :=
  (contDiff_prunedEvalNet_w mask x).differentiable (by simp)

lemma gradient_prunedEvalNet_eq {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ prunedEvalNet mask u x) w =
      pruneProj mask (gradient (fun u ↦ evalNet u x) (pruneProj mask w)) := by
  have hdiff : DifferentiableAt ℝ (fun u : WeightVec d L r_n ↦ evalNet u x) (pruneProj mask w) :=
    (contDiff_evalNet_w (L := L) (r := r_n) x).differentiable (by simp) _
  have hg := hdiff.hasGradientAt.hasFDerivAt.comp w (pruneProjCLM mask).hasFDerivAt
  have hfun : (fun u ↦ prunedEvalNet mask u x) = (fun u ↦ evalNet u x) ∘ pruneProj mask := rfl
  have hderivEq :
      InnerProductSpace.toDual ℝ (WeightVec d L r_n)
          (pruneProj mask (gradient (fun u ↦ evalNet u x) (pruneProj mask w))) =
        (InnerProductSpace.toDual ℝ (WeightVec d L r_n)
          (gradient (fun u ↦ evalNet u x) (pruneProj mask w))).comp
          (pruneProjCLM mask) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      pruneProjCLM_apply]
    exact inner_pruneProj_left mask _ v
  rw [← hfun, ← hderivEq] at hg
  exact (hasGradientAt_iff_hasFDerivAt.mpr hg).gradient

lemma prunedEmpiricalRisk_eq_sum {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    prunedEmpiricalRisk mask X Y w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (prunedEvalNet mask w (X i) - Y i) ^ 2 := by
  rw [prunedEmpiricalRisk_def, empiricalRisk_def]
  rfl

lemma gradient_prunedEmpiricalRisk_eq_sum {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    gradient (prunedEmpiricalRisk mask X Y) w =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (2 * (prunedEvalNet mask w (X i) - Y i)) •
          gradient (fun u ↦ prunedEvalNet mask u (X i)) w := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun u : WeightVec d L r_n ↦ (prunedEvalNet mask u (X i) - Y i) ^ 2)
        (InnerProductSpace.toDual ℝ (WeightVec d L r_n)
          ((2 * (prunedEvalNet mask w (X i) - Y i)) •
            gradient (fun u ↦ prunedEvalNet mask u (X i)) w)) w := by
    intro i
    have hg := ((differentiable_prunedEvalNet_w mask (X i) w).hasGradientAt).hasFDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - Y i) ^ 2)
        (2 * (prunedEvalNet mask w (X i) - Y i)) (prunedEvalNet mask w (X i)) := by
      have hm := ((hasDerivAt_id (prunedEvalNet mask w (X i))).sub_const (Y i)).mul
        ((hasDerivAt_id (prunedEvalNet mask w (X i))).sub_const (Y i))
      have hfn : (fun t : ℝ ↦ (t - Y i) ^ 2) =
          (fun x ↦ id x - Y i) * (fun x ↦ id x - Y i) := by
        ext t; simp [sq]
      rw [hfn]
      refine hm.congr_deriv ?_
      dsimp only [id_eq]
      ring
    refine (hsq.comp_hasFDerivAt w hg).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  have hsum : HasFDerivAt
      (fun u : WeightVec d L r_n ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (prunedEvalNet mask u (X i) - Y i) ^ 2)
      (InnerProductSpace.toDual ℝ (WeightVec d L r_n)
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (2 * (prunedEvalNet mask w (X i) - Y i)) •
            gradient (fun u ↦ prunedEvalNet mask u (X i)) w)) w := by
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (n : ℝ)⁻¹
    refine hs.congr_fderiv ?_
    ext v
    simp [map_sum, smul_eq_mul]
  have hfun : prunedEmpiricalRisk mask X Y =
      fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (prunedEvalNet mask u (X i) - Y i) ^ 2 := by
    ext u
    exact prunedEmpiricalRisk_eq_sum mask X Y u
  rw [hfun]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

end PrunedEvalAndGrad

/-! ### Exact Pruned Coordinate Partial Derivatives -/

section PartialDerivatives

/-- Pre-activation linear combination at first hidden neuron `i` (`l = 0`). -/
noncomputable def preInput {d L r_n : ℕ} (w : WeightVec d L r_n) (i : Fin r_n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i)

lemma preInput_def {d L r_n : ℕ} (w : WeightVec d L r_n) (i : Fin r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    preInput w i x = (∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i) := rfl

/-- Pre-activation linear combination at hidden layer `l + 1` and neuron `i` (`(se5eq2)`). -/
noncomputable def preHidden {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (l : Fin (L - 1)) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k ∈ mask l i, w (.hiddenW l i k) * prunedEvalLayerNet mask w l.1 k x) +
    w (.hiddenB l i)

lemma preHidden_def {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (l : Fin (L - 1)) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    preHidden mask w l i x =
      (∑ k ∈ mask l i, w (.hiddenW l i k) * prunedEvalLayerNet mask w l.1 k x) +
        w (.hiddenB l i) := rfl

lemma prunedEvalLayerNet_zero_eq {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w 0 i x = Real.sigmoid (preInput w i x) :=
  prunedEvalLayerNet_zero mask w i x

lemma prunedEvalLayerNet_succ_eq {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    {l : ℕ} (hl : l < L - 1) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) :
    prunedEvalLayerNet mask w (l + 1) i x =
      Real.sigmoid (preHidden mask w ⟨l, hl⟩ i x) :=
  prunedEvalLayerNet_succ mask w hl i x

/-- Direct pre-activation derivative contribution at hidden layer `l` and neuron `i`. -/
noncomputable def layerDirectPartial {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d))
    (l : Fin (L - 1)) (i : Fin r_n) : WeightIdx d L r_n → ℝ
  | .hiddenW l' i' k =>
      if l' = l ∧ i' = i ∧ k ∈ mask l i then prunedEvalLayerNet mask w l.1 k x else 0
  | .hiddenB l' i' => if l' = l ∧ i' = i then 1 else 0
  | _ => 0

/-- Exact coordinate partial derivative `∂ f_{w,i}^{(l+1)}(x) / ∂ w_e` of a pruned hidden layer
activation along weight coordinate `e : WeightIdx d L r_n`. -/
noncomputable def layerPartial {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin r_n → WeightIdx d L r_n → ℝ
  | 0, i, e =>
      deriv Real.sigmoid (preInput w i x) *
        (match e with
        | .inputW i' j => if i' = i then x j else 0
        | .inputB i' => if i' = i then 1 else 0
        | _ => 0)
  | l + 1, i, e =>
      if hl : l < L - 1 then
        deriv Real.sigmoid (preHidden mask w ⟨l, hl⟩ i x) *
          (layerDirectPartial mask w x ⟨l, hl⟩ i e +
            ∑ k ∈ mask ⟨l, hl⟩ i,
              w (.hiddenW ⟨l, hl⟩ i k) * layerPartial mask w x l k e)
      else 0

lemma layerPartial_zero {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin r_n) (e : WeightIdx d L r_n) :
    layerPartial mask w x 0 i e =
      deriv Real.sigmoid (preInput w i x) *
        (match e with
        | .inputW i' j => if i' = i then x j else 0
        | .inputB i' => if i' = i then 1 else 0
        | _ => 0) := rfl

lemma layerPartial_succ {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) {l : ℕ} (hl : l < L - 1) (i : Fin r_n)
    (e : WeightIdx d L r_n) :
    layerPartial mask w x (l + 1) i e =
      deriv Real.sigmoid (preHidden mask w ⟨l, hl⟩ i x) *
        (layerDirectPartial mask w x ⟨l, hl⟩ i e +
          ∑ k ∈ mask ⟨l, hl⟩ i,
            w (.hiddenW ⟨l, hl⟩ i k) * layerPartial mask w x l k e) := by
  rw [layerPartial]
  simp only [hl, ↓reduceDIte]

lemma layerPartial_outputW {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) (l : ℕ) (i k₀ : Fin r_n) :
    layerPartial mask w x l i (.outputW k₀) = 0 := by
  induction l generalizing i with
  | zero => simp [layerPartial_zero]
  | succ l ih =>
    by_cases hl : l < L - 1
    · rw [layerPartial_succ _ _ _ hl]
      simp [layerDirectPartial, ih]
    · rw [layerPartial]
      simp [hl]

/-- Exact coordinate partial derivative `∂ f_w(x) / ∂ w_e` of `prunedEvalNet mask w x` (`1 ≤ L`). -/
noncomputable def netPartial {d L r_n : ℕ} (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) : WeightIdx d L r_n → ℝ
  | .outputW k => if 1 ≤ L then prunedEvalLayerNet mask w (L - 1) k x else 0
  | e =>
      if 1 ≤ L then
        ∑ k : Fin r_n, w (.outputW k) * layerPartial mask w x (L - 1) k e
      else 0

lemma netPartial_eq_add {d L r_n : ℕ} (hL : 1 ≤ L) (mask : PruneMask L r_n)
    (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) (e : WeightIdx d L r_n) :
    netPartial mask w x e =
      (match e with
      | .outputW k => prunedEvalLayerNet mask w (L - 1) k x
      | _ => 0) +
        ∑ k : Fin r_n, w (.outputW k) * layerPartial mask w x (L - 1) k e := by
  cases e with
  | outputW k₀ =>
    simp [netPartial, hL, layerPartial_outputW]
  | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ =>
    simp [netPartial, hL]

private lemma single_apply {d L r_n : ℕ} (e e' : WeightIdx d L r_n) (a : ℝ) :
    (EuclideanSpace.single e a : WeightVec d L r_n) e' = if e' = e then a else 0 := by
  change (Pi.single e a : WeightIdx d L r_n → ℝ) e' = if e' = e then a else 0
  simp only [Pi.single_apply]

private lemma piLp_sum_apply {d L r_n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → WeightVec d L r_n) (e : WeightIdx d L r_n) :
    (∑ i ∈ s, F i) e = ∑ i ∈ s, F i e := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma hasGradientAt_coord {d L r_n : ℕ} (e : WeightIdx d L r_n)
    (w : WeightVec d L r_n) :
    HasGradientAt (fun u : WeightVec d L r_n ↦ u e)
      (EuclideanSpace.single e (1 : ℝ)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let clm : WeightVec d L r_n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) e).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : WeightIdx d L r_n ↦ ℝ)).toContinuousLinearMap
  have hclm : clm = InnerProductSpace.toDual ℝ (WeightVec d L r_n)
      (EuclideanSpace.single e (1 : ℝ)) := by
    ext v
    simp only [clm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, single_apply]
    simp [mul_ite]
  rw [← hclm]
  exact clm.hasFDerivAt

private lemma hasGradientAt_add_grad {d L r_n : ℕ} {f g : WeightVec d L r_n → ℝ}
    {f' g' w : WeightVec d L r_n}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun u ↦ f u + g u) (f' + g') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.add hg).congr_fderiv ?_
  ext v
  simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]

private lemma hasGradientAt_mul_const_grad {d L r_n : ℕ} {f : WeightVec d L r_n → ℝ}
    {f' w : WeightVec d L r_n} (c : ℝ) (hf : HasGradientAt f f' w) :
    HasGradientAt (fun u ↦ f u * c) (c • f') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.mul_const c).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left]

private lemma hasGradientAt_mul_grad {d L r_n : ℕ} {f g : WeightVec d L r_n → ℝ}
    {f' g' w : WeightVec d L r_n}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun u ↦ f u * g u) (f w • g' + g w • f') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]

private lemma hasGradientAt_sum_grad {d L r_n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → WeightVec d L r_n → ℝ} {f' : ι → WeightVec d L r_n} {w : WeightVec d L r_n}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) w) :
    HasGradientAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum := HasFDerivAt.fun_sum (u := s) fun i hi ↦ (hf i hi).hasFDerivAt
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, map_sum]

private lemma hasDerivAt_comp_hasGradientAt_grad {d L r_n : ℕ} {φ : ℝ → ℝ} {φ' : ℝ}
    {g : WeightVec d L r_n → ℝ} {g' w : WeightVec d L r_n}
    (hφ : HasDerivAt φ φ' (g w)) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun u ↦ φ (g u)) (φ' • g') w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hφ.comp_hasFDerivAt w hg).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]

/-- Exact gradient formula for hidden layer activation `w ↦ prunedEvalLayerNet mask w l i x`
when `l ≤ L - 1`. -/
theorem hasGradientAt_prunedEvalLayerNet {d L r_n : ℕ}
    (mask : PruneMask L r_n) (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ {l : ℕ}, l ≤ L - 1 → ∀ i : Fin r_n,
      HasGradientAt (fun u ↦ prunedEvalLayerNet mask u l i x)
        (WithLp.toLp 2 (layerPartial mask w x l i)) w := by
  intro l hl i
  induction l generalizing i with
  | zero =>
    have hpre : HasGradientAt (fun u ↦ preInput u i x)
        ((∑ j : Fin d, x j • EuclideanSpace.single (.inputW i j) (1 : ℝ)) +
          EuclideanSpace.single (.inputB i) (1 : ℝ)) w := by
      have hfn : (fun u : WeightVec d L r_n ↦ preInput u i x) =
          fun u ↦ (∑ j : Fin d, u (.inputW i j) * x j) + u (.inputB i) := by
        ext u; exact preInput_def u i x
      rw [hfn]
      exact hasGradientAt_add_grad
        (hasGradientAt_sum_grad Finset.univ fun j _ ↦
          hasGradientAt_mul_const_grad (x j) (hasGradientAt_coord (.inputW i j) w))
        (hasGradientAt_coord (.inputB i) w)
    have hsig : HasGradientAt (fun u ↦ Real.sigmoid (preInput u i x))
        (deriv Real.sigmoid (preInput w i x) •
          ((∑ j : Fin d, x j • EuclideanSpace.single (.inputW i j) (1 : ℝ)) +
            EuclideanSpace.single (.inputB i) (1 : ℝ))) w := by
      have hs := Real.hasDerivAt_sigmoid (preInput w i x)
      rw [← Real.deriv_sigmoid_apply] at hs
      exact hasDerivAt_comp_hasGradientAt_grad hs hpre
    have hfn : (fun u ↦ prunedEvalLayerNet mask u 0 i x) =
        fun u ↦ Real.sigmoid (preInput u i x) := by
      ext u; exact prunedEvalLayerNet_zero_eq mask u i x
    have hvec :
        deriv Real.sigmoid (preInput w i x) •
          ((∑ j : Fin d, x j • EuclideanSpace.single (.inputW i j) (1 : ℝ)) +
            EuclideanSpace.single (.inputB i) (1 : ℝ)) =
          WithLp.toLp 2 (layerPartial mask w x 0 i) := by
      apply PiLp.ext
      intro e
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, piLp_sum_apply,
        single_apply, layerPartial_zero]
      change deriv Real.sigmoid (preInput w i x) *
          ((∑ j : Fin d, x j * if e = WeightIdx.inputW i j then 1 else 0) +
            if e = WeightIdx.inputB i then 1 else 0) = _
      congr 1
      cases e with
      | inputW i' j' =>
        by_cases hi : i' = i
        · subst hi
          simp
        · simp [hi]
      | inputB i' =>
        by_cases hi : i' = i <;> simp [hi]
      | hiddenW _ _ _ | hiddenB _ _ | outputW _ =>
        simp
    rw [hfn, ← hvec]
    exact hsig
  | succ l ih =>
    have hlt : l < L - 1 := by omega
    have ih_l := fun k ↦ ih (Nat.le_of_lt hlt) k
    have hpre : HasGradientAt (fun u ↦ preHidden mask u ⟨l, hlt⟩ i x)
        ((∑ k ∈ mask ⟨l, hlt⟩ i,
            (w (.hiddenW ⟨l, hlt⟩ i k) • WithLp.toLp 2 (layerPartial mask w x l k) +
              prunedEvalLayerNet mask w l k x •
                EuclideanSpace.single (.hiddenW ⟨l, hlt⟩ i k) (1 : ℝ))) +
          EuclideanSpace.single (.hiddenB ⟨l, hlt⟩ i) (1 : ℝ)) w := by
      have hfn : (fun u : WeightVec d L r_n ↦ preHidden mask u ⟨l, hlt⟩ i x) =
          fun u ↦ (∑ k ∈ mask ⟨l, hlt⟩ i,
            u (.hiddenW ⟨l, hlt⟩ i k) * prunedEvalLayerNet mask u l k x) +
            u (.hiddenB ⟨l, hlt⟩ i) := by
        ext u; exact preHidden_def mask u ⟨l, hlt⟩ i x
      rw [hfn]
      exact hasGradientAt_add_grad
        (hasGradientAt_sum_grad (mask ⟨l, hlt⟩ i) fun k _ ↦
          hasGradientAt_mul_grad (hasGradientAt_coord (.hiddenW ⟨l, hlt⟩ i k) w) (ih_l k))
        (hasGradientAt_coord (.hiddenB ⟨l, hlt⟩ i) w)
    have hsig : HasGradientAt (fun u ↦ Real.sigmoid (preHidden mask u ⟨l, hlt⟩ i x))
        (deriv Real.sigmoid (preHidden mask w ⟨l, hlt⟩ i x) •
          ((∑ k ∈ mask ⟨l, hlt⟩ i,
              (w (.hiddenW ⟨l, hlt⟩ i k) • WithLp.toLp 2 (layerPartial mask w x l k) +
                prunedEvalLayerNet mask w l k x •
                  EuclideanSpace.single (.hiddenW ⟨l, hlt⟩ i k) (1 : ℝ))) +
            EuclideanSpace.single (.hiddenB ⟨l, hlt⟩ i) (1 : ℝ))) w := by
      have hs := Real.hasDerivAt_sigmoid (preHidden mask w ⟨l, hlt⟩ i x)
      rw [← Real.deriv_sigmoid_apply] at hs
      exact hasDerivAt_comp_hasGradientAt_grad hs hpre
    have hfn : (fun u ↦ prunedEvalLayerNet mask u (l + 1) i x) =
        fun u ↦ Real.sigmoid (preHidden mask u ⟨l, hlt⟩ i x) := by
      ext u; exact prunedEvalLayerNet_succ_eq mask u hlt i x
    have hvec :
        deriv Real.sigmoid (preHidden mask w ⟨l, hlt⟩ i x) •
          ((∑ k ∈ mask ⟨l, hlt⟩ i,
              (w (.hiddenW ⟨l, hlt⟩ i k) • WithLp.toLp 2 (layerPartial mask w x l k) +
                prunedEvalLayerNet mask w l k x •
                  EuclideanSpace.single (.hiddenW ⟨l, hlt⟩ i k) (1 : ℝ))) +
            EuclideanSpace.single (.hiddenB ⟨l, hlt⟩ i) (1 : ℝ)) =
          WithLp.toLp 2 (layerPartial mask w x (l + 1) i) := by
      apply PiLp.ext
      intro e
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, piLp_sum_apply,
        single_apply, layerPartial_succ _ _ _ hlt]
      change deriv Real.sigmoid (preHidden mask w ⟨l, hlt⟩ i x) *
          ((∑ k ∈ mask ⟨l, hlt⟩ i,
              (w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e +
                prunedEvalLayerNet mask w l k x *
                  if e = WeightIdx.hiddenW ⟨l, hlt⟩ i k then 1 else 0)) +
            if e = WeightIdx.hiddenB ⟨l, hlt⟩ i then 1 else 0) = _
      congr 1
      rw [Finset.sum_add_distrib, add_assoc, add_comm
        (∑ k ∈ mask ⟨l, hlt⟩ i, w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e)]
      congr 1
      cases e with
      | hiddenW l' i' k' =>
        simp only [layerDirectPartial]
        by_cases hcond : l' = ⟨l, hlt⟩ ∧ i' = i
        · rcases hcond with ⟨rfl, rfl⟩
          simp [Finset.sum_ite_eq]
        · simp only [WeightIdx.hiddenW.injEq, ← and_assoc, hcond, false_and, ↓reduceIte,
            mul_zero, Finset.sum_const_zero, reduceCtorEq, add_zero]
      | hiddenB l' i' =>
        simp only [layerDirectPartial]
        by_cases hcond : l' = ⟨l, hlt⟩ ∧ i' = i <;> simp [hcond]
      | inputW _ _ | inputB _ | outputW _ =>
        simp [layerDirectPartial]
    rw [hfn, ← hvec]
    exact hsig

/-- Exact gradient formula for `w ↦ prunedEvalNet mask w x` (`1 ≤ L`). -/
theorem hasGradientAt_prunedEvalNet {d L r_n : ℕ} (hL : 1 ≤ L)
    (mask : PruneMask L r_n) (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun u ↦ prunedEvalNet mask u x) (WithLp.toLp 2 (netPartial mask w x)) w := by
  have hsum := hasGradientAt_sum_grad (Finset.univ : Finset (Fin r_n)) fun k _ ↦
    hasGradientAt_mul_grad (hasGradientAt_coord (.outputW k) w)
      (hasGradientAt_prunedEvalLayerNet mask w x le_rfl k)
  have hfn : (fun u ↦ prunedEvalNet mask u x) =
      fun u ↦ ∑ k : Fin r_n, u (.outputW k) * prunedEvalLayerNet mask u (L - 1) k x := by
    ext u; exact prunedEvalNet_eq_sum hL mask u x
  have hvec :
      (∑ k : Fin r_n,
        (w (.outputW k) • WithLp.toLp 2 (layerPartial mask w x (L - 1) k) +
          prunedEvalLayerNet mask w (L - 1) k x •
            EuclideanSpace.single (.outputW k) (1 : ℝ))) =
      WithLp.toLp 2 (netPartial mask w x) := by
    apply PiLp.ext
    intro e
    simp only [piLp_sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      single_apply, netPartial_eq_add hL]
    change (∑ k : Fin r_n,
        (w (.outputW k) * layerPartial mask w x (L - 1) k e +
          prunedEvalLayerNet mask w (L - 1) k x *
            if e = WeightIdx.outputW k then 1 else 0)) = _
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    cases e with
    | outputW k₀ =>
      simp
    | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ =>
      simp
  rw [hfn, ← hvec]
  exact hsum

lemma gradient_prunedEvalNet_apply {d L r_n : ℕ} (hL : 1 ≤ L)
    (mask : PruneMask L r_n) (w : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d))
    (e : WeightIdx d L r_n) :
    gradient (fun u ↦ prunedEvalNet mask u x) w e = netPartial mask w x e := by
  rw [(hasGradientAt_prunedEvalNet hL mask w x).gradient]

lemma gradient_prunedEmpiricalRisk_apply {d L r_n n : ℕ} (hL : 1 ≤ L)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n) (e : WeightIdx d L r_n) :
    gradient (prunedEmpiricalRisk mask X Y) w e =
      (n : ℝ)⁻¹ * ∑ s : Fin n,
        2 * (prunedEvalNet mask w (X s) - Y s) * netPartial mask w (X s) e := by
  rw [gradient_prunedEmpiricalRisk_eq_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [gradient_prunedEvalNet_apply hL]

end PartialDerivatives

/-! ### Sigmoid Lipschitz Estimates and Coordinate Sum Decompositions -/

section SigmoidAndCoordSums

lemma abs_sigmoid_sub_le (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hdiff : Differentiable ℝ Real.sigmoid := fun t ↦ (Real.hasDerivAt_sigmoid t).differentiableAt
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (Real.sigmoid u)]
    exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm (Real.sigmoid u), abs_sub_comm u v,
    abs_of_nonneg (sub_nonneg.mpr (Real.sigmoid_le huv)), abs_of_nonneg (sub_nonneg.mpr huv)]
  exact image_sub_le_mul_sub_of_deriv_le hdiff Real.deriv_sigmoid_le_quarter huv

lemma abs_deriv_sigmoid_sub_le (u v : ℝ) :
    |deriv Real.sigmoid u - deriv Real.sigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hfac : deriv Real.sigmoid u - deriv Real.sigmoid v =
      (Real.sigmoid u - Real.sigmoid v) * (1 - Real.sigmoid u - Real.sigmoid v) := by
    rw [Real.deriv_sigmoid_apply, Real.deriv_sigmoid_apply]
    ring
  have hbd : |1 - Real.sigmoid u - Real.sigmoid v| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Real.sigmoid_le_one u, Real.sigmoid_le_one v]
    · linarith [Real.sigmoid_nonneg u, Real.sigmoid_nonneg v]
  rw [hfac, abs_mul]
  calc |Real.sigmoid u - Real.sigmoid v| * |1 - Real.sigmoid u - Real.sigmoid v|
      ≤ |Real.sigmoid u - Real.sigmoid v| * 1 :=
        mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    _ = |Real.sigmoid u - Real.sigmoid v| := mul_one _
    _ ≤ (1 / 4 : ℝ) * |u - v| := abs_sigmoid_sub_le u v

private def weightIdxSumEquiv (d L r : ℕ) :
    WeightIdx d L r ≃
      ((Fin r × Fin d) ⊕ Fin r) ⊕ ((Fin (L - 1) × Fin r × Fin r) ⊕ (Fin (L - 1) × Fin r)) ⊕
        Fin r where
  toFun
    | .inputW i j => Sum.inl (Sum.inl (i, j))
    | .inputB i => Sum.inl (Sum.inr i)
    | .hiddenW l i k => Sum.inr (Sum.inl (Sum.inl (l, i, k)))
    | .hiddenB l i => Sum.inr (Sum.inl (Sum.inr (l, i)))
    | .outputW k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl (i, j)) => .inputW i j
    | Sum.inl (Sum.inr i) => .inputB i
    | Sum.inr (Sum.inl (Sum.inl (l, i, k))) => .hiddenW l i k
    | Sum.inr (Sum.inl (Sum.inr (l, i))) => .hiddenB l i
    | Sum.inr (Sum.inr k) => .outputW k
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (⟨_, _⟩ | _) | (⟨_, _, _⟩ | ⟨_, _⟩) | _ <;> rfl

lemma sum_weightIdx {d L r_n : ℕ} (f : WeightIdx d L r_n → ℝ) :
    ∑ e : WeightIdx d L r_n, f e =
      (∑ i : Fin r_n, ∑ j : Fin d, f (.inputW i j)) +
      (∑ i : Fin r_n, f (.inputB i)) +
      (∑ l : Fin (L - 1), ∑ i : Fin r_n, ∑ k : Fin r_n, f (.hiddenW l i k)) +
      (∑ l : Fin (L - 1), ∑ i : Fin r_n, f (.hiddenB l i)) +
      (∑ k : Fin r_n, f (.outputW k)) := by
  have heq : ∑ e : WeightIdx d L r_n, f e =
      ∑ y, f ((weightIdxSumEquiv d L r_n).symm y) :=
    Fintype.sum_equiv (weightIdxSumEquiv d L r_n) f
      (fun y ↦ f ((weightIdxSumEquiv d L r_n).symm y)) (fun e ↦ by simp)
  rw [heq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, weightIdxSumEquiv, Equiv.coe_fn_symm_mk]
  ring

lemma abs_weight_sub_le_norm {d L r_n : ℕ} (w₁ w₂ : WeightVec d L r_n)
    (e : WeightIdx d L r_n) : |w₁ e - w₂ e| ≤ ‖w₁ - w₂‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w₁ - w₂) e

lemma sum_sq_outputW_sub_le {d L r_n : ℕ} (w₁ w₂ : WeightVec d L r_n) :
    ∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ) (w₁ - w₂)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [sum_weightIdx]
  have h1 : 0 ≤ ∑ i : Fin r_n, ∑ j : Fin d, (w₁ (.inputW i j) - w₂ (.inputW i j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin r_n, (w₁ (.inputB i) - w₂ (.inputB i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ l : Fin (L - 1), ∑ i : Fin r_n, ∑ k : Fin r_n,
      (w₁ (.hiddenW l i k) - w₂ (.hiddenW l i k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  have h4 : 0 ≤ ∑ l : Fin (L - 1), ∑ i : Fin r_n,
      (w₁ (.hiddenB l i) - w₂ (.hiddenB l i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

lemma sum_sq_hiddenW_sub_le {d L r_n : ℕ} (mask : PruneMask L r_n)
    (l : Fin (L - 1)) (i : Fin r_n) (w₁ w₂ : WeightVec d L r_n) :
    ∑ k ∈ mask l i, (w₁ (.hiddenW l i k) - w₂ (.hiddenW l i k)) ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : WeightIdx d L r_n ↦ ℝ) (w₁ - w₂)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [sum_weightIdx]
  have hmask_le : ∑ k ∈ mask l i, (w₁ (.hiddenW l i k) - w₂ (.hiddenW l i k)) ^ 2 ≤
      ∑ k : Fin r_n, (w₁ (.hiddenW l i k) - w₂ (.hiddenW l i k)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hi_le : ∑ k : Fin r_n, (w₁ (.hiddenW l i k) - w₂ (.hiddenW l i k)) ^ 2 ≤
      ∑ i' : Fin r_n, ∑ k : Fin r_n, (w₁ (.hiddenW l i' k) - w₂ (.hiddenW l i' k)) ^ 2 :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k : Fin r_n,
      (w₁ (.hiddenW l i' k) - w₂ (.hiddenW l i' k)) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hl_le : (∑ i' : Fin r_n, ∑ k : Fin r_n,
      (w₁ (.hiddenW l i' k) - w₂ (.hiddenW l i' k)) ^ 2) ≤
      ∑ l' : Fin (L - 1), ∑ i' : Fin r_n, ∑ k : Fin r_n,
        (w₁ (.hiddenW l' i' k) - w₂ (.hiddenW l' i' k)) ^ 2 :=
    Finset.single_le_sum (f := fun l' ↦ ∑ i' : Fin r_n, ∑ k : Fin r_n,
      (w₁ (.hiddenW l' i' k) - w₂ (.hiddenW l' i' k)) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ l)
  have h1 : 0 ≤ ∑ i' : Fin r_n, ∑ j : Fin d, (w₁ (.inputW i' j) - w₂ (.inputW i' j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i' : Fin r_n, (w₁ (.inputB i') - w₂ (.inputB i')) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ l' : Fin (L - 1), ∑ i' : Fin r_n,
      (w₁ (.hiddenB l' i') - w₂ (.hiddenB l' i')) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ ∑ k : Fin r_n, (w₁ (.outputW k) - w₂ (.outputW k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

lemma sum_sq_weighted_finset_le {ι α : Type*} [Fintype α] (s : Finset ι)
    (c : ι → ℝ) (g : ι → α → ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (hc : ∑ k ∈ s, (c k) ^ 2 ≤ C) (hg : ∀ k ∈ s, ∑ e : α, (g k e) ^ 2 ≤ B) :
    ∑ e : α, (∑ k ∈ s, c k * g k e) ^ 2 ≤ C * (s.card : ℝ) * B := by
  have hpt : ∀ e : α, (∑ k ∈ s, c k * g k e) ^ 2 ≤ C * ∑ k ∈ s, (g k e) ^ 2 := fun e ↦
    (Finset.sum_mul_sq_le_sq_mul_sq s c (fun k ↦ g k e)).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ e : α, (∑ k ∈ s, c k * g k e) ^ 2
      ≤ ∑ e : α, C * ∑ k ∈ s, (g k e) ^ 2 := Finset.sum_le_sum fun e _ ↦ hpt e
    _ = C * ∑ k ∈ s, ∑ e : α, (g k e) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C * ∑ _ ∈ s, B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) hC
    _ = C * (s.card : ℝ) * B := by simp [mul_assoc]

lemma sq_inv_card_sum_le (n : ℕ) (f : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ s : Fin n, f s) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ s : Fin n, (f s) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc ((n : ℝ)⁻¹ * ∑ s : Fin n, f s) ^ 2
        = (n : ℝ)⁻¹ ^ 2 * (∑ s : Fin n, f s) ^ 2 := mul_pow _ _ 2
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ s : Fin n, f s ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ s : Fin n, f s ^ 2 := by field_simp [hn_pos.ne']

lemma inv_card_sum_le_of_le (n : ℕ) {g : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ s : Fin n, g s ≤ M) :
    (n : ℝ)⁻¹ * ∑ s : Fin n, g s ≤ M := by
  by_cases hn : n = 0
  · subst hn; simp [hM]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ∑ s : Fin n, g s
        ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hg s)
            (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * ((n : ℝ) * M) := by simp
      _ = M := by field_simp [hn_pos.ne']

lemma r_n_three_halves_sq (r_n : ℕ) :
    ((r_n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (r_n : ℝ) ^ 3 := by
  by_cases hr : r_n = 0
  · subst hr; simp
  · have hpos : (0 : ℝ) < r_n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num

end SigmoidAndCoordSums

/-! ### Uniform Layer-Wise Gradient Norm and Lipschitz Estimates -/

section LayerBoundsAndLipschitz

/-- Layer-wise `L²` gradient energy constant `G_l(d, r, a)` independent of `r_n, B_n, γ, w, x`. -/
noncomputable def layerGradSqConst (d r : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => ((d : ℝ) * a ^ 2 + 1) / 16
  | l + 1 => ((r : ℝ) + 1 + (r : ℝ) ^ 2 * layerGradSqConst d r a l) / 8

lemma layerGradSqConst_pos (d r : ℕ) (a : ℝ) (l : ℕ) :
    0 < layerGradSqConst d r a l := by
  induction l with
  | zero => rw [layerGradSqConst]; positivity
  | succ l ih => rw [layerGradSqConst]; positivity

/-- Layer-wise activation Lipschitz constant `E_l(d, r, a)` independent of `r_n, B_n, γ, w, x`. -/
noncomputable def layerLipConst (d r : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => ((d : ℝ) + 1) * a / 4
  | l + 1 => ((r : ℝ) + 1 + (r : ℝ) * layerLipConst d r a l) / 4

lemma layerLipConst_pos (d r : ℕ) {a : ℝ} (ha : 0 < a) (l : ℕ) :
    0 < layerLipConst d r a l := by
  induction l with
  | zero => rw [layerLipConst]; positivity
  | succ l ih => rw [layerLipConst]; positivity

/-- Layer-wise gradient `L²` Lipschitz constant `D_l(d, r, a)` independent of
`r_n, B_n, γ, w, x`. -/
noncomputable def layerGradDiffConst (d r : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => (layerLipConst d r a 0) ^ 2 * ((d : ℝ) * a ^ 2 + 1)
  | l + 1 =>
    32 * (layerLipConst d r a (l + 1)) ^ 2 * layerGradSqConst d r a (l + 1) +
      (3 / 8 : ℝ) *
        ((r : ℝ) * (layerLipConst d r a l) ^ 2 +
          (r : ℝ) * layerGradSqConst d r a l +
          (r : ℝ) ^ 2 * layerGradDiffConst d r a l)

lemma layerGradDiffConst_pos (d r : ℕ) {a : ℝ} (ha : 0 < a) (l : ℕ) :
    0 < layerGradDiffConst d r a l := by
  induction l with
  | zero =>
    rw [layerGradDiffConst]
    have h1 := layerLipConst_pos d r ha 0
    positivity
  | succ l ih =>
    rw [layerGradDiffConst]
    have h1 := layerLipConst_pos d r ha (l + 1)
    have h2 := layerGradSqConst_pos d r a (l + 1)
    have h3 := layerLipConst_pos d r ha l
    have h4 := layerGradSqConst_pos d r a l
    positivity

private lemma sum_sq_hiddenW_mask_le {d L r_n r : ℕ} {B_n : ℝ} (mask : PruneMask L r_n)
    (hmask : IsActiveBoundedBy mask r) (w : WeightVec d L r_n)
    (hw : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B_n)
    (l : Fin (L - 1)) (i : Fin r_n) :
    ∑ k ∈ mask l i, (w (.hiddenW l i k)) ^ 2 ≤ (r : ℝ) * B_n ^ 2 := by
  calc ∑ k ∈ mask l i, (w (.hiddenW l i k)) ^ 2
      ≤ ∑ _ ∈ mask l i, B_n ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 := hw l i k
        rw [abs_le] at h1
        nlinarith
    _ = ((mask l i).card : ℝ) * B_n ^ 2 := by simp
    _ ≤ (r : ℝ) * B_n ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmask l i) (sq_nonneg _)

private lemma sum_sq_layerDirectPartial_le {d L r_n r : ℕ} (mask : PruneMask L r_n)
    (hmask : IsActiveBoundedBy mask r) (w : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) (l : Fin (L - 1)) (i : Fin r_n) :
    ∑ e : WeightIdx d L r_n, (layerDirectPartial mask w x l i e) ^ 2 ≤ (r : ℝ) + 1 := by
  rw [sum_weightIdx]
  have h_inW : (∑ i' : Fin r_n, ∑ j : Fin d,
      (layerDirectPartial mask w x l i (.inputW i' j)) ^ 2) = 0 := by simp [layerDirectPartial]
  have h_inB : (∑ i' : Fin r_n, (layerDirectPartial mask w x l i (.inputB i')) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_outW : (∑ k : Fin r_n, (layerDirectPartial mask w x l i (.outputW k)) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_hidW : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n, ∑ k : Fin r_n,
      (layerDirectPartial mask w x l i (.hiddenW l' i' k)) ^ 2) ≤ (r : ℝ) := by
    rw [Fintype.sum_eq_single l (fun l' hl' ↦ by simp [layerDirectPartial, hl']),
      Fintype.sum_eq_single i (fun i' hi' ↦ by simp [layerDirectPartial, hi'])]
    calc ∑ k : Fin r_n, (layerDirectPartial mask w x l i (.hiddenW l i k)) ^ 2
        ≤ ∑ k : Fin r_n, (if k ∈ mask l i then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [layerDirectPartial, true_and]
          split_ifs
          · have hbd := abs_prunedEvalLayerNet_le_one mask w l.1 k x
            rw [abs_le] at hbd; nlinarith
          · norm_num
      _ = ((mask l i).card : ℝ) := by simp [Finset.sum_ite_mem]
      _ ≤ (r : ℝ) := by exact_mod_cast hmask l i
  have h_hidB : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n,
      (layerDirectPartial mask w x l i (.hiddenB l' i')) ^ 2) = 1 := by
    rw [Fintype.sum_eq_single l (fun l' hl' ↦ by simp [layerDirectPartial, hl']),
      Fintype.sum_eq_single i (fun i' hi' ↦ by simp [layerDirectPartial, hi'])]
    simp [layerDirectPartial]
  linarith

private lemma sum_sq_hidden_rec_le {d L r_n r : ℕ} {a B_n : ℝ} (hBn : 1 ≤ B_n)
    (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r) (w : WeightVec d L r_n)
    (hw : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B_n)
    (x : EuclideanSpace ℝ (Fin d)) {l : ℕ} (hl : l < L - 1) (i : Fin r_n)
    (ih : ∀ k ∈ mask ⟨l, hl⟩ i,
      ∑ e : WeightIdx d L r_n, (layerPartial mask w x l k e) ^ 2 ≤
        layerGradSqConst d r a l * B_n ^ (2 * l)) :
    ∑ e : WeightIdx d L r_n,
      (∑ k ∈ mask ⟨l, hl⟩ i, w (.hiddenW ⟨l, hl⟩ i k) * layerPartial mask w x l k e) ^ 2 ≤
      (r : ℝ) ^ 2 * layerGradSqConst d r a l * B_n ^ (2 * (l + 1)) := by
  have hBn_pos : 0 ≤ B_n := by linarith
  have hG := (layerGradSqConst_pos d r a l).le
  have h1 := sum_sq_weighted_finset_le (mask ⟨l, hl⟩ i)
    (fun k ↦ w (.hiddenW ⟨l, hl⟩ i k)) (fun k e ↦ layerPartial mask w x l k e)
    (by positivity) (sum_sq_hiddenW_mask_le mask hmask w hw ⟨l, hl⟩ i) ih
  have hcard : ((mask ⟨l, hl⟩ i).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmask ⟨l, hl⟩ i
  calc ∑ e : WeightIdx d L r_n,
        (∑ k ∈ mask ⟨l, hl⟩ i, w (.hiddenW ⟨l, hl⟩ i k) * layerPartial mask w x l k e) ^ 2
      ≤ ((r : ℝ) * B_n ^ 2) * ((mask ⟨l, hl⟩ i).card : ℝ) *
          (layerGradSqConst d r a l * B_n ^ (2 * l)) := h1
    _ ≤ ((r : ℝ) * B_n ^ 2) * (r : ℝ) * (layerGradSqConst d r a l * B_n ^ (2 * l)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (r : ℝ) ^ 2 * layerGradSqConst d r a l * B_n ^ (2 * (l + 1)) := by
        rw [show 2 * (l + 1) = 2 * l + 2 by omega, pow_add]
        ring

lemma sum_sq_layerPartial_le {d L r_n r : ℕ} {a B_n : ℝ} (hBn : 1 ≤ B_n)
    (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r) (w : WeightVec d L r_n)
    (hw : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a) :
    ∀ {l : ℕ}, l ≤ L - 1 → ∀ i : Fin r_n,
      ∑ e : WeightIdx d L r_n, (layerPartial mask w x l i e) ^ 2 ≤
        layerGradSqConst d r a l * B_n ^ (2 * l) := by
  intro l hl i
  have hx' := mem_closedCube_iff_abs_le.mp hx
  induction l generalizing i with
  | zero =>
    rw [sum_weightIdx]
    have h_hidW : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n, ∑ k : Fin r_n,
        (layerPartial mask w x 0 i (.hiddenW l' i' k)) ^ 2) = 0 := by simp [layerPartial_zero]
    have h_hidB : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n,
        (layerPartial mask w x 0 i (.hiddenB l' i')) ^ 2) = 0 := by simp [layerPartial_zero]
    have h_outW : (∑ k : Fin r_n, (layerPartial mask w x 0 i (.outputW k)) ^ 2) = 0 := by
      simp [layerPartial_zero]
    have h_dsig : (deriv Real.sigmoid (preInput w i x)) ^ 2 ≤ (1 / 16 : ℝ) := by
      have hpos := (Real.deriv_sigmoid_pos (preInput w i x)).le
      have hle := Real.deriv_sigmoid_le_quarter (preInput w i x)
      nlinarith
    have h_inW : (∑ i' : Fin r_n, ∑ j : Fin d,
        (layerPartial mask w x 0 i (.inputW i' j)) ^ 2) ≤ (d : ℝ) * a ^ 2 / 16 := by
      have hrew : ∀ i' : Fin r_n, ∑ j : Fin d,
          (layerPartial mask w x 0 i (.inputW i' j)) ^ 2 =
          if i' = i then ∑ j : Fin d, (deriv Real.sigmoid (preInput w i x) * x j) ^ 2
          else 0 := fun i' ↦ by
        by_cases hi : i' = i
        · subst hi; simp [layerPartial_zero]
        · simp [layerPartial_zero, hi]
      simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ j : Fin d, (deriv Real.sigmoid (preInput w i x) * x j) ^ 2
          ≤ ∑ _ : Fin d, (1 / 16 : ℝ) * a ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [mul_pow]
            have h1 := hx' j
            rw [abs_le] at h1
            exact mul_le_mul h_dsig (by nlinarith) (sq_nonneg _) (by positivity)
        _ = (d : ℝ) * a ^ 2 / 16 := by simp; ring
    have h_inB : (∑ i' : Fin r_n, (layerPartial mask w x 0 i (.inputB i')) ^ 2) ≤ (1 / 16 : ℝ) := by
      have hrew : ∀ i' : Fin r_n, (layerPartial mask w x 0 i (.inputB i')) ^ 2 =
          if i' = i then (deriv Real.sigmoid (preInput w i x)) ^ 2 else 0 := fun i' ↦ by
        by_cases hi : i' = i
        · subst hi; simp [layerPartial_zero]
        · simp [layerPartial_zero, hi]
      simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact h_dsig
    rw [layerGradSqConst, mul_zero, pow_zero, mul_one]
    linarith
  | succ l ih =>
    have hlt : l < L - 1 := by omega
    have ih_l : ∀ k ∈ mask ⟨l, hlt⟩ i,
        ∑ e : WeightIdx d L r_n, (layerPartial mask w x l k e) ^ 2 ≤
          layerGradSqConst d r a l * B_n ^ (2 * l) :=
      fun k _ ↦ ih (Nat.le_of_lt hlt) k
    have h_dsig : (deriv Real.sigmoid (preHidden mask w ⟨l, hlt⟩ i x)) ^ 2 ≤ (1 / 16 : ℝ) := by
      have hpos := (Real.deriv_sigmoid_pos (preHidden mask w ⟨l, hlt⟩ i x)).le
      have hle := Real.deriv_sigmoid_le_quarter (preHidden mask w ⟨l, hlt⟩ i x)
      nlinarith
    have h_dir := sum_sq_layerDirectPartial_le mask hmask w x ⟨l, hlt⟩ i
    have h_rec := sum_sq_hidden_rec_le hBn mask hmask w hw x hlt i ih_l
    have h_v : ∑ e : WeightIdx d L r_n,
        (layerDirectPartial mask w x ⟨l, hlt⟩ i e +
          ∑ k ∈ mask ⟨l, hlt⟩ i, w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e) ^ 2 ≤
        2 * ((r : ℝ) + 1) + 2 * ((r : ℝ) ^ 2 * layerGradSqConst d r a l * B_n ^ (2 * (l + 1))) := by
      calc ∑ e : WeightIdx d L r_n,
            (layerDirectPartial mask w x ⟨l, hlt⟩ i e +
              ∑ k ∈ mask ⟨l, hlt⟩ i, w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e) ^ 2
          ≤ ∑ e : WeightIdx d L r_n,
              (2 * (layerDirectPartial mask w x ⟨l, hlt⟩ i e) ^ 2 +
                2 * (∑ k ∈ mask ⟨l, hlt⟩ i,
                  w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e) ^ 2) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            nlinarith [sq_nonneg (layerDirectPartial mask w x ⟨l, hlt⟩ i e -
              ∑ k ∈ mask ⟨l, hlt⟩ i, w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e)]
        _ = 2 * (∑ e : WeightIdx d L r_n, (layerDirectPartial mask w x ⟨l, hlt⟩ i e) ^ 2) +
              2 * (∑ e : WeightIdx d L r_n, (∑ k ∈ mask ⟨l, hlt⟩ i,
                w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ _ := by linarith
    have h_all : ∑ e : WeightIdx d L r_n, (layerPartial mask w x (l + 1) i e) ^ 2 ≤
        (1 / 16 : ℝ) *
          (2 * ((r : ℝ) + 1) +
            2 * ((r : ℝ) ^ 2 * layerGradSqConst d r a l * B_n ^ (2 * (l + 1)))) := by
      calc ∑ e : WeightIdx d L r_n, (layerPartial mask w x (l + 1) i e) ^ 2
          = (deriv Real.sigmoid (preHidden mask w ⟨l, hlt⟩ i x)) ^ 2 *
              ∑ e : WeightIdx d L r_n,
                (layerDirectPartial mask w x ⟨l, hlt⟩ i e +
                  ∑ k ∈ mask ⟨l, hlt⟩ i,
                    w (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w x l k e) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [layerPartial_succ _ _ _ hlt, mul_pow]
        _ ≤ _ :=
            mul_le_mul h_dsig h_v (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hpow : 1 ≤ B_n ^ (2 * (l + 1)) := one_le_pow₀ hBn
    have h_r : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) * B_n ^ (2 * (l + 1)) :=
      le_mul_of_one_le_right (by positivity) hpow
    rw [layerGradSqConst]
    linarith

lemma abs_preInput_sub_le {d L r_n : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (w₁ w₂ : WeightVec d L r_n) (i : Fin r_n) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCube d a) :
    |preInput w₁ i x - preInput w₂ i x| ≤ ((d : ℝ) + 1) * a * ‖w₁ - w₂‖ := by
  have hx' := mem_closedCube_iff_abs_le.mp hx
  rw [preInput_def, preInput_def]
  have hrew : (∑ j : Fin d, w₁ (.inputW i j) * x j) + w₁ (.inputB i) -
      ((∑ j : Fin d, w₂ (.inputW i j) * x j) + w₂ (.inputB i)) =
      (∑ j : Fin d, (w₁ (.inputW i j) - w₂ (.inputW i j)) * x j) +
        (w₁ (.inputB i) - w₂ (.inputB i)) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  have h1 : |∑ j : Fin d, (w₁ (.inputW i j) - w₂ (.inputW i j)) * x j| ≤
      (d : ℝ) * a * ‖w₁ - w₂‖ := by
    calc |∑ j : Fin d, (w₁ (.inputW i j) - w₂ (.inputW i j)) * x j|
        ≤ ∑ j : Fin d, |(w₁ (.inputW i j) - w₂ (.inputW i j)) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, ‖w₁ - w₂‖ * a := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (abs_weight_sub_le_norm w₁ w₂ (.inputW i j)) (hx' j)
            (abs_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * a * ‖w₁ - w₂‖ := by simp; ring
  have h2 : |w₁ (.inputB i) - w₂ (.inputB i)| ≤ a * ‖w₁ - w₂‖ :=
    (abs_weight_sub_le_norm w₁ w₂ (.inputB i)).trans (le_mul_of_one_le_left (norm_nonneg _) ha)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_preHidden_sub_of_layer_le {d L r_n r : ℕ} {B_n C_l : ℝ}
    (hBn : 1 ≤ B_n) (hCl : 0 ≤ C_l) (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r)
    (w₁ w₂ : WeightVec d L r_n)
    (hw₂ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {l : ℕ} (hl : l < L - 1) (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d))
    (ih : ∀ k : Fin r_n,
      |prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x| ≤
        C_l * B_n ^ l * ‖w₁ - w₂‖) :
    |preHidden mask w₁ ⟨l, hl⟩ i x - preHidden mask w₂ ⟨l, hl⟩ i x| ≤
      ((r : ℝ) + 1 + (r : ℝ) * C_l) * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by
  have hBn_pos : 0 ≤ B_n := by linarith
  rw [preHidden_def, preHidden_def]
  have hrew :
      (∑ k ∈ mask ⟨l, hl⟩ i,
        w₁ (.hiddenW ⟨l, hl⟩ i k) * prunedEvalLayerNet mask w₁ l k x) +
        w₁ (.hiddenB ⟨l, hl⟩ i) -
      ((∑ k ∈ mask ⟨l, hl⟩ i,
        w₂ (.hiddenW ⟨l, hl⟩ i k) * prunedEvalLayerNet mask w₂ l k x) +
        w₂ (.hiddenB ⟨l, hl⟩ i)) =
      (∑ k ∈ mask ⟨l, hl⟩ i,
        ((w₁ (.hiddenW ⟨l, hl⟩ i k) - w₂ (.hiddenW ⟨l, hl⟩ i k)) *
          prunedEvalLayerNet mask w₁ l k x +
          w₂ (.hiddenW ⟨l, hl⟩ i k) *
            (prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x))) +
        (w₁ (.hiddenB ⟨l, hl⟩ i) - w₂ (.hiddenB ⟨l, hl⟩ i)) := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  have hsum :
      |∑ k ∈ mask ⟨l, hl⟩ i,
        ((w₁ (.hiddenW ⟨l, hl⟩ i k) - w₂ (.hiddenW ⟨l, hl⟩ i k)) *
          prunedEvalLayerNet mask w₁ l k x +
          w₂ (.hiddenW ⟨l, hl⟩ i k) *
            (prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x))| ≤
      (r : ℝ) * (1 + C_l * B_n ^ (l + 1)) * ‖w₁ - w₂‖ := by
    calc |∑ k ∈ mask ⟨l, hl⟩ i,
          ((w₁ (.hiddenW ⟨l, hl⟩ i k) - w₂ (.hiddenW ⟨l, hl⟩ i k)) *
            prunedEvalLayerNet mask w₁ l k x +
            w₂ (.hiddenW ⟨l, hl⟩ i k) *
              (prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x))|
        ≤ ∑ k ∈ mask ⟨l, hl⟩ i,
            |(w₁ (.hiddenW ⟨l, hl⟩ i k) - w₂ (.hiddenW ⟨l, hl⟩ i k)) *
              prunedEvalLayerNet mask w₁ l k x +
              w₂ (.hiddenW ⟨l, hl⟩ i k) *
                (prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ mask ⟨l, hl⟩ i, (1 + C_l * B_n ^ (l + 1)) * ‖w₁ - w₂‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hA : |(w₁ (.hiddenW ⟨l, hl⟩ i k) - w₂ (.hiddenW ⟨l, hl⟩ i k)) *
              prunedEvalLayerNet mask w₁ l k x| ≤ ‖w₁ - w₂‖ := by
            rw [abs_mul]
            simpa using mul_le_mul (abs_weight_sub_le_norm w₁ w₂ (.hiddenW ⟨l, hl⟩ i k))
              (abs_prunedEvalLayerNet_le_one mask w₁ l k x) (abs_nonneg _) (norm_nonneg _)
          have hB : |w₂ (.hiddenW ⟨l, hl⟩ i k) *
              (prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x)| ≤
              C_l * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by
            rw [abs_mul]
            calc |w₂ (.hiddenW ⟨l, hl⟩ i k)| *
                  |prunedEvalLayerNet mask w₁ l k x - prunedEvalLayerNet mask w₂ l k x|
                ≤ B_n * (C_l * B_n ^ l * ‖w₁ - w₂‖) :=
                  mul_le_mul (hw₂ ⟨l, hl⟩ i k) (ih k) (abs_nonneg _) hBn_pos
              _ = C_l * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by rw [pow_succ]; ring
          exact (abs_add_le _ _).trans (by linarith)
      _ = ((mask ⟨l, hl⟩ i).card : ℝ) * ((1 + C_l * B_n ^ (l + 1)) * ‖w₁ - w₂‖) := by simp
      _ ≤ (r : ℝ) * ((1 + C_l * B_n ^ (l + 1)) * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmask ⟨l, hl⟩ i) (by positivity)
      _ = (r : ℝ) * (1 + C_l * B_n ^ (l + 1)) * ‖w₁ - w₂‖ := by ring
  have hB : |w₁ (.hiddenB ⟨l, hl⟩ i) - w₂ (.hiddenB ⟨l, hl⟩ i)| ≤ ‖w₁ - w₂‖ :=
    abs_weight_sub_le_norm w₁ w₂ (.hiddenB ⟨l, hl⟩ i)
  have hpow : 1 ≤ B_n ^ (l + 1) := one_le_pow₀ hBn
  have hrn : ((r : ℝ) + 1) * ‖w₁ - w₂‖ ≤ ((r : ℝ) + 1) * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by
    have h1 : ((r : ℝ) + 1) * 1 ≤ ((r : ℝ) + 1) * B_n ^ (l + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact (abs_add_le _ _).trans (by linarith)

lemma abs_prunedEvalLayerNet_sub_le {d L r_n r : ℕ} {a B_n : ℝ} (ha : 1 ≤ a) (hBn : 1 ≤ B_n)
    (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r) (w₁ w₂ : WeightVec d L r_n)
    (hw₂ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a) :
    ∀ {l : ℕ}, l ≤ L - 1 → ∀ i : Fin r_n,
      |prunedEvalLayerNet mask w₁ l i x - prunedEvalLayerNet mask w₂ l i x| ≤
        layerLipConst d r a l * B_n ^ l * ‖w₁ - w₂‖ := by
  intro l hl i
  induction l generalizing i with
  | zero =>
    rw [prunedEvalLayerNet_zero_eq, prunedEvalLayerNet_zero_eq, layerLipConst, pow_zero, mul_one]
    have h1 := abs_sigmoid_sub_le (preInput w₁ i x) (preInput w₂ i x)
    have h2 := abs_preInput_sub_le ha w₁ w₂ i hx
    linarith
  | succ l ih =>
    have hlt : l < L - 1 := by omega
    have hCl := (layerLipConst_pos d r (by linarith : 0 < a) l).le
    rw [prunedEvalLayerNet_succ_eq _ _ hlt, prunedEvalLayerNet_succ_eq _ _ hlt]
    have hpre := abs_preHidden_sub_of_layer_le hBn hCl mask hmask w₁ w₂ hw₂ hlt i x
      (fun k ↦ ih (Nat.le_of_lt hlt) k)
    have hsig := abs_sigmoid_sub_le (preHidden mask w₁ ⟨l, hlt⟩ i x)
      (preHidden mask w₂ ⟨l, hlt⟩ i x)
    rw [layerLipConst]
    linarith

lemma abs_preHidden_sub_le {d L r_n r : ℕ} {a B_n : ℝ} (ha : 1 ≤ a) (hBn : 1 ≤ B_n)
    (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r) (w₁ w₂ : WeightVec d L r_n)
    (hw₂ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a)
    {l : ℕ} (hl : l < L - 1) (i : Fin r_n) :
    |preHidden mask w₁ ⟨l, hl⟩ i x - preHidden mask w₂ ⟨l, hl⟩ i x| ≤
      4 * layerLipConst d r a (l + 1) * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by
  have hCl := (layerLipConst_pos d r (by linarith : 0 < a) l).le
  have h4 : 4 * layerLipConst d r a (l + 1) = (r : ℝ) + 1 + (r : ℝ) * layerLipConst d r a l := by
    rw [layerLipConst]; ring
  rw [h4]
  exact abs_preHidden_sub_of_layer_le hBn hCl mask hmask w₁ w₂ hw₂ hl i x
    (fun k ↦ abs_prunedEvalLayerNet_sub_le ha hBn mask hmask w₁ w₂ hw₂ hx (Nat.le_of_lt hl) k)

private lemma sum_sq_layerDirectPartial_sub_le {d L r_n r : ℕ} {a B_n : ℝ} (ha : 1 ≤ a)
    (hBn : 1 ≤ B_n) (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r)
    (w₁ w₂ : WeightVec d L r_n)
    (hw₂ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a)
    {l : ℕ} (hl : l < L - 1) (i : Fin r_n) :
    ∑ e : WeightIdx d L r_n,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i e -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i e) ^ 2 ≤
      (r : ℝ) * (layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2 := by
  rw [sum_weightIdx]
  have h_inW : (∑ i' : Fin r_n, ∑ j : Fin d,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.inputW i' j) -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.inputW i' j)) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_inB : (∑ i' : Fin r_n,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.inputB i') -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.inputB i')) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_hidB : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.hiddenB l' i') -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.hiddenB l' i')) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_outW : (∑ k : Fin r_n,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.outputW k) -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.outputW k)) ^ 2) = 0 := by
    simp [layerDirectPartial]
  have h_hidW : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n, ∑ k : Fin r_n,
      (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.hiddenW l' i' k) -
        layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.hiddenW l' i' k)) ^ 2) ≤
      (r : ℝ) * (layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2 := by
    rw [Fintype.sum_eq_single ⟨l, hl⟩ (fun l' hl' ↦ by simp [layerDirectPartial, hl']),
      Fintype.sum_eq_single i (fun i' hi' ↦ by simp [layerDirectPartial, hi'])]
    calc ∑ k : Fin r_n,
          (layerDirectPartial mask w₁ x ⟨l, hl⟩ i (.hiddenW ⟨l, hl⟩ i k) -
            layerDirectPartial mask w₂ x ⟨l, hl⟩ i (.hiddenW ⟨l, hl⟩ i k)) ^ 2
        ≤ ∑ k : Fin r_n, (if k ∈ mask ⟨l, hl⟩ i
            then (layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [layerDirectPartial, true_and]
          split_ifs
          · have hsub := abs_prunedEvalLayerNet_sub_le ha hBn mask hmask w₁ w₂ hw₂ hx
              (Nat.le_of_lt hl) k
            have hsq : (prunedEvalLayerNet mask w₁ l k x -
                prunedEvalLayerNet mask w₂ l k x) ^ 2 ≤
                (layerLipConst d r a l * B_n ^ l * ‖w₁ - w₂‖) ^ 2 := by
              rw [← sq_abs (prunedEvalLayerNet mask w₁ l k x -
                prunedEvalLayerNet mask w₂ l k x)]
              exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
            refine hsq.trans_eq ?_
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm l 2]
          · simp
      _ = ((mask ⟨l, hl⟩ i).card : ℝ) *
            ((layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2) := by
          simp [Finset.sum_ite_mem]
      _ ≤ (r : ℝ) * ((layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2) := by
          have hBn_pos : 0 ≤ B_n := by linarith
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmask ⟨l, hl⟩ i) (by positivity)
      _ = (r : ℝ) * (layerLipConst d r a l) ^ 2 * B_n ^ (2 * l) * ‖w₁ - w₂‖ ^ 2 := by ring
  linarith

lemma sum_sq_layerPartial_sub_le {d L r_n r : ℕ} {a B_n : ℝ} (ha : 1 ≤ a) (hBn : 1 ≤ B_n)
    (mask : PruneMask L r_n) (hmask : IsActiveBoundedBy mask r) (w₁ w₂ : WeightVec d L r_n)
    (hw₁ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₁ (.hiddenW l i k)| ≤ B_n)
    (hw₂ : ∀ (l : Fin (L - 1)) (i k : Fin r_n), |w₂ (.hiddenW l i k)| ≤ B_n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d a) :
    ∀ {l : ℕ}, l ≤ L - 1 → ∀ i : Fin r_n,
      ∑ e : WeightIdx d L r_n, (layerPartial mask w₁ x l i e - layerPartial mask w₂ x l i e) ^ 2 ≤
        layerGradDiffConst d r a l * B_n ^ (4 * l) * ‖w₁ - w₂‖ ^ 2 := by
  intro l hl i
  have hx' := mem_closedCube_iff_abs_le.mp hx
  have hBn_pos : 0 ≤ B_n := by linarith
  induction l generalizing i with
  | zero =>
    let coeff : WeightIdx d L r_n → ℝ := fun e ↦ match e with
      | .inputW i' j => if i' = i then x j else 0
      | .inputB i' => if i' = i then 1 else 0
      | _ => 0
    have hcoeff_sq : ∑ e : WeightIdx d L r_n, (coeff e) ^ 2 ≤ (d : ℝ) * a ^ 2 + 1 := by
      rw [sum_weightIdx]
      have h_hidW : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n, ∑ k : Fin r_n,
          (coeff (.hiddenW l' i' k)) ^ 2) = 0 := by simp [coeff]
      have h_hidB : (∑ l' : Fin (L - 1), ∑ i' : Fin r_n,
          (coeff (.hiddenB l' i')) ^ 2) = 0 := by simp [coeff]
      have h_outW : (∑ k : Fin r_n, (coeff (.outputW k)) ^ 2) = 0 := by simp [coeff]
      have h_inW : (∑ i' : Fin r_n, ∑ j : Fin d, (coeff (.inputW i' j)) ^ 2) ≤
          (d : ℝ) * a ^ 2 := by
        have hrew : ∀ i' : Fin r_n, ∑ j : Fin d, (coeff (.inputW i' j)) ^ 2 =
            if i' = i then ∑ j : Fin d, (x j) ^ 2 else 0 := fun i' ↦ by
          by_cases hi : i' = i
          · subst hi; simp [coeff]
          · simp [coeff, hi]
        simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        calc ∑ j : Fin d, (x j) ^ 2
            ≤ ∑ _ : Fin d, a ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 := hx' j
              rw [abs_le] at h1
              nlinarith
          _ = (d : ℝ) * a ^ 2 := by simp
      have h_inB : (∑ i' : Fin r_n, (coeff (.inputB i')) ^ 2) = 1 := by
        have hrew : ∀ i' : Fin r_n, (coeff (.inputB i')) ^ 2 =
            if i' = i then 1 else 0 := fun i' ↦ by
          by_cases hi : i' = i
          · subst hi; simp [coeff]
          · simp [coeff, hi]
        simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    have hdiff : (deriv Real.sigmoid (preInput w₁ i x) -
        deriv Real.sigmoid (preInput w₂ i x)) ^ 2 ≤
        (layerLipConst d r a 0) ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
      have h1 := abs_deriv_sigmoid_sub_le (preInput w₁ i x) (preInput w₂ i x)
      have h2 := abs_preInput_sub_le ha w₁ w₂ i hx
      have h3 : |deriv Real.sigmoid (preInput w₁ i x) - deriv Real.sigmoid (preInput w₂ i x)| ≤
          layerLipConst d r a 0 * ‖w₁ - w₂‖ := by
        rw [layerLipConst]
        linarith
      rw [← sq_abs (deriv Real.sigmoid (preInput w₁ i x) - deriv Real.sigmoid (preInput w₂ i x))]
      exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq (mul_pow _ _ 2)
    rw [layerGradDiffConst, mul_zero, pow_zero, mul_one]
    calc ∑ e : WeightIdx d L r_n,
          (layerPartial mask w₁ x 0 i e - layerPartial mask w₂ x 0 i e) ^ 2
        = (deriv Real.sigmoid (preInput w₁ i x) - deriv Real.sigmoid (preInput w₂ i x)) ^ 2 *
            ∑ e : WeightIdx d L r_n, (coeff e) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          cases e <;> simp only [layerPartial_zero, coeff] <;> ring
      _ ≤ ((layerLipConst d r a 0) ^ 2 * ‖w₁ - w₂‖ ^ 2) * ((d : ℝ) * a ^ 2 + 1) :=
          mul_le_mul hdiff hcoeff_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (layerLipConst d r a 0) ^ 2 * ((d : ℝ) * a ^ 2 + 1) * ‖w₁ - w₂‖ ^ 2 := by ring
  | succ l ih =>
    have hlt : l < L - 1 := by omega
    have ih_l : ∀ k ∈ mask ⟨l, hlt⟩ i,
        ∑ e : WeightIdx d L r_n,
          (layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e) ^ 2 ≤
        layerGradDiffConst d r a l * B_n ^ (4 * l) * ‖w₁ - w₂‖ ^ 2 :=
      fun k _ ↦ ih (Nat.le_of_lt hlt) k
    let d₁ := deriv Real.sigmoid (preHidden mask w₁ ⟨l, hlt⟩ i x)
    let d₂ := deriv Real.sigmoid (preHidden mask w₂ ⟨l, hlt⟩ i x)
    let v₁ : WeightIdx d L r_n → ℝ := fun e ↦
      layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e +
        ∑ k ∈ mask ⟨l, hlt⟩ i, w₁ (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w₁ x l k e
    let v₂ : WeightIdx d L r_n → ℝ := fun e ↦
      layerDirectPartial mask w₂ x ⟨l, hlt⟩ i e +
        ∑ k ∈ mask ⟨l, hlt⟩ i, w₂ (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w₂ x l k e
    have hsplit : ∑ e : WeightIdx d L r_n,
        (layerPartial mask w₁ x (l + 1) i e - layerPartial mask w₂ x (l + 1) i e) ^ 2 ≤
        2 * (d₁ - d₂) ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e) ^ 2) +
          2 * d₂ ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e - v₂ e) ^ 2) := by
      calc ∑ e : WeightIdx d L r_n,
            (layerPartial mask w₁ x (l + 1) i e - layerPartial mask w₂ x (l + 1) i e) ^ 2
          = ∑ e : WeightIdx d L r_n, ((d₁ - d₂) * v₁ e + d₂ * (v₁ e - v₂ e)) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [layerPartial_succ _ _ _ hlt, layerPartial_succ _ _ _ hlt]
            dsimp only [d₁, d₂, v₁, v₂]
            ring
        _ ≤ ∑ e : WeightIdx d L r_n,
              (2 * (d₁ - d₂) ^ 2 * (v₁ e) ^ 2 + 2 * d₂ ^ 2 * (v₁ e - v₂ e) ^ 2) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            nlinarith [sq_nonneg ((d₁ - d₂) * v₁ e - d₂ * (v₁ e - v₂ e))]
        _ = 2 * (d₁ - d₂) ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e) ^ 2) +
              2 * d₂ ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e - v₂ e) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hd_diff : (d₁ - d₂) ^ 2 ≤
        (layerLipConst d r a (l + 1)) ^ 2 * B_n ^ (2 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
      have h1 := abs_deriv_sigmoid_sub_le (preHidden mask w₁ ⟨l, hlt⟩ i x)
        (preHidden mask w₂ ⟨l, hlt⟩ i x)
      have h2 := abs_preHidden_sub_le ha hBn mask hmask w₁ w₂ hw₂ hx hlt i
      have h3 : |d₁ - d₂| ≤ layerLipConst d r a (l + 1) * B_n ^ (l + 1) * ‖w₁ - w₂‖ := by
        dsimp only [d₁, d₂]
        linarith
      rw [← sq_abs (d₁ - d₂)]
      refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (l + 1) 2]
    have hv1 : ∑ e : WeightIdx d L r_n, (v₁ e) ^ 2 ≤
        16 * layerGradSqConst d r a (l + 1) * B_n ^ (2 * (l + 1)) := by
      have hdir := sum_sq_layerDirectPartial_le mask hmask w₁ x ⟨l, hlt⟩ i
      have hrec := sum_sq_hidden_rec_le hBn mask hmask w₁ hw₁ x hlt i fun k _ ↦
        sum_sq_layerPartial_le hBn mask hmask w₁ hw₁ hx (Nat.le_of_lt hlt) k
      have hpow : 1 ≤ B_n ^ (2 * (l + 1)) := one_le_pow₀ hBn
      have h_r : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) * B_n ^ (2 * (l + 1)) :=
        le_mul_of_one_le_right (by positivity) hpow
      calc ∑ e : WeightIdx d L r_n, (v₁ e) ^ 2
          ≤ ∑ e : WeightIdx d L r_n,
              (2 * (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e) ^ 2 +
                2 * (∑ k ∈ mask ⟨l, hlt⟩ i,
                  w₁ (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w₁ x l k e) ^ 2) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            dsimp only [v₁]
            nlinarith [sq_nonneg (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e -
              ∑ k ∈ mask ⟨l, hlt⟩ i, w₁ (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w₁ x l k e)]
        _ = 2 * (∑ e : WeightIdx d L r_n, (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e) ^ 2) +
              2 * (∑ e : WeightIdx d L r_n, (∑ k ∈ mask ⟨l, hlt⟩ i,
                w₁ (.hiddenW ⟨l, hlt⟩ i k) * layerPartial mask w₁ x l k e) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * ((r : ℝ) + 1) +
              2 * ((r : ℝ) ^ 2 * layerGradSqConst d r a l * B_n ^ (2 * (l + 1))) := by linarith
        _ ≤ 16 * layerGradSqConst d r a (l + 1) * B_n ^ (2 * (l + 1)) := by
            rw [layerGradSqConst]
            linarith
    have hterm1 : 2 * (d₁ - d₂) ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e) ^ 2) ≤
        32 * (layerLipConst d r a (l + 1)) ^ 2 * layerGradSqConst d r a (l + 1) *
          B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
      have hG := (layerGradSqConst_pos d r a (l + 1)).le
      have hprod := mul_le_mul hd_diff hv1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)
      calc 2 * (d₁ - d₂) ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e) ^ 2)
          = 2 * ((d₁ - d₂) ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e) ^ 2)) := by ring
        _ ≤ 2 * (((layerLipConst d r a (l + 1)) ^ 2 * B_n ^ (2 * (l + 1)) * ‖w₁ - w₂‖ ^ 2) *
              (16 * layerGradSqConst d r a (l + 1) * B_n ^ (2 * (l + 1)))) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 32 * (layerLipConst d r a (l + 1)) ^ 2 * layerGradSqConst d r a (l + 1) *
              B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
            rw [show 4 * (l + 1) = 2 * (l + 1) + 2 * (l + 1) by omega, pow_add]; ring
    have hd2_sq : 2 * d₂ ^ 2 ≤ (1 / 8 : ℝ) := by
      have hpos := (Real.deriv_sigmoid_pos (preHidden mask w₂ ⟨l, hlt⟩ i x)).le
      have hle := Real.deriv_sigmoid_le_quarter (preHidden mask w₂ ⟨l, hlt⟩ i x)
      change 0 ≤ d₂ at hpos
      change d₂ ≤ 1 / 4 at hle
      nlinarith
    have hv_diff : ∑ e : WeightIdx d L r_n, (v₁ e - v₂ e) ^ 2 ≤
        3 * ((r : ℝ) * (layerLipConst d r a l) ^ 2 +
          (r : ℝ) * layerGradSqConst d r a l +
          (r : ℝ) ^ 2 * layerGradDiffConst d r a l) *
          B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
      have hA : ∑ e : WeightIdx d L r_n,
          (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e -
            layerDirectPartial mask w₂ x ⟨l, hlt⟩ i e) ^ 2 ≤
          (r : ℝ) * (layerLipConst d r a l) ^ 2 * B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
        have h1 := sum_sq_layerDirectPartial_sub_le ha hBn mask hmask w₁ w₂ hw₂ hx hlt i
        have hpow : B_n ^ (2 * l) ≤ B_n ^ (4 * (l + 1)) := pow_le_pow_right₀ hBn (by omega)
        have hL := (layerLipConst_pos d r (by linarith : 0 < a) l).le
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _))
      have hB : ∑ e : WeightIdx d L r_n,
          (∑ k ∈ mask ⟨l, hlt⟩ i,
            (w₁ (.hiddenW ⟨l, hlt⟩ i k) - w₂ (.hiddenW ⟨l, hlt⟩ i k)) *
              layerPartial mask w₁ x l k e) ^ 2 ≤
          (r : ℝ) * layerGradSqConst d r a l * B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
        have h1 := sum_sq_weighted_finset_le (mask ⟨l, hlt⟩ i)
          (fun k ↦ w₁ (.hiddenW ⟨l, hlt⟩ i k) - w₂ (.hiddenW ⟨l, hlt⟩ i k))
          (fun k e ↦ layerPartial mask w₁ x l k e) (sq_nonneg _)
          (sum_sq_hiddenW_sub_le mask ⟨l, hlt⟩ i w₁ w₂)
          (fun k _ ↦ sum_sq_layerPartial_le hBn mask hmask w₁ hw₁ hx (Nat.le_of_lt hlt) k)
        have hcard : ((mask ⟨l, hlt⟩ i).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmask ⟨l, hlt⟩ i
        have hG := (layerGradSqConst_pos d r a l).le
        have hpow : B_n ^ (2 * l) ≤ B_n ^ (4 * (l + 1)) := pow_le_pow_right₀ hBn (by omega)
        calc ∑ e : WeightIdx d L r_n,
              (∑ k ∈ mask ⟨l, hlt⟩ i,
                (w₁ (.hiddenW ⟨l, hlt⟩ i k) - w₂ (.hiddenW ⟨l, hlt⟩ i k)) *
                  layerPartial mask w₁ x l k e) ^ 2
            ≤ ‖w₁ - w₂‖ ^ 2 * ((mask ⟨l, hlt⟩ i).card : ℝ) *
                (layerGradSqConst d r a l * B_n ^ (2 * l)) := h1
          _ ≤ ‖w₁ - w₂‖ ^ 2 * (r : ℝ) * (layerGradSqConst d r a l * B_n ^ (4 * (l + 1))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hcard (sq_nonneg _))
                (mul_le_mul_of_nonneg_left hpow hG) (by positivity) (by positivity)
          _ = (r : ℝ) * layerGradSqConst d r a l * B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by ring
      have hC : ∑ e : WeightIdx d L r_n,
          (∑ k ∈ mask ⟨l, hlt⟩ i,
            w₂ (.hiddenW ⟨l, hlt⟩ i k) *
              (layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e)) ^ 2 ≤
          (r : ℝ) ^ 2 * layerGradDiffConst d r a l * B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
        have h1 := sum_sq_weighted_finset_le (mask ⟨l, hlt⟩ i)
          (fun k ↦ w₂ (.hiddenW ⟨l, hlt⟩ i k))
          (fun k e ↦ layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e)
          (by positivity) (sum_sq_hiddenW_mask_le mask hmask w₂ hw₂ ⟨l, hlt⟩ i) ih_l
        have hD := (layerGradDiffConst_pos d r (by linarith : 0 < a) l).le
        have hpow : B_n ^ (4 * l + 2) ≤ B_n ^ (4 * (l + 1)) := pow_le_pow_right₀ hBn (by omega)
        calc ∑ e : WeightIdx d L r_n,
              (∑ k ∈ mask ⟨l, hlt⟩ i,
                w₂ (.hiddenW ⟨l, hlt⟩ i k) *
                  (layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e)) ^ 2
            ≤ ((r : ℝ) * B_n ^ 2) * ((mask ⟨l, hlt⟩ i).card : ℝ) *
                (layerGradDiffConst d r a l * B_n ^ (4 * l) * ‖w₁ - w₂‖ ^ 2) := h1
          _ ≤ ((r : ℝ) * B_n ^ 2) * (r : ℝ) *
                (layerGradDiffConst d r a l * B_n ^ (4 * l) * ‖w₁ - w₂‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left
                (by exact_mod_cast hmask ⟨l, hlt⟩ i) (by positivity)
          _ = (r : ℝ) ^ 2 * layerGradDiffConst d r a l * B_n ^ (4 * l + 2) * ‖w₁ - w₂‖ ^ 2 := by
              rw [pow_add]; ring
          _ ≤ (r : ℝ) ^ 2 * layerGradDiffConst d r a l * B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
                (sq_nonneg _)
      have h3sum : ∀ a1 a2 a3 : ℝ, (a1 + a2 + a3) ^ 2 ≤ 3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2 :=
        fun a1 a2 a3 ↦ by
          nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a2 - a3), sq_nonneg (a1 - a3)]
      have hv_split : ∀ e : WeightIdx d L r_n, v₁ e - v₂ e =
          (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e -
            layerDirectPartial mask w₂ x ⟨l, hlt⟩ i e) +
          (∑ k ∈ mask ⟨l, hlt⟩ i,
            (w₁ (.hiddenW ⟨l, hlt⟩ i k) - w₂ (.hiddenW ⟨l, hlt⟩ i k)) *
              layerPartial mask w₁ x l k e) +
          (∑ k ∈ mask ⟨l, hlt⟩ i,
            w₂ (.hiddenW ⟨l, hlt⟩ i k) *
              (layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e)) := fun e ↦ by
        dsimp only [v₁, v₂]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum_le : ∑ e : WeightIdx d L r_n, (v₁ e - v₂ e) ^ 2 ≤
          3 * (∑ e : WeightIdx d L r_n,
              (layerDirectPartial mask w₁ x ⟨l, hlt⟩ i e -
                layerDirectPartial mask w₂ x ⟨l, hlt⟩ i e) ^ 2) +
            3 * (∑ e : WeightIdx d L r_n, (∑ k ∈ mask ⟨l, hlt⟩ i,
              (w₁ (.hiddenW ⟨l, hlt⟩ i k) - w₂ (.hiddenW ⟨l, hlt⟩ i k)) *
                layerPartial mask w₁ x l k e) ^ 2) +
            3 * (∑ e : WeightIdx d L r_n, (∑ k ∈ mask ⟨l, hlt⟩ i,
              w₂ (.hiddenW ⟨l, hlt⟩ i k) *
                (layerPartial mask w₁ x l k e - layerPartial mask w₂ x l k e)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [hv_split e]
        exact h3sum _ _ _
      linarith
    have hterm2 : 2 * d₂ ^ 2 * (∑ e : WeightIdx d L r_n, (v₁ e - v₂ e) ^ 2) ≤
        (3 / 8 : ℝ) *
          ((r : ℝ) * (layerLipConst d r a l) ^ 2 +
            (r : ℝ) * layerGradSqConst d r a l +
            (r : ℝ) ^ 2 * layerGradDiffConst d r a l) *
          B_n ^ (4 * (l + 1)) * ‖w₁ - w₂‖ ^ 2 := by
      have hprod := mul_le_mul hd2_sq hv_diff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by norm_num)
      exact hprod.trans_eq (by ring)
    rw [layerGradDiffConst]
    linarith

end LayerBoundsAndLipschitz

end Papers.arxiv_2608_25743
