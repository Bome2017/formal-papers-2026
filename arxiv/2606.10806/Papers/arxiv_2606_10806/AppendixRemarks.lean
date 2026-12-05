module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Chen, Xiang Jiang, "Moonshine: An
   Autonomous Mathematical Research Agent Centered on Conjecture Generation", arXiv:2606.10806
   (v1), https://arxiv.org/abs/2606.10806v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10806.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2606_10806.ConvexInjectivity
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Appendix Remarks: Non-Constancy, Rank Necessity, General Activations, and Complex Networks

This module formalizes all four supplementary remarks in Appendix A of Xiaoyang Chen and
Xiang Jiang, *Moonshine: An Autonomous Mathematical Research Agent Centered on Conjecture
Generation* (`arXiv:2606.10806v1`).

## Main declarations

* `AffineRidgeSigmoidNet.tendsto_det_jacobianMatrix_ray`: for `1 ≤ n < N`, there exists a
  direction `u : Fin n → ℝ` along which `det DF(t • u) → 0` as `t → +∞`.
* `AffineRidgeSigmoidNet.not_const_det_jacobianMatrix_of_lt_width`: for `1 ≤ n < N`, `det DF(x)`
  cannot be a nonzero constant (Remark A.1).
* `AffineRidgeSigmoidNet.rank_eq_of_det_jacobianMatrix_ne_zero`,
  `AffineRidgeSigmoidNet.width_ge_of_isPositiveJacobian`: necessity of full rank
  `rank W⁽¹⁾ = rank W⁽²⁾ = n` and `N ≥ n` (Remark A.2).
* `GeneralActivationNet`, `GeneralActivationNet.injective_of_eq_width`,
  `GeneralActivationNet.injective_of_succ_width`: generalization to arbitrary strictly increasing
  `C¹` activation functions `φ : ℝ → ℝ` with `φ' > 0` and smooth inverse on their open interval
  image for widths `N = n` and `N = n + 1` (Remark A.3).
* `complexSigmoid`, `ComplexAffineRidgeSigmoidNet`,
  `ComplexAffineRidgeSigmoidNet.holomorphicDomain`,
  `ComplexAffineRidgeSigmoidNet.periodLattice`,
  `ComplexAffineRidgeSigmoidNet.not_injOn_of_eq_width`,
  `complexWidthTwoThreeCounterexample`,
  `complexWidthTwoThreeCounterexample_not_injOn`: complex-domain counterexamples in both the
  square case `N = n` and the overcomplete case `(n, N) = (2, 3)` (Remark A.4).

## Source correspondence

* Appendix A, Remark A.1 (`arXiv:2606.10806v1`) ->
  `AffineRidgeSigmoidNet.tendsto_det_jacobianMatrix_ray`,
  `AffineRidgeSigmoidNet.not_const_det_jacobianMatrix_of_lt_width`.
* Appendix A, Remark A.2 (`arXiv:2606.10806v1`) ->
  `AffineRidgeSigmoidNet.rank_eq_of_det_jacobianMatrix_ne_zero`,
  `AffineRidgeSigmoidNet.width_ge_of_isPositiveJacobian`.
* Appendix A, Remark A.3 (`arXiv:2606.10806v1`) ->
  `GeneralActivationNet`, `GeneralActivationNet.injective_of_eq_width`,
  `GeneralActivationNet.injective_of_succ_width`.
* Appendix A, Remark A.4 (`arXiv:2606.10806v1`) ->
  `complexSigmoid`, `ComplexAffineRidgeSigmoidNet`,
  `ComplexAffineRidgeSigmoidNet.not_injOn_of_eq_width`,
  `complexWidthTwoThreeCounterexample_not_injOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10806

open scoped Matrix

/-! ### Remark A.1: The Jacobian determinant cannot be a nonzero constant when `1 ≤ n < N` -/

private lemma exists_dotProduct_ne_zero_of_finset {n : ℕ} (S : Finset (Fin n → ℝ))
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ u : Fin n → ℝ, ∀ v ∈ S, dotProduct v u ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨u', hu'⟩ := ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a S')
    have hex : ∃ j₀ : Fin n, a j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    let bad : Finset ℝ :=
      (insert a S').image fun v ↦ -(dotProduct v u') / (v j₀)
    have hcard : bad.card ≤ (insert a S').card := Finset.card_image_le
    let cand : Finset ℝ := (Finset.range ((insert a S').card + 1)).image (fun k : ℕ ↦ (k : ℝ))
    have hcand_card : cand.card = (insert a S').card + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hdiff : (cand \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : cand ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    rcases hdiff with ⟨t, ht⟩
    rw [Finset.mem_sdiff] at ht
    refine ⟨u' + t • Pi.single j₀ 1, fun v hv ↦ ?_⟩
    have hdot : dotProduct v (u' + t • Pi.single j₀ 1) = dotProduct v u' + t * v j₀ := by
      simp [dotProduct_add, dotProduct_smul, dotProduct_single]
    rw [hdot]
    intro heq
    by_cases hvj : v j₀ = 0
    · rw [hvj, mul_zero, add_zero] at heq
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hj₀ hvj
      · exact hu' v hv' heq
    · apply ht.2
      refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
      field_simp [hvj]
      linarith

private lemma tendsto_sigmoid_deriv_atTop :
    Filter.Tendsto (fun y : ℝ ↦ Real.sigmoid y * (1 - Real.sigmoid y)) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_sigmoid_atTop.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atTop)
  simpa using h

private lemma tendsto_sigmoid_deriv_atBot :
    Filter.Tendsto (fun y : ℝ ↦ Real.sigmoid y * (1 - Real.sigmoid y)) Filter.atBot (nhds 0) := by
  have h := Real.tendsto_sigmoid_atBot.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atBot)
  simpa using h

private lemma tendsto_sigmoid_deriv_affine_atTop {α β : ℝ} (hα : α ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ Real.sigmoid (t * α + β) * (1 - Real.sigmoid (t * α + β)))
      Filter.atTop (nhds 0) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ t * α + β) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atBot_add
        (Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id) tendsto_const_nhds
    exact tendsto_sigmoid_deriv_atBot.comp hlim
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ t * α + β) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add
        (Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id) tendsto_const_nhds
    exact tendsto_sigmoid_deriv_atTop.comp hlim

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t : ℝ ↦ ∑ i ∈ s, g i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa using h1.add h2

private lemma tendsto_finset_prod_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t : ℝ ↦ ∏ i ∈ s, g i t) Filter.atTop (nhds 0) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | @cons a s' ha hs' ih =>
    simp_rw [Finset.prod_cons]
    have h1 := hg a (Finset.mem_cons_self a s')
    have h2 := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    simpa using h1.mul h2

namespace AffineRidgeSigmoidNet

/-- **Remark A.1 (`arXiv:2606.10806v1`, Appendix A)**:
For any network `F ∈ 𝓝_{n,N}` with `1 ≤ n < N`, there exists a direction `u ∈ ℝ^n` such that
`det DF(t • u) → 0` as `t → +∞`. -/
theorem tendsto_det_jacobianMatrix_ray {n N : ℕ} (hn : 1 ≤ n)
    (net : AffineRidgeSigmoidNet n N) :
    ∃ u : Fin n → ℝ,
      Filter.Tendsto (fun t : ℝ ↦ (jacobianMatrix net (t • u)).det) Filter.atTop (nhds 0) := by
  classical
  let nonzeroRows : Finset (Fin n → ℝ) :=
    (Finset.univ.filter fun j : Fin N ↦ net.inputWeights.row j ≠ 0).image
      fun j ↦ net.inputWeights.row j
  obtain ⟨u, hu⟩ := exists_dotProduct_ne_zero_of_finset nonzeroRows (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2)
  refine ⟨u, ?_⟩
  have hcb : ∀ t : ℝ, (jacobianMatrix net (t • u)).det =
      ∑ f : Fin n → Fin N,
        (∏ i : Fin n, net.outputWeights i (f i)) *
          (∏ i : Fin n,
            let z := (net.inputWeights *ᵥ (t • u) + net.hiddenBias) (f i)
            Real.sigmoid z * (1 - Real.sigmoid z)) *
          (net.inputWeights.submatrix f id).det := by
    intro t
    rw [jacobianMatrix_eval, Matrix.mul_assoc,
      Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have hsub : ((net.sigmoidDerivDiag (t • u) * net.inputWeights).submatrix f id) =
        Matrix.diagonal (fun i : Fin n ↦
          let z := (net.inputWeights *ᵥ (t • u) + net.hiddenBias) (f i)
          Real.sigmoid z * (1 - Real.sigmoid z)) *
        net.inputWeights.submatrix f id := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, sigmoidDerivDiag_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  simp_rw [hcb]
  refine tendsto_finset_sum_zero Finset.univ fun f _ ↦ ?_
  by_cases hrow : ∀ i : Fin n, net.inputWeights.row (f i) ≠ 0
  · have hi₀ : Fin n := ⟨0, by omega⟩
    have hfactor : ∀ i : Fin n, Filter.Tendsto (fun t : ℝ ↦
        let z := (net.inputWeights *ᵥ (t • u) + net.hiddenBias) (f i)
        Real.sigmoid z * (1 - Real.sigmoid z)) Filter.atTop (nhds 0) := by
      intro i
      have hnei : dotProduct (net.inputWeights.row (f i)) u ≠ 0 := by
        apply hu
        exact Finset.mem_image.mpr
          ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow i⟩, rfl⟩
      have hlin : ∀ t : ℝ, (net.inputWeights *ᵥ (t • u) + net.hiddenBias) (f i) =
          t * dotProduct (net.inputWeights.row (f i)) u + net.hiddenBias (f i) := by
        intro t
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_assoc]
      simpa [hlin] using tendsto_sigmoid_deriv_affine_atTop
        (β := net.hiddenBias (f i)) hnei
    have hprod : Filter.Tendsto (fun t : ℝ ↦
        ∏ i : Fin n,
          let z := (net.inputWeights *ᵥ (t • u) + net.hiddenBias) (f i)
          Real.sigmoid z * (1 - Real.sigmoid z)) Filter.atTop (nhds 0) :=
      tendsto_finset_prod_zero Finset.univ ⟨hi₀, Finset.mem_univ hi₀⟩ fun i _ ↦ hfactor i
    simpa using (tendsto_const_nhds.mul hprod).mul tendsto_const_nhds
  · push Not at hrow
    rcases hrow with ⟨i₀, hi₀⟩
    have hdet0 : (net.inputWeights.submatrix f id).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
      simpa using congrFun hi₀ j
    simp [hdet0]

/-- **Remark A.1 (`arXiv:2606.10806v1`, Appendix A)**:
For any network `F ∈ 𝓝_{n,N}` with `1 ≤ n < N`, the Jacobian determinant `det DF(x)` cannot be
equal to a nonzero constant `c ≠ 0`. -/
theorem not_const_det_jacobianMatrix_of_lt_width {n N : ℕ} (hn : 1 ≤ n)
    (net : AffineRidgeSigmoidNet n N) {c : ℝ} (hc : c ≠ 0) :
    ∃ x : Fin n → ℝ, (jacobianMatrix net x).det ≠ c := by
  obtain ⟨u, hlim⟩ := net.tendsto_det_jacobianMatrix_ray hn
  by_contra hall
  push Not at hall
  have hconst : Filter.Tendsto (fun t : ℝ ↦ (jacobianMatrix net (t • u)).det)
      Filter.atTop (nhds c) := by
    simp [hall]
  exact hc (tendsto_nhds_unique hconst hlim)

/-! ### Remark A.2: Necessity of full-rank conditions -/

/-- **Remark A.2 (`arXiv:2606.10806v1`, Appendix A)**:
If `det DF(x) ≠ 0` at some point `x ∈ ℝ^n` (in particular, if `F ∈ 𝓝_{n,N}^+`), then both
weight matrices `W⁽¹⁾` and `W⁽²⁾` have rank `n`, and consequently `n ≤ N`. -/
theorem rank_eq_of_det_jacobianMatrix_ne_zero {n N : ℕ}
    (net : AffineRidgeSigmoidNet n N) {x : Fin n → ℝ}
    (hdet : (jacobianMatrix net x).det ≠ 0) :
    net.inputWeights.rank = n ∧ net.outputWeights.rank = n ∧ n ≤ N := by
  have hunit : IsUnit (jacobianMatrix net x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet)
  have hrank_prod : (jacobianMatrix net x).rank = n := by
    simpa using Matrix.rank_of_isUnit _ hunit
  rw [jacobianMatrix_eval] at hrank_prod
  have hle_out : (net.outputWeights * net.sigmoidDerivDiag x * net.inputWeights).rank ≤
      net.outputWeights.rank := by
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  have hle_in : (net.outputWeights * net.sigmoidDerivDiag x * net.inputWeights).rank ≤
      net.inputWeights.rank :=
    Matrix.rank_mul_le_right _ _
  have hout_le_n : net.outputWeights.rank ≤ n := by
    simpa using net.outputWeights.rank_le_height
  have hin_le_n : net.inputWeights.rank ≤ n := by
    simpa using net.inputWeights.rank_le_width
  have hin_le_N : net.inputWeights.rank ≤ N := by
    simpa using net.inputWeights.rank_le_height
  omega

/-- Every positive-Jacobian network `F ∈ 𝓝_{n,N}^+` satisfies `rank W⁽¹⁾ = rank W⁽²⁾ = n`
and `n ≤ N` (Remark A.2). -/
theorem width_ge_of_isPositiveJacobian {n N : ℕ} {net : AffineRidgeSigmoidNet n N}
    (hpos : net.IsPositiveJacobian) :
    net.inputWeights.rank = n ∧ net.outputWeights.rank = n ∧ n ≤ N :=
  net.rank_eq_of_det_jacobianMatrix_ne_zero (hpos 0).ne'

end AffineRidgeSigmoidNet

/-! ### Remark A.3: General strictly increasing `C¹` activation functions -/

/-- A one-hidden-layer affine-ridge network `F(x) = W⁽²⁾ φ(W⁽¹⁾ x + b⁽¹⁾) + b⁽²⁾` with a
general scalar activation function `φ : ℝ → ℝ` (Remark A.3 of `arXiv:2606.10806v1`). -/
@[ext]
structure GeneralActivationNet (n N : ℕ) where
  /-- Scalar activation function `φ : ℝ → ℝ`. -/
  act : ℝ → ℝ
  /-- Input-to-hidden weight matrix `W⁽¹⁾ ∈ ℝ^{N × n}`. -/
  inputWeights : Matrix (Fin N) (Fin n) ℝ
  /-- Hidden-to-output weight matrix `W⁽²⁾ ∈ ℝ^{n × N}`. -/
  outputWeights : Matrix (Fin n) (Fin N) ℝ
  /-- Hidden-layer bias vector `b⁽¹⁾ ∈ ℝ^N`. -/
  hiddenBias : Fin N → ℝ
  /-- Output-layer bias vector `b⁽²⁾ ∈ ℝ^n`. -/
  outputBias : Fin n → ℝ

namespace GeneralActivationNet

/-- Evaluation map `F(x) = W⁽²⁾ φ(W⁽¹⁾ x + b⁽¹⁾) + b⁽²⁾`. -/
def eval {n N : ℕ} (net : GeneralActivationNet n N) (x : Fin n → ℝ) : Fin n → ℝ :=
  net.outputWeights *ᵥ (fun i ↦ net.act ((net.inputWeights *ᵥ x + net.hiddenBias) i)) +
    net.outputBias

instance {n N : ℕ} :
    CoeFun (GeneralActivationNet n N) (fun _ ↦ (Fin n → ℝ) → (Fin n → ℝ)) where
  coe := eval

lemma eval_def {n N : ℕ} (net : GeneralActivationNet n N) (x : Fin n → ℝ) :
    net x =
      net.outputWeights *ᵥ (fun i ↦ net.act ((net.inputWeights *ᵥ x + net.hiddenBias) i)) +
        net.outputBias :=
  rfl

private lemma strictMono_of_differentiable_deriv_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ t : ℝ, 0 < deriv f t) :
    StrictMono f := by
  intro a b hab
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ deriv f x) hab
    hf.continuous.continuousOn (fun x _ ↦ (hf x).hasDerivAt)
  have hpos_c := hpos c
  rw [hc_eq, div_pos_iff] at hpos_c
  rcases hpos_c with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith

/-- **Remark A.3 (`arXiv:2606.10806v1`, Appendix A)**:
For any strictly increasing `C¹` activation function `φ : ℝ → ℝ` with `φ'(t) > 0` for all
`t ∈ ℝ`, an equal-width (`N = n`) network with `det DF(x) > 0` everywhere is globally
injective. -/
theorem injective_of_eq_width {n : ℕ} {net : GeneralActivationNet n n}
    (hdiff : ContDiff ℝ 1 net.act)
    (hderiv_pos : ∀ t : ℝ, 0 < deriv net.act t)
    (hpos : ∀ x : Fin n → ℝ, 0 < (jacobianMatrix net x).det) :
    Function.Injective net := by
  have h1diff : Differentiable ℝ net.act := hdiff.differentiable (by decide)
  have hmono : StrictMono net.act :=
    strictMono_of_differentiable_deriv_pos h1diff hderiv_pos
  have hjac0 : jacobianMatrix net 0 =
      net.outputWeights *
        Matrix.diagonal (fun i ↦ deriv net.act ((net.inputWeights *ᵥ 0 + net.hiddenBias) i)) *
        net.inputWeights := by
    let aff1 : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ net.inputWeights *ᵥ y + net.hiddenBias
    let actVec : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ net.act (z i)
    let aff2 : (Fin n → ℝ) → (Fin n → ℝ) := fun w ↦ net.outputWeights *ᵥ w + net.outputBias
    have hact_diff : Differentiable ℝ actVec := by
      refine differentiable_pi.mpr fun i ↦ ?_
      exact h1diff.comp (differentiable_pi.mp differentiable_id i)
    have haff1_diff : Differentiable ℝ aff1 :=
      (net.inputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    have haff2_diff : Differentiable ℝ aff2 :=
      (net.outputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    have hcomp : (net : (Fin n → ℝ) → (Fin n → ℝ)) = aff2 ∘ (actVec ∘ aff1) := rfl
    rw [hcomp, jacobianMatrix_comp (haff2_diff _) (hact_diff.comp haff1_diff 0),
      jacobianMatrix_comp (hact_diff _) (haff1_diff 0),
      jacobianMatrix_mulVec_add, jacobianMatrix_mulVec_add, Matrix.mul_assoc]
    congr 1
    have hpi : HasFDerivAt actVec
        (ContinuousLinearMap.pi fun i ↦
          deriv net.act (aff1 0 i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) (aff1 0) := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      exact (h1diff (aff1 0 i)).hasDerivAt.comp_hasFDerivAt (aff1 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt hpi]
    congr 1
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [aff1]
    · simp [hij]
  have hdet0 : (jacobianMatrix net 0).det ≠ 0 := (hpos 0).ne'
  rw [hjac0, Matrix.det_mul, Matrix.det_mul] at hdet0
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.mk0 _ (left_ne_zero_of_mul (left_ne_zero_of_mul hdet0))) with ⟨uA, huA⟩
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.mk0 _ (right_ne_zero_of_mul hdet0)) with ⟨uB, huB⟩
  intro x y hxy
  have h1 : net.outputWeights *ᵥ
      (fun i ↦ net.act ((net.inputWeights *ᵥ x + net.hiddenBias) i)) =
      net.outputWeights *ᵥ
      (fun i ↦ net.act ((net.inputWeights *ᵥ y + net.hiddenBias) i)) :=
    add_right_cancel hxy
  have h2 : (fun i ↦ net.act ((net.inputWeights *ᵥ x + net.hiddenBias) i)) =
      (fun i ↦ net.act ((net.inputWeights *ᵥ y + net.hiddenBias) i)) := by
    have h1' := congrArg ((↑uA⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) h1
    simpa [← huA, Matrix.mulVec_mulVec] using h1'
  have h3 : net.inputWeights *ᵥ x + net.hiddenBias =
      net.inputWeights *ᵥ y + net.hiddenBias := by
    ext i
    exact hmono.injective (congrFun h2 i)
  have h4 : net.inputWeights *ᵥ x = net.inputWeights *ᵥ y := add_right_cancel h3
  have h4' := congrArg ((↑uB⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) h4
  simpa [← huB, Matrix.mulVec_mulVec] using h4'

private lemma jacobianMatrix_eval_general {n N : ℕ} (net : GeneralActivationNet n N)
    (hdiff : Differentiable ℝ net.act) (x : Fin n → ℝ) :
    jacobianMatrix net x =
      net.outputWeights *
        Matrix.diagonal (fun i ↦ deriv net.act ((net.inputWeights *ᵥ x + net.hiddenBias) i)) *
        net.inputWeights := by
  let aff1 : (Fin n → ℝ) → (Fin N → ℝ) := fun y ↦ net.inputWeights *ᵥ y + net.hiddenBias
  let actVec : (Fin N → ℝ) → (Fin N → ℝ) := fun z i ↦ net.act (z i)
  let aff2 : (Fin N → ℝ) → (Fin n → ℝ) := fun w ↦ net.outputWeights *ᵥ w + net.outputBias
  have hact_diff : Differentiable ℝ actVec := by
    refine differentiable_pi.mpr fun i ↦ ?_
    exact hdiff.comp (differentiable_pi.mp differentiable_id i)
  have haff1_diff : Differentiable ℝ aff1 :=
    (net.inputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
  have haff2_diff : Differentiable ℝ aff2 :=
    (net.outputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
  have hcomp : (net : (Fin n → ℝ) → (Fin n → ℝ)) = aff2 ∘ (actVec ∘ aff1) := rfl
  rw [hcomp, jacobianMatrix_comp (haff2_diff _) (hact_diff.comp haff1_diff x),
    jacobianMatrix_comp (hact_diff _) (haff1_diff x),
    jacobianMatrix_mulVec_add, jacobianMatrix_mulVec_add, Matrix.mul_assoc]
  congr 1
  have hpi : HasFDerivAt actVec
      (ContinuousLinearMap.pi fun i ↦
        deriv net.act (aff1 x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) (aff1 x) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    exact (hdiff (aff1 x i)).hasDerivAt.comp_hasFDerivAt (aff1 x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
  rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt hpi]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [aff1]
  · simp [hij]

/-- **Remark A.3 (`arXiv:2606.10806v1`, Appendix A, width `N = n + 1`)**:
For any strictly increasing `C¹` activation function `φ : ℝ → ℝ` (`φ'(t) > 0`) mapping `ℝ` into a
nonempty open convex interval `I` with a `C¹` inverse `φInv` on `I`, a width `N = n + 1` network
with `det DF(x) > 0` everywhere is globally injective. -/
theorem injective_of_succ_width {n : ℕ} {net : GeneralActivationNet n (n + 1)}
    {I : Set ℝ} (hneI : I.Nonempty) (hopenI : IsOpen I) (hconvI : Convex ℝ I)
    (hdiff : ContDiff ℝ 1 net.act)
    (hderiv_pos : ∀ t : ℝ, 0 < deriv net.act t)
    (hmemI : ∀ t : ℝ, net.act t ∈ I)
    {actInv : ℝ → ℝ} (hinv_diff : ContDiffOn ℝ 1 actInv I)
    (hleft_inv : ∀ t : ℝ, actInv (net.act t) = t)
    (hright_inv : ∀ y ∈ I, net.act (actInv y) = y)
    (hpos : ∀ x : Fin n → ℝ, 0 < (jacobianMatrix net x).det) :
    Function.Injective net := by
  have h1diff : Differentiable ℝ net.act := hdiff.differentiable (by decide)
  have hmono : StrictMono net.act :=
    strictMono_of_differentiable_deriv_pos h1diff hderiv_pos
  have hinjB : Function.Injective net.inputWeights.mulVecLin := by
    have hdet0 : (jacobianMatrix net 0).det ≠ 0 := (hpos 0).ne'
    rw [jacobianMatrix_eval_general net h1diff 0] at hdet0
    rcases (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet0) with ⟨uJ, huJ⟩
    intro u v huv
    have hmul : (net.outputWeights *
        Matrix.diagonal (fun i ↦ deriv net.act ((net.inputWeights *ᵥ 0 + net.hiddenBias) i)) *
        net.inputWeights) *ᵥ u =
        (net.outputWeights *
        Matrix.diagonal (fun i ↦ deriv net.act ((net.inputWeights *ᵥ 0 + net.hiddenBias) i)) *
        net.inputWeights) *ᵥ v := by
      have huv' : net.inputWeights *ᵥ u = net.inputWeights *ᵥ v := huv
      rw [← Matrix.mulVec_mulVec, huv', Matrix.mulVec_mulVec]
    have hmul' := congrArg ((↑uJ⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← huJ, Units.inv_mul,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul'
    exact hmul'
  obtain ⟨σ, hB₁_unit⟩ := exists_perm_isUnit_top_rows net.inputWeights hinjB
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ net.inputWeights (σ (Fin.castSucc j)) k
  let c₁ : Fin n → ℝ := fun j ↦ net.hiddenBias (σ (Fin.castSucc j))
  let a_row : Fin n → ℝ := fun k ↦ net.inputWeights (σ (Fin.last n)) k
  let β₀ : ℝ := net.hiddenBias (σ (Fin.last n))
  let a : Fin n → ℝ := B₁⁻¹ᵀ *ᵥ a_row
  let β : ℝ := β₀ - dotProduct a_row (B₁⁻¹ *ᵥ c₁)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ net.outputWeights i (σ (Fin.castSucc j))
  let w : Fin n → ℝ := fun i ↦ net.outputWeights i (σ (Fin.last n))
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ B₁⁻¹ *ᵥ (z - c₁)
  let vecAct : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ net.act (z i)
  let vecActInv : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ actInv (y i)
  let T : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y ↦ C *ᵥ y + net.act (dotProduct a (vecActInv y) + β) • w
  let Ω : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ i, y i ∈ I}
  have hB₁_mul_inv : B₁ * B₁⁻¹ = 1 := Matrix.mul_nonsing_inv B₁ hB₁_unit
  have hB₁_inv_mul : B₁⁻¹ * B₁ = 1 := Matrix.nonsing_inv_mul B₁ hB₁_unit
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ h12 ↦ ?_, fun x ↦ ⟨B₁ *ᵥ x + c₁, ?_⟩⟩
    · have h1 : B₁ *ᵥ (B₁⁻¹ *ᵥ (z₁ - c₁)) = B₁ *ᵥ (B₁⁻¹ *ᵥ (z₂ - c₁)) := congrArg (B₁ *ᵥ ·) h12
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB₁_mul_inv, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
      exact sub_left_inj.mp h1
    · simp [φ, Matrix.mulVec_mulVec, hB₁_inv_mul]
  have hpre_top : ∀ (z : Fin n → ℝ) (j : Fin n),
      (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.castSucc j)) = z j := by
    intro z j
    have hrow : (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.castSucc j)) =
        (B₁ *ᵥ φ z + c₁) j := by
      simp [B₁, c₁, Matrix.mulVec, dotProduct]
    rw [hrow]
    simp [φ, Matrix.mulVec_mulVec, hB₁_mul_inv]
  have hpre_last : ∀ z : Fin n → ℝ,
      (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.last n)) = dotProduct a z + β := by
    intro z
    have hrow : (net.inputWeights *ᵥ φ z + net.hiddenBias) (σ (Fin.last n)) =
        dotProduct a_row (B₁⁻¹ *ᵥ (z - c₁)) + β₀ := by
      simp only [φ, Pi.add_apply, Matrix.mulVec, dotProduct, a_row, β₀]
    have hdot1 : dotProduct a_row (B₁⁻¹ *ᵥ (z - c₁)) = dotProduct a (z - c₁) := by
      dsimp [a]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hdot2 : dotProduct a c₁ = dotProduct a_row (B₁⁻¹ *ᵥ c₁) := by
      dsimp [a]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hrow, hdot1, dotProduct_sub, hdot2]
    dsimp [β]
    ring
  have hnet_eq : ∀ z : Fin n → ℝ, net (φ z) = T (vecAct z) + net.outputBias := by
    intro z
    rw [eval_def]
    ext i
    simp only [Pi.add_apply]
    have hsum_perm :
        (net.outputWeights *ᵥ
          fun k ↦ net.act ((net.inputWeights *ᵥ φ z + net.hiddenBias) k)) i =
        ∑ k : Fin (n + 1),
          net.outputWeights i (σ k) *
            net.act ((net.inputWeights *ᵥ φ z + net.hiddenBias) (σ k)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp σ _).symm
    change (net.outputWeights *ᵥ
        fun k ↦ net.act ((net.inputWeights *ᵥ φ z + net.hiddenBias) k)) i + net.outputBias i =
      T (vecAct z) i + net.outputBias i
    rw [hsum_perm, Fin.sum_univ_castSucc]
    simp only [hpre_top, hpre_last]
    simp [T, C, w, vecAct, vecActInv, hleft_inv, Matrix.mulVec, dotProduct, mul_comm]
  have hact_right : ∀ {y : Fin n → ℝ}, y ∈ Ω → vecAct (vecActInv y) = y := by
    intro y hy
    ext i
    exact hright_inv (y i) (hy i)
  have hact_inj : Function.Injective vecAct := fun z₁ z₂ hz ↦ by
    ext i
    exact hmono.injective (congrFun hz i)
  have hvecAct_diff : Differentiable ℝ vecAct :=
    differentiable_pi.mpr fun i ↦ h1diff.comp (differentiable_pi.mp differentiable_id i)
  have hnet_diff : Differentiable ℝ (net : (Fin n → ℝ) → (Fin n → ℝ)) := by
    have haff1 : Differentiable ℝ (fun x : Fin n → ℝ ↦ net.inputWeights *ᵥ x + net.hiddenBias) :=
      (net.inputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    have hactN : Differentiable ℝ (fun z : Fin (n + 1) → ℝ ↦ fun k ↦ net.act (z k)) :=
      differentiable_pi.mpr fun k ↦ h1diff.comp (differentiable_pi.mp differentiable_id k)
    have haff2 : Differentiable ℝ
        (fun u : Fin (n + 1) → ℝ ↦ net.outputWeights *ᵥ u + net.outputBias) :=
      (net.outputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    exact haff2.comp (hactN.comp haff1)
  have hh_cont : ContDiffOn ℝ 1 (fun y ↦ net.act (dotProduct a (vecActInv y) + β)) Ω := by
    intro y hy
    have hinv_at : ContDiffAt ℝ 1 vecActInv y := by
      refine contDiffAt_pi.mpr fun i ↦ ?_
      have hi : ContDiffAt ℝ 1 actInv (y i) :=
        (hinv_diff (y i) (hy i)).contDiffAt (hopenI.mem_nhds (hy i))
      exact hi.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt
    have hdot_at : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ dotProduct a (vecActInv u) + β) y := by
      have h1 : ContDiffAt ℝ 1 (fun u : Fin n → ℝ ↦ ∑ i : Fin n, a i * vecActInv u i) y :=
        ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_pi.mp hinv_at) i)
      exact h1.add contDiffAt_const
    exact (hdiff.contDiffAt.comp y hdot_at).contDiffWithinAt
  have hT_det : ∀ y ∈ Ω, (jacobianMatrix T y).det ≠ 0 := by
    intro y hy
    let z := vecActInv y
    have hzy : vecAct z = y := hact_right hy
    have hφ_eq : φ = fun u : Fin n → ℝ ↦ B₁⁻¹ *ᵥ u + (-(B₁⁻¹ *ᵥ c₁)) := by
      ext u
      simp [φ, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]
    have hφ_diff : Differentiable ℝ φ := by
      rw [hφ_eq]
      exact (B₁⁻¹.mulVecLin.toContinuousLinearMap.differentiable).add_const _
    have hφ_jac : jacobianMatrix φ z = B₁⁻¹ := by
      rw [hφ_eq]
      exact jacobianMatrix_mulVec_add B₁⁻¹ (-(B₁⁻¹ *ᵥ c₁)) z
    have hfun_eq : (net ∘ φ) = (fun u ↦ u + net.outputBias) ∘ (T ∘ vecAct) :=
      funext hnet_eq
    have hT_cont : ContDiffAt ℝ 1 T y :=
      (C.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt).add
        ((hh_cont y hy).contDiffAt (by
          have hΩ_open : IsOpen Ω := by
            have hΩ_eq : Ω = ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' I := by
              ext u; simp [Ω]
            rw [hΩ_eq]
            exact isOpen_iInter_of_finite fun i ↦ hopenI.preimage (continuous_apply i)
          exact hΩ_open.mem_nhds hy) |>.smul contDiffAt_const)
    have hT_diff : DifferentiableAt ℝ T (vecAct z) := by
      rw [hzy]
      exact hT_cont.differentiableAt one_ne_zero
    have hshift_diff : DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u + net.outputBias)
        ((T ∘ vecAct) z) :=
      differentiableAt_id.add_const _
    have hshift_jac : jacobianMatrix (fun u : Fin n → ℝ ↦ u + net.outputBias)
        ((T ∘ vecAct) z) = 1 := by
      have h1 : (fun u : Fin n → ℝ ↦ u + net.outputBias) =
          fun u ↦ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u + net.outputBias := by
        ext u; simp
      rw [h1, jacobianMatrix_mulVec_add]
    have hlhs := jacobianMatrix_comp (hnet_diff (φ z)) (hφ_diff z)
    have hrhs1 := jacobianMatrix_comp hshift_diff (hT_diff.comp z (hvecAct_diff z))
    have hrhs2 := jacobianMatrix_comp hT_diff (hvecAct_diff z)
    have hjac_eq : jacobianMatrix net (φ z) * B₁⁻¹ =
        jacobianMatrix T y * jacobianMatrix vecAct z := by
      have h1 : jacobianMatrix (net ∘ φ) z =
          jacobianMatrix ((fun u ↦ u + net.outputBias) ∘ (T ∘ vecAct)) z := by
        rw [hfun_eq]
      rw [hlhs, hφ_jac, hrhs1, hshift_jac, Matrix.one_mul, hrhs2, hzy] at h1
      exact h1
    have hdet_lhs : (jacobianMatrix net (φ z) * B₁⁻¹).det ≠ 0 := by
      rw [Matrix.det_mul]
      have hinv_unit : IsUnit B₁⁻¹.det := by
        rw [← Matrix.isUnit_iff_isUnit_det] at hB₁_unit ⊢
        rcases hB₁_unit with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        have hinv : B₁⁻¹ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
          apply Matrix.inv_eq_right_inv
          have huB : B₁ = ↑u := hu.symm
          rw [huB, Units.mul_inv]
        exact hinv.symm
      exact mul_ne_zero (hpos (φ z)).ne' hinv_unit.ne_zero
    rw [hjac_eq, Matrix.det_mul] at hdet_lhs
    exact left_ne_zero_of_mul hdet_lhs
  obtain ⟨y₀, hy₀⟩ := hneI
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ y₀, fun _ ↦ hy₀⟩
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' I := by
      ext u; simp [Ω]
    rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun i ↦ hopenI.preimage (continuous_apply i)
  have hΩ_conv : Convex ℝ Ω := by
    have hΩ_eq : Ω = Set.univ.pi (fun _ : Fin n ↦ I) := by
      ext u; simp [Ω]
    rw [hΩ_eq]
    exact convex_pi fun _ _ ↦ hconvI
  let L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q ↦ C *ᵥ q.1 + q.2 • w
      map_add' := fun q₁ q₂ ↦ by simp [Matrix.mulVec_add, add_smul]; abel
      map_smul' := fun c q ↦ by simp [Matrix.mulVec_smul, smul_add, mul_smul] }
  have hT_inj : Set.InjOn T Ω :=
    injective_of_graph_projection_det_ne_zero hΩ_ne hΩ_open hΩ_conv hh_cont L hT_det
  intro x₁ x₂ hx12
  obtain ⟨z₁, rfl⟩ := hφ_bij.2 x₁
  obtain ⟨z₂, rfl⟩ := hφ_bij.2 x₂
  rw [hnet_eq, hnet_eq] at hx12
  have hT12 : T (vecAct z₁) = T (vecAct z₂) := add_right_cancel hx12
  have hs12 : vecAct z₁ = vecAct z₂ :=
    hT_inj (fun i ↦ hmemI (z₁ i)) (fun i ↦ hmemI (z₂ i)) hT12
  rw [hact_inj hs12]

end GeneralActivationNet

/-! ### Remark A.4: Complex-domain counterexamples -/

/-- The complex logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹` (Remark A.4 of `arXiv:2606.10806v1`). -/
noncomputable def complexSigmoid (z : ℂ) : ℂ :=
  (1 + Complex.exp (-z))⁻¹

lemma complexSigmoid_def (z : ℂ) :
    complexSigmoid z = (1 + Complex.exp (-z))⁻¹ :=
  rfl

/-- Complex sigmoid is `2πi`-periodic: `σ(z + 2πi) = σ(z)`. -/
theorem complexSigmoid_add_two_pi_mul_I (z : ℂ) :
    complexSigmoid (z + 2 * Real.pi * Complex.I) = complexSigmoid z := by
  simp only [complexSigmoid_def, neg_add, Complex.exp_add]
  have hper : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hper, mul_one]

/-- Complex sigmoid is invariant under `z ↦ z - 2πi`. -/
theorem complexSigmoid_sub_two_pi_mul_I (z : ℂ) :
    complexSigmoid (z - 2 * Real.pi * Complex.I) = complexSigmoid z := by
  simpa using (complexSigmoid_add_two_pi_mul_I (z - 2 * Real.pi * Complex.I)).symm

/-- Complex sigmoid is invariant under integer multiples of `2πi`. -/
theorem complexSigmoid_add_int_mul_two_pi_mul_I (z : ℂ) (m : ℤ) :
    complexSigmoid (z + 2 * (m : ℂ) * Real.pi * Complex.I) = complexSigmoid z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : z + 2 * ((k + 1 : ℤ) : ℂ) * Real.pi * Complex.I =
        (z + 2 * (k : ℂ) * Real.pi * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, complexSigmoid_add_two_pi_mul_I]
    exact ih
  | pred k ih =>
    have h : z + 2 * ((-k - 1 : ℤ) : ℂ) * Real.pi * Complex.I =
        (z + 2 * ((-k : ℤ) : ℂ) * Real.pi * Complex.I) - 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, complexSigmoid_sub_two_pi_mul_I]
    exact ih

/-- A complex one-hidden-layer shallow sigmoid network `F(z) = W σ(A z + b) + c`
(Remark A.4 of `arXiv:2606.10806v1`). -/
@[ext]
structure ComplexAffineRidgeSigmoidNet (n N : ℕ) where
  /-- Input matrix `A ∈ ℂ^{N × n}`. -/
  inputWeights : Matrix (Fin N) (Fin n) ℂ
  /-- Output matrix `W ∈ ℂ^{n × N}`. -/
  outputWeights : Matrix (Fin n) (Fin N) ℂ
  /-- Hidden bias `b ∈ ℂ^N`. -/
  hiddenBias : Fin N → ℂ
  /-- Output bias `c ∈ ℂ^n`. -/
  outputBias : Fin n → ℂ

namespace ComplexAffineRidgeSigmoidNet

/-- Evaluation map `F(z) = W σ(A z + b) + c` of a complex shallow sigmoid network. -/
noncomputable def eval {n N : ℕ} (net : ComplexAffineRidgeSigmoidNet n N)
    (z : Fin n → ℂ) : Fin n → ℂ :=
  net.outputWeights *ᵥ (fun j ↦ complexSigmoid ((net.inputWeights *ᵥ z + net.hiddenBias) j)) +
    net.outputBias

noncomputable instance {n N : ℕ} :
    CoeFun (ComplexAffineRidgeSigmoidNet n N) (fun _ ↦ (Fin n → ℂ) → (Fin n → ℂ)) where
  coe := eval

lemma eval_def {n N : ℕ} (net : ComplexAffineRidgeSigmoidNet n N) (z : Fin n → ℂ) :
    net z =
      net.outputWeights *ᵥ (fun j ↦ complexSigmoid ((net.inputWeights *ᵥ z + net.hiddenBias) j)) +
        net.outputBias :=
  rfl

/-- The natural holomorphic domain `Ω = ℂ^n \ ⋃_{j,k} {z : ℓ_j(z) = (2k+1)πi}` away from all
poles of the componentwise complex sigmoid (Remark A.4). -/
def holomorphicDomain {n N : ℕ} (net : ComplexAffineRidgeSigmoidNet n N) :
    Set (Fin n → ℂ) :=
  {z | ∀ (j : Fin N) (k : ℤ),
    (net.inputWeights *ᵥ z + net.hiddenBias) j ≠ (2 * (k : ℂ) + 1) * Real.pi * Complex.I}

/-- The period lattice `L(A) = {v ∈ ℂ^n : A v ∈ (2πiℤ)^N}` of the input matrix `A`. -/
def periodLattice {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {v | ∀ j : Fin N, ∃ m : ℤ, (A *ᵥ v) j = 2 * (m : ℂ) * Real.pi * Complex.I}

/-- Translation by any vector in the period lattice `L(A)` preserves the holomorphic domain `Ω`
and leaves the complex network `F` invariant (Remark A.4). -/
theorem map_add_of_mem_periodLattice {n N : ℕ} (net : ComplexAffineRidgeSigmoidNet n N)
    {z v : Fin n → ℂ} (hz : z ∈ net.holomorphicDomain) (hv : v ∈ periodLattice net.inputWeights) :
    z + v ∈ net.holomorphicDomain ∧ net (z + v) = net z := by
  refine ⟨fun j k heq ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hv j
    have hlin : (net.inputWeights *ᵥ (z + v) + net.hiddenBias) j =
        (net.inputWeights *ᵥ z + net.hiddenBias) j + 2 * (m : ℂ) * Real.pi * Complex.I := by
      simp only [Matrix.mulVec_add, Pi.add_apply, hm]
      ring
    rw [hlin] at heq
    apply hz j (k - m)
    have hshift : (2 * ((k - m : ℤ) : ℂ) + 1) * Real.pi * Complex.I =
        (2 * (k : ℂ) + 1) * Real.pi * Complex.I - 2 * (m : ℂ) * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hshift]
    exact eq_sub_of_add_eq heq
  · simp only [eval_def]
    congr 2
    ext j
    obtain ⟨m, hm⟩ := hv j
    have hlin : (net.inputWeights *ᵥ (z + v) + net.hiddenBias) j =
        (net.inputWeights *ᵥ z + net.hiddenBias) j + 2 * (m : ℂ) * Real.pi * Complex.I := by
      simp only [Matrix.mulVec_add, Pi.add_apply, hm]
      ring
    rw [hlin, complexSigmoid_add_int_mul_two_pi_mul_I]

/-- Complex Jacobian matrix `DF(z) = W · diag(σ'(Az + b)) · A` on the holomorphic domain `Ω`. -/
noncomputable def complexJacobian {n N : ℕ} (net : ComplexAffineRidgeSigmoidNet n N)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  net.outputWeights *
    Matrix.diagonal (fun j ↦
      let ζ := (net.inputWeights *ᵥ z + net.hiddenBias) j
      Complex.exp (-ζ) / (1 + Complex.exp (-ζ)) ^ 2) *
    net.inputWeights

/-- **Remark A.4 (Square complex case `N = n`)**:
For any `n ≥ 1` and invertible `A, W ∈ GL_n(ℂ)`, the complex Jacobian determinant `det DF(z)`
is nonzero on the entire holomorphic domain `Ω`, yet `F` fails to be injective on `Ω`. -/
theorem not_injOn_of_eq_width {n : ℕ} (hn : 1 ≤ n)
    (net : ComplexAffineRidgeSigmoidNet n n)
    (hA : IsUnit net.inputWeights.det)
    (hW : IsUnit net.outputWeights.det) :
    (∀ z ∈ net.holomorphicDomain, (net.complexJacobian z).det ≠ 0) ∧
      ¬ Set.InjOn net net.holomorphicDomain := by
  rcases (Matrix.isUnit_iff_isUnit_det _).mpr hA with ⟨uA, huA⟩
  refine ⟨fun z hz ↦ ?_, fun hinj ↦ ?_⟩
  · rw [complexJacobian, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (mul_ne_zero hW.ne_zero ?_) hA.ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hden : 1 + Complex.exp (-((net.inputWeights *ᵥ z + net.hiddenBias) j)) ≠ 0 := by
      intro h0
      have hexp : Complex.exp (-((net.inputWeights *ᵥ z + net.hiddenBias) j)) =
          Complex.exp (Real.pi * Complex.I) := by
        rw [Complex.exp_pi_mul_I]
        exact eq_neg_of_add_eq_zero_right h0
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      apply hz j (-k - 1)
      have hk' : (net.inputWeights *ᵥ z + net.hiddenBias) j =
          (2 * ((-k - 1 : ℤ) : ℂ) + 1) * Real.pi * Complex.I := by
        have hneg := congrArg Neg.neg hk
        simp only [neg_neg] at hneg
        rw [hneg]
        push_cast
        ring
      exact hk'
    exact div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 hden)
  · have hdom : net.holomorphicDomain.Nonempty := by
      let ones : Fin n → ℂ := fun _ ↦ 1
      let w₀ : Fin n → ℂ := (↑uA⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ ones
      let M : ℝ := (Finset.univ.image fun j : Fin n ↦ |(net.hiddenBias j).re|).max'
        (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      let t : ℝ := M + 1
      refine ⟨(t : ℂ) • w₀, fun j k heq ↦ ?_⟩
      have hmul : net.inputWeights *ᵥ ((t : ℂ) • w₀) = (t : ℂ) • ones := by
        rw [Matrix.mulVec_smul]
        congr 1
        dsimp [w₀]
        rw [← huA, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      have hre := congrArg Complex.re heq
      rw [Pi.add_apply, hmul, Pi.smul_apply, smul_eq_mul] at hre
      have hpole : ((2 * (k : ℂ) + 1) * Real.pi * Complex.I).re = 0 := by
        simp [Complex.mul_re, Complex.add_re]
      have hle : |(net.hiddenBias j).re| ≤ M :=
        Finset.le_max' (Finset.univ.image fun j : Fin n ↦ |(net.hiddenBias j).re|)
          |(net.hiddenBias j).re| (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hneg_le : -M ≤ (net.hiddenBias j).re := (abs_le.mp hle).1
      simp only [ones, mul_one, Complex.add_re, Complex.ofReal_re] at hre
      linarith
    rcases hdom with ⟨z₀, hz₀⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let rhs : Fin n → ℂ := fun j ↦ if j = i₀ then 2 * Real.pi * Complex.I else 0
    let v : Fin n → ℂ := (↑uA⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ rhs
    have hAv : net.inputWeights *ᵥ v = rhs := by
      dsimp [v]
      rw [← huA, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    have hv_lat : v ∈ periodLattice net.inputWeights := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        refine ⟨1, ?_⟩
        simp [hAv, rhs]
      · refine ⟨0, ?_⟩
        simp [hAv, rhs, hj]
    have hv0 : v ≠ 0 := by
      intro hvz
      have h0 := congrFun hAv i₀
      rw [hvz, Matrix.mulVec_zero] at h0
      simp only [Pi.zero_apply, rhs, ↓reduceIte] at h0
      exact mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero h0.symm
    obtain ⟨hzv_dom, hzv_eq⟩ := net.map_add_of_mem_periodLattice hz₀ hv_lat
    have heq_pt : z₀ + v = z₀ := hinj hzv_dom hz₀ hzv_eq
    exact hv0 (add_eq_left.mp heq_pt)

end ComplexAffineRidgeSigmoidNet

/-- Explicit `(n, N) = (2, 3)` complex shallow sigmoid network exhibiting kernel cancellation
(Remark A.4 of `arXiv:2606.10806v1`). -/
noncomputable def complexWidthTwoThreeCounterexample : ComplexAffineRidgeSigmoidNet 2 3 where
  inputWeights := Matrix.of fun i j : Fin _ ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => (Real.sqrt 2 : ℂ)
    | 1, 0 => (Real.sqrt 3 : ℂ)
    | 1, 1 => 1
    | _, _ => 1
  outputWeights := Matrix.of fun i j : Fin _ ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => -1
    | _, _ => 0
  hiddenBias := 0
  outputBias := 0

private lemma not_exists_int_odd_pi_eq_sqrt_combo (k : ℤ) :
    (Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1) ≠ (2 * (k : ℝ) + 1) / 2 := by
  intro heq
  have h1 : Real.sqrt 3 + 2 * Real.sqrt 2 = 2 * (k : ℝ) - 2 := by
    have hmul := congrArg (fun x : ℝ ↦ 2 * x) heq
    ring_nf at hmul
    linarith
  have h2 : (Real.sqrt 3 + 2 * Real.sqrt 2) ^ 2 = (2 * (k : ℝ) - 2) ^ 2 := by rw [h1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 4 * (Real.sqrt 3 * Real.sqrt 2) = (2 * (k : ℝ) - 2) ^ 2 - 11 := by
    calc 4 * (Real.sqrt 3 * Real.sqrt 2)
        = (Real.sqrt 3 + 2 * Real.sqrt 2) ^ 2 - Real.sqrt 3 ^ 2 - 4 * Real.sqrt 2 ^ 2 := by ring
      _ = (2 * (k : ℝ) - 2) ^ 2 - 11 := by rw [h2, hsq3, hsq2]; ring
  have h4 : (4 * (Real.sqrt 3 * Real.sqrt 2)) ^ 2 = ((2 * (k : ℝ) - 2) ^ 2 - 11) ^ 2 := by
    rw [h3]
  have h5 : (96 : ℝ) = ((2 * (k : ℝ) - 2) ^ 2 - 11) ^ 2 := by
    calc (96 : ℝ) = 16 * (Real.sqrt 3 ^ 2 * Real.sqrt 2 ^ 2) := by rw [hsq3, hsq2]; norm_num
      _ = (4 * (Real.sqrt 3 * Real.sqrt 2)) ^ 2 := by ring
      _ = ((2 * (k : ℝ) - 2) ^ 2 - 11) ^ 2 := h4
  let m : ℤ := (2 * k - 2) ^ 2 - 11
  have hm : (96 : ℤ) = m ^ 2 := by
    exact_mod_cast h5
  have hpos : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have : m ≤ -1 := by omega
    have hcase : m ≤ -10 ∨ (-9 ≤ m ∧ m ≤ -1) := by omega
    rcases hcase with h10 | ⟨h9, h1'⟩ <;> nlinarith
  have hcase : m ≤ 9 ∨ 10 ≤ m := by omega
  rcases hcase with h9 | h10 <;> nlinarith

/-- **Remark A.4 (Higher-width complex counterexample `n = 2, N = 3`)**:
For `complexWidthTwoThreeCounterexample`, both `0` and
`z = (2πi / (√3 - 1), 2πi / (√2 - 1))` lie in the holomorphic domain `Ω`, `z ≠ 0`, and
`F(z) = F(0) = 0`, so `F` is not injective on `Ω`. -/
theorem complexWidthTwoThreeCounterexample_not_injOn :
    ¬ Set.InjOn complexWidthTwoThreeCounterexample
      complexWidthTwoThreeCounterexample.holomorphicDomain := by
  intro hinj
  have hs3_pos : 0 < Real.sqrt 3 - 1 := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hs2_pos : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hinv3 : 1 / (Real.sqrt 3 - 1) = (Real.sqrt 3 + 1) / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hs3_pos.ne']
    nlinarith
  have hinv2 : 1 / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hs2_pos.ne']
    nlinarith
  have hmul3 : Real.sqrt 3 * (2 * Real.pi / (Real.sqrt 3 - 1)) =
      2 * Real.pi / (Real.sqrt 3 - 1) + 2 * Real.pi := by
    have h1 : Real.sqrt 3 * (2 * Real.pi / (Real.sqrt 3 - 1)) =
        2 * Real.pi * (Real.sqrt 3 * (1 / (Real.sqrt 3 - 1))) := by ring
    have h2 : 2 * Real.pi / (Real.sqrt 3 - 1) + 2 * Real.pi =
        2 * Real.pi * (1 / (Real.sqrt 3 - 1) + 1) := by ring
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [h1, h2, hinv3]
    ring_nf
    rw [hsq]
    ring
  have hmul2 : Real.sqrt 2 * (2 * Real.pi / (Real.sqrt 2 - 1)) =
      2 * Real.pi / (Real.sqrt 2 - 1) + 2 * Real.pi := by
    have h1 : Real.sqrt 2 * (2 * Real.pi / (Real.sqrt 2 - 1)) =
        2 * Real.pi * (Real.sqrt 2 * (1 / (Real.sqrt 2 - 1))) := by ring
    have h2 : 2 * Real.pi / (Real.sqrt 2 - 1) + 2 * Real.pi =
        2 * Real.pi * (1 / (Real.sqrt 2 - 1) + 1) := by ring
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h1, h2, hinv2]
    ring_nf
    rw [hsq]
    ring
  let c₀ : ℝ := 2 * Real.pi * ((Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1))
  let z : Fin 2 → ℂ := fun j ↦
    if j = 0 then ((2 * Real.pi / (Real.sqrt 3 - 1) : ℝ) : ℂ) * Complex.I
    else ((2 * Real.pi / (Real.sqrt 2 - 1) : ℝ) : ℂ) * Complex.I
  have hrow2 : (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
      complexWidthTwoThreeCounterexample.hiddenBias) 2 = (c₀ : ℂ) * Complex.I := by
    simp only [complexWidthTwoThreeCounterexample, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero, z]
    have hreal : 2 * Real.pi / (Real.sqrt 3 - 1) + 2 * Real.pi / (Real.sqrt 2 - 1) = c₀ := by
      dsimp [c₀]
      calc 2 * Real.pi / (Real.sqrt 3 - 1) + 2 * Real.pi / (Real.sqrt 2 - 1)
          = 2 * Real.pi * (1 / (Real.sqrt 3 - 1)) + 2 * Real.pi * (1 / (Real.sqrt 2 - 1)) := by
            ring
        _ = 2 * Real.pi * ((Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1)) := by
            rw [hinv3, hinv2]; ring
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
    simpa [Complex.ofReal_add, add_mul] using hC
  have hrow0 : (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
      complexWidthTwoThreeCounterexample.hiddenBias) 0 =
      (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
        complexWidthTwoThreeCounterexample.hiddenBias) 2 + 2 * Real.pi * Complex.I := by
    rw [hrow2]
    simp only [complexWidthTwoThreeCounterexample, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero, z]
    have hreal : 2 * Real.pi / (Real.sqrt 3 - 1) +
        Real.sqrt 2 * (2 * Real.pi / (Real.sqrt 2 - 1)) = c₀ + 2 * Real.pi := by
      rw [hmul2]
      dsimp [c₀]
      calc 2 * Real.pi / (Real.sqrt 3 - 1) + (2 * Real.pi / (Real.sqrt 2 - 1) + 2 * Real.pi)
          = 2 * Real.pi * (1 / (Real.sqrt 3 - 1)) +
              2 * Real.pi * (1 / (Real.sqrt 2 - 1)) + 2 * Real.pi := by ring
        _ = 2 * Real.pi * ((Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1)) + 2 * Real.pi := by
            rw [hinv3, hinv2]; ring
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc] using hC
  have hrow1 : (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
      complexWidthTwoThreeCounterexample.hiddenBias) 1 =
      (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
        complexWidthTwoThreeCounterexample.hiddenBias) 2 + 2 * Real.pi * Complex.I := by
    rw [hrow2]
    simp only [complexWidthTwoThreeCounterexample, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero, z]
    have hreal : Real.sqrt 3 * (2 * Real.pi / (Real.sqrt 3 - 1)) +
        2 * Real.pi / (Real.sqrt 2 - 1) = c₀ + 2 * Real.pi := by
      rw [hmul3]
      dsimp [c₀]
      calc (2 * Real.pi / (Real.sqrt 3 - 1) + 2 * Real.pi) + 2 * Real.pi / (Real.sqrt 2 - 1)
          = 2 * Real.pi * (1 / (Real.sqrt 3 - 1)) +
              2 * Real.pi * (1 / (Real.sqrt 2 - 1)) + 2 * Real.pi := by ring
        _ = 2 * Real.pi * ((Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1)) + 2 * Real.pi := by
            rw [hinv3, hinv2]; ring
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc] using hC
  have hnot_pole2 : ∀ k : ℤ,
      (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
        complexWidthTwoThreeCounterexample.hiddenBias) 2 ≠
        (2 * (k : ℂ) + 1) * Real.pi * Complex.I := by
    intro k heq
    rw [hrow2] at heq
    have hpi : c₀ = (2 * (k : ℝ) + 1) * Real.pi := by
      simpa [Complex.mul_re] using congrArg Complex.im heq
    dsimp [c₀] at hpi
    have hdiv := mul_right_cancel₀ Real.pi_ne_zero (by linarith :
      2 * ((Real.sqrt 3 + 1) / 2 + (Real.sqrt 2 + 1)) * Real.pi = (2 * (k : ℝ) + 1) * Real.pi)
    exact not_exists_int_odd_pi_eq_sqrt_combo k (by linarith)
  have hz_dom : z ∈ complexWidthTwoThreeCounterexample.holomorphicDomain := by
    intro j k heq
    fin_cases j
    · change (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
        complexWidthTwoThreeCounterexample.hiddenBias) 0 = _ at heq
      rw [hrow0] at heq
      apply hnot_pole2 (k - 1)
      push_cast
      linear_combination heq
    · change (complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
        complexWidthTwoThreeCounterexample.hiddenBias) 1 = _ at heq
      rw [hrow1] at heq
      apply hnot_pole2 (k - 1)
      push_cast
      linear_combination heq
    · exact hnot_pole2 k heq
  have h0_dom : (0 : Fin 2 → ℂ) ∈ complexWidthTwoThreeCounterexample.holomorphicDomain := by
    intro j k heq
    simp only [complexWidthTwoThreeCounterexample, Matrix.mulVec_zero, zero_add,
      Pi.zero_apply] at heq
    have hodd : (2 * (k : ℝ) + 1) = 0 := by
      simpa [Complex.mul_re] using congrArg Complex.im heq
    have hoddZ : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast hodd
    omega
  have heval_eq :
      complexWidthTwoThreeCounterexample z = complexWidthTwoThreeCounterexample 0 := by
    have hs0 : complexSigmoid
        ((complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
          complexWidthTwoThreeCounterexample.hiddenBias) 0) =
        complexSigmoid
        ((complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
          complexWidthTwoThreeCounterexample.hiddenBias) 2) := by
      rw [hrow0, complexSigmoid_add_two_pi_mul_I]
    have hs1 : complexSigmoid
        ((complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
          complexWidthTwoThreeCounterexample.hiddenBias) 1) =
        complexSigmoid
        ((complexWidthTwoThreeCounterexample.inputWeights *ᵥ z +
          complexWidthTwoThreeCounterexample.hiddenBias) 2) := by
      rw [hrow1, complexSigmoid_add_two_pi_mul_I]
    ext i
    simp only [ComplexAffineRidgeSigmoidNet.eval_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.add_apply]
    have hs0' : complexSigmoid (∑ x, complexWidthTwoThreeCounterexample.inputWeights 0 x * z x +
        complexWidthTwoThreeCounterexample.hiddenBias 0) =
        complexSigmoid (∑ x, complexWidthTwoThreeCounterexample.inputWeights 2 x * z x +
          complexWidthTwoThreeCounterexample.hiddenBias 2) := hs0
    have hs1' : complexSigmoid (∑ x, complexWidthTwoThreeCounterexample.inputWeights 1 x * z x +
        complexWidthTwoThreeCounterexample.hiddenBias 1) =
        complexSigmoid (∑ x, complexWidthTwoThreeCounterexample.inputWeights 2 x * z x +
          complexWidthTwoThreeCounterexample.hiddenBias 2) := hs1
    rw [hs0', hs1']
    fin_cases i <;>
      simp [complexWidthTwoThreeCounterexample, Matrix.of_apply]
  have hz_eq_zero : z = 0 := hinj hz_dom h0_dom heval_eq
  have h0_im := congrArg (fun v : Fin 2 → ℂ ↦ (v 0).im) hz_eq_zero
  simp only [z, ↓reduceIte, Pi.zero_apply, Complex.zero_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h0_im
  have hnum_pos : 0 < 2 * Real.pi / (Real.sqrt 3 - 1) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) hs3_pos
  linarith

end Papers.arxiv_2606_10806
