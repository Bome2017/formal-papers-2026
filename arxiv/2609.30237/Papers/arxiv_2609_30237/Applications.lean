module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, "Proximity operator
   of the weighted squared $\ell_{2,\infty}$ norm with applications", arXiv:2609.30237,
   https://arxiv.org/abs/2609.30237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30237.ConvexProx
public import Papers.arxiv_2609_30237.WeaklyConvexProx

import PaperLib.Optimization.FirstOrder.ProximalSplitting.Operators
import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Applications to Multi-Signal Denoising and Weighted Max-Min Dispersion

Unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Section 3 of *Proximity operator of the weighted squared $\ell_{2,\infty}$ norm
with applications* (`arXiv:2609.30237`):

- **Section 3.1**: `hasGradientAt_denoisingSmoothObj`,
  `lipschitzWith_denoisingGrad`, `hasLipschitzGrad_denoisingSmoothObj`,
  `convexOn_denoisingSmoothObj`, `exists_isMinOn_denoisingObj`,
  `denoisingFBStepReg_closed_form`, `tendsto_denoisingFBIterReg` (Proposition 3.1),
  `tendsto_denoisingFBIter`.
- **Section 3.2**: `projDiagonal_eq_metricProj`,
  `normalCone_diagonalSubspace_eq_orth`, `dispersionPenaltyObj_eq_moreauEnvelope`,
  `hasGradientAt_dispersionSmoothObj`, `lipschitzWith_dispersionGrad`, `diagBlock`,
  `dispersion_diag_reformulation`, `dispersionVSStep_closed_form`,
  `dispersion_projected_variable_smoothing_rate` (Theorem 3.1).
- **Joint non-vacuity witnesses (`N = 2, n = 2`)**: `joint_witness_convex_and_denoising`,
  `joint_witness_weaklyConvex_and_dispersion`.

## Source correspondence

Corresponds to `main_prox.tex`, Section 3 (`arXiv:2609.30237`,
lines 388–502).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace
namespace Papers.arxiv_2609_30237

/-! ### Section 3.1: Multi-Signal Denoising -/
section Denoising
private def blockProjLinear {N n : ℕ} (j : Fin N) :
    BlockSpace N n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] private lemma blockProjLinear_apply {N n : ℕ} (j : Fin N) (x : BlockSpace N n) :
    blockProjLinear j x = x j := rfl
private def blockProjCLM {N n : ℕ} (j : Fin N) :
    BlockSpace N n →L[ℝ] EuclideanSpace ℝ (Fin n) := (blockProjLinear j).toContinuousLinearMap
private lemma blockProjCLM_apply {N n : ℕ} (j : Fin N) (x : BlockSpace N n) :
    blockProjCLM j x = x j := rfl

/-- Fréchet gradient of the smooth quadratic regularization term
$H(\mathbf{x}) = \lambda \sum_{j=1}^N \|L_j x^j\|^2$:
$\nabla H(\mathbf{x}) = 2\lambda (L_1^\top L_1 x^1, \dots, L_N^\top L_N x^N)$. -/
theorem hasGradientAt_denoisingSmoothObj {N n m : ℕ} (lamReg : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) :
    HasGradientAt (denoisingSmoothObj lamReg L) (denoisingGrad lamReg L x) x := by
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasStrictFDerivAt_norm_sq (L j (x j))).hasFDerivAt.comp x
      ((L j).comp (blockProjLinear j)).toContinuousLinearMap.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt,
    show denoisingSmoothObj lamReg L = fun y ↦ lamReg * (∑ j : Fin N,
      ((fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2) ∘
        ((L j).comp (blockProjLinear j)).toContinuousLinearMap)) y by
      ext y; simp [denoisingSmoothObj_def]]
  refine (hsum.const_mul lamReg).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, blockSpace_inner, denoisingGrad_apply,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, blockProjLinear_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, LinearMap.adjoint_inner_left]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Global Lipschitz continuity of `denoisingGrad lamReg L` with Lipschitz constant
$L_H = 2\lambda \max_{1 \le j \le N} \|L_j^\top L_j\|$. -/
theorem lipschitzWith_denoisingGrad {N n m : ℕ} [NeZero N] {lamReg : ℝ} (hlam : 0 ≤ lamReg)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x y : BlockSpace N n) :
    ‖denoisingGrad lamReg L x - denoisingGrad lamReg L y‖ ≤
      (2 * lamReg *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)) *
        ‖x - y‖ := by
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (Finset.le_sup'
    (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)
    (Finset.mem_univ 0))
  have hsq : ‖denoisingGrad lamReg L x - denoisingGrad lamReg L y‖ ^ 2 ≤
      ((2 * lamReg * M) * ‖x - y‖) ^ 2 := by
    rw [blockSpace_norm_sq, mul_pow, blockSpace_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : (denoisingGrad lamReg L x - denoisingGrad lamReg L y) j =
        (2 * lamReg) • (((LinearMap.adjoint (L j)).comp (L j)) (x j - y j)) := by
      change denoisingGrad lamReg L x j - denoisingGrad lamReg L y j = _
      simp only [denoisingGrad_apply, LinearMap.comp_apply, map_sub, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hop : ‖((LinearMap.adjoint (L j)).comp (L j)) (x j - y j)‖ ≤ M * ‖x j - y j‖ :=
      ((((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap).le_opNorm (x j - y j)).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup'
          (fun i : Fin N ↦ ‖((LinearMap.adjoint (L i)).comp (L i)).toContinuousLinearMap‖)
          (Finset.mem_univ j)) (norm_nonneg _))
    have hopsq : ‖((LinearMap.adjoint (L j)).comp (L j)) (x j - y j)‖ ^ 2 ≤
        M ^ 2 * ‖x j - y j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (by ring)
    calc (2 * lamReg) ^ 2 * ‖((LinearMap.adjoint (L j)).comp (L j)) (x j - y j)‖ ^ 2
        ≤ (2 * lamReg) ^ 2 * (M ^ 2 * ‖x j - y j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hopsq (sq_nonneg _)
      _ = (2 * lamReg * M) ^ 2 * ‖(x - y) j‖ ^ 2 := by
          change (2 * lamReg) ^ 2 * (M ^ 2 * ‖x j - y j‖ ^ 2) =
            (2 * lamReg * M) ^ 2 * ‖x j - y j‖ ^ 2
          ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) (norm_nonneg _))).2

/-- Coordinate-free $L_H$-smoothness (`TauCeti.HasLipschitzGrad`) of `denoisingSmoothObj`. -/
theorem hasLipschitzGrad_denoisingSmoothObj {N n m : ℕ} [NeZero N] {lamReg : ℝ}
    (hlam : 0 ≤ lamReg)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    TauCeti.HasLipschitzGrad
      (2 * lamReg *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖))
      (denoisingSmoothObj lamReg L) (denoisingGrad lamReg L) := by
  have hM_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)
      (Finset.mem_univ 0))
  exact ⟨by positivity, fun x ↦ (hasGradientAt_denoisingSmoothObj lamReg L x).hasFDerivAt,
    lipschitzWith_denoisingGrad hlam L⟩

/-- Convexity of `denoisingSmoothObj lamReg L` for `0 ≤ lamReg`. -/
theorem convexOn_denoisingSmoothObj {N n m : ℕ} {lamReg : ℝ} (hlam : 0 ≤ lamReg)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (denoisingSmoothObj lamReg L) := by
  have hconv_norm : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2) :=
    ConvexOn.pow (convexOn_norm convex_univ) (fun _ _ ↦ norm_nonneg _) 2
  have hterm : ∀ j : Fin N, ConvexOn ℝ Set.univ (fun x : BlockSpace N n ↦ ‖L j (x j)‖ ^ 2) :=
    fun j ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hlin : L j ((a • x + b • y) j) = a • L j (x j) + b • L j (y j) := by
        change L j (a • x j + b • y j) = _; rw [map_add, map_smul, map_smul]
      dsimp only
      rw [hlin]
      exact hconv_norm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hsum : ∀ s : Finset (Fin N),
      ConvexOn ℝ Set.univ (fun x : BlockSpace N n ↦ ∑ j ∈ s, ‖L j (x j)‖ ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ Set.univ _)
    | insert a s ha ih =>
      have heq : (fun x : BlockSpace N n ↦ ∑ j ∈ insert a s, ‖L j (x j)‖ ^ 2) =
          (fun x ↦ ‖L a (x a)‖ ^ 2) + (fun x ↦ ∑ j ∈ s, ‖L j (x j)‖ ^ 2) := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]; exact (hterm a).add ih
  convert (hsum Finset.univ).smul hlam using 1
  ext x; simp [denoisingSmoothObj_def]

private lemma continuous_denoisingSmoothObj {N n m : ℕ} (lamReg : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (denoisingSmoothObj lamReg L) := by
  rw [show denoisingSmoothObj lamReg L = fun x ↦ lamReg * ∑ j : Fin N, ‖L j (x j)‖ ^ 2 from
    funext (denoisingSmoothObj_def lamReg L)]
  suffices ∀ s : Finset (Fin N), Continuous (fun x : BlockSpace N n ↦ ∑ j ∈ s, ‖L j (x j)‖ ^ 2) from
    continuous_const.mul (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : BlockSpace N n ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have heq : (fun x : BlockSpace N n ↦ ∑ j ∈ insert a s, ‖L j (x j)‖ ^ 2) =
        fun x ↦ ‖L a (x a)‖ ^ 2 + ∑ j ∈ s, ‖L j (x j)‖ ^ 2 := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact ((continuous_norm.comp
      ((L a).comp (blockProjLinear a)).toContinuousLinearMap.continuous).pow 2).add ih

/-- Coercivity and global minimizer existence for the multi-signal denoising problem
`\eqref{dro_quad_sep}`: for `0 ≤ lamReg` and `ω > 0`, the composite objective admits a global
minimizer on `BlockSpace N n`. -/
theorem exists_isMinOn_denoisingObj {N n m : ℕ} [NeZero N] {lamReg : ℝ} (hlam : 0 ≤ lamReg)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (b : BlockSpace N n) :
    ∃ xStar : BlockSpace N n,
      IsMinOn (fun x ↦ denoisingSmoothObj lamReg L x + weightedL2InftySqShift ω b x)
        Set.univ xStar := by
  set F : BlockSpace N n → ℝ := fun x ↦
    denoisingSmoothObj lamReg L x + weightedL2InftySqShift ω b x
  set ωMin := Finset.univ.inf' Finset.univ_nonempty ω
  have hωMin : 0 < ωMin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hω i
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hcoerc : ∀ x : BlockSpace N n, (ωMin / N) * ‖x - b‖ ^ 2 ≤ F x := by
    intro x
    have hH_nn : 0 ≤ denoisingSmoothObj lamReg L x :=
      mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm : ∀ i : Fin N, ωMin * ‖(x - b) i‖ ^ 2 ≤ weightedL2InftySqShift ω b x := fun i ↦
      (mul_le_mul_of_nonneg_right (Finset.inf'_le ω (Finset.mem_univ i)) (sq_nonneg _)).trans
        (le_weightedL2InftySq ω (x - b) i)
    have hsum_le : ωMin * ‖x - b‖ ^ 2 ≤ (N : ℝ) * weightedL2InftySqShift ω b x := by
      calc ωMin * ‖x - b‖ ^ 2
          = ∑ i : Fin N, ωMin * ‖(x - b) i‖ ^ 2 := by rw [blockSpace_norm_sq, Finset.mul_sum]
        _ ≤ ∑ _i : Fin N, weightedL2InftySqShift ω b x := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) * weightedL2InftySqShift ω b x := by simp
    calc (ωMin / N) * ‖x - b‖ ^ 2
        = (ωMin * ‖x - b‖ ^ 2) / N := by ring
      _ ≤ ((N : ℝ) * weightedL2InftySqShift ω b x) / N := div_le_div_of_nonneg_right hsum_le hN.le
      _ = weightedL2InftySqShift ω b x := mul_div_cancel_left₀ _ hN.ne'
      _ ≤ F x := le_add_of_nonneg_left hH_nn
  have hFb_nn : 0 ≤ F b := by simpa using hcoerc b
  let R : ℝ := Real.sqrt (F b / (ωMin / N)) + 1
  have hR_pos : 0 < R := by positivity
  have hcont : Continuous F :=
    (continuous_denoisingSmoothObj lamReg L).add
      ((continuous_weightedL2InftySq ω).comp (continuous_id.sub continuous_const))
  obtain ⟨xStar, _, hxStar_min⟩ := (isCompact_closedBall b R).exists_isMinOn
    (Metric.nonempty_closedBall.2 hR_pos.le) hcont.continuousOn
  refine ⟨xStar, isMinOn_univ_iff.2 fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall b R
  · exact hxStar_min hx
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have hR_sq : F b < (ωMin / N) * R ^ 2 := by
      refine (div_lt_iff₀' (by positivity)).1 ?_
      calc F b / (ωMin / N) = Real.sqrt (F b / (ωMin / N)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ < R ^ 2 := pow_lt_pow_left₀ (lt_add_one _) (Real.sqrt_nonneg _) two_ne_zero
    have hxb : F b ≤ F x := by
      have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR_pos.le hx.le 2) (by positivity : 0 ≤ ωMin / N)
      linarith [hcoerc x]
    exact (hxStar_min (Metric.mem_closedBall_self hR_pos.le)).trans hxb

/-- Closed-form evaluation of `denoisingFBStepReg` via `ConvexProx` when
$y = x - \gamma \nabla H(x) \neq b$. -/
theorem denoisingFBStepReg_closed_form {N n m : ℕ} [NeZero N] (lamReg : ℝ) {gamma : ℝ≥0}
    (hgamma : 0 < gamma)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (b x : BlockSpace N n)
    (hne : x - (gamma : ℝ) • denoisingGrad lamReg L x ≠ b)
    {σ : Equiv.Perm (Fin N)}
    (hσ : Monotone
      ((fun i ↦ ω i * ‖(x - (gamma : ℝ) • denoisingGrad lamReg L x) i - b i‖ ^ 2) ∘ σ)) :
    let y := x - (gamma : ℝ) • denoisingGrad lamReg L x
    let pBar := convexSimplexSol (fun j ↦ ω j * ‖y j - b j‖ ^ 2) (fun j ↦ (gamma : ℝ) * ω j) σ
    denoisingFBStepReg lamReg gamma L ω b x =
      b + WithLp.toLp 2 (fun i : Fin N ↦
        (1 / (1 + 2 * ((gamma : ℝ) * ω i) * pBar i)) • (y i - b i)) := by
  intro y pBar; rw [denoisingFBStepReg_def]; congr 1
  exact proximalMap_weightedL2InftySq_closed_form hω hgamma (sub_ne_zero.2 hne) hσ

private lemma denoisingFBStepReg_eq_proxGradStep {N n m : ℕ} [NeZero N] (lamReg : ℝ)
    {gamma : ℝ≥0} (hgamma : 0 < gamma)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i) (b x : BlockSpace N n) :
    denoisingFBStepReg lamReg gamma L ω b x =
      TauCeti.proxGradStep (denoisingGrad lamReg L)
        (fun z : BlockSpace N n ↦ (weightedL2InftySqShift ω b z : EReal)) gamma x := by
  rw [denoisingFBStepReg_def, TauCeti.proxGradStep_def]
  have hwc : NonsmoothOptimization.IsWeaklyConvex 0 (weightedL2InftySq ω (n := n)) :=
    (convexOn_weightedL2InftySq fun i ↦ (hω i).le).isWeaklyConvexOn le_rfl
  exact (proximalMap_comp_sub_of_isWeaklyConvex (continuous_weightedL2InftySq ω) hwc hgamma
    (by simp) b (x - (gamma : ℝ) • denoisingGrad lamReg L x)).symm

/-- **Proposition 3.1**: For `0 ≤ lamReg`, `ω > 0`, and step size
`0 < gamma` with `gamma * L_H < 2` where $L_H = 2\lambda \max_j \|L_j^\top L_j\|$, the
forward–backward iterates `denoisingFBIterReg` converge to a global minimizer of the
multi-signal denoising problem `\eqref{dro_quad_sep}`. -/
theorem tendsto_denoisingFBIterReg {N n m : ℕ} [NeZero N] {lamReg : ℝ} (hlam : 0 ≤ lamReg)
    {gamma : ℝ≥0} (hgamma : 0 < gamma)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i)
    (hstep : (gamma : ℝ) *
      (2 * lamReg *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)) < 2)
    (b x₀ : BlockSpace N n) :
    ∃ xBar : BlockSpace N n,
      IsMinOn (fun x ↦ denoisingSmoothObj lamReg L x + weightedL2InftySqShift ω b x)
        Set.univ xBar ∧
      Filter.Tendsto (denoisingFBIterReg lamReg gamma L ω b x₀) Filter.atTop (𝓝 xBar) := by
  set L_H := 2 * lamReg * Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)
  set H := denoisingSmoothObj lamReg L
  set gradH := denoisingGrad lamReg L
  set ψ : BlockSpace N n → EReal :=
    fun z : BlockSpace N n ↦ (weightedL2InftySqShift ω b z : EReal)
  have hH_smooth : TauCeti.HasLipschitzGrad L_H H gradH :=
    hasLipschitzGrad_denoisingSmoothObj hlam L
  have hH_conv : ConvexOn ℝ Set.univ H := convexOn_denoisingSmoothObj hlam L
  have hψ_prop : TauCeti.IsProper ψ := TauCeti.isProper_coe _
  have hψ_lsc : LowerSemicontinuous ψ := (continuous_coe_real_ereal.comp
    ((continuous_weightedL2InftySq ω).comp
      (continuous_id.sub continuous_const))).lowerSemicontinuous
  have hψ_conv : Convex ℝ {p : BlockSpace N n × ℝ | ψ p.1 ≤ p.2} := by
    have h0 := convexOn_weightedL2InftySq (n := n) fun i ↦ (hω i).le
    intro p hp q hq a c ha hc hac
    simp only [mem_ofPred_eq, ψ, EReal.coe_le_coe_iff, weightedL2InftySqShift_apply,
      Prod.fst_add, Prod.snd_add] at hp hq ⊢
    rw [show (a • p).1 + (c • q).1 - b = a • (p.1 - b) + c • (q.1 - b) by
      calc a • p.1 + c • q.1 - b = a • p.1 + c • q.1 - (a + c) • b := by rw [hac, one_smul]
        _ = a • (p.1 - b) + c • (q.1 - b) := by module]
    simpa [smul_eq_mul] using (h0.2 (mem_univ (p.1 - b)) (mem_univ (q.1 - b)) ha hc hac).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hc))
  obtain ⟨xMin, hxMin⟩ := exists_isMinOn_denoisingObj hlam L hω b
  have hfix : (Function.fixedPoints (TauCeti.proxGradStep gradH ψ gamma)).Nonempty := by
    refine ⟨xMin, ?_⟩
    rw [Function.mem_fixedPoints_iff,
      TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
        hψ_prop hψ_lsc hψ_conv hgamma hH_conv hH_smooth.hasFDerivAt]
    intro z
    simp only [TauCeti.erealCompositeObj_coe, ψ, EReal.coe_le_coe_iff]
    exact isMinOn_univ_iff.1 hxMin z
  have hstep_seq : ∀ k,
      denoisingFBIterReg lamReg gamma L ω b x₀ (k + 1) =
        TauCeti.proxGradStep gradH ψ gamma
          (denoisingFBIterReg lamReg gamma L ω b x₀ k) + 0 := fun k ↦ by
    rw [denoisingFBIterReg_succ, denoisingFBStepReg_eq_proxGradStep lamReg hgamma L hω b, add_zero]
  have hT_avg : ∃ α : ℝ, IsAveraged α (TauCeti.proxGradStep gradH ψ gamma) := by
    rcases hH_smooth.nonneg.eq_or_lt with hL0 | hLpos
    · have hgrad0 : gradH = 0 := by
        funext x
        have hlip := hH_smooth.lipschitz x 0
        rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
        have h0 : gradH 0 = 0 := by ext j; simp [gradH, denoisingGrad_apply]
        rw [hlip, h0, Pi.zero_apply]
      have hT_eq : TauCeti.proxGradStep gradH ψ gamma = TauCeti.proximalMap ψ gamma := by
        funext x; rw [hgrad0, TauCeti.proxGradStep_zero_grad]
      refine ⟨1 / 2, (PaperLib.Optimization.isAveraged_iff_norm_sub_sq_add_div_le (α := 1 / 2)
        (by norm_num) (by norm_num)).2 fun x y ↦ ?_⟩
      have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
      rw [hT_eq, h1, one_mul]
      exact TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hψ_prop hψ_conv hψ_lsc hgamma x y
    · exact ⟨_, PaperLib.Optimization.isAveraged_proxGradStep hLpos (NNReal.coe_pos.2 hgamma)
        ((lt_div_iff₀ hLpos).2 hstep) hH_conv hH_smooth hψ_prop hψ_conv hψ_lsc⟩
  obtain ⟨α, hAvg⟩ := hT_avg
  have hzero_sum : Summable (fun _ : ℕ ↦ ‖(0 : BlockSpace N n)‖) := by simp
  obtain ⟨xBar, ⟨hxBar_fix, hxBar_lim⟩, _⟩ :=
    PaperLib.Optimization.existsUnique_mem_and_tendsto_of_inexact_isAveraged
      hAvg hfix hstep_seq hzero_sum
  refine ⟨xBar, ?_, hxBar_lim⟩
  rw [Function.mem_fixedPoints_iff,
    TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
      hψ_prop hψ_lsc hψ_conv hgamma hH_conv hH_smooth.hasFDerivAt] at hxBar_fix
  refine isMinOn_univ_iff.2 fun z ↦ ?_
  have hz := hxBar_fix z
  simp only [TauCeti.erealCompositeObj_coe, ψ, EReal.coe_le_coe_iff] at hz
  exact hz

/-- Convergence of `denoisingFBIter` (when the step size equals the regularization parameter
$\lambda \in (0, 2\beta)$). -/
theorem tendsto_denoisingFBIter {N n m : ℕ} [NeZero N] {lam : ℝ≥0} (hlam : 0 < lam)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i)
    (hstep : (lam : ℝ) *
      (2 * (lam : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin N ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)) < 2)
    (b x₀ : BlockSpace N n) :
    ∃ xBar : BlockSpace N n,
      IsMinOn (fun x ↦ denoisingSmoothObj (lam : ℝ) L x + weightedL2InftySqShift ω b x)
        Set.univ xBar ∧
      Filter.Tendsto (denoisingFBIter lam L ω b x₀) Filter.atTop (𝓝 xBar) := by
  have heq : denoisingFBIter lam L ω b x₀ = denoisingFBIterReg (lam : ℝ) lam L ω b x₀ := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => rw [denoisingFBIter_succ, denoisingFBIterReg_succ, denoisingFBStep_def, ih]
  rw [heq]
  exact tendsto_denoisingFBIterReg (NNReal.coe_nonneg lam) hlam L hω hstep b x₀

end Denoising

/-! ### Section 3.2: Weighted Max-Min Dispersion -/

section Dispersion

private lemma isClosed_diagonalSubspace (N n : ℕ) :
    IsClosed (diagonalSubspace N n : Set (BlockSpace N n)) :=
  (diagonalSubspace N n).isClosed_of_finiteDimensional

private lemma convex_diagonalSubspace (N n : ℕ) :
    Convex ℝ (diagonalSubspace N n : Set (BlockSpace N n)) := (diagonalSubspace N n).convex

private lemma nonempty_diagonalSubspace (N n : ℕ) :
    (diagonalSubspace N n : Set (BlockSpace N n)).Nonempty := ⟨0, zero_mem _⟩

/-- Closed-form orthogonal projection onto the diagonal subspace $\mathcal{D}$:
$P_{\mathcal{D}}(\mathbf{x}) = (\frac{1}{N}\sum_{i=1}^N x_i)_{j=1}^N$. -/
theorem projDiagonal_eq_metricProj {N n : ℕ} [NeZero N] (x : BlockSpace N n) :
    Optimization.metricProj (diagonalSubspace N n : Set (BlockSpace N n)) x =
      projDiagonal N n x := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_diagonalSubspace N n)
    (isClosed_diagonalSubspace N n) (convex_diagonalSubspace N n)]
  refine ⟨projDiagonal_mem_diagonalSubspace N n x, fun y hy ↦ ?_⟩
  have hy_const : ∀ j : Fin N, y j = y 0 := fun j ↦ hy j 0
  set c : EuclideanSpace ℝ (Fin n) := ((N : ℝ)⁻¹) • ∑ i : Fin N, x i
  have hsum_zero : ∑ j : Fin N, (x j - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    dsimp only [c]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]
  have hinner : ⟪x - projDiagonal N n x, y - projDiagonal N n x⟫ = 0 := by
    rw [blockSpace_inner]
    have hterm : ∀ j : Fin N,
        ⟪(x - projDiagonal N n x) j, (y - projDiagonal N n x) j⟫ = ⟪x j - c, y 0 - c⟫ := fun j ↦ by
      change ⟪x j - projDiagonal N n x j, y j - projDiagonal N n x j⟫ = ⟪x j - c, y 0 - c⟫
      rw [projDiagonal_apply, hy_const j]
    simp_rw [hterm]
    rw [← sum_inner, hsum_zero, inner_zero_left]
  exact hinner.le

/-- Normal cone of the diagonal subspace $\mathcal{D}$ at any $x \in \mathcal{D}$ equals its
orthogonal complement $\mathcal{D}^\perp$. -/
theorem normalCone_diagonalSubspace_eq_orth {N n : ℕ} {x : BlockSpace N n}
    (hx : x ∈ diagonalSubspace N n) :
    Optimization.normalCone (diagonalSubspace N n : Set (BlockSpace N n)) x =
      {v : BlockSpace N n | ∀ y ∈ diagonalSubspace N n, ⟪v, y⟫ = 0} := by
  ext v
  simp only [Optimization.mem_normalCone_iff, SetLike.mem_coe, hx, true_and, mem_ofPred_eq]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (x + y) ((diagonalSubspace N n).add_mem hx hy)
    have h2 := h (x - y) ((diagonalSubspace N n).sub_mem hx hy)
    rw [add_sub_cancel_left] at h1; rw [sub_sub_cancel_left, inner_neg_right] at h2; linarith
  · rw [h (y - x) ((diagonalSubspace N n).sub_mem hy hx)]

private lemma isProper_erealIndicator {E : Type*} {S : Set E} (hS : S.Nonempty) :
    TauCeti.IsProper (Optimization.erealIndicator S) :=
  TauCeti.isProper_iff.2 ⟨fun z ↦ Optimization.erealIndicator_ne_bot S z,
    let ⟨s₀, hs₀⟩ := hS; ⟨s₀, by simp [hs₀]⟩⟩

private lemma convex_epigraph_erealIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | Optimization.erealIndicator S p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hpS : p.1 ∈ S := by
    by_contra hnot
    exact EReal.coe_ne_top _ (top_le_iff.1 (Optimization.erealIndicator_of_notMem hnot ▸ hp))
  have hqS : q.1 ∈ S := by
    by_contra hnot
    exact EReal.coe_ne_top _ (top_le_iff.1 (Optimization.erealIndicator_of_notMem hnot ▸ hq))
  rw [Optimization.erealIndicator_of_mem hpS, EReal.coe_nonneg] at hp
  rw [Optimization.erealIndicator_of_mem hqS, EReal.coe_nonneg] at hq
  have hmem : (a • p + b • q).1 ∈ S := hS hpS hqS ha hb hab
  rw [Optimization.erealIndicator_of_mem hmem, EReal.coe_nonneg]
  change 0 ≤ a * p.2 + b * q.2; positivity

private lemma lowerSemicontinuous_erealIndicator {E : Type*} [TopologicalSpace E]
    {S : Set E} (hS : IsClosed S) :
    LowerSemicontinuous (Optimization.erealIndicator S) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · suffices Optimization.erealIndicator S ⁻¹' Set.Iic r = ∅ by rw [this]; exact isClosed_empty
    ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    by_cases hx : x ∈ S
    · rw [Optimization.erealIndicator_of_mem hx]; exact not_le_of_gt hr
    · rw [Optimization.erealIndicator_of_notMem hx, top_le_iff]
      rintro rfl; exact not_lt_of_ge le_top hr
  · suffices Optimization.erealIndicator S ⁻¹' Set.Iic 0 = S by rw [this]; exact hS
    ext x; simp only [mem_preimage, mem_Iic]; by_cases hx : x ∈ S <;> simp [hx]
  · cases r with
    | bot => exact absurd hr (not_lt_of_ge bot_le)
    | top =>
      suffices Optimization.erealIndicator S ⁻¹' Set.Iic ⊤ = Set.univ by
        rw [this]; exact isClosed_univ
      ext x; simp
    | coe c =>
      have hc : 0 ≤ c := by exact_mod_cast hr.le
      suffices Optimization.erealIndicator S ⁻¹' Set.Iic (c : EReal) = S by rw [this]; exact hS
      ext x; simp only [mem_preimage, mem_Iic]; by_cases hx : x ∈ S <;> simp [hx, hc]

private lemma proximalMap_erealIndicator_one_eq_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : E) :
    TauCeti.proximalMap (Optimization.erealIndicator S) 1 y = Optimization.metricProj S y := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_erealIndicator hS_ne) (convex_epigraph_erealIndicator hS_conv)
    (lowerSemicontinuous_erealIndicator hS_closed) zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_erealIndicator hS_ne) (convex_epigraph_erealIndicator hS_conv) zero_lt_one,
    NNReal.coe_one, inv_one, one_smul,
    ← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    Optimization.mem_normalCone_iff]
  exact (Optimization.eq_metricProj_iff hS_ne hS_closed hS_conv).1 rfl

private lemma infDist_eq_norm_sub_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (y : E) :
    Metric.infDist y S = ‖y - Optimization.metricProj S y‖ := by
  refine le_antisymm ?_ ?_
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hS_ne hS_closed hS_conv y)
  · refine (Metric.le_infDist hS_ne).2 fun z hz ↦ ?_
    rw [dist_eq_norm]
    have hvi := Optimization.inner_sub_metricProj_le_zero hS_ne hS_closed hS_conv y hz
    have hsq : ‖y - Optimization.metricProj S y‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      calc ‖y - Optimization.metricProj S y‖ ^ 2
          ≤ ‖y - Optimization.metricProj S y‖ ^ 2 -
              2 * ⟪y - Optimization.metricProj S y, z - Optimization.metricProj S y⟫ +
              ‖z - Optimization.metricProj S y‖ ^ 2 := by
            nlinarith [sq_nonneg ‖z - Optimization.metricProj S y‖, hvi]
        _ = ‖(y - Optimization.metricProj S y) - (z - Optimization.metricProj S y)‖ ^ 2 :=
            (norm_sub_sq_real _ _).symm
        _ = ‖y - z‖ ^ 2 := by congr 1; abel_nf
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Equivalence between the quadratic distance penalty $P(y) = \frac{1}{2} d^2(y, S)$ and the
unit-parameter Moreau envelope $e_1(\iota_S)(y)$ for nonempty closed convex $S$. -/
theorem dispersionPenaltyObj_eq_moreauEnvelope {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (y : EuclideanSpace ℝ (Fin n)) :
    dispersionPenaltyObj S y = TauCeti.moreauEnvelope (Optimization.erealIndicator S) 1 y := by
  rw [dispersionPenaltyObj_def,
    TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_erealIndicator hS_ne)
      (convex_epigraph_erealIndicator hS_conv) (lowerSemicontinuous_erealIndicator hS_closed)
      zero_lt_one y,
    proximalMap_erealIndicator_one_eq_metricProj hS_ne hS_closed hS_conv y,
    Optimization.erealIndicator_of_mem (Optimization.metricProj_mem hS_ne hS_closed hS_conv y),
    EReal.toReal_zero, zero_add, NNReal.coe_one, mul_one,
    infDist_eq_norm_sub_metricProj hS_ne hS_closed hS_conv y]
  ring

/-- Fréchet gradient of $H(\mathbf{x}) = \frac{\lambda}{2} d^2(x_1, S)$:
$\nabla H(\mathbf{x}) = (\lambda(x_1 - P_S(x_1)), 0, \dots, 0)$. -/
theorem hasGradientAt_dispersionSmoothObj {N n : ℕ} [NeZero N] (lam : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (x : BlockSpace N n) :
    HasGradientAt (dispersionSmoothObj lam S) (dispersionGrad lam S x) x := by
  have hpen : HasGradientAt (dispersionPenaltyObj S)
      (x 0 - Optimization.metricProj S (x 0)) (x 0) := by
    rw [show dispersionPenaltyObj S = TauCeti.moreauEnvelope (Optimization.erealIndicator S) 1 from
      funext (dispersionPenaltyObj_eq_moreauEnvelope hS_ne hS_closed hS_conv)]
    have hg := TauCeti.hasGradientAt_moreauEnvelope (isProper_erealIndicator hS_ne)
      (convex_epigraph_erealIndicator hS_conv) (lowerSemicontinuous_erealIndicator hS_closed)
      zero_lt_one (x 0)
    rwa [NNReal.coe_one, inv_one, one_smul,
      proximalMap_erealIndicator_one_eq_metricProj hS_ne hS_closed hS_conv (x 0)] at hg
  have hcomp := hpen.hasFDerivAt.comp x (blockProjCLM (N := N) 0).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt,
    show dispersionSmoothObj lam S = fun y ↦ lam * (dispersionPenaltyObj S ∘ blockProjCLM 0) y from
      funext fun y ↦ dispersionSmoothObj_def lam S y]
  convert hcomp.const_mul lam using 1
  ext v
  have hsum : ∑ i : Fin N,
      ⟪if i = 0 then lam • (x 0 - Optimization.metricProj S (x 0)) else 0, v i⟫ =
      ⟪lam • (x 0 - Optimization.metricProj S (x 0)), v 0⟫ := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  symm
  change lam * ((InnerProductSpace.toDual ℝ _ (x 0 - Optimization.metricProj S (x 0)))
    (blockProjCLM 0 v)) = ⟪dispersionGrad lam S x, v⟫
  rw [InnerProductSpace.toDual_apply_apply, blockProjCLM_apply, blockSpace_inner]
  simp only [dispersionGrad_apply]
  rw [hsum, real_inner_smul_left]

/-- Global $\lambda$-Lipschitz continuity of $\nabla H$ for `0 ≤ lam`. -/
theorem lipschitzWith_dispersionGrad {N n : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    LipschitzWith (Real.toNNReal lam) (dispersionGrad (N := N) lam S) := by
  have hres : LipschitzWith 1
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y - Optimization.metricProj S y) := by
    have h := TauCeti.lipschitzWith_smul_sub_proximalMap (isProper_erealIndicator hS_ne)
      (convex_epigraph_erealIndicator hS_conv) (lowerSemicontinuous_erealIndicator hS_closed)
      zero_lt_one
    simpa [NNReal.coe_one, proximalMap_erealIndicator_one_eq_metricProj hS_ne hS_closed hS_conv]
      using h
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal lam hlam, dist_eq_norm, dist_eq_norm]
  have hsq : ‖dispersionGrad lam S x - dispersionGrad lam S y‖ ^ 2 ≤ (lam * ‖x - y‖) ^ 2 := by
    rw [blockSpace_norm_sq, Finset.sum_eq_single (0 : Fin N)]
    · have h0 : (dispersionGrad lam S x - dispersionGrad lam S y) (0 : Fin N) =
          lam • ((x 0 - Optimization.metricProj S (x 0)) -
            (y 0 - Optimization.metricProj S (y 0))) := by
        change dispersionGrad lam S x 0 - dispersionGrad lam S y 0 = _
        simp [dispersionGrad_apply, smul_sub]
      rw [h0, norm_smul, Real.norm_of_nonneg hlam, mul_pow, mul_pow]
      have hd0 : ‖(x 0 - Optimization.metricProj S (x 0)) -
          (y 0 - Optimization.metricProj S (y 0))‖ ≤ ‖x 0 - y 0‖ := by
        simpa [dist_eq_norm] using hres.dist_le_mul (x 0) (y 0)
      have hx0 : ‖x 0 - y 0‖ ≤ ‖x - y‖ := by
        have h1 : ‖(x - y) (0 : Fin N)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
          rw [blockSpace_norm_sq]
          exact Finset.single_le_sum (fun (j : Fin N) _ ↦ sq_nonneg ‖(x - y) j‖)
            (Finset.mem_univ (0 : Fin N))
        exact (abs_le_of_sq_le_sq' h1 (norm_nonneg _)).2
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hd0.trans hx0) 2) (sq_nonneg lam)
    · intro i _ hi
      change ‖dispersionGrad lam S x i - dispersionGrad lam S y i‖ ^ 2 = 0
      simp [dispersionGrad_apply, hi]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hlam (norm_nonneg _))).2

/-- Diagonal embedding $y \mapsto (y, \dots, y)$ from $\mathbb{R}^n$ into `BlockSpace N n`. -/
def diagBlock (N n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : BlockSpace N n :=
  WithLp.toLp 2 (fun _ : Fin N ↦ y)

private lemma diagBlock_mem_diagonalSubspace (N n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    diagBlock N n y ∈ diagonalSubspace N n := fun _ _ ↦ rfl

private lemma diagBlock_apply (N n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    diagBlock N n y i = y := rfl

private lemma eq_diagBlock_of_mem_diagonalSubspace {N n : ℕ} [NeZero N] {x : BlockSpace N n}
    (hx : x ∈ diagonalSubspace N n) : x = diagBlock N n (x 0) := by
  ext i j; exact congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) (hx i 0)

/-- Equivalence between the penalized dispersion problem `\eqref{pen_max_dis}` on $\mathbb{R}^n$
and the diagonal-constrained composite problem `\eqref{app_w_2}` on `BlockSpace N n`. -/
theorem dispersion_diag_reformulation {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u : BlockSpace N n)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun y ↦ lam * dispersionPenaltyObj S y +
        Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -ω i * ‖y - u i‖ ^ 2))
      Set.univ yStar ↔
    IsMinOn (fun x ↦ dispersionSmoothObj lam S x + negWeightedL2InftySqShift ω u x)
      (diagonalSubspace N n : Set (BlockSpace N n)) (diagBlock N n yStar) := by
  have heval : ∀ y : EuclideanSpace ℝ (Fin n),
      dispersionSmoothObj lam S (diagBlock N n y) +
        negWeightedL2InftySqShift ω u (diagBlock N n y) =
        lam * dispersionPenaltyObj S y +
          Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -ω i * ‖y - u i‖ ^ 2) := fun y ↦ by
    simp only [dispersionSmoothObj_def, negWeightedL2InftySqShift_apply, negWeightedL2InftySq_def,
      diagBlock_apply, neg_mul]; rfl
  refine ⟨fun hy x hx ↦ ?_, fun hx y _ ↦ ?_⟩
  · change dispersionSmoothObj lam S (diagBlock N n yStar) +
      negWeightedL2InftySqShift ω u (diagBlock N n yStar) ≤
      dispersionSmoothObj lam S x + negWeightedL2InftySqShift ω u x
    rw [eq_diagBlock_of_mem_diagonalSubspace hx, heval, heval]; exact hy (mem_univ (x 0))
  · change lam * dispersionPenaltyObj S yStar +
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -ω i * ‖yStar - u i‖ ^ 2) ≤
      lam * dispersionPenaltyObj S y +
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -ω i * ‖y - u i‖ ^ 2)
    rw [← heval yStar, ← heval y]; exact hx (diagBlock_mem_diagonalSubspace N n y)

/-- Closed-form step of the projected variable-smoothing algorithm `\eqref{alg_proj_w_1}`
via `WeaklyConvexProx`. -/
theorem dispersionVSStep_closed_form {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i)
    (u x : BlockSpace N n) {k : ℕ} (hk : 1 ≤ k) (hC : 0 < C) (_halpha : 0 < alpha)
    (hmu_lt : C * (k : ℝ) ^ (-alpha) * (2 * Finset.univ.sup' Finset.univ_nonempty ω) < 1)
    (hx : ∀ i, x i ≠ u i) {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone ((fun i ↦ ω i * ‖x i - u i‖ ^ 2) ∘ σ)) :
    let muk_real := C * (k : ℝ) ^ (-alpha)
    let muVec : Fin N → ℝ := fun i ↦ muk_real * ω i
    let pBar := weaklyConvexSimplexSol (fun i ↦ ω i * ‖x i - u i‖ ^ 2) muVec σ
    let pk := u + WithLp.toLp 2 (fun i : Fin N ↦
      (1 / (1 - 2 * muVec i * pBar i)) • (x i - u i))
    dispersionVSStep lam C alpha S ω u x k =
      projDiagonal N n ((1 / (1 + lam * muk_real)) •
        (muk_real • (lam • x - dispersionGrad lam S x) + pk)) := by
  intro muk_real muVec pBar pk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hmuk_pos : 0 < muk_real := mul_pos hC (Real.rpow_pos_of_pos hk_pos (-alpha))
  have hmu_coe : (muk_real.toNNReal : ℝ) = muk_real := Real.coe_toNNReal muk_real hmuk_pos.le
  have hprox := proximalMap_negWeightedL2InftySqShift_closed_form hω (Real.toNNReal_pos.2 hmuk_pos)
    (by rwa [hmu_coe]) u x hx hσ
  rw [hmu_coe] at hprox
  rw [dispersionVSStep_def]
  change projDiagonal N n ((1 / (1 + lam * muk_real)) •
    (muk_real • (lam • x - dispersionGrad lam S x) +
      TauCeti.proximalMap
        (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal))
        muk_real.toNNReal x)) = _
  rw [hprox]

/-! ### Proof of Theorem 3.1 -/

private lemma continuous_negWeightedL2InftySqShift {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (u : BlockSpace N n) : Continuous (negWeightedL2InftySqShift ω u) :=
  (continuous_negWeightedL2InftySq ω).comp (continuous_id.sub continuous_const)

private lemma isWeaklyConvex_negWeightedL2InftySqShift {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) (u : BlockSpace N n) :
    NonsmoothOptimization.IsWeaklyConvex
      (2 * Finset.univ.sup' Finset.univ_nonempty ω) (negWeightedL2InftySqShift ω u) :=
  isWeaklyConvex_comp_sub (isWeaklyConvex_negWeightedL2InftySq hω) u

private lemma block_comp_norm_le {N n : ℕ} (x : BlockSpace N n) (i : Fin N) : ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [blockSpace_norm_sq]
    exact Finset.single_le_sum (fun (j : Fin N) _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma negWeightedL2InftySqShift_sub_le {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) (u x y : BlockSpace N n) :
    negWeightedL2InftySqShift ω u x - negWeightedL2InftySqShift ω u y ≤
      (Finset.univ.sup' Finset.univ_nonempty ω) * (‖y - u‖ + ‖x - u‖) * ‖x - y‖ := by
  set ωMax := Finset.univ.sup' Finset.univ_nonempty ω
  have hωMax_nn : 0 ≤ ωMax := (hω 0).le.trans (Finset.le_sup' ω (Finset.mem_univ 0))
  rw [negWeightedL2InftySqShift_apply, negWeightedL2InftySqShift_apply,
    negWeightedL2InftySq_def, sub_le_iff_le_add, Finset.sup'_le_iff Finset.univ_nonempty]
  intro i _
  have hnorm_diff : ‖y i - u i‖ ^ 2 - ‖x i - u i‖ ^ 2 ≤ (‖y - u‖ + ‖x - u‖) * ‖x - y‖ := by
    have hsum : ‖y i - u i‖ + ‖x i - u i‖ ≤ ‖y - u‖ + ‖x - u‖ :=
      add_le_add (block_comp_norm_le (y - u) i) (block_comp_norm_le (x - u) i)
    have hdiff : ‖y i - u i‖ - ‖x i - u i‖ ≤ ‖x - y‖ := by
      calc ‖y i - u i‖ - ‖x i - u i‖ ≤ ‖(y i - u i) - (x i - u i)‖ := norm_sub_norm_le _ _
        _ = ‖(y - x) i‖ := by rw [sub_sub_sub_cancel_right]; rfl
        _ ≤ ‖y - x‖ := block_comp_norm_le (y - x) i
        _ = ‖x - y‖ := norm_sub_rev y x
    rcases le_or_gt (‖y i - u i‖) (‖x i - u i‖) with hle | hgt
    · exact (by nlinarith [norm_nonneg (y i - u i)] :
        ‖y i - u i‖ ^ 2 - ‖x i - u i‖ ^ 2 ≤ 0).trans (by positivity)
    · exact ((by ring : ‖y i - u i‖ ^ 2 - ‖x i - u i‖ ^ 2 =
        (‖y i - u i‖ + ‖x i - u i‖) * (‖y i - u i‖ - ‖x i - u i‖)) ▸
        mul_le_mul hsum hdiff (sub_nonneg.2 hgt.le) (by positivity))
  have hterm : ω i * (‖y i - u i‖ ^ 2 - ‖x i - u i‖ ^ 2) ≤
      ωMax * (‖y - u‖ + ‖x - u‖) * ‖x - y‖ :=
    (mul_le_mul_of_nonneg_left hnorm_diff (hω i).le).trans
      ((mul_le_mul_of_nonneg_right (Finset.le_sup' ω (Finset.mem_univ i))
        (by positivity)).trans_eq (by ring))
  have hrel : -(ω i * ‖x.ofLp i - u.ofLp i‖ ^ 2) =
      ω i * (‖y i - u i‖ ^ 2 - ‖x i - u i‖ ^ 2) + (-(ω i * ‖y i - u i‖ ^ 2)) := by ring
  exact hrel.trans_le (add_le_add hterm (le_negWeightedL2InftySq ω (y - u) i))

private lemma norm_sub_proximalMap_negWeighted_le {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) (u x : BlockSpace N n) {mu : ℝ≥0} (hmu_pos : 0 < mu)
    (hmu_le : (2 * Finset.univ.sup' Finset.univ_nonempty ω) * (mu : ℝ) ≤ 1 / 2) :
    ‖x - TauCeti.proximalMap
      (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) mu x‖ ≤
      (mu : ℝ) * (8 * Finset.univ.sup' Finset.univ_nonempty ω * ‖x - u‖) := by
  set g := negWeightedL2InftySqShift ω u
  set ωMax := Finset.univ.sup' Finset.univ_nonempty ω
  set ρ := 2 * ωMax
  set p := TauCeti.proximalMap (fun z : BlockSpace N n ↦ (g z : EReal)) mu x
  have hρ : 0 < 1 - ρ * (mu : ℝ) := by linarith
  have hsup_nn : 0 ≤ ωMax := (hω 0).le.trans (Finset.le_sup' ω (Finset.mem_univ 0))
  have heq := NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex
    (isWeaklyConvex_negWeightedL2InftySqShift hω u) (continuous_negWeightedL2InftySqShift ω u)
    hmu_pos hρ x
  have hle := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex
    (isWeaklyConvex_negWeightedL2InftySqShift hω u) (continuous_negWeightedL2InftySqShift ω u)
    hmu_pos hρ x x
  have hmu' : (0 : ℝ) < mu := NNReal.coe_pos.2 hmu_pos
  have hquad : ‖x - p‖ ^ 2 / (2 * (mu : ℝ)) ≤ g x - g p := by
    change TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) mu x =
      g p + ‖x - p‖ ^ 2 / (2 * (mu : ℝ)) at heq
    change TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) mu x ≤
      g x + ‖x - x‖ ^ 2 / (2 * (mu : ℝ)) at hle
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at hle
    linarith
  have hpu : ‖p - u‖ ≤ ‖x - p‖ + ‖x - u‖ := by
    calc ‖p - u‖ = ‖(x - u) - (x - p)‖ := by congr 1; abel
      _ ≤ ‖x - u‖ + ‖x - p‖ := norm_sub_le _ _
      _ = ‖x - p‖ + ‖x - u‖ := add_comm _ _
  have hlip : g x - g p ≤ ωMax * (‖x - p‖ + 2 * ‖x - u‖) * ‖x - p‖ :=
    (negWeightedL2InftySqShift_sub_le hω u x p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hsup_nn) (norm_nonneg _))
  by_cases hxp : ‖x - p‖ = 0
  · rw [hxp]; exact mul_nonneg (NNReal.coe_nonneg mu) (by positivity)
  · have hxp_pos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxp)
    have h1 : ‖x - p‖ ^ 2 ≤
        ‖x - p‖ * (2 * (mu : ℝ) * ωMax * (‖x - p‖ + 2 * ‖x - u‖)) :=
      ((div_le_iff₀ (by positivity : 0 < 2 * (mu : ℝ))).1 (hquad.trans hlip)).trans_eq (by ring)
    have h2 : ‖x - p‖ ≤ 2 * (mu : ℝ) * ωMax * (‖x - p‖ + 2 * ‖x - u‖) :=
      le_of_mul_le_mul_left (by linarith [show ‖x - p‖ * ‖x - p‖ = ‖x - p‖ ^ 2 by ring]) hxp_pos
    have hhalf : 1 / 2 ≤ 1 - 2 * (mu : ℝ) * ωMax := by
      have : 2 * (mu : ℝ) * ωMax = ρ * (mu : ℝ) := by dsimp only [ρ]; ring
      linarith
    have h3 : (1 / 2 : ℝ) * ‖x - p‖ ≤ (1 - 2 * (mu : ℝ) * ωMax) * ‖x - p‖ :=
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
    linarith [show 2 * (mu : ℝ) * ωMax * (‖x - p‖ + 2 * ‖x - u‖) =
      2 * (mu : ℝ) * ωMax * ‖x - p‖ + 4 * (mu : ℝ) * ωMax * ‖x - u‖ by ring,
      show (mu : ℝ) * (8 * ωMax * ‖x - u‖) = 2 * (4 * (mu : ℝ) * ωMax * ‖x - u‖) by ring]

private lemma rpow_scale_sub_bound {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {N₀ k : ℕ} (hN₀ : 1 ≤ N₀) (hk : N₀ ≤ k) :
    (k : ℝ) ^ (1 - alpha) * ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1) ≤
      ((k : ℝ) + 1) ^ (1 - alpha) - (N₀ : ℝ) ^ (1 - alpha) := by
  set β : ℝ := 1 - alpha
  have hβ0 : 0 < β := sub_pos.2 halpha1
  have hβ1 : β < 1 := sub_lt_self 1 halpha0
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  set c : ℝ := 1 / (N₀ : ℝ)
  have hc_pos : 0 < c := one_div_pos.2 hN₀_pos
  have hc_le1 : c ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hN₀) hN₀_pos.le
  set r : ℝ := (k : ℝ) / (N₀ : ℝ)
  have hr_ge1 : 1 ≤ r := (one_le_div hN₀_pos).2 (Nat.cast_le.2 hk)
  have hconc := (Real.concaveOn_rpow hβ0.le hβ1.le).2
  set d : ℝ := (r - 1) * c
  have hd_nn : 0 ≤ d := mul_nonneg (sub_nonneg.2 hr_ge1) hc_pos.le
  have hinc : (r * (1 + c)) ^ β - (r + c) ^ β ≤ (1 + d) ^ β - 1 := by
    rcases hd_nn.eq_or_lt with hd0 | hd_pos
    · have hr1 : r = 1 := by
        rcases mul_eq_zero.1 hd0.symm with h1 | h2
        · linarith
        · exact absurd h2 hc_pos.ne'
      rw [hr1, ← hd0]; norm_num
    · set D : ℝ := (r + c - 1) + d
      have hD_pos : 0 < D := by dsimp only [D]; linarith
      set t1 : ℝ := d / D
      set t2 : ℝ := (r + c - 1) / D
      have ht1_nn : 0 ≤ t1 := div_nonneg hd_pos.le hD_pos.le
      have ht2_nn : 0 ≤ t2 := div_nonneg (by linarith) hD_pos.le
      have htsum : t1 + t2 = 1 := by
        dsimp only [t1, t2]; rw [← add_div, div_eq_iff hD_pos.ne']; dsimp only [D]; ring
      have hc1 := hconc (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show 0 ≤ r * (1 + c) by positivity) ht1_nn ht2_nn htsum
      have hc2 := hconc (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show 0 ≤ r * (1 + c) by positivity) ht2_nn ht1_nn (by linarith [htsum])
      simp only [smul_eq_mul, Real.one_rpow] at hc1 hc2
      rw [show t1 * 1 + t2 * (r * (1 + c)) = r + c by
        dsimp only [t1, t2]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_eq_iff hD_pos.ne']; dsimp only [D, d]; ring] at hc1
      rw [show t2 * 1 + t1 * (r * (1 + c)) = 1 + d by
        dsimp only [t1, t2]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_eq_iff hD_pos.ne']; dsimp only [D, d]; ring] at hc2
      have hsum_ineq : 1 + (r * (1 + c)) ^ β ≤ (r + c) ^ β + (1 + d) ^ β := by
        have h := add_le_add hc1 hc2
        rw [show (t1 * 1 + t2 * (r * (1 + c)) ^ β) + (t2 * 1 + t1 * (r * (1 + c)) ^ β) =
          (t1 + t2) * (1 + (r * (1 + c)) ^ β) by ring, htsum, one_mul] at h
        exact h
      linarith
  have hid_le : (1 + d) ^ β ≤ r ^ β :=
    Real.rpow_le_rpow (by positivity) (by dsimp only [d]; nlinarith) hβ0.le
  have hhr : r ^ β * ((1 + c) ^ β - 1) ≤ (r + c) ^ β - 1 := by
    rw [Real.mul_rpow (by linarith) (by linarith)] at hinc; linarith
  have hmul_N₀ := mul_le_mul_of_nonneg_left hhr (Real.rpow_nonneg hN₀_pos.le β)
  have hterm1 : (N₀ : ℝ) ^ β * (r + c) ^ β = ((k : ℝ) + 1) ^ β := by
    rw [← Real.mul_rpow hN₀_pos.le (by positivity)]; congr 1
    dsimp only [r, c]; field_simp [hN₀_pos.ne']
  have hterm2 : (N₀ : ℝ) ^ β * r ^ β = (k : ℝ) ^ β := by
    rw [← Real.mul_rpow hN₀_pos.le (by positivity)]; congr 1
    dsimp only [r]; field_simp [hN₀_pos.ne']
  rw [mul_sub ((N₀ : ℝ) ^ β) ((r + c) ^ β) 1, mul_one, hterm1] at hmul_N₀
  rw [← mul_assoc, hterm2] at hmul_N₀
  linarith

private lemma sum_rpow_neg_ge {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {N₀ k : ℕ} (hN₀ : 1 ≤ N₀) (hk : N₀ ≤ k) :
    (k : ℝ) ^ (1 - alpha) * ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1) ≤
      ∑ j ∈ Finset.Icc N₀ k, (j : ℝ) ^ (-alpha) := by
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  have hstep : ∀ j ∈ Finset.Icc N₀ k,
      ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-alpha) ≤ (j : ℝ) ^ (-alpha) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (hN₀.trans (Finset.mem_Icc.1 hj).1)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-alpha)) (Set.uIcc (j : ℝ) ((j : ℝ) + 1)) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (by rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1])
    have hle : ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-alpha) ≤
        ∫ _t in (j : ℝ)..((j : ℝ) + 1), (j : ℝ) ^ (-alpha) :=
      intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable
        intervalIntegrable_const fun t ht ↦ Real.rpow_le_rpow_of_nonpos hj_pos ht.1 (by linarith)
    simpa using hle
  have hsum_int : ∑ j ∈ Finset.Icc N₀ k, ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-alpha) =
      ∫ t in (N₀ : ℝ)..((k : ℝ) + 1), t ^ (-alpha) := by
    clear hstep
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih]
      have hm_le : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      have hm1_le : (N₀ : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-alpha))
          (Set.uIcc (N₀ : ℝ) ((m : ℝ) + 1 + 1)) :=
        ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by
          rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1])
      have hmem : (m : ℝ) + 1 ∈ Set.uIcc (N₀ : ℝ) ((m : ℝ) + 1 + 1) :=
        Set.mem_uIcc_of_le hm1_le (by linarith)
      simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
        (hcont.mono (Set.uIcc_subset_uIcc_left (x := (m : ℝ) + 1) hmem)).intervalIntegrable
        (hcont.mono (Set.uIcc_subset_uIcc_right (x := (m : ℝ) + 1) hmem)).intervalIntegrable
  have hftc : ∫ t in (N₀ : ℝ)..((k : ℝ) + 1), t ^ (-alpha) =
      (((k : ℝ) + 1) ^ (1 - alpha) - (N₀ : ℝ) ^ (1 - alpha)) / (1 - alpha) := by
    have hk_ge : (N₀ : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).2 hk]
    have hne : ∀ t ∈ Set.uIcc (N₀ : ℝ) ((k : ℝ) + 1), t ≠ 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le hk_ge] at ht; linarith [ht.1]
    have hderiv : ∀ t ∈ Set.uIcc (N₀ : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun s : ℝ ↦ s ^ (1 - alpha) / (1 - alpha)) (t ^ (-alpha)) t := fun t ht ↦ by
      have hd :=
        (Real.hasDerivAt_rpow_const (p := 1 - alpha) (Or.inl (hne t ht))).div_const (1 - alpha)
      convert hd using 1
      rw [show 1 - alpha - 1 = -alpha by ring, mul_div_cancel_left₀ _ (sub_pos.2 halpha1).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hne t ht)).intervalIntegrable,
      sub_div]
  have hβ_pos : 0 < 1 - alpha := sub_pos.2 halpha1
  have hnum_nn : 0 ≤ ((k : ℝ) + 1) ^ (1 - alpha) - (N₀ : ℝ) ^ (1 - alpha) :=
    sub_nonneg.2 (Real.rpow_le_rpow hN₀_pos.le
      (by linarith [Nat.cast_le (α := ℝ).2 hk]) hβ_pos.le)
  calc (k : ℝ) ^ (1 - alpha) * ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1)
      ≤ ((k : ℝ) + 1) ^ (1 - alpha) - (N₀ : ℝ) ^ (1 - alpha) :=
        rpow_scale_sub_bound halpha0 halpha1 hN₀ hk
    _ ≤ (((k : ℝ) + 1) ^ (1 - alpha) - (N₀ : ℝ) ^ (1 - alpha)) / (1 - alpha) :=
        le_div_self hnum_nn hβ_pos (by linarith)
    _ = ∫ t in (N₀ : ℝ)..((k : ℝ) + 1), t ^ (-alpha) := hftc.symm
    _ = ∑ j ∈ Finset.Icc N₀ k, ∫ t in (j : ℝ)..((j : ℝ) + 1), t ^ (-alpha) := hsum_int.symm
    _ ≤ ∑ j ∈ Finset.Icc N₀ k, (j : ℝ) ^ (-alpha) := Finset.sum_le_sum hstep

/-- **Theorem 3.1**: Convergence rate of the projected variable-smoothing
algorithm for the weighted max-min dispersion problem `\eqref{app_w_2}`. For $\alpha \in (0, 1)$,
$C \in (0, 1/4]$, bounded iterates $(\mathbf{x}^k)$, and $(F_k(\mathbf{x}^k))$ bounded below by
$F^*$, there exist $\ell \ge 0$ and $N_0 \ge 1$ such that for all $k \ge N_0$,
$\min_{N_0 \le j \le k} d(-\nabla H(\mathbf{x}^j),
\partial g(\mathrm{prox}_{\mu_j g}(\mathbf{x}^j)) + N_{\mathcal{D}}(\mathbf{x}^j)) \le
k^{(\alpha-1)/2}\widetilde{C}_{N_0}$ and
$\|\mathbf{x}^k - \mathrm{prox}_{\mu_k g}(\mathbf{x}^k)\| \le k^{-\alpha} C \ell$. -/
theorem dispersion_projected_variable_smoothing_rate {N n : ℕ} [NeZero N]
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i)
    {lam : ℝ} (hlam : 0 < lam)
    {u x₁ : BlockSpace N n} (hx₁ : x₁ ∈ diagonalSubspace N n)
    {alpha C : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hC0 : 0 < C) (hC1 : C ≤ 1 / 4)
    (hbdd : Bornology.IsBounded (Set.range (dispersionVSIter lam C alpha S ω u x₁)))
    {FStar : ℝ} (hlow : ∀ k : ℕ, 1 ≤ k →
      FStar ≤ dispersionSmoothingObj lam C alpha S ω u
        (dispersionVSIter lam C alpha S ω u x₁ k) k) :
    let xSeq := dispersionVSIter lam C alpha S ω u x₁
    ∃ (ell : ℝ) (N₀ : ℕ),
      0 ≤ ell ∧ 1 ≤ N₀ ∧
      (∀ k : ℕ, N₀ ≤ k →
        (∃ j ∈ Finset.Icc N₀ k,
          Metric.infDist (-dispersionGrad lam S (xSeq j))
            (NonsmoothOptimization.clarkeGradSet (negWeightedL2InftySqShift ω u)
              (TauCeti.proximalMap
                (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal))
                (Real.toNNReal (C * (j : ℝ) ^ (-alpha))) (xSeq j)) +
              Optimization.normalCone
                (diagonalSubspace N n : Set (BlockSpace N n)) (xSeq j)) ≤
            (k : ℝ) ^ ((alpha - 1) / 2) *
              dispersionRateConst lam C alpha FStar ell
                (dispersionSmoothingObj lam C alpha S ω u (xSeq N₀) N₀) N₀) ∧
        ‖xSeq k -
          TauCeti.proximalMap
            (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal))
            (Real.toNNReal (C * (k : ℝ) ^ (-alpha))) (xSeq k)‖ ≤
          (k : ℝ) ^ (-alpha) * C * ell) := by
  intro xSeq
  set H : BlockSpace N n → ℝ := dispersionSmoothObj lam S
  set gradH : BlockSpace N n → BlockSpace N n := dispersionGrad lam S
  set g := negWeightedL2InftySqShift ω u
  set D : Set (BlockSpace N n) := (diagonalSubspace N n : Set (BlockSpace N n))
  set ωMax := Finset.univ.sup' Finset.univ_nonempty ω
  have hωMax : 0 < ωMax := (hω 0).trans_le (Finset.le_sup' ω (Finset.mem_univ 0))
  set ρ : ℝ := 2 * ωMax
  have hρ : 0 < ρ := by positivity
  have hg_wc : NonsmoothOptimization.IsWeaklyConvex ρ g :=
    isWeaklyConvex_negWeightedL2InftySqShift hω u
  have hg_cont : Continuous g := continuous_negWeightedL2InftySqShift ω u
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hbdd
  set M₀ := max 0 M
  have hM₀_nn : 0 ≤ M₀ := le_max_left 0 M
  have hx_norm : ∀ k : ℕ, ‖xSeq k‖ ≤ M₀ := fun k ↦
    (hM (xSeq k) (mem_range_self k)).trans (le_max_right 0 M)
  set ell : ℝ := 8 * ωMax * (M₀ + ‖u‖)
  have hell_nn : 0 ≤ ell := by positivity
  let muR : ℕ → ℝ := fun k ↦ C * (k : ℝ) ^ (-alpha)
  let muN : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (muR k)
  let pSeq : ℕ → BlockSpace N n := fun k ↦
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (g z : EReal)) (muN k) (xSeq k)
  have hmuR_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < muR k := fun hk ↦
    mul_pos hC0 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) (-alpha))
  have hmuN_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < muN k := fun hk ↦ Real.toNNReal_pos.2 (hmuR_pos hk)
  have hmuN_coe : ∀ {k : ℕ}, 1 ≤ k → (muN k : ℝ) = muR k :=
    fun hk ↦ Real.coe_toNNReal _ (hmuR_pos hk).le
  have hmuR_anti : ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → muR k ≤ muR j := fun hj hjk ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 hj) (Nat.cast_le.2 hjk) (by linarith)) hC0.le
  have htend : Filter.Tendsto muR Filter.atTop (𝓝 0) := by
    simpa [muR] using
      ((tendsto_rpow_neg_atTop halpha0).comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htend).2 (1 / (2 * ρ)) (by positivity))
  let N₀ : ℕ := max 1 N₁
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left 1 N₁
  have hN₀_geN₁ : N₁ ≤ N₀ := le_max_right 1 N₁
  have hρmu_le : ∀ {k : ℕ}, N₀ ≤ k → ρ * muR k ≤ 1 / 2 := fun hk ↦
    (mul_le_mul_of_nonneg_left (hN₁ _ (hN₀_geN₁.trans hk)).le hρ.le).trans_eq
      (by field_simp [hρ.ne'])
  have hprox_bound : ∀ {k : ℕ}, N₀ ≤ k → ‖xSeq k - pSeq k‖ ≤ muR k * ell := fun {k} hk ↦ by
    have hk1 : 1 ≤ k := hN₀_ge1.trans hk
    have hb := norm_sub_proximalMap_negWeighted_le hω u (xSeq k) (hmuN_pos hk1)
      (by rw [hmuN_coe hk1]; exact hρmu_le hk)
    rw [hmuN_coe hk1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hx_norm k) le_rfl)) (by positivity)) (hmuR_pos hk1).le)
  have hx_mem_D : ∀ {k : ℕ}, 1 ≤ k → xSeq k ∈ D := fun {k} hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hx₁
    | succ m hm _ =>
      rw [show xSeq (m + 1) = projDiagonal N n ((1 / (1 + lam * muR m)) •
          (muR m • (lam • xSeq m - gradH (xSeq m)) + pSeq m)) by
        change dispersionVSIter lam C alpha S ω u x₁ (m + 1) = _
        rw [dispersionVSIter_succ lam C alpha S ω u x₁ hm, dispersionVSStep_def]]
      exact projDiagonal_mem_diagonalSubspace N n _
  have hH_smooth : TauCeti.HasLipschitzGrad lam H gradH := by
    have hlip := lipschitzWith_dispersionGrad (N := N) hlam.le hS_ne hS_closed hS_conv
    refine ⟨hlam.le, fun x ↦
      (hasGradientAt_dispersionSmoothObj lam hS_ne hS_closed hS_conv x).hasFDerivAt, fun x y ↦ ?_⟩
    simpa [dist_eq_norm, Real.coe_toNNReal lam hlam.le] using hlip.dist_le_mul x y
  have hstep_rel : ∀ {j : ℕ}, N₀ ≤ j →
      let wj := (1 / (1 + lam * muR j)) • (muR j • (lam • xSeq j - gradH (xSeq j)) + pSeq j)
      xSeq (j + 1) = Optimization.metricProj D wj ∧
      ((muR j)⁻¹ + lam) • (wj - xSeq j) = -((muR j)⁻¹ • (xSeq j - pSeq j)) - gradH (xSeq j) := by
    intro j hj wj
    have hj1 : 1 ≤ j := hN₀_ge1.trans hj
    have hmuj : 0 < muR j := hmuR_pos hj1
    have hdenom : 0 < 1 + lam * muR j := by positivity
    have hx_succ : xSeq (j + 1) = Optimization.metricProj D wj := by
      rw [projDiagonal_eq_metricProj]
      change dispersionVSIter lam C alpha S ω u x₁ (j + 1) = _
      rw [dispersionVSIter_succ lam C alpha S ω u x₁ hj1, dispersionVSStep_def]
    have hid : ((muR j)⁻¹ + lam) • (wj - xSeq j) =
        -((muR j)⁻¹ • (xSeq j - pSeq j)) - gradH (xSeq j) := by
      have hcoef : ((muR j)⁻¹ + lam) * (1 / (1 + lam * muR j)) = (muR j)⁻¹ := by
        field_simp [hmuj.ne', hdenom.ne']
      calc ((muR j)⁻¹ + lam) • (wj - xSeq j)
          = ((muR j)⁻¹ + lam) • wj - ((muR j)⁻¹ + lam) • xSeq j := smul_sub _ _ _
        _ = (((muR j)⁻¹ + lam) * (1 / (1 + lam * muR j))) •
              (muR j • (lam • xSeq j - gradH (xSeq j)) + pSeq j) -
            ((muR j)⁻¹ + lam) • xSeq j := by dsimp only [wj]; rw [smul_smul]
        _ = (muR j)⁻¹ • (muR j • (lam • xSeq j - gradH (xSeq j)) + pSeq j) -
            ((muR j)⁻¹ + lam) • xSeq j := by rw [hcoef]
        _ = (lam • xSeq j - gradH (xSeq j)) + (muR j)⁻¹ • pSeq j -
            (muR j)⁻¹ • xSeq j - lam • xSeq j := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hmuj.ne', one_smul, add_smul]; abel
        _ = -((muR j)⁻¹ • (xSeq j - pSeq j)) - gradH (xSeq j) := by rw [smul_sub]; abel
    exact ⟨hx_succ, hid⟩
  have hlyap : ∀ {j : ℕ}, N₀ ≤ j →
      dispersionSmoothingObj lam C alpha S ω u (xSeq (j + 1)) (j + 1) -
        dispersionSmoothingObj lam C alpha S ω u (xSeq j) j +
        (1 / 2 : ℝ) * ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 ≤
      (muR j - muR (j + 1)) * ell ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := hN₀_ge1.trans hj
    have hj1' : 1 ≤ j + 1 := Nat.le_add_left 1 j
    have hmuj : 0 < muR j := hmuR_pos hj1
    have hmuj1 : 0 < muR (j + 1) := hmuR_pos hj1'
    have hρj : 0 < 1 - ρ * muR j := by linarith [hρmu_le hj]
    have hρj1 : 0 < 1 - ρ * muR (j + 1) := by linarith [hρmu_le (hj.trans (Nat.le_succ j))]
    set wj := (1 / (1 + lam * muR j)) • (muR j • (lam • xSeq j - gradH (xSeq j)) + pSeq j)
    obtain ⟨hx_proj, hid⟩ := hstep_rel hj
    have hvi : ⟪wj - xSeq (j + 1), xSeq j - xSeq (j + 1)⟫ ≤ 0 := by
      rw [hx_proj]
      exact Optimization.inner_sub_metricProj_le_zero (nonempty_diagonalSubspace N n)
        (isClosed_diagonalSubspace N n) (convex_diagonalSubspace N n) wj (hx_mem_D hj1)
    have hinner_wj : ‖xSeq (j + 1) - xSeq j‖ ^ 2 ≤ ⟪wj - xSeq j, xSeq (j + 1) - xSeq j⟫ := by
      have h1 : wj - xSeq (j + 1) = (wj - xSeq j) - (xSeq (j + 1) - xSeq j) := by abel
      have h2 : xSeq j - xSeq (j + 1) = -(xSeq (j + 1) - xSeq j) := by abel
      rw [h1, h2, inner_sub_left, inner_neg_right, inner_neg_right,
        real_inner_self_eq_norm_sq] at hvi
      linarith
    have hcoef_pos : 0 < (muR j)⁻¹ + lam := by positivity
    have hinner_scaled : ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 ≤
        ⟪-((muR j)⁻¹ • (xSeq j - pSeq j)) - gradH (xSeq j), xSeq (j + 1) - xSeq j⟫ := by
      rw [← hid, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hinner_wj hcoef_pos.le
    rw [inner_sub_left, inner_neg_left] at hinner_scaled
    have hH_desc := hH_smooth.apply_le_add_inner_add_div_norm_sq (xSeq j) (xSeq (j + 1))
    have hL_env : max ((muN j : ℝ)⁻¹) (ρ / (1 - ρ * (muN j : ℝ))) = (muR j)⁻¹ := by
      rw [hmuN_coe hj1, max_eq_left]
      have h1 : ρ / (1 - ρ * muR j) ≤ 2 * ρ := by rw [div_le_iff₀ hρj]; nlinarith [hρmu_le hj]
      have h2 : 2 * ρ ≤ (muR j)⁻¹ := by
        rw [le_inv_comm₀ (by positivity : 0 < 2 * ρ) (by positivity)]
        calc muR j ≤ 1 / (2 * ρ) := (le_div_iff₀' (by positivity)).2 (by linarith [hρmu_le hj])
          _ = (2 * ρ)⁻¹ := one_div _
      exact h1.trans h2
    have henv_smooth : TauCeti.HasLipschitzGrad ((muR j)⁻¹)
        (TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j))
        (fun x ↦ (muR j)⁻¹ • (x - TauCeti.proximalMap
          (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j) x)) := by
      refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
      · convert (NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex
          hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj) x).hasFDerivAt using 1
        ext v; simp [hmuN_coe hj1, innerSL_apply_apply]
      · have hlip := NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isWeaklyConvex
          hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj)
        have hd := hlip.dist_le_mul x y
        rw [dist_eq_norm, dist_eq_norm,
          NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex
            hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj) x,
          NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex
            hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj) y,
          hmuN_coe hj1] at hd
        refine hd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [Real.coe_toNNReal _ (by positivity), abs_of_pos hρ, ← hmuN_coe hj1, hL_env,
          hmuN_coe hj1]
    have henv_desc := henv_smooth.apply_le_add_inner_add_div_norm_sq (xSeq j) (xSeq (j + 1))
    set qj := TauCeti.proximalMap (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j) (xSeq (j + 1))
    have henv_switch :
        TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN (j + 1))
          (xSeq (j + 1)) -
        TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j)
          (xSeq (j + 1)) ≤
        (1 / (2 * muR (j + 1)) - 1 / (2 * muR j)) * ‖xSeq (j + 1) - qj‖ ^ 2 := by
      have he0 := NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex
        hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj) (xSeq (j + 1))
      have he1 := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex
        hg_wc hg_cont (hmuN_pos hj1') (by simpa [hmuN_coe hj1'] using hρj1) (xSeq (j + 1)) qj
      rw [hmuN_coe hj1] at he0; rw [hmuN_coe hj1'] at he1
      calc TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN (j + 1))
              (xSeq (j + 1)) -
            TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j)
              (xSeq (j + 1))
          ≤ (g qj + ‖xSeq (j + 1) - qj‖ ^ 2 / (2 * muR (j + 1))) -
              (g qj + ‖xSeq (j + 1) - qj‖ ^ 2 / (2 * muR j)) := sub_le_sub he1 he0.ge
        _ = (1 / (2 * muR (j + 1)) - 1 / (2 * muR j)) * ‖xSeq (j + 1) - qj‖ ^ 2 := by ring
    have htele_rhs : (1 / (2 * muR (j + 1)) - 1 / (2 * muR j)) *
        ‖xSeq (j + 1) - qj‖ ^ 2 ≤ (muR j - muR (j + 1)) * ell ^ 2 := by
      have hdiff_nn : 0 ≤ 1 / (2 * muR (j + 1)) - 1 / (2 * muR j) :=
        sub_nonneg.2 (one_div_le_one_div_of_le (by positivity)
          (by linarith [hmuR_anti hj1 (Nat.le_succ j)]))
      have hqj_le : ‖xSeq (j + 1) - qj‖ ≤ muR j * ell := by
        have hp := norm_sub_proximalMap_negWeighted_le hω u (xSeq (j + 1)) (hmuN_pos hj1)
          (by rw [hmuN_coe hj1]; exact hρmu_le hj)
        rw [hmuN_coe hj1] at hp
        refine hp.trans (mul_le_mul_of_nonneg_left ?_ hmuj.le)
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hx_norm (j + 1)) le_rfl)) (by positivity)
      have hqj_sq : ‖xSeq (j + 1) - qj‖ ^ 2 ≤ (muR j * ell) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hqj_le 2
      have hrat : (1 / 2 : ℝ) * (muR j / muR (j + 1)) ≤ 1 := by
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 hj1'
        have hdiv_le2 : (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ hj_pos]; push_cast; linarith [Nat.one_le_cast (α := ℝ).2 hj1]
        have hdiv_ge1 : (1 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / (j : ℝ)) :=
          (one_le_div hj_pos).2 (by push_cast; linarith)
        have hrpow_le2 : (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ alpha ≤ 2 :=
          ((Real.rpow_le_rpow_of_exponent_le hdiv_ge1 halpha1.le).trans_eq
            (Real.rpow_one _)).trans hdiv_le2
        have hmu_div : muR j / muR (j + 1) = (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ alpha := by
          dsimp only [muR]
          rw [mul_div_mul_left _ _ hC0.ne', Real.rpow_neg hj_pos.le, Real.rpow_neg hj1_pos.le,
            inv_div_inv, Real.div_rpow hj1_pos.le hj_pos.le]
        rw [hmu_div]; linarith
      have hmu_sub : 0 ≤ muR j - muR (j + 1) := sub_nonneg.2 (hmuR_anti hj1 (Nat.le_succ j))
      calc (1 / (2 * muR (j + 1)) - 1 / (2 * muR j)) * ‖xSeq (j + 1) - qj‖ ^ 2
          ≤ (1 / (2 * muR (j + 1)) - 1 / (2 * muR j)) * (muR j * ell) ^ 2 :=
            mul_le_mul_of_nonneg_left hqj_sq hdiff_nn
        _ = ((1 / 2) * (muR j / muR (j + 1))) * (muR j - muR (j + 1)) * ell ^ 2 := by
            field_simp [hmuj.ne', hmuj1.ne']
        _ ≤ 1 * (muR j - muR (j + 1)) * ell ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrat hmu_sub) (sq_nonneg ell)
        _ = (muR j - muR (j + 1)) * ell ^ 2 := by ring
    rw [dispersionSmoothingObj_def, dispersionSmoothingObj_def]
    change H (xSeq (j + 1)) +
      TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN (j + 1)) (xSeq (j + 1)) -
      (H (xSeq j) +
        TauCeti.moreauEnvelope (fun z : BlockSpace N n ↦ (g z : EReal)) (muN j) (xSeq j)) +
      (1 / 2 : ℝ) * ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 ≤
      (muR j - muR (j + 1)) * ell ^ 2
    linarith [show (1 / 2 : ℝ) * ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 =
      ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 -
        (lam / 2 * ‖xSeq (j + 1) - xSeq j‖ ^ 2 + (muR j)⁻¹ / 2 * ‖xSeq (j + 1) - xSeq j‖ ^ 2) by
      ring]
  have htele : ∀ (f : ℕ → ℝ) {k : ℕ}, N₀ ≤ k →
      ∑ j ∈ Finset.Icc N₀ k, (f (j + 1) - f j) = f (k + 1) - f N₀ := by
    intro f k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih]; ring
  have hsum_lyap : ∀ {k : ℕ}, N₀ ≤ k →
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc N₀ k, ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 ≤
        dispersionSmoothingObj lam C alpha S ω u (xSeq N₀) N₀ - FStar + muR N₀ * ell ^ 2 := by
    intro k hk
    have hsum_le :=
      Finset.sum_le_sum (s := Finset.Icc N₀ k) fun j hj ↦ hlyap (Finset.mem_Icc.1 hj).1
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      htele (fun j ↦ dispersionSmoothingObj lam C alpha S ω u (xSeq j) j) hk,
      show ∑ i ∈ Finset.Icc N₀ k, (muR i - muR (i + 1)) = muR N₀ - muR (k + 1) by
        have h := htele muR hk; simp only [Finset.sum_sub_distrib] at h ⊢; linarith] at hsum_le
    have hlow_k1 := hlow (k + 1) (Nat.le_add_left 1 k)
    have hmu_k1_nn : 0 ≤ muR (k + 1) * ell ^ 2 :=
      mul_nonneg (hmuR_pos (Nat.le_add_left 1 k)).le (sq_nonneg ell)
    linarith [show (muR N₀ - muR (k + 1)) * ell ^ 2 =
      muR N₀ * ell ^ 2 - muR (k + 1) * ell ^ 2 by ring,
      show ∑ j ∈ Finset.Icc N₀ k, (1 / 2 : ℝ) * ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc N₀ k, ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hstat_bound : ∀ {j : ℕ}, N₀ ≤ j →
      Metric.infDist (-gradH (xSeq j))
        (NonsmoothOptimization.clarkeGradSet g (pSeq j) +
          Optimization.normalCone D (xSeq j)) ≤
      ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ := by
    intro j hj
    have hj1 : 1 ≤ j := hN₀_ge1.trans hj
    have hmuj : 0 < muR j := hmuR_pos hj1
    have hρj : 0 < 1 - ρ * muR j := by linarith [hρmu_le hj]
    set wj := (1 / (1 + lam * muR j)) • (muR j • (lam • xSeq j - gradH (xSeq j)) + pSeq j)
    obtain ⟨hx_proj, hid⟩ := hstep_rel hj
    have hv_mem : (muR j)⁻¹ • (xSeq j - pSeq j) ∈
        NonsmoothOptimization.clarkeGradSet g (pSeq j) := by
      simpa [pSeq, hmuN_coe hj1] using
        NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet
          hg_wc hg_cont (hmuN_pos hj1) (by simpa [hmuN_coe hj1] using hρj) (xSeq j)
    have hw_orth : wj - xSeq (j + 1) ∈ Optimization.normalCone D (xSeq j) := by
      have hw_next : wj - xSeq (j + 1) ∈ Optimization.normalCone D (xSeq (j + 1)) := by
        rw [hx_proj]
        exact ⟨Optimization.metricProj_mem (nonempty_diagonalSubspace N n)
          (isClosed_diagonalSubspace N n) (convex_diagonalSubspace N n) wj,
          fun y hy ↦ Optimization.inner_sub_metricProj_le_zero (nonempty_diagonalSubspace N n)
            (isClosed_diagonalSubspace N n) (convex_diagonalSubspace N n) wj hy⟩
      change wj - xSeq (j + 1) ∈
          Optimization.normalCone (diagonalSubspace N n : Set (BlockSpace N n)) (xSeq (j + 1))
        at hw_next
      change wj - xSeq (j + 1) ∈
        Optimization.normalCone (diagonalSubspace N n : Set (BlockSpace N n)) (xSeq j)
      rwa [normalCone_diagonalSubspace_eq_orth (hx_mem_D (Nat.le_add_left 1 j)),
        ← normalCone_diagonalSubspace_eq_orth (hx_mem_D hj1)] at hw_next
    have hsum_mem : (muR j)⁻¹ • (xSeq j - pSeq j) + ((muR j)⁻¹ + lam) • (wj - xSeq (j + 1)) ∈
        NonsmoothOptimization.clarkeGradSet g (pSeq j) + Optimization.normalCone D (xSeq j) :=
      Set.add_mem_add hv_mem (Optimization.smul_mem_normalCone (by positivity) hw_orth)
    have hdiff_eq : -gradH (xSeq j) -
        ((muR j)⁻¹ • (xSeq j - pSeq j) + ((muR j)⁻¹ + lam) • (wj - xSeq (j + 1))) =
        ((muR j)⁻¹ + lam) • (xSeq (j + 1) - xSeq j) := by
      rw [show ((muR j)⁻¹ + lam) • (wj - xSeq (j + 1)) =
          ((muR j)⁻¹ + lam) • (wj - xSeq j) - ((muR j)⁻¹ + lam) • (xSeq (j + 1) - xSeq j) by
        rw [← smul_sub]; congr 1; abel, hid]; abel
    exact (Metric.infDist_le_dist_of_mem hsum_mem).trans_eq
      (by rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity)])
  refine ⟨ell, N₀, hell_nn, hN₀_ge1, fun k hk ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨jMin, hjMin_mem, hjMin_le⟩ := Finset.exists_min_image (Finset.Icc N₀ k)
      (fun j ↦ Metric.infDist (-gradH (xSeq j))
        (NonsmoothOptimization.clarkeGradSet g (pSeq j) + Optimization.normalCone D (xSeq j)))
      (Finset.nonempty_Icc.2 hk)
    refine ⟨jMin, hjMin_mem, ?_⟩
    set dMin := Metric.infDist (-gradH (xSeq jMin))
      (NonsmoothOptimization.clarkeGradSet g (pSeq jMin) + Optimization.normalCone D (xSeq jMin))
    have hterm_le : ∀ j ∈ Finset.Icc N₀ k,
        dMin ^ 2 * ((j : ℝ) ^ (-alpha) / (lam + C⁻¹)) ≤
          ((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖ ^ 2 := fun j hj ↦ by
      have hjN₀ : N₀ ≤ j := (Finset.mem_Icc.1 hj).1
      have hj1 : 1 ≤ j := hN₀_ge1.trans hjN₀
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
      have hinv_le : (muR j)⁻¹ + lam ≤ (lam + C⁻¹) * (j : ℝ) ^ alpha := by
        have h1 : (muR j)⁻¹ = C⁻¹ * (j : ℝ) ^ alpha := by
          dsimp only [muR]; rw [mul_inv, Real.rpow_neg hj_pos.le, inv_inv]
        have h2 : 1 ≤ (j : ℝ) ^ alpha := Real.one_le_rpow (Nat.one_le_cast.2 hj1) halpha0.le
        rw [h1]; nlinarith
      have hrecip : (j : ℝ) ^ (-alpha) / (lam + C⁻¹) ≤ ((muR j)⁻¹ + lam)⁻¹ := by
        rw [Real.rpow_neg hj_pos.le, div_eq_mul_inv, ← mul_inv, mul_comm]
        exact inv_anti₀ (by positivity) hinv_le
      have hd_j : dMin ^ 2 ≤ (((muR j)⁻¹ + lam) * ‖xSeq (j + 1) - xSeq j‖) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg ((hjMin_le j hj).trans (hstat_bound hjN₀)) 2
      have hcoef_j : 0 < (muR j)⁻¹ + lam := by positivity
      exact (mul_le_mul hd_j hrecip (by positivity) (sq_nonneg _)).trans_eq
        (by field_simp [hcoef_j.ne'])
    set M_N0 := dispersionSmoothingObj lam C alpha S ω u (xSeq N₀) N₀ - FStar + muR N₀ * ell ^ 2
    have hlam_pos : 0 < lam + C⁻¹ := by positivity
    have hsum_dMin :
        dMin ^ 2 * ((∑ j ∈ Finset.Icc N₀ k, (j : ℝ) ^ (-alpha)) / (2 * (lam + C⁻¹))) ≤ M_N0 := by
      rw [show dMin ^ 2 * ((∑ j ∈ Finset.Icc N₀ k, (j : ℝ) ^ (-alpha)) / (2 * (lam + C⁻¹))) =
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc N₀ k, dMin ^ 2 * ((j : ℝ) ^ (-alpha) / (lam + C⁻¹)) by
        rw [← Finset.mul_sum, ← Finset.sum_div]; field_simp [hlam_pos.ne']]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)).trans
        (hsum_lyap hk)
    have hden_pos : 0 < (1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1 := sub_pos.2 (Real.one_lt_rpow
      (lt_add_of_pos_right 1 (one_div_pos.2 (Nat.cast_pos.2 hN₀_ge1))) (sub_pos.2 halpha1))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (hN₀_ge1.trans hk)
    have hlow_prod : dMin ^ 2 * ((k : ℝ) ^ (1 - alpha) * ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1) /
        (2 * (lam + C⁻¹))) ≤ M_N0 :=
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sum_rpow_neg_ge halpha0 halpha1 hN₀_ge1 hk) (by positivity))
        (sq_nonneg dMin)).trans hsum_dMin
    have hM_N0_nn : 0 ≤ M_N0 := (mul_nonneg (sq_nonneg dMin) (by positivity)).trans hlow_prod
    have hsq_final : dMin ^ 2 ≤ ((k : ℝ) ^ ((alpha - 1) / 2) * dispersionRateConst lam C alpha
        FStar ell (dispersionSmoothingObj lam C alpha S ω u (xSeq N₀) N₀) N₀) ^ 2 := by
      rw [dispersionRateConst_def, mul_pow, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hden_pos.le, Real.sq_sqrt hM_N0_nn,
        ← Real.rpow_natCast ((k : ℝ) ^ ((alpha - 1) / 2)) 2, ← Real.rpow_mul hk_pos.le,
        show (alpha - 1) / 2 * ((2 : ℕ) : ℝ) = -(1 - alpha) by push_cast; ring,
        Real.rpow_neg hk_pos.le]
      refine ((le_div_iff₀ (by positivity)).2 hlow_prod).trans_eq ?_
      field_simp [hden_pos.ne', (Real.rpow_pos_of_pos hk_pos (1 - alpha)).ne']
    exact (abs_le_of_sq_le_sq' hsq_final (by rw [dispersionRateConst_def]; positivity)).2
  · exact (hprox_bound hk).trans_eq (by dsimp only [muR]; ring)

end Dispersion

/-! ### Joint Non-Vacuity Witnesses (`N = 2, n = 2`) -/

section JointWitnesses

private lemma witnessWeights_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

private lemma witnessBlock_norm_sq :
    ‖(WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]] : BlockSpace 2 2) 0‖ ^ 2
      = 1 ∧
    ‖(WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]] : BlockSpace 2 2) 1‖ ^ 2
      = 4 := by
  refine ⟨?_, ?_⟩ <;> rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> simp; norm_num

/-- Joint non-vacuity witness on `BlockSpace 2 2` with distinct positive weights `ω = ![1, 2]`:
verifies simultaneously the hypotheses of Proposition 2.2 (`convexSimplexSol` and
`proximalMap_weightedL2InftySq_closed_form`) and Proposition 3.1 (`tendsto_denoisingFBIterReg`). -/
theorem joint_witness_convex_and_denoising :
    let ω : Fin 2 → ℝ := ![1, 2]
    let lamReg : ℝ := 1
    let gamma : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let L : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ LinearMap.id
    let b : BlockSpace 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
    let σ := Equiv.refl (Fin 2)
    ω 0 ≠ ω 1 ∧
    convexSimplexSol (fun i ↦ ω i * ‖b i‖ ^ 2) (fun i ↦ (gamma : ℝ) * ω i) σ ∈
      Optimization.stdSimplex (Fin 2) ∧
    IsMaxOn (convexAuxObj (fun i ↦ ω i * ‖b i‖ ^ 2) (fun i ↦ (gamma : ℝ) * ω i))
      (Optimization.stdSimplex (Fin 2))
      (convexSimplexSol (fun i ↦ ω i * ‖b i‖ ^ 2) (fun i ↦ (gamma : ℝ) * ω i) σ) ∧
    ∃ xBar : BlockSpace 2 2,
      IsMinOn (fun x ↦ denoisingSmoothObj lamReg L x + weightedL2InftySqShift ω b x)
        Set.univ xBar ∧
      Filter.Tendsto (denoisingFBIterReg lamReg gamma L ω b 0) Filter.atTop (𝓝 xBar) := by
  intro ω lamReg gamma L b σ
  have hω : ∀ i : Fin 2, 0 < ω i := witnessWeights_pos
  have hv0 : ω 0 * ‖b 0‖ ^ 2 = 1 := by dsimp only [ω, b]; rw [witnessBlock_norm_sq.1]; norm_num
  have hv1 : ω 1 * ‖b 1‖ ^ 2 = 8 := by dsimp only [ω, b]; rw [witnessBlock_norm_sq.2]; norm_num
  have hα_nn : ∀ i : Fin 2, 0 ≤ ω i * ‖b i‖ ^ 2 := fun i ↦ mul_nonneg (hω i).le (sq_nonneg _)
  have hσ : Monotone ((fun i : Fin 2 ↦ ω i * ‖b i‖ ^ 2) ∘ σ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Function.comp_apply, σ, hv0, hv1] at hij ⊢
  have hα_pos : 0 < ω (σ ⟨1, by norm_num⟩) * ‖b (σ ⟨1, by norm_num⟩)‖ ^ 2 := by
    change 0 < ω 1 * ‖b 1‖ ^ 2; linarith
  have hgamma_pos : (0 : ℝ≥0) < gamma := Subtype.mk_lt_mk.2 (by norm_num)
  have hlamVec : ∀ i : Fin 2, 0 < (gamma : ℝ) * ω i :=
    fun i ↦ mul_pos (NNReal.coe_pos.2 hgamma_pos) (hω i)
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖) ≤ 1 := by
    rw [Finset.sup'_le_iff]; intro j _
    rw [show ((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ _ by ext v i; simp [L]]
    exact ContinuousLinearMap.norm_id_le
  have hstep : (gamma : ℝ) * (2 * lamReg * Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ ‖((LinearMap.adjoint (L j)).comp (L j)).toContinuousLinearMap‖)) < 2 := by
    change (1 / 2 : ℝ) * (2 * 1 * _) < 2; nlinarith
  refine ⟨by norm_num [ω], convexSimplexSol_mem_stdSimplex hα_nn hσ hα_pos hlamVec,
    isMaxOn_convexAuxObj_convexSimplexSol hα_nn hσ hα_pos hlamVec,
    tendsto_denoisingFBIterReg (by norm_num) hgamma_pos L hω hstep b 0⟩

/-- Joint non-vacuity witness on `BlockSpace 2 2` with distinct positive weights `ω = ![1, 2]` and
compact convex unit disk `S = Metric.closedBall 0 1`: verifies simultaneously the hypotheses of
Proposition 2.6 (`weaklyConvexSimplexSol`) and Theorem 3.1
(`dispersion_projected_variable_smoothing_rate`). -/
theorem joint_witness_weaklyConvex_and_dispersion :
    let ω : Fin 2 → ℝ := ![1, 2]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let u₁ : BlockSpace 2 2 :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
    let mu : ℝ≥0 := ⟨1 / 16, by norm_num⟩
    let σ := Equiv.swap (0 : Fin 2) 1
    S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ IsCompact S ∧
    weaklyConvexSimplexSol (fun i ↦ ω i * ‖u₁ i‖ ^ 2) (fun i ↦ (mu : ℝ) * ω i) σ ∈
      Optimization.stdSimplex (Fin 2) ∧
    IsMaxOn (weaklyConvexAuxObj (fun i ↦ ω i * ‖u₁ i‖ ^ 2) (fun i ↦ (mu : ℝ) * ω i))
      (Optimization.stdSimplex (Fin 2))
      (weaklyConvexSimplexSol (fun i ↦ ω i * ‖u₁ i‖ ^ 2) (fun i ↦ (mu : ℝ) * ω i) σ) ∧
    ∃ (ell : ℝ) (N₀ : ℕ), 0 ≤ ell ∧ 1 ≤ N₀ ∧ ∀ k : ℕ, N₀ ≤ k →
      (∃ j ∈ Finset.Icc N₀ k,
        Metric.infDist (-dispersionGrad 1 S (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 j))
          (NonsmoothOptimization.clarkeGradSet (negWeightedL2InftySqShift ω 0)
            (TauCeti.proximalMap
              (fun z : BlockSpace 2 2 ↦ (negWeightedL2InftySqShift ω 0 z : EReal))
              (Real.toNNReal ((1 / 8 : ℝ) * (j : ℝ) ^ (-(1 / 2 : ℝ))))
              (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 j)) +
            Optimization.normalCone
              (diagonalSubspace 2 2 : Set (BlockSpace 2 2))
              (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 j)) ≤
          (k : ℝ) ^ (((1 / 2 : ℝ) - 1) / 2) *
            dispersionRateConst 1 (1 / 8) (1 / 2) (-1) ell
              (dispersionSmoothingObj 1 (1 / 8) (1 / 2) S ω 0
                (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 N₀) N₀) N₀) ∧
      ‖dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 k -
        TauCeti.proximalMap
          (fun z : BlockSpace 2 2 ↦ (negWeightedL2InftySqShift ω 0 z : EReal))
          (Real.toNNReal ((1 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))))
          (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 k)‖ ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 8) * ell := by
  intro ω S u₁ mu σ
  have hω : ∀ i : Fin 2, 0 < ω i := witnessWeights_pos
  have hv0 : ω 0 * ‖u₁ 0‖ ^ 2 = 1 := by dsimp only [ω, u₁]; rw [witnessBlock_norm_sq.1]; norm_num
  have hv1 : ω 1 * ‖u₁ 1‖ ^ 2 = 8 := by dsimp only [ω, u₁]; rw [witnessBlock_norm_sq.2]; norm_num
  have hα_pos : ∀ i : Fin 2, 0 < ω i * ‖u₁ i‖ ^ 2 := fun i ↦ by
    fin_cases i
    · change 0 < ω 0 * ‖u₁ 0‖ ^ 2; linarith
    · change 0 < ω 1 * ‖u₁ 1‖ ^ 2; linarith
  have hσ : Antitone ((fun i : Fin 2 ↦ ω i * ‖u₁ i‖ ^ 2) ∘ σ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Function.comp_apply, σ, hv0, hv1] at hij ⊢
  have hmu_bnd : ∀ i : Fin 2, 0 < (mu : ℝ) * ω i ∧ (mu : ℝ) * ω i < 1 / 2 := fun i ↦ by
    change 0 < (1 / 16 : ℝ) * ω i ∧ (1 / 16 : ℝ) * ω i < 1 / 2
    fin_cases i <;> norm_num [ω]
  have hS_ne : S.Nonempty := Metric.nonempty_closedBall.2 zero_le_one
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have hS_conv : Convex ℝ S := convex_closedBall 0 1
  have hS_comp : IsCompact S := isCompact_closedBall 0 1
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := Metric.mem_closedBall_self zero_le_one
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty ω ≤ 2 := by
    rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [ω]
  have hmuk_bnd : ∀ k : ℕ, 1 ≤ k →
      0 < (1 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (2 * Finset.univ.sup' Finset.univ_nonempty ω) *
        ((Real.toNNReal ((1 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    intro k hk
    have hpos : 0 < (1 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) _)
    have hle1 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hk) (by norm_num)
    refine ⟨hpos, ?_⟩
    rw [Real.coe_toNNReal _ hpos.le]; nlinarith [hpos.le, hsup_le, hle1]
  have hprox_zero : ∀ k : ℕ, 1 ≤ k →
      TauCeti.proximalMap
        (fun z : BlockSpace 2 2 ↦ (negWeightedL2InftySqShift ω 0 z : EReal))
        (Real.toNNReal ((1 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)))) 0 = 0 := fun k hk ↦ by
    obtain ⟨hpos, hle_half⟩ := hmuk_bnd k hk
    simpa using norm_sub_proximalMap_negWeighted_le hω 0 (0 : BlockSpace 2 2)
      (Real.toNNReal_pos.2 hpos) hle_half
  have hiter_zero : ∀ k : ℕ, dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 k = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · rfl
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
        rw [dispersionVSIter_succ 1 (1 / 8) (1 / 2) S ω 0 0 hm1, ih, dispersionVSStep_def]
        dsimp only; rw [hprox_zero m hm1]
        rw [show dispersionGrad 1 S (0 : BlockSpace 2 2) = 0 by
          ext j i; simp [dispersionGrad_apply, Optimization.metricProj_eq_self h0S]]
        ext j i; simp [projDiagonal_apply]
  have hbdd : Bornology.IsBounded (Set.range (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0)) :=
    isBounded_iff_forall_norm_le.2 ⟨0, by rintro _ ⟨k, rfl⟩; rw [hiter_zero k, norm_zero]⟩
  have hlow : ∀ k : ℕ, 1 ≤ k →
      (-1 : ℝ) ≤ dispersionSmoothingObj 1 (1 / 8) (1 / 2) S ω 0
        (dispersionVSIter 1 (1 / 8) (1 / 2) S ω 0 0 k) k := fun k hk ↦ by
    obtain ⟨hpos, hle_half⟩ := hmuk_bnd k hk
    rw [hiter_zero k, dispersionSmoothingObj_def, dispersionSmoothObj_def,
      dispersionPenaltyObj_eq_moreauEnvelope hS_ne hS_closed hS_conv,
      TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_erealIndicator hS_ne)
        (convex_epigraph_erealIndicator hS_conv) (lowerSemicontinuous_erealIndicator hS_closed)
        zero_lt_one,
      proximalMap_erealIndicator_one_eq_metricProj hS_ne hS_closed hS_conv,
      PiLp.zero_apply, Optimization.metricProj_eq_self h0S, Optimization.erealIndicator_of_mem h0S,
      EReal.toReal_zero, sub_self, norm_zero]
    have henv0 := NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex
      (isWeaklyConvex_negWeightedL2InftySqShift hω 0) (continuous_negWeightedL2InftySqShift ω 0)
      (Real.toNNReal_pos.2 hpos) (by linarith) (0 : BlockSpace 2 2)
    rw [hprox_zero k hk, show negWeightedL2InftySqShift ω 0 (0 : BlockSpace 2 2) = 0 by
      simp [negWeightedL2InftySqShift_apply, negWeightedL2InftySq_def]] at henv0
    rw [henv0]; norm_num
  refine ⟨hS_ne, hS_closed, hS_conv, hS_comp,
    weaklyConvexSimplexSol_mem_stdSimplex hα_pos hσ hmu_bnd,
    isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol hα_pos hσ hmu_bnd,
    dispersion_projected_variable_smoothing_rate hS_ne hS_closed hS_conv hω zero_lt_one
      (zero_mem _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbdd hlow⟩

end JointWitnesses

end Papers.arxiv_2609_30237
