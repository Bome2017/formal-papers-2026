module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2602_01136.StabilityProfile

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Source Discrepancy Counterexamples for Forward and Attribution Stability

This module formalizes Lean 4 counterexamples, under standard Lean axioms, to the forward and
attribution Lipschitz claims in Theorem 4.1 (`\label{thm:unified-matrix-stability}`, Part (ii)) of
`preprint.tex` (`arXiv:2602.01136v1`), constructed directly on
`MLPSpec ℝ L`, `mlpEuclidean`, `inputJacobian`, `paramJacobian`, `ntkGram`, `lossHessian`, and
`globalStabilityIndex` while satisfying all standing regularity and bounded-support assumptions
of the preprint.

## Main declarations

* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_nonconvex_forward_counterexample` —
  bounded non-convex `\mathrm{supp}(\mu) = \{-r, r\}` forward Lipschitz failure.
* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_relu_attribution_counterexample` and
  `Papers.arxiv_2602_01136.thm_unified_matrix_stability_tanh_scaling_attribution_counterexample` —
  attribution Lipschitz failures on convex `[-1, 1]` for ReLU (`\Psi = \mathrm{id}`) and `C^\infty`
  `tanh` (`\Psi_M = M \cdot \mathrm{id}`).

## Source correspondence

Addresses `\label{thm:unified-matrix-stability}` Part (ii) and Appendix Section A.1 in Section 4.1–
Section 4.2 of `preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Shared helpers -/

private lemma quadLoss1D_eq (yhat y : EuclideanSpace ℝ (Fin 1)) :
    quadLoss1D yhat y = (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 := rfl

private lemma l2_opNorm_le_of_sq_sum_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ i : m, ∑ j : n, M i j ^ 2 ≤ B ^ 2) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) ≤ B := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := Matrix.l2_opNorm_sq_le_sum_sq_singularValuesFin M
  rw [Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq] at h1
  have h2 : ∑ a : m, ∑ b : n, ‖M a b‖ ^ 2 = ∑ a : m, ∑ b : n, M a b ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg M) hB).mp ((h1.trans_eq h2).trans hsum)

private lemma l2_opNorm_le_sqrt_sq_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) ≤
      Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) :=
  l2_opNorm_le_of_sq_sum_le M (Real.sqrt_nonneg _)
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).ge

private lemma l2_opNorm_fin1_eq_abs (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) = |M 0 0| := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm (l2_opNorm_le_of_sq_sum_le M (abs_nonneg _) (by simp [sq_abs])) ?_
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M 0 0

private lemma l2_opNorm_fin_one_row_ge {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (Fin 1) p ℝ) (k : p) :
    |M 0 k| ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M 0 k

private lemma continuous_fintype_sum {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp [continuous_const]) ?_
  intro a s ha ih
  simpa [Finset.sum_insert ha, Pi.add_def] using (hf a).add ih

private lemma norm_three_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ℝ) (p q r : ι) :
    ‖a • EuclideanSpace.single p (1 : ℝ) + b • EuclideanSpace.single q (1 : ℝ) +
        c • EuclideanSpace.single r (1 : ℝ)‖ ≤ |a| + |b| + |c| :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (by simp [norm_smul, PiLp.norm_single]))
    (by simp [norm_smul, PiLp.norm_single]))

private lemma div_cosh_le_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u / Real.cosh u ≤ 1 := by
  refine (div_le_one (Real.cosh_pos u)).mpr ?_
  have hexp := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, div_one] at hexp
  have hneg : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Real.cosh_eq]; nlinarith [sq_nonneg (u - 1)]

private lemma support_dirac_add_dirac {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (a b : α) :
    (Measure.dirac a + Measure.dirac b).support = ({a, b} : Set α) := by
  rw [Measure.support_add, Measure.support_dirac, Measure.support_dirac, closure_singleton,
    closure_singleton, Set.union_singleton, Set.pair_comm]

private lemma support_volume_restrict_closedBall {d : ℕ} :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.closedBall 0 1)).support =
      Metric.closedBall 0 1 := by
  apply Set.Subset.antisymm
  · intro x hx; by_contra hxnot
    have ho : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hp := (Measure.mem_support_iff_forall x).mp hx _ (ho.mem_nhds hxnot)
    rw [Measure.restrict_apply ho.measurableSet, Set.compl_inter_self, measure_empty] at hp
    exact hp.ne rfl
  · intro x hx; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVopen x hxV
    let m : ℝ := min (r / 2) (1 / 2)
    have hm_pos : 0 < m := lt_min (half_pos hr_pos) (by norm_num)
    have hx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    let z : EuclideanSpace ℝ (Fin d) := (1 - m) • x
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hm_le : m ≤ 1 / 2 := min_le_right _ _
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    have hz_V : z ∈ V := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, show z - x = (-m) • x from by
        dsimp [z]; rw [sub_smul, one_smul, neg_smul]; abel]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hm_pos.le]
      exact ((mul_le_mul_of_nonneg_left hx_le hm_pos.le).trans_eq (mul_one m)).trans_lt
        ((min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr_pos))
    exact ((Metric.isOpen_ball.inter hVopen).measure_pos volume ⟨z, hz_ball, hz_V⟩).trans_le
      ((measure_mono (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ V)
        (t := V ∩ Metric.closedBall 0 1) fun w hw ↦
          ⟨hw.2, Metric.ball_subset_closedBall hw.1⟩).trans
        ((Measure.restrict_apply hVopen.measurableSet).symm.trans_le (measure_mono hVU)))

private lemma globalStabilityIndex_le_of_pointwise {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)) × Y)}
    (hsupp : (μ.prod ν).support ⊆ S) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y, (x, y) ∈ S → pointwiseStabilityScale A θ ℓ xs x y ≤ C) :
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ ∧ globalStabilityIndex A θ ℓ xs μ ν ≤ C := by
  have hle_enn : globalStabilityIndexENN A θ ℓ xs μ ν ≤ ENNReal.ofReal C := by
    rw [globalStabilityIndexENN_def]; refine sSup_le ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact ENNReal.ofReal_le_ofReal (hbound x y (hsupp hxy))
  refine ⟨lt_of_le_of_lt hle_enn ENNReal.ofReal_lt_top, ?_⟩
  rw [globalStabilityIndex_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq (ENNReal.toReal_ofReal hC)

private lemma paramJacobian_apply_eq_fderiv_coord {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (o : Fin (A.width (Fin.last L)))
    (hd : DifferentiableAt ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ))
    (p : A.ParameterIndex) :
    paramJacobian A θ x o p =
      fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x o) (ofParameters A θ)
        (EuclideanSpace.single p 1) := by
  rw [paramJacobian_apply]
  have hproj :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ) o).hasFDerivAt
      (x := mlpEuclidean A (toParameters A (ofParameters A θ)) x)
  have hc := (hproj.comp (ofParameters A θ) hd.hasFDerivAt).fderiv
  exact (congrFun (congrArg DFunLike.coe hc) (EuclideanSpace.single p 1)).symm

private lemma hasGradientAt_half_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {grad_g : E} {η : E}
    (hg : HasGradientAt g grad_g η) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * g z ^ 2) (g η • grad_g) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hg.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, map_smul]; ring

private lemma norm_fderiv_gradient_half_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {grad_g : E → E}
    {η₀ : E} {dg : E →L[ℝ] E}
    (hg : ∀ᶠ η in 𝓝 η₀, HasGradientAt g (grad_g η) η) (hdg : HasFDerivAt grad_g dg η₀) :
    ‖fderiv ℝ (gradient (fun η ↦ (1 / 2 : ℝ) * g η ^ 2)) η₀‖ ≤
      ‖grad_g η₀‖ ^ 2 + |g η₀| * ‖dg‖ := by
  have hev : gradient (fun η ↦ (1 / 2 : ℝ) * g η ^ 2) =ᶠ[𝓝 η₀] fun η ↦ g η • grad_g η :=
    hg.mono fun _ h ↦ (hasGradientAt_half_sq h).gradient
  have hsmul : HasFDerivAt (fun η ↦ g η • grad_g η)
      ((innerSL ℝ (grad_g η₀)).smulRight (grad_g η₀) + g η₀ • dg) η₀ :=
    ((hg.self_of_nhds.hasFDerivAt).smul hdg).congr_fderiv
      (by ext v; simp [add_comm, ContinuousLinearMap.smulRight_apply])
  rw [(hsmul.congr_of_eventuallyEq hev).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : ‖((innerSL ℝ (grad_g η₀)).smulRight (grad_g η₀) + g η₀ • dg) v‖ ≤
      ‖⟪grad_g η₀, v⟫_ℝ • grad_g η₀‖ + ‖g η₀ • dg v‖ := by
    simpa [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply] using
      norm_add_le ((innerSL ℝ (grad_g η₀)).smulRight (grad_g η₀) v) ((g η₀ • dg) v)
  have h2 : ‖⟪grad_g η₀, v⟫_ℝ • grad_g η₀‖ ≤ ‖grad_g η₀‖ ^ 2 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪grad_g η₀, v⟫_ℝ| * ‖grad_g η₀‖ ≤ (‖grad_g η₀‖ * ‖v‖) * ‖grad_g η₀‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖grad_g η₀‖ ^ 2 * ‖v‖ := by ring
  have h3 : ‖g η₀ • dg v‖ ≤ |g η₀| * ‖dg‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (dg.le_opNorm v) (abs_nonneg _)
  linarith

private lemma not_differentiableAt_zero_of_pos_neg {f : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → f t = t) (hneg : ∀ t : ℝ, t < 0 → f t = 0) :
    ¬ DifferentiableAt ℝ f 0 := fun hdiff ↦ by
  have : (𝓝[<] (0 : ℝ)).NeBot := nhdsLT_neBot 0
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have hf0 : f 0 = 0 := tendsto_nhds_unique
    (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_nhdsWithin_congr (fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦ (hneg t ht).symm)
      tendsto_const_nhds)
  have hr : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nhdsWithin_congr (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ by
      rw [hpos t ht, hf0, sub_zero, div_self ht.ne']) tendsto_const_nhds
  have hl : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[<] 0) (𝓝 0) :=
    tendsto_nhdsWithin_congr (fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦ by
      rw [hneg t ht, hf0, sub_zero, zero_div]) tendsto_const_nhds
  have h1 := tendsto_nhds_unique (by
    simpa [slope, vadd_eq_add, add_zero, div_eq_inv_mul] using
      hdiff.hasDerivAt.tendsto_slope_zero_right) hr
  have h0 := tendsto_nhds_unique (by
    simpa [slope, vadd_eq_add, add_zero, div_eq_inv_mul] using
      hdiff.hasDerivAt.tendsto_slope_zero_left) hl
  linarith

/-! ### 1. Non-convex `supp μ` forward Lipschitz failure -/

/-- Depth-2 `1 → 1 → 1` `tanh` MLP specification. -/
noncomputable abbrev tanh1DSpec : MLPSpec ℝ 2 where
  width _ := 1
  activation _ := Real.tanh

/-- Steep depth-2 `tanh` parameters `W₁ = [[1 / r^2]], b₁ = 0, W₂ = [[1]], b₂ = 0`. -/
noncomputable def steepTanhParams (r : ℝ) : tanh1DSpec.Parameters :=
  fun i ↦ match i with | ⟨0, _⟩ => (Matrix.of fun _ _ ↦ 1 / r ^ 2, 0) | ⟨1, _⟩ => (1, 0)

/-- Symmetric non-convex two-point measure `dirac (-r) + dirac r` on `ℝ`. -/
noncomputable def twoPointMeasure (r : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.dirac (WithLp.toLp 2 ![-r]) + Measure.dirac (WithLp.toLp 2 ![r])

/-- Single-point sample `![r]` on `ℝ`. -/
noncomputable def zeroSample1D (r : ℝ) : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![r]]

private noncomputable abbrev tW1 : tanh1DSpec.ParameterIndex := ⟨0, .inl (0, 0)⟩
private noncomputable abbrev tB1 : tanh1DSpec.ParameterIndex := ⟨0, .inr 0⟩
private noncomputable abbrev tW2 : tanh1DSpec.ParameterIndex := ⟨1, .inl (0, 0)⟩
private noncomputable abbrev tB2 : tanh1DSpec.ParameterIndex := ⟨1, .inr 0⟩

private lemma sum_tanh1D_params (f : tanh1DSpec.ParameterIndex → ℝ) :
    ∑ p, f p = f tW1 + f tB1 + f tW2 + f tB2 := by
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]; ring

private lemma mlpEuclidean_tanh1D_toParameters (η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η) x 0 =
      η tW2 * Real.tanh (η tW1 * x 0 + η tB1) + η tB2 := by
  rw [mlpEuclidean_succ]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, toParameters_apply_fst, toParameters_apply_snd]
  have h1 : evalPrefixEuclidean tanh1DSpec (toParameters tanh1DSpec η) (Fin.last 1).castSucc x 0 =
      Real.tanh (η tW1 * x 0 + η tB1) := by
    change evalPrefixEuclidean tanh1DSpec (toParameters tanh1DSpec η) (Fin.succ 0) x 0 = _
    rw [evalPrefixEuclidean_succ, PiLp.toLp_apply,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, MLPSpec.layerActivation_castSucc]
    simp [preActivation_apply, Matrix.mulVec, dotProduct]
  rw [h1]; rfl

private noncomputable def tanh1DGradVec (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex) :
    EuclideanSpace ℝ tanh1DSpec.ParameterIndex :=
  let u := η tW1 * x 0 + η tB1
  (η tW2 * x 0 * (Real.cosh u)⁻¹ ^ 2) • EuclideanSpace.single tW1 1 +
    (η tW2 * (Real.cosh u)⁻¹ ^ 2) • EuclideanSpace.single tB1 1 +
    Real.tanh u • EuclideanSpace.single tW2 1 + EuclideanSpace.single tB2 1

private lemma hasGradientAt_tanh1D (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex) :
    HasGradientAt (fun η' ↦ mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η') x 0)
      (tanh1DGradVec x η) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : tanh1DSpec.ParameterIndex ↦ ℝ) p
  have hu : HasFDerivAt (fun η' ↦ η' tW1 * x 0 + η' tB1) (x 0 • π tW1 + π tB1) η :=
    (((π tW1).hasFDerivAt.const_mul (x 0)).add (π tB1).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun η' ↦ by simp only [Pi.add_apply, π, PiLp.proj_apply]; ring)
  have hadd := ((π tW2).hasFDerivAt.mul
    ((Real.hasDerivAt_tanh (η tW1 * x 0 + η tB1)).comp_hasFDerivAt η hu)).add (π tB2).hasFDerivAt
  refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun η' ↦ by
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, π, PiLp.proj_apply,
      mlpEuclidean_tanh1D_toParameters])).congr_fderiv ?_
  ext v; simp only [InnerProductSpace.toDual_apply_apply, Function.comp_apply, tanh1DGradVec,
    add_apply, smul_apply, smul_eq_mul, π, PiLp.proj_apply, one_div, inv_pow]
  rw [PiLp.inner_apply, sum_tanh1D_params]
  have hdisj : tW1 ≠ tB1 ∧ tW1 ≠ tW2 ∧ tW1 ≠ tB2 ∧ tB1 ≠ tW2 ∧ tB1 ≠ tB2 ∧ tW2 ≠ tB2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h
  simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, hdisj, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm, hdisj.2.2.2.1.symm,
    hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  ring

private lemma steepTanh_param_hess_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : |x 0| = r) :
    (open scoped Matrix.Norms.L2Operator in
        ‖paramJacobian tanh1DSpec (steepTanhParams r) x‖) ≤ 2 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖lossHessian tanh1DSpec (steepTanhParams r) quadLoss1D x 0‖) ≤ 16 := by
  let η₀ := ofParameters tanh1DSpec (steepTanhParams r)
  let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : tanh1DSpec.ParameterIndex ↦ ℝ) p
  let u := fun η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦ η tW1 * x 0 + η tB1
  let du : EuclideanSpace ℝ tanh1DSpec.ParameterIndex →L[ℝ] ℝ := x 0 • π tW1 + π tB1
  have hu : ∀ η, HasFDerivAt u du η := fun η ↦
    (((π tW1).hasFDerivAt.const_mul (x 0)).add (π tB1).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun η' ↦ by simp only [u, Pi.add_apply, π, PiLp.proj_apply]; ring)
  have hdisj : tW1 ≠ tB1 ∧ tW1 ≠ tW2 ∧ tW1 ≠ tB2 ∧ tB1 ≠ tW2 ∧ tB1 ≠ tB2 ∧ tW2 ≠ tB2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h
  have hinv_le1 : (Real.cosh (u η₀))⁻¹ ^ 2 ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (Real.one_le_cosh (u η₀))
    nlinarith [inv_nonneg.mpr (Real.cosh_pos (u η₀)).le]
  have hw2_eq : η₀ tW2 = 1 := by simp [η₀, steepTanhParams]
  have hb2_eq : η₀ tB2 = 0 := by simp [η₀, steepTanhParams]
  have hx_le : |x 0| ≤ 1 := hx ▸ hr1
  have hgrad_norm : ‖tanh1DGradVec x η₀‖ ^ 2 ≤ 4 := by
    have h4 : ‖tanh1DGradVec x η₀‖ ^ 2 = (η₀ tW2 * x 0 * (Real.cosh (u η₀))⁻¹ ^ 2) ^ 2 +
        (η₀ tW2 * (Real.cosh (u η₀))⁻¹ ^ 2) ^ 2 + Real.tanh (u η₀) ^ 2 + 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sum_tanh1D_params]
      simp only [inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq,
        Fin.isValue, tanh1DGradVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, hdisj, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm,
        hdisj.2.2.2.1.symm, hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm, ↓reduceIte, mul_zero,
        add_zero, zero_add, mul_one, hw2_eq, abs_one, sq_abs, u]
    rw [h4, hw2_eq, one_mul, one_mul]
    have hsq1 : (x 0 * (Real.cosh (u η₀))⁻¹ ^ 2) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr <| by
      rw [abs_mul, hx, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hinv_le1 hr0.le).trans (by linarith)
    have hsq2 : ((Real.cosh (u η₀))⁻¹ ^ 2) ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_nonneg (sq_nonneg _)]; exact hinv_le1)
    have hsq3 : Real.tanh (u η₀) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
      (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩)
    linarith
  have hpj : (open scoped Matrix.Norms.L2Operator in
      ‖paramJacobian tanh1DSpec (steepTanhParams r) x‖) ≤ 2 := by
    refine l2_opNorm_le_of_sq_sum_le _ (by norm_num) ?_
    rw [Fin.sum_univ_one, sum_tanh1D_params]
    have hd := (contDiff_mlpEuclidean_param tanh1DSpec (n := 1)
      (fun _ ↦ Real.contDiff_tanh) x).differentiable one_ne_zero
      (ofParameters tanh1DSpec (steepTanhParams r))
    have hp (p) : paramJacobian tanh1DSpec (steepTanhParams r) x 0 p = tanh1DGradVec x η₀ p := by
      rw [paramJacobian_apply_eq_fderiv_coord _ _ _ _ hd,
        (hasGradientAt_tanh1D x η₀).hasFDerivAt.fderiv]
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply]
    rw [hp tW1, hp tB1, hp tW2, hp tB2]
    have h4' : (tanh1DGradVec x η₀ tW1) ^ 2 + (tanh1DGradVec x η₀ tB1) ^ 2 +
        (tanh1DGradVec x η₀ tW2) ^ 2 + (tanh1DGradVec x η₀ tB2) ^ 2 = ‖tanh1DGradVec x η₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sum_tanh1D_params]; simp [sq]
    rw [h4']; linarith
  have hcosh_inv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Real.cosh s)⁻¹ ^ 2)
      (-2 * Real.tanh t / Real.cosh t ^ 2) t := fun t ↦ by
    refine (((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').pow 2).congr_deriv ?_
    have hc := (Real.cosh_pos t).ne'
    simp [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
  let sech2 := fun η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦ (Real.cosh (u η))⁻¹ ^ 2
  have hsech2 : HasFDerivAt sech2 ((-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2) • du) η₀ :=
    (hcosh_inv (u η₀)).comp_hasFDerivAt η₀ (hu η₀)
  let dc1 := (x 0 * η₀ tW2) • ((-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2) • du) +
    sech2 η₀ • (x 0 • π tW2)
  let dc2 := η₀ tW2 • ((-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2) • du) + sech2 η₀ • π tW2
  let dc3 := (1 / Real.cosh (u η₀) ^ 2) • du
  let dg := dc1.smulRight (EuclideanSpace.single tW1 (1 : ℝ)) +
    dc2.smulRight (EuclideanSpace.single tB1 (1 : ℝ)) +
    dc3.smulRight (EuclideanSpace.single tW2 (1 : ℝ))
  have hdg : HasFDerivAt (tanh1DGradVec x) dg η₀ := by
    have h1 := (((π tW2).hasFDerivAt.const_mul (x 0)).mul hsech2).smul_const
      (EuclideanSpace.single tW1 (1 : ℝ))
    have h2 := ((π tW2).hasFDerivAt.mul hsech2).smul_const (EuclideanSpace.single tB1 (1 : ℝ))
    have h3 := ((Real.hasDerivAt_tanh (u η₀)).comp_hasFDerivAt η₀ (hu η₀)).smul_const
      (EuclideanSpace.single tW2 (1 : ℝ))
    refine (((h1.add h2).add h3).add_const
        (EuclideanSpace.single tB2 (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ ?_)
    ext p; simp only [tanh1DGradVec, Pi.add_apply, Pi.mul_apply, Function.comp_apply, sech2, π,
      PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
    ring
  have hdg_le : ‖dg‖ ≤ 12 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv1 : |v tW1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v tW1
    have hvb : |v tB1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v tB1
    have hv2 : |v tW2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v tW2
    have hdu_v : |du v| ≤ 2 * ‖v‖ := by
      change |x 0 * v tW1 + v tB1| ≤ 2 * ‖v‖
      calc _ ≤ |x 0| * |v tW1| + |v tB1| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ 1 * ‖v‖ + ‖v‖ := by gcongr
        _ = 2 * ‖v‖ := by ring
    have hcoef : |-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2| ≤ 2 := by
      have ht : |Real.tanh (u η₀)| ≤ 1 :=
        abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos (Real.cosh_pos _))]
      exact (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos _))).mpr
        (by nlinarith [Real.one_le_cosh (u η₀)])
    have hsech_abs : |sech2 η₀| ≤ 1 := by
      dsimp [sech2]; rw [abs_of_nonneg (sq_nonneg _)]; exact hinv_le1
    have hdc1 : |dc1 v| ≤ 5 * ‖v‖ := by
      change |x 0 * η₀ tW2 * (-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2 * du v) +
        sech2 η₀ * (x 0 * v tW2)| ≤ 5 * ‖v‖
      rw [hw2_eq, mul_one]
      calc _ ≤ |x 0| * (|-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2| * |du v|) +
              |sech2 η₀| * (|x 0| * |v tW2|) :=
            (abs_add_le _ _).trans (by simp only [abs_mul, le_rfl])
        _ ≤ 1 * (2 * (2 * ‖v‖)) + 1 * (1 * ‖v‖) := by gcongr
        _ = 5 * ‖v‖ := by ring
    have hdc2 : |dc2 v| ≤ 5 * ‖v‖ := by
      change |η₀ tW2 * (-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2 * du v) +
        sech2 η₀ * v tW2| ≤ 5 * ‖v‖
      rw [hw2_eq, one_mul]
      calc _ ≤ |-2 * Real.tanh (u η₀) / Real.cosh (u η₀) ^ 2| * |du v| + |sech2 η₀| * |v tW2| :=
            (abs_add_le _ _).trans (by simp only [abs_mul, le_rfl])
        _ ≤ 2 * (2 * ‖v‖) + 1 * ‖v‖ := by gcongr
        _ = 5 * ‖v‖ := by ring
    have hdc3 : |dc3 v| ≤ 2 * ‖v‖ := by
      change |(1 / Real.cosh (u η₀) ^ 2) * du v| ≤ 2 * ‖v‖
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hinv2 : 1 / Real.cosh (u η₀) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh (u η₀)])
      calc (1 / Real.cosh (u η₀) ^ 2) * |du v| ≤ 1 * (2 * ‖v‖) := by gcongr
        _ = 2 * ‖v‖ := one_mul _
    exact (norm_three_single_le (dc1 v) (dc2 v) (dc3 v) tW1 tB1 tW2).trans (by linarith)
  have hev_loss : exampleLossParam tanh1DSpec quadLoss1D x 0 =
      fun η ↦ (1 / 2 : ℝ) * (mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η) x 0) ^ 2 := by
    ext η; rw [exampleLossParam_def, quadLoss1D_eq, sub_zero, PiLp.norm_eq_of_L2]
    simp [Real.sq_sqrt (sq_nonneg _)]
  have hhess : (open scoped Matrix.Norms.L2Operator in
      ‖lossHessian tanh1DSpec (steepTanhParams r) quadLoss1D x 0‖) ≤ 16 := by
    rw [l2_opNorm_lossHessian, hev_loss]
    have hb := norm_fderiv_gradient_half_sq_le (Eventually.of_forall (hasGradientAt_tanh1D x)) hdg
    have hg0 : |mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η₀) x 0| ≤ 1 := by
      rw [mlpEuclidean_tanh1D_toParameters, hw2_eq, hb2_eq, one_mul, add_zero]
      exact abs_le.mpr ⟨(Real.neg_one_lt_tanh (u η₀)).le, (Real.tanh_lt_one (u η₀)).le⟩
    linarith [mul_le_mul hg0 hdg_le (norm_nonneg _) zero_le_one]
  exact ⟨hpj, hhess⟩

private lemma steepTanh_globalStabilityIndex_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    globalStabilityIndexENN tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) < ⊤ ∧
      1 ≤ globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) ∧
      globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) ≤ 4 := by
  let μ := twoPointMeasure r
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hsupp_sub : (μ.prod ν).support ⊆
      ({WithLp.toLp 2 ![-r], WithLp.toLp 2 ![r]} : Set _) ×ˢ ({0} : Set _) := by
    rw [support_prod_eq_of_sfinite μ ν, show μ = twoPointMeasure r from rfl, twoPointMeasure,
      support_dirac_add_dirac, Measure.support_dirac, closure_singleton]
  have hpt : ∀ x y, x ∈ ({WithLp.toLp 2 ![-r], WithLp.toLp 2 ![r]} : Set _) → y ∈ ({0} : Set _) →
      pointwiseStabilityScale tanh1DSpec (steepTanhParams r)
        quadLoss1D (zeroSample1D r) x y ≤ 4 := by
    intro x y hx hy; have hy0 : y = 0 := by simpa using hy
    subst hy0
    have hx_abs : |x 0| = r := by rcases hx with rfl | rfl <;> simp [abs_of_pos hr0]
    have hx_cosh : Real.cosh ((1 / r ^ 2) * x 0) = Real.cosh (1 / r) := by
      rcases hx with rfl | rfl <;> simp only [Matrix.cons_val_zero]
      · rw [mul_neg, Real.cosh_neg]; congr 1; field_simp [hr0.ne']
      · congr 1; field_simp [hr0.ne']
    have hJac : (open scoped Matrix.Norms.L2Operator in
        ‖inputJacobian tanh1DSpec (steepTanhParams r) x‖) ≤ 4 := by
      have hprod : productJacobian tanh1DSpec (steepTanhParams r) x =
          (steepTanhParams r (Fin.last 1)).1 *
            (layerDerivDiag tanh1DSpec (steepTanhParams r) x (0 : Fin 2) *
              (steepTanhParams r (0 : Fin 2)).1) := by
        calc productJacobian tanh1DSpec (steepTanhParams r) x
            = (steepTanhParams r (Fin.last 1)).1 *
                prefixProductJacobian tanh1DSpec (steepTanhParams r) x (0 : Fin 2).succ :=
              productJacobian_succ tanh1DSpec (steepTanhParams r) x
          _ = (steepTanhParams r (Fin.last 1)).1 *
                (layerDerivDiag tanh1DSpec (steepTanhParams r) x (0 : Fin 2) *
                  (steepTanhParams r (0 : Fin 2)).1) := by
              rw [prefixProductJacobian_succ, Fin.castSucc_zero, prefixProductJacobian_zero,
                Matrix.mul_one]
      rw [l2_opNorm_fin1_eq_abs, inputJacobian_eq_productJacobian_of_differentiableAt _ _ _
        (fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt), hprod]
      suffices h_eq :
          |((steepTanhParams r (Fin.last 1)).1 *
            (layerDerivDiag tanh1DSpec (steepTanhParams r) x (0 : Fin 2) *
              (steepTanhParams r (0 : Fin 2)).1)) 0 0| =
          |deriv (tanh1DSpec.layerActivation 0)
            (((Matrix.of fun _ _ ↦ (r ^ 2)⁻¹) *ᵥ x.ofLp) 0)| * (r ^ 2)⁻¹ by
        rw [h_eq,
          show tanh1DSpec.layerActivation 0 = Real.tanh from
            MLPSpec.layerActivation_of_lt tanh1DSpec 0 (by decide),
          show ((Matrix.of fun _ _ ↦ (r ^ 2)⁻¹) *ᵥ x.ofLp) 0 = (1 / r ^ 2) * x 0 by
            simp [Matrix.mulVec, dotProduct, one_div],
          Real.deriv_tanh, hx_cosh]
        have hdiv := pow_le_pow_left₀ (by positivity) (div_cosh_le_one_of_nonneg (by positivity :
          0 ≤ 1 / r)) 2
        have heq : |1 / Real.cosh (1 / r) ^ 2| * (r ^ 2)⁻¹ =
            ((1 / r) / Real.cosh (1 / r)) ^ 2 := by
          rw [abs_of_pos (by positivity)]; ring
        rw [heq]; linarith
      simp [steepTanhParams, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    obtain ⟨hPJac, hHess_n⟩ := steepTanh_param_hess_le hr0 hr1 hx_abs
    have hNtk : Real.sqrt (symmMaxEigenvalue
        (ntkGram tanh1DSpec (steepTanhParams r) (zeroSample1D r))) ≤ 2 := by
      rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef _ _ _)]
      have hle := l2_opNorm_ntkGram_le_card_mul_sq_of_width_one tanh1DSpec (steepTanhParams r)
        (zeroSample1D r) rfl (B := 2) fun i ↦ by
          fin_cases i
          exact (steepTanh_param_hess_le hr0 hr1 (by simp [zeroSample1D, abs_of_pos hr0])).1
      simp only [Nat.cast_one, one_mul] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    have hHess : Real.sqrt (symmMaxEigenvalue
        (lossHessian tanh1DSpec (steepTanhParams r) quadLoss1D x 0)) ≤ 4 :=
      (Real.sqrt_le_sqrt ((symmMaxEigenvalue_le_l2_opNorm _).trans hHess_n)).trans_eq
        (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [pointwiseStabilityScale_def]
    exact max_le (max_le hJac (hPJac.trans (by norm_num)))
      (max_le (hNtk.trans (by norm_num)) hHess)
  obtain ⟨hfin, hle4⟩ := globalStabilityIndex_le_of_pointwise tanh1DSpec (steepTanhParams r)
    quadLoss1D (zeroSample1D r) hsupp_sub (by norm_num) (fun x y h ↦ hpt x y h.1 h.2)
  have hmem : (WithLp.toLp 2 ![r], (0 : EuclideanSpace ℝ (Fin 1))) ∈ (μ.prod ν).support := by
    rw [support_prod_eq_of_sfinite μ ν, show μ = twoPointMeasure r from rfl, twoPointMeasure,
      support_dirac_add_dirac, Measure.support_dirac, closure_singleton]
    exact ⟨by simp, by simp⟩
  have hge1 : 1 ≤ globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
      (twoPointMeasure r) (Measure.dirac 0) := by
    have hp := paramJacobian_norm_le_globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D
      (zeroSample1D r) hfin hmem
    have hd := (contDiff_mlpEuclidean_param tanh1DSpec (n := 1)
      (fun _ ↦ Real.contDiff_tanh) (WithLp.toLp 2 ![r])).differentiable one_ne_zero
      (ofParameters tanh1DSpec (steepTanhParams r))
    have hentry : paramJacobian tanh1DSpec (steepTanhParams r) (WithLp.toLp 2 ![r]) 0 tB2 = 1 := by
      rw [paramJacobian_apply_eq_fderiv_coord _ _ _ _ hd,
        (hasGradientAt_tanh1D (WithLp.toLp 2 ![r]) _).hasFDerivAt.fderiv]
      simp [InnerProductSpace.toDual_apply_apply, tanh1DGradVec, PiLp.inner_apply,
        PiLp.single_apply]
    have hrow := l2_opNorm_fin_one_row_ge
      (paramJacobian tanh1DSpec (steepTanhParams r) (WithLp.toLp 2 ![r])) tB2
    rw [hentry, abs_one] at hrow
    exact hrow.trans hp
  exact ⟨hfin, hge1, hle4⟩

/-- Non-convex bounded-support counterexample to forward Lipschitz stability under bounded
`\mathfrak{S}`. -/
theorem thm_unified_matrix_stability_nonconvex_forward_counterexample :
    (∀ j t, |deriv (tanh1DSpec.activation j) t| ≤ 1) ∧
    (∀ r : ℝ, 0 < r → Bornology.IsBounded (twoPointMeasure r).support ∧
      ¬ Convex ℝ (twoPointMeasure r).support) ∧
    (∀ r ∈ Set.Ioc (0 : ℝ) 1,
      globalStabilityIndexENN tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) < ⊤ ∧
      1 ≤ globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) ∧
      globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) ≤ 4) ∧
    (∀ C₁ : ℝ, ∃ r ∈ Set.Ioc (0 : ℝ) 1,
      ∃ x ∈ (twoPointMeasure r).support, ∃ x' ∈ (twoPointMeasure r).support,
        C₁ * globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
          (twoPointMeasure r) (Measure.dirac 0) * ‖x - x'‖ <
        ‖mlpEuclidean tanh1DSpec (steepTanhParams r) x -
          mlpEuclidean tanh1DSpec (steepTanhParams r) x'‖) := by
  refine ⟨fun _ t ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ steepTanh_globalStabilityIndex_bounds hr.1 hr.2,
    fun C₁ ↦ ?_⟩
  · rw [show tanh1DSpec.activation _ = Real.tanh from rfl, Real.deriv_tanh,
      abs_of_nonneg (by positivity), one_div, inv_le_one_iff₀]
    exact Or.inr (by nlinarith [Real.one_le_cosh t])
  · rw [twoPointMeasure, support_dirac_add_dirac]
    refine ⟨(Set.toFinite _).isBounded, fun hconv ↦ ?_⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        ({WithLp.toLp 2 ![-r], WithLp.toLp 2 ![r]} : Set _) := by
      have hmid := hconv (by simp : WithLp.toLp 2 ![-r] ∈ _) (by simp : WithLp.toLp 2 ![r] ∈ _)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hmid using 1; ext i; fin_cases i; simp
    rcases h0 with h0 | h0 <;> have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0 <;>
      simp at h00 <;> linarith
  · have htanh1 : 0 < Real.tanh 1 := by simpa using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1)
    let r : ℝ := min 1 (Real.tanh 1 / (8 * (|C₁| + 1)))
    have hr0 : 0 < r := lt_min zero_lt_one (div_pos htanh1 (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
    let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-r]
    refine ⟨r, ⟨hr0, hr1⟩, x, by rw [twoPointMeasure, support_dirac_add_dirac]; simp [x],
      x', by rw [twoPointMeasure, support_dirac_add_dirac]; simp [x'], ?_⟩
    have hS_le := (steepTanh_globalStabilityIndex_bounds hr0 hr1).2.2
    have hS_nn := globalStabilityIndex_nonneg tanh1DSpec (steepTanhParams r) quadLoss1D
      (zeroSample1D r) (twoPointMeasure r) (Measure.dirac 0)
    have hdx : ‖x - x'‖ = 2 * r := by
      rw [PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, x, x', Matrix.cons_val_zero, sub_neg_eq_add,
        ← two_mul, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : 0 ≤ 2 * r)]
    have hfx : mlpEuclidean tanh1DSpec (steepTanhParams r) x 0 = Real.tanh (1 / r) := by
      have h := mlpEuclidean_tanh1D_toParameters (ofParameters tanh1DSpec (steepTanhParams r)) x
      rw [toParameters_ofParameters] at h
      rw [h]; simp only [ofParameters_apply_inl, ofParameters_apply_inr, steepTanhParams,
        Matrix.one_apply, ↓reduceIte, one_mul, Pi.zero_apply, add_zero, Matrix.of_apply, x,
        Matrix.cons_val_zero]
      congr 1; field_simp [hr0.ne']
    have hfx' : mlpEuclidean tanh1DSpec (steepTanhParams r) x' 0 = -Real.tanh (1 / r) := by
      have h := mlpEuclidean_tanh1D_toParameters (ofParameters tanh1DSpec (steepTanhParams r)) x'
      rw [toParameters_ofParameters] at h
      rw [h]; simp only [ofParameters_apply_inl, ofParameters_apply_inr, steepTanhParams,
        Matrix.one_apply, ↓reduceIte, one_mul, Pi.zero_apply, add_zero, Matrix.of_apply, x',
        Matrix.cons_val_zero, mul_neg, Real.tanh_neg]
      congr 2; field_simp [hr0.ne']
    have hdy : ‖mlpEuclidean tanh1DSpec (steepTanhParams r) x -
        mlpEuclidean tanh1DSpec (steepTanhParams r) x'‖ = 2 * Real.tanh (1 / r) := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, hfx, hfx', sub_neg_eq_add,
        ← two_mul, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (mul_nonneg zero_le_two
          (Real.tanh_nonneg (by positivity)))]
    have hmono : Real.tanh 1 ≤ Real.tanh (1 / r) :=
      Real.tanh_strictMono.monotone ((one_le_div hr0).mpr hr1)
    have hCS : C₁ * globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) ≤ |C₁| * 4 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) hS_nn).trans
        (mul_le_mul_of_nonneg_left hS_le (abs_nonneg C₁))
    have hmul : C₁ * globalStabilityIndex tanh1DSpec (steepTanhParams r) quadLoss1D (zeroSample1D r)
        (twoPointMeasure r) (Measure.dirac 0) * ‖x - x'‖ ≤ |C₁| * 4 * (2 * r) := by
      rw [hdx]; exact mul_le_mul_of_nonneg_right hCS (by linarith)
    have h8 : 8 * (|C₁| + 1) * r ≤ Real.tanh 1 := by
      calc 8 * (|C₁| + 1) * r ≤ 8 * (|C₁| + 1) * (Real.tanh 1 / (8 * (|C₁| + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = Real.tanh 1 := mul_div_cancel₀ _ (by positivity)
    linarith

/-! ### 2. Attribution Lipschitz failures on convex `[-1, 1]` -/

/-- Depth-2 `1 → 1 → 1` ReLU MLP specification. -/
abbrev reluSpec : MLPSpec ℝ 2 where
  width _ := 1
  activation _ t := max 0 t

/-- Unit-weight zero-bias parameters for `reluSpec`. -/
def reluParams : reluSpec.Parameters := fun _ ↦ (1, 0)

private abbrev rW1 : reluSpec.ParameterIndex := ⟨0, .inl (0, 0)⟩
private abbrev rB1 : reluSpec.ParameterIndex := ⟨0, .inr 0⟩
private abbrev rW2 : reluSpec.ParameterIndex := ⟨1, .inl (0, 0)⟩
private abbrev rB2 : reluSpec.ParameterIndex := ⟨1, .inr 0⟩

private lemma sum_relu_params (f : reluSpec.ParameterIndex → ℝ) :
    ∑ p, f p = f rW1 + f rB1 + f rW2 + f rB2 := by
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]; ring

private lemma mlpEuclidean_relu_toParameters (η : EuclideanSpace ℝ reluSpec.ParameterIndex)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean reluSpec (toParameters reluSpec η) x 0 =
      η rW2 * max 0 (η rW1 * x 0 + η rB1) + η rB2 := by
  rw [mlpEuclidean_succ]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, toParameters_apply_fst, toParameters_apply_snd]
  have h1 : evalPrefixEuclidean reluSpec (toParameters reluSpec η) (Fin.last 1).castSucc x 0 =
      max 0 (η rW1 * x 0 + η rB1) := by
    change evalPrefixEuclidean reluSpec (toParameters reluSpec η) (Fin.succ 0) x 0 = _
    rw [evalPrefixEuclidean_succ, PiLp.toLp_apply,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, MLPSpec.layerActivation_castSucc]
    simp [preActivation_apply, Matrix.mulVec, dotProduct]
  rw [h1]; rfl

private lemma mlpEuclidean_reluParams (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean reluSpec reluParams x 0 = max 0 (x 0) := by
  have h := mlpEuclidean_relu_toParameters (ofParameters reluSpec reluParams) x
  rw [toParameters_ofParameters] at h; simpa [reluParams] using h

private lemma relu_inputJacobian_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    DifferentiableAt ℝ (mlpEuclidean reluSpec reluParams) x ∧
      inputJacobian reluSpec reluParams x = 1 := by
  have hev : mlpEuclidean reluSpec reluParams =ᶠ[𝓝 x] id :=
    Eventually.mono ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).mem_nhds
      hx) fun z (hz : 0 < z 0) ↦ by
        ext o; fin_cases o
        change (mlpEuclidean reluSpec reluParams z) 0 = z 0
        rw [mlpEuclidean_reluParams, max_eq_right hz.le]
  have hf := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hev
  exact ⟨hf.differentiableAt, by
    ext i j; fin_cases i; fin_cases j; rw [inputJacobian_apply, hf.fderiv]; simp⟩

private lemma relu_inputJacobian_neg {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 < 0) :
    DifferentiableAt ℝ (mlpEuclidean reluSpec reluParams) x ∧
      inputJacobian reluSpec reluParams x = 0 := by
  have hev : mlpEuclidean reluSpec reluParams =ᶠ[𝓝 x] 0 :=
    Eventually.mono ((isOpen_lt (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const).mem_nhds
      hx) fun z (hz : z 0 < 0) ↦ by
        ext o; fin_cases o
        change (mlpEuclidean reluSpec reluParams z) 0 = 0
        rw [mlpEuclidean_reluParams, max_eq_left hz.le]
  have hf := (hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 1)) x).congr_of_eventuallyEq hev
  exact ⟨hf.differentiableAt, by
    ext i j; fin_cases i; fin_cases j; rw [inputJacobian_apply, hf.fderiv]; simp⟩

private lemma relu_inputJacobian_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 0) :
    inputJacobian reluSpec reluParams x = 0 := by
  have hnd : ¬ DifferentiableAt ℝ (mlpEuclidean reluSpec reluParams) x := fun hdiff ↦ by
    have hx0 : x = 0 := by ext i; fin_cases i; exact hx
    subst hx0
    have hl : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hd0 : HasFDerivAt (mlpEuclidean reluSpec reluParams)
        (fderiv ℝ (mlpEuclidean reluSpec reluParams) 0)
        ((0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    have hc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt 0
      (hd0.comp_hasDerivAt 0 hl)
    have hmax : (fun t : ℝ ↦ (mlpEuclidean reluSpec reluParams
        (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0) = fun t ↦ max 0 t := by
      ext t
      rw [mlpEuclidean_reluParams]; simp
    exact not_differentiableAt_zero_of_pos_neg (fun t ht ↦ max_eq_right ht.le)
      (fun t ht ↦ max_eq_left ht.le) (hmax ▸ hc.differentiableAt)
  ext i j; fin_cases i; fin_cases j
  rw [inputJacobian_apply, fderiv_zero_of_not_differentiableAt hnd]; simp

private lemma relu_param_pos_bounds {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) :
    (open scoped Matrix.Norms.L2Operator in ‖paramJacobian reluSpec reluParams x‖) ≤ 2 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖lossHessian reluSpec reluParams quadLoss1D x 0‖) ≤ 8 := by
  let η₀ := ofParameters reluSpec reluParams
  let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : reluSpec.ParameterIndex ↦ ℝ) p
  let g : EuclideanSpace ℝ reluSpec.ParameterIndex → ℝ :=
    fun η ↦ η rW2 * (η rW1 * x 0 + η rB1) + η rB2
  let grad_g : EuclideanSpace ℝ reluSpec.ParameterIndex →
      EuclideanSpace ℝ reluSpec.ParameterIndex := fun η ↦
    (η rW2 * x 0) • EuclideanSpace.single rW1 1 + η rW2 • EuclideanSpace.single rB1 1 +
      (η rW1 * x 0 + η rB1) • EuclideanSpace.single rW2 1 + EuclideanSpace.single rB2 1
  have hopen : IsOpen {η : EuclideanSpace ℝ reluSpec.ParameterIndex | 0 < η rW1 * x 0 + η rB1} :=
    isOpen_lt continuous_const (((π rW1).continuous.mul continuous_const).add (π rB1).continuous)
  have hmem : η₀ ∈ {η : EuclideanSpace ℝ reluSpec.ParameterIndex | 0 < η rW1 * x 0 + η rB1} := by
    simpa [η₀, reluParams] using hx0
  have hdisj : rW1 ≠ rB1 ∧ rW1 ≠ rW2 ∧ rW1 ≠ rB2 ∧ rB1 ≠ rW2 ∧ rB1 ≠ rB2 ∧ rW2 ≠ rB2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h
  have hgrad_g : ∀ η, HasGradientAt g (grad_g η) η := fun η ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun η' : EuclideanSpace ℝ reluSpec.ParameterIndex ↦
        η' rW1 * x 0 + η' rB1) (x 0 • π rW1 + π rB1) η :=
      (((π rW1).hasFDerivAt.const_mul (x 0)).add (π rB1).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun η' ↦ by simp only [Pi.add_apply, π, PiLp.proj_apply]; ring)
    refine (((π rW2).hasFDerivAt.mul hlin).add (π rB2).hasFDerivAt).congr_fderiv ?_
    ext v; simp only [InnerProductSpace.toDual_apply_apply, grad_g, add_apply, smul_apply,
      smul_eq_mul, π, PiLp.proj_apply]
    rw [PiLp.inner_apply, sum_relu_params]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, hdisj, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm,
      hdisj.2.2.2.1.symm, hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm, ↓reduceIte, mul_zero,
      add_zero, zero_add, mul_one]; ring
  have hev_m : (fun η ↦ mlpEuclidean reluSpec (toParameters reluSpec η) x) =ᶠ[𝓝 η₀]
      fun η ↦ WithLp.toLp 2 (fun _ ↦ g η) :=
    Eventually.mono (hopen.mem_nhds hmem) fun η (hη : 0 < η rW1 * x 0 + η rB1) ↦ by
      ext o; fin_cases o
      change (mlpEuclidean reluSpec (toParameters reluSpec η) x) 0 = g η
      rw [mlpEuclidean_relu_toParameters, max_eq_right hη.le]
  have hd_m := (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦
    ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp η₀ (hasFDerivAt_pi.mpr fun _ ↦
      (hgrad_g η₀).hasFDerivAt)).differentiableAt).congr_of_eventuallyEq hev_m
  have hpj : (open scoped Matrix.Norms.L2Operator in
      ‖paramJacobian reluSpec reluParams x‖) ≤ 2 := by
    refine l2_opNorm_le_of_sq_sum_le _ (by norm_num) ?_
    rw [Fin.sum_univ_one, sum_relu_params]
    have hev0 : (fun η ↦ mlpEuclidean reluSpec (toParameters reluSpec η) x 0) =ᶠ[𝓝 η₀] g :=
      Eventually.mono hev_m fun _ h ↦ congrArg (· 0) h
    have hp (p) : paramJacobian reluSpec reluParams x 0 p = grad_g η₀ p := by
      rw [paramJacobian_apply_eq_fderiv_coord _ _ _ _ hd_m, hev0.fderiv_eq,
        (hgrad_g η₀).hasFDerivAt.fderiv]
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply]
    rw [hp rW1, hp rB1, hp rW2, hp rB2]
    simp [grad_g, hdisj, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm, hdisj.2.2.2.1.symm,
      hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm, η₀, reluParams]; nlinarith
  let dg := (x 0 • π rW2).smulRight (EuclideanSpace.single rW1 (1 : ℝ)) +
    (π rW2).smulRight (EuclideanSpace.single rB1 (1 : ℝ)) +
    (x 0 • π rW1 + π rB1).smulRight (EuclideanSpace.single rW2 (1 : ℝ))
  have hdg : HasFDerivAt grad_g dg η₀ := by
    have h1 := ((π rW2).hasFDerivAt (x := η₀) |>.const_mul (x 0)).smul_const
      (EuclideanSpace.single rW1 (1 : ℝ))
    have h2 := (π rW2).hasFDerivAt (x := η₀) |>.smul_const (EuclideanSpace.single rB1 (1 : ℝ))
    have hlin : HasFDerivAt (fun η : EuclideanSpace ℝ reluSpec.ParameterIndex ↦
        η rW1 * x 0 + η rB1) (x 0 • π rW1 + π rB1) η₀ :=
      (((π rW1).hasFDerivAt.const_mul (x 0)).add (π rB1).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun η ↦ by simp only [Pi.add_apply, π, PiLp.proj_apply]; ring)
    exact (((h1.add h2).add (hlin.smul_const (EuclideanSpace.single rW2 (1 : ℝ)))).add_const
      (EuclideanSpace.single rB2 (1 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun η ↦ by
        simp only [grad_g, π, PiLp.proj_apply, Pi.add_apply]
        rw [mul_comm (x 0) (η rW2)])
  have hev_grad : gradient (exampleLossParam reluSpec quadLoss1D x 0) =ᶠ[𝓝 η₀]
      gradient (fun η ↦ (1 / 2 : ℝ) * g η ^ 2) :=
    Eventually.mono (hopen.mem_nhds hmem) fun η hη ↦ by
      have hη_ev : exampleLossParam reluSpec quadLoss1D x 0 =ᶠ[𝓝 η] fun z ↦ (1 / 2 : ℝ) * g z ^ 2 :=
        Eventually.mono (hopen.mem_nhds hη) fun z (hz : 0 < z rW1 * x 0 + z rB1) ↦ by
          rw [exampleLossParam_def, quadLoss1D_eq, sub_zero, PiLp.norm_eq_of_L2]
          simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
          rw [Real.sq_sqrt (sq_nonneg _), mlpEuclidean_relu_toParameters, max_eq_right hz.le]
      simp only [gradient, hη_ev.fderiv_eq]
  have hhess : (open scoped Matrix.Norms.L2Operator in
      ‖lossHessian reluSpec reluParams quadLoss1D x 0‖) ≤ 8 := by
    rw [l2_opNorm_lossHessian]
    change ‖fderiv ℝ (gradient (exampleLossParam reluSpec quadLoss1D x 0)) η₀‖ ≤ 8
    rw [hev_grad.fderiv_eq]
    have hb := norm_fderiv_gradient_half_sq_le (Eventually.of_forall hgrad_g) hdg
    have hgrad_sq : ‖grad_g η₀‖ ^ 2 ≤ 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sum_relu_params]
      simp [grad_g, hdisj, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm, hdisj.2.2.2.1.symm,
        hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm, η₀, reluParams, sq]; nlinarith
    have hdg_norm : ‖dg‖ ≤ 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hv1 : |v rW1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v rW1
      have hvb : |v rB1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v rB1
      have hv2 : |v rW2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v rW2
      have ha : |(x 0 • π rW2) v| ≤ ‖v‖ := by
        change |x 0 * v rW2| ≤ ‖v‖; rw [abs_mul, abs_of_pos hx0]
        calc x 0 * |v rW2| ≤ x 0 * ‖v‖ := mul_le_mul_of_nonneg_left hv2 hx0.le
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
      have hc : |(x 0 • π rW1 + π rB1) v| ≤ 2 * ‖v‖ := by
        change |x 0 * v rW1 + v rB1| ≤ 2 * ‖v‖
        calc _ ≤ |x 0| * |v rW1| + |v rB1| := (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ 1 * ‖v‖ + ‖v‖ := by gcongr; rwa [abs_of_pos hx0]
          _ = 2 * ‖v‖ := by ring
      exact (norm_three_single_le ((x 0 • π rW2) v) (π rW2 v) ((x 0 • π rW1 + π rB1) v)
        rW1 rB1 rW2).trans (by linarith [show |π rW2 v| ≤ ‖v‖ from hv2])
    have hg0 : |g η₀| ≤ 1 := by simp [g, η₀, reluParams, abs_of_pos hx0, hx1]
    linarith [mul_le_mul hg0 hdg_norm (norm_nonneg _) zero_le_one]
  exact ⟨hpj, hhess⟩

private lemma relu_param_neg_bounds {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 < 0) :
    (open scoped Matrix.Norms.L2Operator in ‖paramJacobian reluSpec reluParams x‖) ≤ 1 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖lossHessian reluSpec reluParams quadLoss1D x 0‖) ≤ 1 := by
  let η₀ := ofParameters reluSpec reluParams
  let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : reluSpec.ParameterIndex ↦ ℝ) p
  let e1 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hopen : IsOpen {η : EuclideanSpace ℝ reluSpec.ParameterIndex | η rW1 * x 0 + η rB1 < 0} :=
    isOpen_lt (((π rW1).continuous.mul continuous_const).add (π rB1).continuous) continuous_const
  have hmem : η₀ ∈ {η : EuclideanSpace ℝ reluSpec.ParameterIndex | η rW1 * x 0 + η rB1 < 0} := by
    simpa [η₀, reluParams] using hx
  have hev : (fun η ↦ mlpEuclidean reluSpec (toParameters reluSpec η) x) =ᶠ[𝓝 η₀]
      fun η ↦ e1.symm (fun _ ↦ η rB2) :=
    Eventually.mono (hopen.mem_nhds hmem) fun η (hη : _ < 0) ↦ by
      ext o; fin_cases o; change (mlpEuclidean reluSpec (toParameters reluSpec η) x) 0 = _
      rw [mlpEuclidean_relu_toParameters, max_eq_left hη.le]; simp [e1]
  have hf_eq := ((e1.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ ↦ π rB2)).hasFDerivAt
    (x := η₀)).congr_of_eventuallyEq hev |>.fderiv
  have hpj : (open scoped Matrix.Norms.L2Operator in
      ‖paramJacobian reluSpec reluParams x‖) ≤ 1 := by
    rw [l2_opNorm_paramJacobian, hf_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ v rB2)‖ ≤ 1 * ‖v‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, one_mul]
    rw [Real.sqrt_sq_eq_abs]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v rB2
  have hgr : ∀ η, HasGradientAt (fun z : EuclideanSpace ℝ reluSpec.ParameterIndex ↦ z rB2)
      (EuclideanSpace.single rB2 (1 : ℝ)) η := fun η ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (π rB2).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply, π]
  have hgrad_ev : gradient (exampleLossParam reluSpec quadLoss1D x 0) =ᶠ[𝓝 η₀]
      gradient (fun η ↦ (1 / 2 : ℝ) * (η rB2) ^ 2) :=
    Eventually.mono (hopen.mem_nhds hmem) fun η hη ↦ by
      have hη_ev : exampleLossParam reluSpec quadLoss1D x 0 =ᶠ[𝓝 η]
          fun z ↦ (1 / 2 : ℝ) * z rB2 ^ 2 :=
        Eventually.mono (hopen.mem_nhds hη) fun z (hz : z rW1 * x 0 + z rB1 < 0) ↦ by
          have h0 : mlpEuclidean reluSpec (toParameters reluSpec z) x =
              e1.symm (fun _ ↦ z rB2) := by
            ext o; fin_cases o; change (mlpEuclidean reluSpec (toParameters reluSpec z) x) 0 = _
            rw [mlpEuclidean_relu_toParameters, max_eq_left hz.le]; simp [e1]
          rw [exampleLossParam_def, h0, quadLoss1D_eq, sub_zero, PiLp.norm_eq_of_L2]
          simp [e1, Real.sq_sqrt (sq_nonneg _)]
      simp only [gradient, hη_ev.fderiv_eq]
  have hhess : (open scoped Matrix.Norms.L2Operator in
      ‖lossHessian reluSpec reluParams quadLoss1D x 0‖) ≤ 1 := by
    rw [l2_opNorm_lossHessian]
    change ‖fderiv ℝ (gradient (exampleLossParam reluSpec quadLoss1D x 0)) η₀‖ ≤ 1
    rw [hgrad_ev.fderiv_eq]
    simpa [PiLp.norm_single] using norm_fderiv_gradient_half_sq_le (Eventually.of_forall hgr)
      (hasFDerivAt_const (EuclideanSpace.single rB2 (1 : ℝ)) η₀)
  exact ⟨hpj, hhess⟩

private lemma relu_param_zero_bounds {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 0) :
    paramJacobian reluSpec reluParams x = 0 ∧
      lossHessian reluSpec reluParams quadLoss1D x 0 = 0 := by
  let η₀ := ofParameters reluSpec reluParams
  have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • EuclideanSpace.single rB1 (1 : ℝ))
      (EuclideanSpace.single rB1 (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single rB1 (1 : ℝ))).const_add η₀
  have hdisj : rW2 ≠ rB1 ∧ rW1 ≠ rB1 ∧ rB2 ≠ rB1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp at h
  have hnd1 : ¬ DifferentiableAt ℝ
      (fun η ↦ mlpEuclidean reluSpec (toParameters reluSpec η) x) η₀ := fun hdiff ↦ by
    have hcomp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt 0
      ((by simpa using hdiff.hasFDerivAt : HasFDerivAt _ _ (η₀ + (0 : ℝ) • _)).comp_hasDerivAt
        0 hline)
    have heq : (fun t : ℝ ↦ (mlpEuclidean reluSpec (toParameters reluSpec
        (η₀ + t • EuclideanSpace.single rB1 1)) x) 0) = fun t ↦ max 0 t := funext fun t ↦ by
      rw [mlpEuclidean_relu_toParameters]
      simp [PiLp.add_apply, PiLp.smul_apply, hdisj, η₀, reluParams, hx]
    exact not_differentiableAt_zero_of_pos_neg (fun t ht ↦ max_eq_right ht.le)
      (fun t ht ↦ max_eq_left ht.le) (heq ▸ hcomp.differentiableAt)
  have hnd2 : ¬ DifferentiableAt ℝ (gradient (exampleLossParam reluSpec quadLoss1D x 0)) η₀ := by
    intro hdiff
    let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : reluSpec.ParameterIndex ↦ ℝ) p
    have hcomp := (π rB1).hasFDerivAt.comp_hasDerivAt 0
      ((by simpa using hdiff.hasFDerivAt : HasFDerivAt _ _ (η₀ + (0 : ℝ) • _)).comp_hasDerivAt
        0 hline)
    have hval_pos : ∀ t : ℝ, 0 < t →
        gradient (exampleLossParam reluSpec quadLoss1D x 0)
          (η₀ + t • EuclideanSpace.single rB1 1) rB1 = t := fun t ht ↦ by
      let ηt := η₀ + t • EuclideanSpace.single rB1 1
      have hopen : IsOpen {η : EuclideanSpace ℝ reluSpec.ParameterIndex | 0 < η rB1} :=
        isOpen_lt continuous_const (π rB1).continuous
      have hmem : 0 < ηt rB1 := by simpa [ηt, η₀, reluParams, PiLp.single_apply] using ht
      have hev : exampleLossParam reluSpec quadLoss1D x 0 =ᶠ[𝓝 ηt]
          fun η ↦ (1 / 2 : ℝ) * (η rW2 * η rB1 + η rB2) ^ 2 :=
        Eventually.mono (hopen.mem_nhds hmem) fun η (hη : 0 < η rB1) ↦ by
          have h0 : mlpEuclidean reluSpec (toParameters reluSpec η) x =
              WithLp.toLp 2 (fun _ ↦ η rW2 * η rB1 + η rB2) := by
            ext o; fin_cases o; change (mlpEuclidean reluSpec (toParameters reluSpec η) x) 0 = _
            rw [mlpEuclidean_relu_toParameters, hx, mul_zero, zero_add, max_eq_right hη.le]
          rw [exampleLossParam_def, h0, quadLoss1D_eq, sub_zero, PiLp.norm_eq_of_L2]
          simp [Real.sq_sqrt (sq_nonneg _)]
      have hg : HasGradientAt (fun η : EuclideanSpace ℝ reluSpec.ParameterIndex ↦
          η rW2 * η rB1 + η rB2) (ηt rB1 • EuclideanSpace.single rW2 1 +
          ηt rW2 • EuclideanSpace.single rB1 1 + EuclideanSpace.single rB2 1) ηt := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine
          (((π rW2).hasFDerivAt.mul (π rB1).hasFDerivAt).add (π rB2).hasFDerivAt).congr_fderiv ?_
        ext v; simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
          π, PiLp.proj_apply]
        rw [PiLp.inner_apply, sum_relu_params]
        have hd1 : rW1 ≠ rW2 ∧ rW1 ≠ rB1 ∧ rW1 ≠ rB2 ∧ rW2 ≠ rB1 ∧ rW2 ≠ rB2 ∧ rB1 ≠ rB2 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h
        simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, hd1, hd1.2.2.2.1.symm, hd1.2.2.2.2.1.symm, hd1.2.2.2.2.2.symm,
          ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]; ring
      rw [gradient, hev.fderiv_eq, ← gradient, (hasGradientAt_half_sq hg).gradient]
      simp [ηt, η₀, reluParams, hdisj.1, hdisj.2.2.symm]
    have hval_neg : ∀ t : ℝ, t < 0 →
        gradient (exampleLossParam reluSpec quadLoss1D x 0)
          (η₀ + t • EuclideanSpace.single rB1 1) rB1 = 0 := fun t ht ↦ by
      let ηt := η₀ + t • EuclideanSpace.single rB1 1
      have hopen : IsOpen {η : EuclideanSpace ℝ reluSpec.ParameterIndex | η rB1 < 0} :=
        isOpen_lt (π rB1).continuous continuous_const
      have hmem : ηt rB1 < 0 := by simpa [ηt, η₀, reluParams, PiLp.single_apply] using ht
      have hev : exampleLossParam reluSpec quadLoss1D x 0 =ᶠ[𝓝 ηt]
          fun η ↦ (1 / 2 : ℝ) * (η rB2) ^ 2 :=
        Eventually.mono (hopen.mem_nhds hmem) fun η (hη : η rB1 < 0) ↦ by
          have h0 : mlpEuclidean reluSpec (toParameters reluSpec η) x =
              WithLp.toLp 2 (fun _ ↦ η rB2) := by
            ext o; fin_cases o; change (mlpEuclidean reluSpec (toParameters reluSpec η) x) 0 = _
            rw [mlpEuclidean_relu_toParameters, hx, mul_zero, zero_add, max_eq_left hη.le]; simp
          rw [exampleLossParam_def, h0, quadLoss1D_eq, sub_zero, PiLp.norm_eq_of_L2]
          simp [Real.sq_sqrt (sq_nonneg _)]
      have hg : HasGradientAt (fun η : EuclideanSpace ℝ reluSpec.ParameterIndex ↦ η rB2)
          (EuclideanSpace.single rB2 1) ηt := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (π rB2).hasFDerivAt.congr_fderiv ?_
        ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.single_apply, π]
      rw [gradient, hev.fderiv_eq, ← gradient, (hasGradientAt_half_sq hg).gradient]
      simp [hdisj.2.2.symm]
    exact not_differentiableAt_zero_of_pos_neg hval_pos hval_neg hcomp.differentiableAt
  exact ⟨by ext i p; fin_cases i
            rw [paramJacobian_apply, fderiv_zero_of_not_differentiableAt hnd1]; simp,
    by ext i j; rw [lossHessian_apply, fderiv_zero_of_not_differentiableAt hnd2]; simp⟩

/-- ReLU attribution Lipschitz counterexample on convex `[-1, 1]` with `\Psi = \mathrm{id}`. -/
theorem thm_unified_matrix_stability_relu_attribution_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.closedBall 0 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    (∀ j, LocallyLipschitz (reluSpec.activation j)) ∧
    (∀ j, ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ (reluSpec.activation j) t) ∧
    (∀ j t, |deriv (reluSpec.activation j) t| ≤ 1) ∧
    (μ.support = Metric.closedBall 0 1 ∧ Convex ℝ μ.support ∧ Bornology.IsBounded μ.support) ∧
    globalStabilityIndexENN reluSpec reluParams quadLoss1D xs μ ν < ⊤ ∧
    globalStabilityIndex reluSpec reluParams quadLoss1D xs μ ν ≤ 3 ∧
    (∀ C₁ : ℝ, ∃ x ∈ μ.support, ∃ x' ∈ μ.support,
      DifferentiableAt ℝ (mlpEuclidean reluSpec reluParams) x ∧
      DifferentiableAt ℝ (mlpEuclidean reluSpec reluParams) x' ∧
      C₁ * globalStabilityIndex reluSpec reluParams quadLoss1D xs μ ν * ‖x - x'‖ <
        (open scoped Matrix.Norms.L2Operator in
          ‖id (inputJacobian reluSpec reluParams x) -
            id (inputJacobian reluSpec reluParams x')‖)) := by
  intro μ ν xs
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hact_lip : ∀ j, LocallyLipschitz (reluSpec.activation j) := fun _ ↦
    (LipschitzWith.mk_one fun a b ↦ by
      change |max 0 a - max 0 b| ≤ |a - b|
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        exact (by linarith : a ≤ a - b).trans (le_abs_self _)
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        exact (by linarith : b ≤ b - a).trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _).locallyLipschitz
  have hact_ae : ∀ j, ∀ᵐ t ∂(volume : Measure ℝ),
      DifferentiableAt ℝ (reluSpec.activation j) t := fun _ ↦ by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t (ht : t ≠ 0)
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ max_eq_left hs.le)
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ max_eq_right hs.le)
  have hact_bd : ∀ j t, |deriv (reluSpec.activation j) t| ≤ 1 := fun _ t ↦ by
    change |deriv (fun s : ℝ ↦ max 0 s) t| ≤ 1
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ max 0 s) =ᶠ[𝓝 t] fun _ ↦ 0 :=
        Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ max_eq_left hs.le
      rw [hev.deriv_eq]; norm_num
    · rw [deriv_zero_of_not_differentiableAt (not_differentiableAt_zero_of_pos_neg
        (fun s hs ↦ max_eq_right hs.le) (fun s hs ↦ max_eq_left hs.le))]; norm_num
    · have hev : (fun s : ℝ ↦ max 0 s) =ᶠ[𝓝 t] id :=
        Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ max_eq_right hs.le
      rw [hev.deriv_eq, deriv_id]; norm_num
  have hsupp_μ : μ.support = Metric.closedBall 0 1 := support_volume_restrict_closedBall
  have hsupp_sub : (μ.prod ν).support ⊆ Metric.closedBall 0 1 ×ˢ ({0} : Set _) := by
    rw [support_prod_eq_of_sfinite μ ν, hsupp_μ, Measure.support_dirac, closure_singleton]
  have hntk : Real.sqrt (symmMaxEigenvalue (ntkGram reluSpec reluParams xs)) ≤ 3 := by
    rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef _ _ _)]
    have hle := l2_opNorm_ntkGram_le_card_mul_sq_of_width_one reluSpec reluParams xs rfl (B := 2)
      fun i ↦ by fin_cases i; exact (relu_param_pos_bounds (by simp [xs]) (by simp [xs])).1
    simp only [Nat.cast_one, one_mul] at hle
    exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (by norm_num)]; norm_num)
  have hpt : ∀ x y, (x, y) ∈ Metric.closedBall 0 1 ×ˢ ({0} : Set _) →
      pointwiseStabilityScale reluSpec reluParams quadLoss1D xs x y ≤ 3 := by
    rintro x y ⟨hx, hy⟩; have hy0 : y = 0 := by simpa using hy
    subst hy0
    have hx_a : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx_b : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_le1 : |x 0| ≤ 1 := hx_a.trans hx_b
    have hJac : (open scoped Matrix.Norms.L2Operator in
        ‖inputJacobian reluSpec reluParams x‖) ≤ 3 := by
      open scoped Matrix.Norms.L2Operator in
      rcases lt_trichotomy (x 0) 0 with hneg | hzero | hpos
      · simp [(relu_inputJacobian_neg hneg).2]
      · simp [relu_inputJacobian_zero hzero]
      · rw [(relu_inputJacobian_pos hpos).2, l2_opNorm_fin1_eq_abs]; simp
    have hPJac : (open scoped Matrix.Norms.L2Operator in
        ‖paramJacobian reluSpec reluParams x‖) ≤ 3 := by
      open scoped Matrix.Norms.L2Operator in
      rcases lt_trichotomy (x 0) 0 with hneg | hzero | hpos
      · exact (relu_param_neg_bounds hneg).1.trans (by norm_num)
      · simp [(relu_param_zero_bounds hzero).1]
      · exact (relu_param_pos_bounds hpos ((le_abs_self _).trans hx_le1)).1.trans (by norm_num)
    have hHess : Real.sqrt (symmMaxEigenvalue (lossHessian reluSpec reluParams quadLoss1D x 0)) ≤
        3 := by
      have hle9 : (open scoped Matrix.Norms.L2Operator in
          ‖lossHessian reluSpec reluParams quadLoss1D x 0‖) ≤ 9 := by
        open scoped Matrix.Norms.L2Operator in
        rcases lt_trichotomy (x 0) 0 with hneg | hzero | hpos
        · exact (relu_param_neg_bounds hneg).2.trans (by norm_num)
        · simp [(relu_param_zero_bounds hzero).2]
        · exact (relu_param_pos_bounds hpos ((le_abs_self _).trans hx_le1)).2.trans (by norm_num)
      exact (Real.sqrt_le_sqrt ((symmMaxEigenvalue_le_l2_opNorm _).trans hle9)).trans_eq
        (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [pointwiseStabilityScale_def]; exact max_le (max_le hJac hPJac) (max_le hntk hHess)
  obtain ⟨hfin, hle3⟩ := globalStabilityIndex_le_of_pointwise reluSpec reluParams quadLoss1D xs
    hsupp_sub (by norm_num) hpt
  refine ⟨hact_lip, hact_ae, hact_bd,
    ⟨hsupp_μ, hsupp_μ ▸ convex_closedBall 0 1, hsupp_μ ▸ isBounded_closedBall⟩, hfin, hle3,
    fun C₁ ↦ ?_⟩
  let t : ℝ := min (1 / 2) (1 / (8 * (|C₁| + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  let x' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-t]
  have hx_mem : x ∈ μ.support := by
    rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simpa [x, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_of_pos ht0] using ht1
  have hx'_mem : x' ∈ μ.support := by
    rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simpa [x', Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_of_pos ht0] using ht1
  obtain ⟨hdx, hJx⟩ := relu_inputJacobian_pos (x := x) (by simpa [x] using ht0)
  obtain ⟨hdx', hJx'⟩ := relu_inputJacobian_neg (x := x') (by simpa [x'] using neg_lt_zero.mpr ht0)
  refine ⟨x, hx_mem, x', hx'_mem, hdx, hdx', ?_⟩
  have hJdiff : (open scoped Matrix.Norms.L2Operator in
      ‖id (inputJacobian reluSpec reluParams x) -
        id (inputJacobian reluSpec reluParams x')‖) = 1 := by
    simp only [id_eq, hJx, hJx', sub_zero]; rw [l2_opNorm_fin1_eq_abs]; simp
  have hxdiff : ‖x - x'‖ = 2 * t := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, x, x', Matrix.cons_val_zero, sub_neg_eq_add,
      ← two_mul, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : 0 ≤ 2 * t)]
  have hCS : C₁ * globalStabilityIndex reluSpec reluParams quadLoss1D xs μ ν ≤ |C₁| * 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (globalStabilityIndex_nonneg _ _ _ _ _ _)).trans
      (mul_le_mul_of_nonneg_left hle3 (abs_nonneg C₁))
  have h8 : 8 * (|C₁| + 1) * t ≤ 1 := by
    calc 8 * (|C₁| + 1) * t ≤ 8 * (|C₁| + 1) * (1 / (8 * (|C₁| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  rw [hJdiff, hxdiff]; nlinarith

/-- Smooth `tanh` attribution Lipschitz counterexample on convex `closedBall 0 1` under
scaling `\Psi_M = M \cdot \mathrm{id}`. -/
theorem thm_unified_matrix_stability_tanh_scaling_attribution_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.closedBall 0 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (tanhWitnessTargets 0)
    (μ.support = Metric.closedBall 0 1 ∧ Convex ℝ μ.support ∧ Bornology.IsBounded μ.support) ∧
    globalStabilityIndexENN tanhWitnessSpec tanhWitnessParams quadLoss1D tanhWitnessSample μ ν < ⊤ ∧
    (∀ C₁ : ℝ, ∃ M : ℝ, 0 < M ∧
      ∃ Ψ : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ,
        (open scoped Matrix.Norms.L2Operator in ∀ A B, ‖Ψ A - Ψ B‖ ≤ M * ‖A - B‖) ∧
        ∃ x ∈ μ.support, ∃ x' ∈ μ.support,
          C₁ * globalStabilityIndex tanhWitnessSpec tanhWitnessParams quadLoss1D
              tanhWitnessSample μ ν * ‖x - x'‖ <
            (open scoped Matrix.Norms.L2Operator in
              ‖Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x) -
                Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x')‖)) := by
  intro μ ν
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hsupp_μ : μ.support = Metric.closedBall 0 1 := support_volume_restrict_closedBall
  have hsupp_sub : (μ.prod ν).support ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ({tanhWitnessTargets 0} : Set _) := by
    rw [support_prod_eq_of_sfinite μ ν, hsupp_μ, Measure.support_dirac, closure_singleton]
  have hcont_j : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (open scoped Matrix.Norms.L2Operator in
        ‖inputJacobian tanhWitnessSpec tanhWitnessParams x‖) := by
    have hcf : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) x‖ :=
      (contDiff_mlpEuclidean_tanhWitness.continuous_fderiv (n := 2) (by norm_num)).norm
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (open scoped Matrix.Norms.L2Operator in
          ‖inputJacobian tanhWitnessSpec tanhWitnessParams x‖)) =
        fun x ↦ ‖fderiv ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) x‖ := by
      ext x; open scoped Matrix.Norms.L2Operator in
      exact l2_opNorm_inputJacobian tanhWitnessSpec tanhWitnessParams x
    rwa [hfun]
  have hcont_p : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt (∑ i : Fin 1, ∑ p : tanhWitnessSpec.ParameterIndex,
        paramJacobian tanhWitnessSpec tanhWitnessParams x i p ^ 2) := by
    have hp := continuous_paramJacobian_of_contDiff tanhWitnessSpec tanhWitnessParams
      (fun _ ↦ Real.contDiff_tanh)
    exact (continuous_fintype_sum fun i ↦ continuous_fintype_sum fun p ↦
      (((continuous_apply p).comp ((continuous_apply i).comp hp)).pow 2)).sqrt
  have hcont_h : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (Real.sqrt
      (∑ i : tanhWitnessSpec.ParameterIndex, ∑ j : tanhWitnessSpec.ParameterIndex,
        lossHessian tanhWitnessSpec tanhWitnessParams quadLoss1D
          x (tanhWitnessTargets 0) i j ^ 2)) := by
    have hq : ContDiff ℝ 2 (fun yhat ↦ quadLoss1D yhat (tanhWitnessTargets 0)) := by
      have heq : (fun yhat : EuclideanSpace ℝ (Fin 1) ↦
          quadLoss1D yhat (tanhWitnessTargets 0)) =
          fun yhat ↦ (1 / 2 : ℝ) *
            ⟪yhat - tanhWitnessTargets 0, yhat - tanhWitnessTargets 0⟫_ℝ := by
        ext yhat; rw [quadLoss1D_eq, real_inner_self_eq_norm_sq]
      rw [heq]
      exact contDiff_const.mul
        ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
    have hh := continuous_lossHessian_of_contDiff tanhWitnessSpec tanhWitnessParams quadLoss1D
      (tanhWitnessTargets 0) (fun _ ↦ Real.contDiff_tanh) hq
    exact ((continuous_fintype_sum fun i ↦ continuous_fintype_sum fun j ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hh)).pow 2)).sqrt).sqrt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).bddAbove_image
    ((hcont_j.max hcont_p).max (continuous_const.max hcont_h)).continuousOn
  have hC_nn : 0 ≤ C :=
    (le_max_of_le_left (le_max_of_le_left (by
      open scoped Matrix.Norms.L2Operator in exact norm_nonneg _))).trans (hC ⟨0, by simp, rfl⟩)
  have hpt : ∀ x y, (x, y) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ({tanhWitnessTargets 0} : Set _) →
      pointwiseStabilityScale tanhWitnessSpec tanhWitnessParams
        quadLoss1D tanhWitnessSample x y ≤ C := by
    rintro x y ⟨hx, hy⟩; have hy0 : y = tanhWitnessTargets 0 := by simpa using hy
    subst hy0; rw [pointwiseStabilityScale_def]
    exact (max_le (max_le (le_max_of_le_left (le_max_left _ _))
      ((l2_opNorm_le_sqrt_sq_sum _).trans (le_max_of_le_left (le_max_right _ _))))
      (max_le (le_max_of_le_right (le_max_left _ _))
        ((Real.sqrt_le_sqrt ((symmMaxEigenvalue_le_l2_opNorm _).trans
          (l2_opNorm_le_sqrt_sq_sum _))).trans (le_max_of_le_right (le_max_right _ _))))).trans
      (hC ⟨x, hx, rfl⟩)
  obtain ⟨hfin, _⟩ := globalStabilityIndex_le_of_pointwise tanhWitnessSpec tanhWitnessParams
    quadLoss1D tanhWitnessSample hsupp_sub hC_nn hpt
  refine ⟨⟨hsupp_μ, hsupp_μ ▸ convex_closedBall 0 1, hsupp_μ ▸ isBounded_closedBall⟩, hfin,
    fun C₁ ↦ ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let x1 : EuclideanSpace ℝ (Fin 2) := tanhWitnessInput0
  have hx0_mem : x0 ∈ μ.support := by rw [hsupp_μ]; simp [x0]
  have hx1_mem : x1 ∈ μ.support := by
    rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    simp [x1, show tanhWitnessInput0 = WithLp.toLp 2 ![1, (0 : ℝ)] from rfl, Fin.sum_univ_two]
  have hJ0 : inputJacobian tanhWitnessSpec tanhWitnessParams x0 0 0 = 5 / Real.cosh 1 ^ 2 := by
    have h := (inputJacobian_tanhWitness_apply x0).1
    simp only [x0, PiLp.zero_apply, zero_add, mul_zero, neg_zero, zero_sub, Real.cosh_neg] at h
    rw [h]; ring
  have hJ1 : inputJacobian tanhWitnessSpec tanhWitnessParams x1 0 0 = 5 / Real.cosh 2 ^ 2 := by
    change inputJacobian tanhWitnessSpec tanhWitnessParams (WithLp.toLp 2 ![1, (0 : ℝ)]) 0 0 = _
    have h := (inputJacobian_tanhWitness_apply (WithLp.toLp 2 ![1, (0 : ℝ)])).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    rw [h, show (1 + 1 : ℝ) = 2 by norm_num,
      show (-1 - 1 : ℝ) = -2 by norm_num, Real.cosh_neg]; ring
  have hJ_lt : inputJacobian tanhWitnessSpec tanhWitnessParams x1 0 0 <
      inputJacobian tanhWitnessSpec tanhWitnessParams x0 0 0 := by
    rw [hJ0, hJ1]
    exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos (Real.cosh_pos 1))
      (pow_lt_pow_left₀ (Real.cosh_strictMonoOn (by norm_num) (by norm_num) (by norm_num))
        (Real.cosh_pos 1).le two_ne_zero)
  let dJ : ℝ := open scoped Matrix.Norms.L2Operator in
    ‖inputJacobian tanhWitnessSpec tanhWitnessParams x0 -
      inputJacobian tanhWitnessSpec tanhWitnessParams x1‖
  have hdJ_pos : 0 < dJ := (abs_pos.mpr (sub_pos.mpr hJ_lt).ne').trans_le (by
    simpa [dJ, Matrix.sub_apply] using l2_opNorm_fin_one_row_ge
      (inputJacobian tanhWitnessSpec tanhWitnessParams x0 -
        inputJacobian tanhWitnessSpec tanhWitnessParams x1) 0)
  let S := globalStabilityIndex tanhWitnessSpec tanhWitnessParams quadLoss1D tanhWitnessSample μ ν
  have hnum_pos : 0 < |C₁| * S * ‖x0 - x1‖ + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (abs_nonneg _)
      (globalStabilityIndex_nonneg _ _ _ _ _ _)) (norm_nonneg _))
    zero_lt_one
  let M : ℝ := (|C₁| * S * ‖x0 - x1‖ + 1) / dJ
  have hM_pos : 0 < M := div_pos hnum_pos hdJ_pos
  let Ψ : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun J ↦ M • J
  refine ⟨M, hM_pos, Ψ, fun A B ↦ ?_, x0, hx0_mem, x1, hx1_mem, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [show Ψ A - Ψ B = M • (A - B) from (smul_sub M A B).symm, norm_smul,
      Real.norm_of_nonneg hM_pos.le]
  · have hnorm_eq : (open scoped Matrix.Norms.L2Operator in
        ‖Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x0) -
          Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x1)‖) = M * dJ := by
      open scoped Matrix.Norms.L2Operator in
      rw [show Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x0) -
          Ψ (inputJacobian tanhWitnessSpec tanhWitnessParams x1) =
          M • (inputJacobian tanhWitnessSpec tanhWitnessParams x0 -
            inputJacobian tanhWitnessSpec tanhWitnessParams x1) from (smul_sub M _ _).symm,
        norm_smul, Real.norm_of_nonneg hM_pos.le]
    rw [hnorm_eq, div_mul_cancel₀ _ hdJ_pos.ne']
    have hle : C₁ * S * ‖x0 - x1‖ ≤ |C₁| * S * ‖x0 - x1‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (globalStabilityIndex_nonneg _ _ _ _ _ _))
        (norm_nonneg _)
    linarith

end Papers.arxiv_2602_01136
