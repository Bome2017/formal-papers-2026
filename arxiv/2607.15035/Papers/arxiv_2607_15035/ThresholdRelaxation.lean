module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, and Chenghua Liu,
   "A Correlation-Gap Bound for Nonlinear Gaussian PCA",
   arXiv:2607.15035 (v1), https://arxiv.org/abs/2607.15035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15035.Defs

import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Deterministic Threshold Relaxation for Nonlinear Gaussian PCA

This module formalizes Section 3.1 ("A deterministic threshold relaxation", lines 399--535) of
*A Correlation-Gap Bound for Nonlinear Gaussian PCA* (`arXiv:2607.15035v1`):

* **Lemma 3** (, lines 417--457): recalled from
  `PaperLib.Probability.Gaussian.MallatZeitouni` in `sInf` and `iInf` forms as
  `Papers.arxiv_2607_15035.threshold_identity` and
  `Papers.arxiv_2607_15035.threshold_identity_iInf`.
* **Convexity, marginal Gaussian identity, and Schur--Horn / Karamata dominance for $h_\tau$**
  (lines 474--514): $u \mapsto h_\tau(u) = \mathbb{E}_{Z \sim N(0,1)}[(u Z^2 - \tau)_+]$ is
  convex, $\mathbb{E}_{g \sim N(0, \Sigma)}[((v_i^\top g)^2 - \tau)_+] =
  h_\tau((V^\top \Sigma V)_{i,i})$, the diagonal $\mu_i = (V^\top \Sigma V)_{i,i}$ satisfies
  `TauCeti.MajorizedBy` relative to $\lambda$, and
  $\sum_i h_\tau(\mu_i) \le \sum_i h_\tau(\lambda_i)$.
* **Lemma 4** (, lines 459--534):
  $\mathcal{R}_d(V; \Sigma) \le \mathsf{U}_d(\lambda)$ for all $V \in O(p)$ and
  $\mathrm{OPT}_d(\Sigma) \le \mathsf{U}_d(\lambda)$.

## Main declarations

* `Papers.arxiv_2607_15035.threshold_identity`,
  `Papers.arxiv_2607_15035.threshold_identity_iInf`: Lemma 3 recalls.
* `Papers.arxiv_2607_15035.hingeGaussianExpectation_nonneg`,
  `Papers.arxiv_2607_15035.hingeGaussianExpectation_zero_right`,
  `Papers.arxiv_2607_15035.integrable_posPart_mul_sq_sub_gaussianReal`,
  `Papers.arxiv_2607_15035.convexOn_hingeGaussianExpectation`: integrability and convexity of
  $h_\tau$.
* `Papers.arxiv_2607_15035.integral_posPart_sqProjVec_sub_eq_hingeGaussianExpectation`: marginal
  Gaussian projection identity.
* `Papers.arxiv_2607_15035.isMajorizedBy_diag_conj_sortedEigenvalues`,
  `Papers.arxiv_2607_15035.sum_hingeGaussianExpectation_diag_le_sortedEigenvalues`: Schur--Horn
  majorization and Karamata inequality.
* `Papers.arxiv_2607_15035.retainedEnergy_le_thresholdRelaxationObj`,
  `Papers.arxiv_2607_15035.retainedEnergy_le_thresholdRelaxation`,
  `Papers.arxiv_2607_15035.optRetainedEnergy_le_thresholdRelaxation`: Lemma 4.

## Source correspondence

* `main.tex` lines 417--457: Lemma 3.
* `main.tex` lines 459--534: Lemma 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15035

open MeasureTheory Matrix Finset Function ProbabilityTheory
open scoped BigOperators RealInnerProductSpace NNReal MatrixOrder

/-! ### Lemma 3: Top-$d$ threshold identity -/

/-- Pointwise threshold identity (`sInf` form) for nonnegative tuples:
$\mathrm{Top}_d(a) = \inf_{\tau \ge 0} \{d\tau + \sum_{i=1}^p (a_i - \tau)_+\}$. -/
theorem threshold_identity {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    topEnergy d a = sInf (topThresholdObj d a '' Set.Ici 0) :=
  topEnergy_eq_sInf_topThresholdObj d ha

/-- Pointwise threshold identity (indexed `iInf` form) for nonnegative tuples. -/
theorem threshold_identity_iInf {p : ℕ} (d : ℕ) {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i) :
    topEnergy d a = ⨅ τ : {τ : ℝ // 0 ≤ τ}, topThresholdObj d a τ.1 :=
  topEnergy_eq_ciInf_topThresholdObj d ha

/-! ### Properties of $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ and Schur--Horn dominance -/

/-- The one-dimensional hinge Gaussian expectation $h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ is
nonnegative. -/
theorem hingeGaussianExpectation_nonneg (τ u : ℝ) :
    0 ≤ hingeGaussianExpectation τ u := by
  rw [hingeGaussianExpectation_def]
  exact integral_nonneg fun z ↦ posPart_nonneg (u * z ^ 2 - τ)

/-- At $u = 0$ and $\tau \ge 0$, $h_\tau(0) = \mathbb{E}(-\tau)_+ = 0$. -/
@[simp]
theorem hingeGaussianExpectation_zero_right {τ : ℝ} (hτ : 0 ≤ τ) :
    hingeGaussianExpectation τ 0 = 0 := by
  rw [hingeGaussianExpectation_def]
  have hzero : (fun z : ℝ ↦ (0 * z ^ 2 - τ)⁺) = fun _ ↦ 0 := by
    ext z
    rw [zero_mul, zero_sub, posPart_eq_zero.mpr (by linarith)]
  rw [hzero, integral_zero]

/-- For every $\tau, u \in \mathbb{R}$, $z \mapsto (u z^2 - \tau)_+$ is integrable under the
standard Gaussian measure $N(0, 1)$. -/
theorem integrable_posPart_mul_sq_sub_gaussianReal (τ u : ℝ) :
    Integrable (fun z : ℝ ↦ (u * z ^ 2 - τ)⁺) (gaussianReal 0 1) := by
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hint_aff : Integrable (fun z : ℝ ↦ u * z ^ 2 - τ) (gaussianReal 0 1) :=
    (hint_sq.const_mul u).sub (integrable_const τ)
  have hmax : (fun z : ℝ ↦ (u * z ^ 2 - τ)⁺) =
      fun z : ℝ ↦ (u * z ^ 2 - τ) ⊔ (0 : ℝ) := by
    ext z
    exact posPart_def (u * z ^ 2 - τ)
  rw [hmax]
  exact hint_aff.sup (integrable_const 0)

/-- For fixed $\tau \in \mathbb{R}$, $u \mapsto h_\tau(u) = \mathbb{E}(u Z^2 - \tau)_+$ is convex
on $\mathbb{R}$. -/
theorem convexOn_hingeGaussianExpectation (τ : ℝ) :
    ConvexOn ℝ Set.univ (hingeGaussianExpectation τ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [hingeGaussianExpectation_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_posPart_mul_sq_sub_gaussianReal τ u₁).const_mul a)
      ((integrable_posPart_mul_sq_sub_gaussianReal τ u₂).const_mul b)]
  refine integral_mono (integrable_posPart_mul_sq_sub_gaussianReal τ (a * u₁ + b * u₂))
    (((integrable_posPart_mul_sq_sub_gaussianReal τ u₁).const_mul a).add
      ((integrable_posPart_mul_sq_sub_gaussianReal τ u₂).const_mul b)) fun z ↦ ?_
  dsimp only
  have hlin : (a * u₁ + b * u₂) * z ^ 2 - τ =
      a * (u₁ * z ^ 2 - τ) + b * (u₂ * z ^ 2 - τ) := by
    linear_combination τ * hab
  rw [hlin, posPart_def]
  refine sup_le ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_posPart _) ha)
      (mul_le_mul_of_nonneg_left (le_posPart _) hb)
  · exact add_nonneg (mul_nonneg ha (posPart_nonneg _)) (mul_nonneg hb (posPart_nonneg _))

/-- For fixed $\tau \in \mathbb{R}$, $u \mapsto h_\tau(u)$ is convex on
$\mathbb{R}_+ = [0, \infty)$. -/
theorem convexOn_Ici_hingeGaussianExpectation (τ : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (hingeGaussianExpectation τ) :=
  (convexOn_hingeGaussianExpectation τ).subset (Set.subset_univ _) (convex_Ici 0)

/-- Under $g \sim N(0, \Sigma)$ with $\Sigma \succeq 0$, the $i$-th linear projection
$Y_i(g) = (V^\top g)_i = v_i^\top g$ has univariate Gaussian law $N(0, \mu_i)$ where
$\mu_i = (V^\top \Sigma V)_{i,i}$. -/
theorem map_mulVec_transpose_multivariateGaussian_zero {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (V : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin p) :
    (multivariateGaussian 0 S).map (fun g : EuclideanSpace ℝ (Fin p) ↦ (Vᵀ *ᵥ g.ofLp) i) =
      gaussianReal 0 ((Vᵀ * S * V) i i).toNNReal := by
  have hVSV : (Vᵀ * S * V).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hS.mul_mul_conjTranspose_same Vᵀ
  have hmapV : (multivariateGaussian 0 S).map Vᵀ.toEuclideanLin =
      multivariateGaussian 0 (Vᵀ * S * V) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) hS Vᵀ 0
    simpa only [map_zero, add_zero, Matrix.transpose_transpose] using h
  have heval := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin p))) hVSV (i := i)).map_eq
  simp only [PiLp.zero_apply] at heval
  have hcomp : (fun g : EuclideanSpace ℝ (Fin p) ↦ (Vᵀ *ᵥ g.ofLp) i) =
      (fun y : EuclideanSpace ℝ (Fin p) ↦ y i) ∘ Vᵀ.toEuclideanLin := by
    ext g
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmapV, heval]

/-- **Marginal Gaussian projection identity**: for $\Sigma \succeq 0$,
$V \in \mathbb{R}^{p \times p}$, $\tau \in \mathbb{R}$, and $i \in [p]$,
$\mathbb{E}_{g \sim N(0, \Sigma)}[((v_i^\top g)^2 - \tau)_+] = h_\tau((V^\top \Sigma V)_{i, i})$. -/
theorem integral_posPart_sqProjVec_sub_eq_hingeGaussianExpectation {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (V : Matrix (Fin p) (Fin p) ℝ)
    (τ : ℝ) (i : Fin p) :
    (∫ g, (sqProjVec V g i - τ)⁺ ∂multivariateGaussian 0 S) =
      hingeGaussianExpectation τ ((Vᵀ * S * V) i i) := by
  set μi : ℝ := (Vᵀ * S * V) i i
  have hVSV : (Vᵀ * S * V).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hS.mul_mul_conjTranspose_same Vᵀ
  have hμ_nn : 0 ≤ μi := hVSV.diag_nonneg
  have hscale : gaussianReal 0 μi.toNNReal =
      (gaussianReal 0 1).map (fun z : ℝ ↦ √μi * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [Real.sq_sqrt hμ_nn, Real.coe_toNNReal μi hμ_nn]
  have hf_cont : Continuous (fun y : ℝ ↦ (y ^ 2 - τ)⁺) := by
    simp only [posPart_def]
    exact Continuous.sup (by fun_prop) continuous_const
  have hmap1 := integral_map (μ := multivariateGaussian 0 S)
    (φ := fun g : EuclideanSpace ℝ (Fin p) ↦ (Vᵀ *ᵥ g.ofLp) i) (by fun_prop)
    (f := fun y : ℝ ↦ (y ^ 2 - τ)⁺) hf_cont.aestronglyMeasurable
  rw [map_mulVec_transpose_multivariateGaussian_zero hS V i] at hmap1
  simp only [← sqProjVec_apply] at hmap1
  rw [← hmap1, hscale,
    integral_map (by fun_prop) hf_cont.aestronglyMeasurable, hingeGaussianExpectation_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [mul_pow, Real.sq_sqrt hμ_nn]

/-- For every $\Sigma \succeq 0$, $V \in \mathbb{R}^{p \times p}$, $\tau \in \mathbb{R}$, and
$i \in [p]$, $g \mapsto ((v_i^\top g)^2 - \tau)_+$ is integrable under $N(0, \Sigma)$. -/
theorem integrable_posPart_sqProjVec_sub_multivariateGaussian {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (V : Matrix (Fin p) (Fin p) ℝ)
    (τ : ℝ) (i : Fin p) :
    Integrable (fun g ↦ (sqProjVec V g i - τ)⁺) (multivariateGaussian 0 S) := by
  set μi : ℝ := (Vᵀ * S * V) i i
  have hVSV : (Vᵀ * S * V).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hS.mul_mul_conjTranspose_same Vᵀ
  have hμ_nn : 0 ≤ μi := hVSV.diag_nonneg
  have hscale : gaussianReal 0 μi.toNNReal =
      (gaussianReal 0 1).map (fun z : ℝ ↦ √μi * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [Real.sq_sqrt hμ_nn, Real.coe_toNNReal μi hμ_nn]
  have hf_cont : Continuous (fun y : ℝ ↦ (y ^ 2 - τ)⁺) := by
    simp only [posPart_def]
    exact Continuous.sup (by fun_prop) continuous_const
  have hint1 : Integrable (fun y : ℝ ↦ (y ^ 2 - τ)⁺) (gaussianReal 0 μi.toNNReal) := by
    rw [hscale, integrable_map_measure hf_cont.aestronglyMeasurable (by fun_prop)]
    have hcomp : ((fun y : ℝ ↦ (y ^ 2 - τ)⁺) ∘ fun z : ℝ ↦ √μi * z) =
        fun z : ℝ ↦ (μi * z ^ 2 - τ)⁺ := by
      ext z
      dsimp only [Function.comp_apply]
      rw [mul_pow, Real.sq_sqrt hμ_nn]
    rw [hcomp]
    exact integrable_posPart_mul_sq_sub_gaussianReal τ μi
  rw [← map_mulVec_transpose_multivariateGaussian_zero hS V i,
    integrable_map_measure hf_cont.aestronglyMeasurable (by fun_prop)] at hint1
  simpa only [Function.comp_def, sqProjVec_apply] using hint1

private noncomputable def colOrthonormalBasis {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  (EuclideanSpace.basisFun (Fin p) ℝ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩)

private theorem re_inner_toEuclideanLin_colOrthonormalBasis {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (i : Fin p) :
    RCLike.re ⟪S.toEuclideanLin (colOrthonormalBasis hV i), colOrthonormalBasis hV i⟫ =
      (Vᵀ * S * V) i i := by
  have hcol (k : Fin p) : (colOrthonormalBasis hV i).ofLp k = V k i := by
    simp [colOrthonormalBasis, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      EuclideanSpace.basisFun_apply]
  simp only [RCLike.re_to_real, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, hcol, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **Schur's majorization theorem for the diagonal of $V^\top \Sigma V$**: for $\Sigma \succeq 0$
and $V \in O(p)$, $\mu_i = (V^\top \Sigma V)_{i,i}$ satisfies `TauCeti.MajorizedBy μ λ`. -/
theorem isMajorizedBy_diag_conj_sortedEigenvalues {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    TauCeti.MajorizedBy (fun i : Fin p ↦ (Vᵀ * S * V) i i) (sortedEigenvalues S) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff,
    TauCeti.decSort_eq_self_of_antitone (antitone_sortedEigenvalues S),
    TauCeti.decSort_eq_comp_sortDesc,
    ← TauCeti.mem_convexHull_range_comp_perm_iff (antitone_sortedEigenvalues S)]
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  set hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)
  rw [sortedEigenvalues_eq_eigenvalues hS.isHermitian]
  have hmem := hT.re_inner_apply_self_mem_convexHull_eigenvalues_comp_perm hn
    (colOrthonormalBasis hV)
  simpa only [re_inner_toEuclideanLin_colOrthonormalBasis S hV] using hmem

/-- **Karamata's inequality for the hinge Gaussian expectations**: for $\Sigma \succeq 0$,
$V \in O(p)$, and $\tau \in \mathbb{R}$,
$\sum_{i=1}^p h_\tau((V^\top \Sigma V)_{i,i}) \le \sum_{i=1}^p h_\tau(\lambda_i(\Sigma))$. -/
theorem sum_hingeGaussianExpectation_diag_le_sortedEigenvalues {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (τ : ℝ) :
    ∑ i : Fin p, hingeGaussianExpectation τ ((Vᵀ * S * V) i i) ≤
      ∑ i : Fin p, hingeGaussianExpectation τ (sortedEigenvalues S i) :=
  (isMajorizedBy_diag_conj_sortedEigenvalues hS hV).sum_comp_le_of_convexOn
    (convexOn_hingeGaussianExpectation τ) (fun _ ↦ Set.mem_univ _)

/-! ### Lemma 4: Threshold relaxation dominates every basis -/

/-- For $\tau \ge 0$, the threshold relaxation objective
$d\tau + \sum_{i=1}^p \mathbb{E}(\lambda_i Z_i^2 - \tau)_+$ is nonnegative. -/
theorem thresholdRelaxationObj_nonneg {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ thresholdRelaxationObj d lam τ := by
  rw [thresholdRelaxationObj_def]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) hτ)
    (sum_nonneg fun i _ ↦ hingeGaussianExpectation_nonneg τ (lam i))

/-- The image of $[0, \infty)$ under `thresholdRelaxationObj d lam` is bounded below by $0$. -/
theorem bddBelow_image_thresholdRelaxationObj {p : ℕ} (d : ℕ) (lam : Fin p → ℝ) :
    BddBelow (thresholdRelaxationObj d lam '' Set.Ici 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact thresholdRelaxationObj_nonneg d lam hτ

private theorem integrable_topThresholdObj_sqProjVec {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (V : Matrix (Fin p) (Fin p) ℝ) (τ : ℝ) :
    Integrable (fun g ↦ topThresholdObj d (sqProjVec V g) τ) (multivariateGaussian 0 S) := by
  simp only [topThresholdObj_def]
  exact (integrable_const ((d : ℝ) * τ)).add
    (integrable_finsetSum univ fun i _ ↦
      integrable_posPart_sqProjVec_sub_multivariateGaussian hS V τ i)

private theorem integral_topThresholdObj_sqProjVec_le {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (τ : ℝ) :
    (∫ g, topThresholdObj d (sqProjVec V g) τ ∂multivariateGaussian 0 S) ≤
      thresholdRelaxationObj d (sortedEigenvalues S) τ := by
  have hint_sum : Integrable (fun g ↦ ∑ i : Fin p, (sqProjVec V g i - τ)⁺)
      (multivariateGaussian 0 S) :=
    integrable_finsetSum univ fun i _ ↦
      integrable_posPart_sqProjVec_sub_multivariateGaussian hS V τ i
  have hint_eq : (∫ g, topThresholdObj d (sqProjVec V g) τ ∂multivariateGaussian 0 S) =
      (d : ℝ) * τ + ∑ i : Fin p, hingeGaussianExpectation τ ((Vᵀ * S * V) i i) := by
    simp only [topThresholdObj_def]
    rw [integral_add (integrable_const ((d : ℝ) * τ)) hint_sum,
      integral_const, probReal_univ, one_smul,
      integral_finsetSum univ fun i _ ↦
        integrable_posPart_sqProjVec_sub_multivariateGaussian hS V τ i]
    congr 1
    exact sum_congr rfl fun i _ ↦
      integral_posPart_sqProjVec_sub_eq_hingeGaussianExpectation hS V τ i
  rw [hint_eq, thresholdRelaxationObj_def]
  exact add_le_add_right (sum_hingeGaussianExpectation_diag_le_sortedEigenvalues hS hV τ) _

/-- For every $d \in \mathbb{N}$, $\Sigma \succeq 0$, $V \in O(p)$, and $\tau \ge 0$, the retained
energy $\mathcal{R}_d(V; \Sigma)$ is bounded above by the threshold relaxation objective at
$\tau$: $\mathcal{R}_d(V; \Sigma) \le d\tau + \sum_{i=1}^p h_\tau(\lambda_i)$. -/
theorem retainedEnergy_le_thresholdRelaxationObj {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    retainedEnergy d V S ≤ thresholdRelaxationObj d (sortedEigenvalues S) τ := by
  rw [retainedEnergy_def]
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun g ↦ topEnergy_nonneg d (sqProjVec_nonneg V g))
    (integrable_topThresholdObj_sqProjVec d hS V τ)
    (Filter.Eventually.of_forall fun g ↦
      topEnergy_le_topThresholdObj_of_nonneg d (sqProjVec V g) hτ)).trans
    (integral_topThresholdObj_sqProjVec_le d hS hV τ)

/-- **Threshold relaxation dominates every basis**: for every $d \in \mathbb{N}$,
$\Sigma \succeq 0$ with sorted eigenvalues $\lambda$, and $V \in O(p)$,
$\mathcal{R}_d(V; \Sigma) \le \mathsf{U}_d(\lambda)$. -/
theorem retainedEnergy_le_thresholdRelaxation {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    retainedEnergy d V S ≤ thresholdRelaxation d (sortedEigenvalues S) := by
  rw [thresholdRelaxation_def]
  refine le_csInf
    ((Set.nonempty_Ici (a := (0 : ℝ))).image (thresholdRelaxationObj d (sortedEigenvalues S))) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact retainedEnergy_le_thresholdRelaxationObj d hS hV hτ

/-- **Threshold relaxation bounds optimal nonlinear retained energy**: for every $d \in \mathbb{N}$
and $\Sigma \succeq 0$ with sorted eigenvalues $\lambda$,
$\mathrm{OPT}_d(\Sigma) \le \mathsf{U}_d(\lambda)$. -/
theorem optRetainedEnergy_le_thresholdRelaxation {p : ℕ} (d : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    optRetainedEnergy d S ≤ thresholdRelaxation d (sortedEigenvalues S) := by
  have : Nonempty (Matrix.orthogonalGroup (Fin p) ℝ) := ⟨⟨1, Submonoid.one_mem _⟩⟩
  rw [optRetainedEnergy_def]
  exact ciSup_le fun V ↦ retainedEnergy_le_thresholdRelaxation d hS V.2

end Papers.arxiv_2607_15035

end
