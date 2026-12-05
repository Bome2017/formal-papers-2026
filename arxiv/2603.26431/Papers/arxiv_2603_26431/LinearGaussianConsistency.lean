module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26431.LinearGaussianKernels

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Multi-Stage Exactness and $W_2$-Consistency of Gaussian Tilting

This module proves the multi-stage Gaussian posterior precision recursion, the closed-form
linear-Gaussian expected information gain formula, exactness of the Gaussian tilting surrogate
$J_{\mathrm{tilt}}$ under Gaussian priors, $2$-Wasserstein consistency of $J_{\mathrm{tilt}}$
under $W_2$-convergent priors, and a concrete 2-stage, 2-sensor witness on
`EuclideanSpace ℝ (Fin 2)` (`arXiv:2603.26431v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.26431».lgPrefixPosteriorMean`,
  `Papers.«arxiv-2603.26431».ae_posterior_prefixObsKernel_lgStageObsKernel`: exact $k$-stage
  Gaussian posterior mean and deterministic precision update $(\Sigma_0^{-1} + F_k)^{-1}$.
* `Papers.«arxiv-2603.26431».eigObjectiveReal_lgStageObsKernel_eq_sum_log_det`: closed-form
  linear-Gaussian expected information gain
  $J_{\mathrm{EIG}} = \sum_{i=1}^M \frac{1}{2} \log \det(I + \Sigma_{i-1} F_i^\Delta)$.
* `Papers.«arxiv-2603.26431».tiltSurrogateObjective_lgStageObsKernel_eq_eigObjective`,
  `Papers.«arxiv-2603.26431».tiltSurrogateObjectiveReal_lgStageObsKernel_eq_eigObjectiveReal`:
  exactness of the Gaussian tilting surrogate in the linear-Gaussian setting with Gaussian prior.
* `Papers.«arxiv-2603.26431».tendsto_tiltSurrogateObjectiveReal_lgStageObsKernel`:
  $2$-Wasserstein stability and consistency of $J_{\mathrm{tilt}}$ as $p_k \to \mathcal{N}(m_0,
  \Sigma_0)$ in $W_2$.
* `Papers.«arxiv-2603.26431».exists_twoStage_linearGaussian_consistency_witness`: concrete
  2-stage, 2-sensor non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with exact objective
  value $\log 2 > 0$.

## Source correspondence

* Section 4.2 (`sections/theoretical_results.tex`, lines 118–281): closed-form linear-Gaussian
  expected information gain and consistency of the Gaussian tilting surrogate (exactness under
  Gaussian priors and $W_2$-convergence of the tilting surrogate).
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

section MultiStageConsistency

variable {ι_θ ι_y : Type*} [Fintype ι_θ] [DecidableEq ι_θ] [Fintype ι_y] [DecidableEq ι_y]

/-- Explicit measurable Gaussian posterior mean map for the $k$-stage prefix observation kernel
under binary weights:
$\hat{m}_k(y_{1:k}) = (\Sigma_0^{-1} + F_k)^{-1} (\Sigma_0^{-1} m_0 + \sum_{r < k} \sum_j
w_{r,j} H_{r,j}^\top R_{r,j}^{-1} (\mathrm{proj}(y_r)_j - b_{r,j}))$. -/
def lgPrefixPosteriorMean {M : ℕ} {d : Type*} [Fintype d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) (R : Fin M → d → Matrix ι_y ι_y ℝ)
    (w : Fin M → d → ℝ) (m₀ : EuclideanSpace ℝ ι_θ) (S₀ : Matrix ι_θ ι_θ ℝ)
    (k : ℕ) (hk : k ≤ M)
    (y_past : Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) : EuclideanSpace ℝ ι_θ :=
  (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹.toEuclideanLin
    (S₀⁻¹.toEuclideanLin m₀ +
      ∑ r : Fin k, ∑ j : d,
        w (Fin.castLE hk r) j •
          (H (Fin.castLE hk r) j).transpose.toEuclideanLin
            ((R (Fin.castLE hk r) j)⁻¹.toEuclideanLin
              (Sum.elim id (fun _ ↦ 0) (y_past r j) - b (Fin.castLE hk r) j)))

/-- Definitional unfolding of `lgPrefixPosteriorMean`. -/
theorem lgPrefixPosteriorMean_def {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (w : Fin M → d → ℝ)
    (m₀ : EuclideanSpace ℝ ι_θ) (S₀ : Matrix ι_θ ι_θ ℝ) (k : ℕ) (hk : k ≤ M)
    (y_past : Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) :
    lgPrefixPosteriorMean H b R w m₀ S₀ k hk y_past =
      (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹.toEuclideanLin
        (S₀⁻¹.toEuclideanLin m₀ +
          ∑ r : Fin k, ∑ j : d,
            w (Fin.castLE hk r) j •
              (H (Fin.castLE hk r) j).transpose.toEuclideanLin
                ((R (Fin.castLE hk r) j)⁻¹.toEuclideanLin
                  (Sum.elim id (fun _ ↦ 0) (y_past r j) - b (Fin.castLE hk r) j))) := by rfl

@[fun_prop]
private lemma measurable_lgPrefixPosteriorMean {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (w : Fin M → d → ℝ)
    (m₀ : EuclideanSpace ℝ ι_θ) (S₀ : Matrix ι_θ ι_θ ℝ) (k : ℕ) (hk : k ≤ M) :
    Measurable (lgPrefixPosteriorMean H b R w m₀ S₀ k hk) := by
  unfold lgPrefixPosteriorMean
  refine (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹.toEuclideanLin
    |>.continuous_of_finiteDimensional.measurable.comp (measurable_const.add ?_)
  refine Finset.measurable_sum Finset.univ fun r _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  refine Measurable.const_smul ?_ (w (Fin.castLE hk r) j)
  refine (H (Fin.castLE hk r) j).transpose.toEuclideanLin.continuous_of_finiteDimensional.measurable
    |>.comp ((R (Fin.castLE hk r) j)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable
      |>.comp (((measurable_id.sumElim measurable_const).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply r))).sub measurable_const))

/-- One-step recursion for `lgPrefixPosteriorMean` when appending a new stage `y_curr` via
`Fin.snoc`. -/
private lemma lgPrefixPosteriorMean_snoc {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    {R : Fin M → d → Matrix ι_y ι_y ℝ} (hR : ∀ i j, (R i j).PosDef)
    (w : Fin M → d → ℝ) (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef)
    (k : ℕ) (hk : k + 1 ≤ M) [DecidablePred fun j : d ↦ w ⟨k, hk⟩ j = 1]
    (y_past : Fin k → d → SensorObs (EuclideanSpace ℝ ι_y))
    (y_curr : d → SensorObs (EuclideanSpace ℝ ι_y)) :
    let F_k := accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
    let S_k := (S₀⁻¹ + F_k)⁻¹
    let m_k := lgPrefixPosteriorMean H b R w m₀ S₀ k (Nat.le_of_succ_le hk) y_past
    lgPrefixPosteriorMean H b R w m₀ S₀ (k + 1) hk (Fin.snoc y_past y_curr) =
      lgPosteriorMean (fun j : {j : d // w ⟨k, hk⟩ j = 1} ↦ H ⟨k, hk⟩ j.1)
        (fun j : {j : d // w ⟨k, hk⟩ j = 1} ↦ b ⟨k, hk⟩ j.1)
        (fun j : {j : d // w ⟨k, hk⟩ j = 1} ↦ R ⟨k, hk⟩ j.1) m_k S_k
        (projActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_curr) := by
  intro F_k S_k m_k
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  have hP_k_pd : (S₀⁻¹ + F_k).PosDef :=
    posDef_inv_add_of_posSemidef hS₀ (posSemidef_accumulatedFIM H hw_nn hR _)
  have hSk_inv : S_k⁻¹ = S₀⁻¹ + F_k :=
    Matrix.nonsing_inv_nonsing_inv (S₀⁻¹ + F_k) (isUnit_iff_ne_zero.mpr hP_k_pd.det_pos.ne')
  have hP_k_mul : (S₀⁻¹ + F_k) * S_k = 1 :=
    Matrix.mul_nonsing_inv (S₀⁻¹ + F_k) (isUnit_iff_ne_zero.mpr hP_k_pd.det_pos.ne')
  have hSmk : S_k⁻¹.toEuclideanLin m_k =
      S₀⁻¹.toEuclideanLin m₀ +
        ∑ r : Fin k, ∑ j : d,
          w (Fin.castLE (Nat.le_of_succ_le hk) r) j •
            (H (Fin.castLE (Nat.le_of_succ_le hk) r) j).transpose.toEuclideanLin
              ((R (Fin.castLE (Nat.le_of_succ_le hk) r) j)⁻¹.toEuclideanLin
                (Sum.elim id (fun _ ↦ 0) (y_past r j) -
                  b (Fin.castLE (Nat.le_of_succ_le hk) r) j)) := by
    rw [hSk_inv]; dsimp only [m_k, lgPrefixPosteriorMean]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hP_k_mul, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hF_succ : S₀⁻¹ + accumulatedFIM w H R ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
      S_k⁻¹ + ∑ j : {j : d // w ⟨k, hk⟩ j = 1},
        (H ⟨k, hk⟩ j.1).transpose * (R ⟨k, hk⟩ j.1)⁻¹ * H ⟨k, hk⟩ j.1 := by
    rw [accumulatedFIM_mk_succ w H R k hk, hSk_inv, add_assoc,
      stageFIMIncrement_eq_sum_active (w ⟨k, hk⟩) (hw_bin ⟨k, hk⟩)]
  have hcurr_sum :
      ∑ j : d, w ⟨k, hk⟩ j •
          (H ⟨k, hk⟩ j).transpose.toEuclideanLin
            ((R ⟨k, hk⟩ j)⁻¹.toEuclideanLin (Sum.elim id (fun _ ↦ 0) (y_curr j) - b ⟨k, hk⟩ j)) =
      ∑ j : {j : d // w ⟨k, hk⟩ j = 1},
          (H ⟨k, hk⟩ j.1).transpose.toEuclideanLin
            ((R ⟨k, hk⟩ j.1)⁻¹.toEuclideanLin
              (projActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_curr j - b ⟨k, hk⟩ j.1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : d ↦ w ⟨k, hk⟩ j = 1)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : d ↦ ¬ w ⟨k, hk⟩ j = 1),
        w ⟨k, hk⟩ j • (H ⟨k, hk⟩ j).transpose.toEuclideanLin
          ((R ⟨k, hk⟩ j)⁻¹.toEuclideanLin (Sum.elim id (fun _ ↦ 0) (y_curr j) - b ⟨k, hk⟩ j)) =
        0 := Finset.sum_eq_zero fun j hj ↦ by
      simp [(hw_bin ⟨k, hk⟩ j).resolve_right (Finset.mem_filter.mp hj).2]
    rw [hz, add_zero,
      Finset.sum_subtype (Finset.univ.filter (fun j : d ↦ w ⟨k, hk⟩ j = 1))
        (p := fun j : d ↦ w ⟨k, hk⟩ j = 1) (fun j ↦ by simp)
        (fun j ↦ w ⟨k, hk⟩ j • (H ⟨k, hk⟩ j).transpose.toEuclideanLin
          ((R ⟨k, hk⟩ j)⁻¹.toEuclideanLin (Sum.elim id (fun _ ↦ 0) (y_curr j) - b ⟨k, hk⟩ j)))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2, projActive_apply]
  have hpast_sum :
      ∑ r : Fin k, ∑ j : d,
          w (Fin.castLE hk r.castSucc) j •
            (H (Fin.castLE hk r.castSucc) j).transpose.toEuclideanLin
              ((R (Fin.castLE hk r.castSucc) j)⁻¹.toEuclideanLin
                (Sum.elim id (fun _ ↦ 0)
                  (Fin.snoc (α := fun _ : Fin (k + 1) ↦ d → SensorObs (EuclideanSpace ℝ ι_y))
                    y_past y_curr r.castSucc j) -
                  b (Fin.castLE hk r.castSucc) j)) =
      ∑ r : Fin k, ∑ j : d,
          w (Fin.castLE (Nat.le_of_succ_le hk) r) j •
            (H (Fin.castLE (Nat.le_of_succ_le hk) r) j).transpose.toEuclideanLin
              ((R (Fin.castLE (Nat.le_of_succ_le hk) r) j)⁻¹.toEuclideanLin
                (Sum.elim id (fun _ ↦ 0) (y_past r j) -
                  b (Fin.castLE (Nat.le_of_succ_le hk) r) j)) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hle : Fin.castLE hk r.castSucc = Fin.castLE (Nat.le_of_succ_le hk) r := rfl
      rw [Fin.snoc_castSucc, hle]
  have hlast_eq : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
  rw [lgPosteriorMean_def, lgPrefixPosteriorMean_def, hF_succ, hSmk]
  congr 1
  rw [Fin.sum_univ_castSucc, add_assoc]
  congr 1
  rw [hpast_sum, hlast_eq]
  congr 1
  simpa only [Fin.snoc_last] using hcurr_sum

/-- Explicit Markov kernel realizing the exact $k$-stage Gaussian posterior
$y_{1:k} \mapsto \mathcal{N}(\hat{m}_k(y_{1:k}), (\Sigma_0^{-1} + F_k)^{-1})$. -/
private def lgPrefixPosteriorKernel {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (w : Fin M → d → ℝ)
    (m₀ : EuclideanSpace ℝ ι_θ) (S₀ : Matrix ι_θ ι_θ ℝ) (k : ℕ) (hk : k ≤ M) :
    Kernel (Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) (EuclideanSpace ℝ ι_θ) :=
  additiveNoiseKernel (measurable_lgPrefixPosteriorMean H b R w m₀ S₀ k hk)
    (multivariateGaussian (0 : EuclideanSpace ℝ ι_θ)
      (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹)

private instance isMarkovKernel_lgPrefixPosteriorKernel {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    (R : Fin M → d → Matrix ι_y ι_y ℝ) (w : Fin M → d → ℝ)
    (m₀ : EuclideanSpace ℝ ι_θ) (S₀ : Matrix ι_θ ι_θ ℝ) (k : ℕ) (hk : k ≤ M) :
    IsMarkovKernel (lgPrefixPosteriorKernel H b R w m₀ S₀ k hk) := by
  unfold lgPrefixPosteriorKernel; infer_instance

private lemma lgPrefixPosteriorKernel_apply {M : ℕ} {d : Type*} [Fintype d]
    (H : Fin M → d → Matrix ι_y ι_θ ℝ) (b : Fin M → d → EuclideanSpace ℝ ι_y)
    {R : Fin M → d → Matrix ι_y ι_y ℝ} (hR : ∀ i j, (R i j).PosDef)
    {w : Fin M → d → ℝ} (hw_nn : ∀ i j, 0 ≤ w i j)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef)
    (k : ℕ) (hk : k ≤ M) (y_past : Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) :
    lgPrefixPosteriorKernel H b R w m₀ S₀ k hk y_past =
      multivariateGaussian (lgPrefixPosteriorMean H b R w m₀ S₀ k hk y_past)
        (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹ := by
  have hF_psd : (accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩).PosSemidef :=
    posSemidef_accumulatedFIM H hw_nn hR ⟨k, Nat.lt_succ_of_le hk⟩
  have hS_k : (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹.PosSemidef :=
    (posDef_inv_add_of_posSemidef hS₀ hF_psd).inv.posSemidef
  unfold lgPrefixPosteriorKernel; rw [additiveNoiseKernel_apply]
  have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι_θ)
    hS_k (lgPrefixPosteriorMean H b R w m₀ S₀ k hk y_past) 1
  simpa only [one_smul, one_pow, add_zero] using hm

/-- **Multi-stage linear-Gaussian posterior precision recursion**: under binary weights
$w_{i, j} \in \{0, 1\}$, positive-definite prior covariance $\Sigma_0$, and positive-definite noise
covariances $R_{i, j}$, the posterior after $k \le M$ stages agrees almost everywhere with
$\mathcal{N}(\hat{m}_k(y_{1:k}), (\Sigma_0^{-1} + F_k)^{-1})$ where $F_k$ is `accumulatedFIM`. -/
theorem ae_posterior_prefixObsKernel_lgStageObsKernel {M : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef)
    (k : ℕ) (hk : k ≤ M) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    ∀ᵐ y_past ∂((prefixObsKernel κ k hk) ∘ₘ multivariateGaussian m₀ S₀),
      ((prefixObsKernel κ k hk) † (multivariateGaussian m₀ S₀)) y_past =
        multivariateGaussian (lgPrefixPosteriorMean H b R w m₀ S₀ k hk y_past)
          (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩)⁻¹ := by
  classical
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  have hcomp_ind : ∀ (k : ℕ) (hk : k ≤ M),
      ((prefixObsKernel κ k hk) ∘ₘ multivariateGaussian m₀ S₀) ⊗ₘ
          lgPrefixPosteriorKernel H b R w m₀ S₀ k hk =
        ((multivariateGaussian m₀ S₀) ⊗ₘ prefixObsKernel κ k hk).map Prod.swap := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hconst : prefixObsKernel κ 0 hk =
          Kernel.const (EuclideanSpace ℝ ι_θ) (Measure.dirac isEmptyElim) :=
        Kernel.ext fun θ ↦ by
          rw [prefixObsKernel_def, trajObsKernel_apply, Kernel.const_apply, Measure.pi_of_empty]
      have hmean0 : ∀ y, lgPrefixPosteriorMean H b R w m₀ S₀ 0 hk y = m₀ := fun y ↦ by
        simp only [lgPrefixPosteriorMean_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        rw [accumulatedFIM_mk_zero, add_zero,
          Matrix.nonsing_inv_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'),
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
          Matrix.mul_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'), Matrix.toLpLin_one,
          LinearMap.id_apply]
      have hpost0 : lgPrefixPosteriorKernel H b R w m₀ S₀ 0 hk =
          Kernel.const _ (multivariateGaussian m₀ S₀) := Kernel.ext fun y ↦ by
        rw [lgPrefixPosteriorKernel_apply H b hR hw_nn m₀ hS₀ 0 hk y, hmean0 y, Kernel.const_apply,
          accumulatedFIM_mk_zero, add_zero,
          Matrix.nonsing_inv_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')]
      have hcomp_c : Kernel.const (EuclideanSpace ℝ ι_θ)
          (Measure.dirac (isEmptyElim : Fin 0 → d → SensorObs (EuclideanSpace ℝ ι_y))) ∘ₘ
            multivariateGaussian m₀ S₀ = Measure.dirac isEmptyElim := by
        ext s hs
        rw [Measure.bind_apply hs (Kernel.const _ _).aemeasurable]
        simp [Kernel.const_apply]
      rw [hconst, hpost0, hcomp_c, Measure.compProd_const, Measure.compProd_const,
        Measure.prod_swap]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ M := Nat.le_of_succ_le hk
      have hih := ih hk_le
      let e_snoc : ((Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) ×
          (d → SensorObs (EuclideanSpace ℝ ι_y))) ≃ᵐ
          (Fin (k + 1) → d → SensorObs (EuclideanSpace ℝ ι_y)) :=
        (MeasurableEquiv.prodComm).trans
          (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ d → SensorObs (EuclideanSpace ℝ ι_y)) (Fin.last k)).symm
      have hsnoc_eq : (fun p : (Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) ×
          (d → SensorObs (EuclideanSpace ℝ ι_y)) ↦ Fin.snoc p.1 p.2) = ⇑e_snoc := by
        ext ⟨yp, yc⟩ j; simp [e_snoc]; rfl
      let κ_past := prefixObsKernel κ k hk_le
      let κ_curr := κ ⟨k, hk⟩
      have hsucc : prefixObsKernel κ (k + 1) hk = (κ_past ×ₖ κ_curr).map e_snoc := by
        rw [prefixObsKernel_succ_eq_map_snoc κ k hk, hsnoc_eq]
      let H' : {j : d // w ⟨k, hk⟩ j = 1} → Matrix ι_y ι_θ ℝ := fun j ↦ H ⟨k, hk⟩ j.1
      let b' : {j : d // w ⟨k, hk⟩ j = 1} → EuclideanSpace ℝ ι_y := fun j ↦ b ⟨k, hk⟩ j.1
      let R' : {j : d // w ⟨k, hk⟩ j = 1} → Matrix ι_y ι_y ℝ := fun j ↦ R ⟨k, hk⟩ j.1
      have hR' : ∀ j, (R' j).PosDef := fun j ↦ hR ⟨k, hk⟩ j.1
      let κ_act := lgActiveKernel H' b' R'
      have hcurr_map : κ_curr = κ_act.map (embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩)) :=
        lgStageObsKernel_eq_map_embedActive (H ⟨k, hk⟩) (b ⟨k, hk⟩) (R ⟨k, hk⟩)
          (w ⟨k, hk⟩) (hw_bin ⟨k, hk⟩) (mem_Icc_of_binary (hw_bin ⟨k, hk⟩))
      set F_k := accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk_le⟩
      set S_k := (S₀⁻¹ + F_k)⁻¹
      have hS_k_pd : S_k.PosDef :=
        (posDef_inv_add_of_posSemidef hS₀ (posSemidef_accumulatedFIM H hw_nn hR _)).inv
      have hSk_inv : S_k⁻¹ = S₀⁻¹ + F_k := Matrix.nonsing_inv_nonsing_inv (S₀⁻¹ + F_k)
        (isUnit_iff_ne_zero.mpr (posDef_inv_add_of_posSemidef hS₀
          (posSemidef_accumulatedFIM H hw_nn hR _)).det_pos.ne')
      have hS_succ_eq :
          (S₀⁻¹ + accumulatedFIM w H R ⟨k + 1, Nat.lt_succ_of_le hk⟩)⁻¹ =
            (S_k⁻¹ + ∑ j : {j : d // w ⟨k, hk⟩ j = 1}, (H' j).transpose * (R' j)⁻¹ * H' j)⁻¹ := by
        congr 1
        rw [accumulatedFIM_mk_succ w H R k hk, hSk_inv, add_assoc,
          stageFIMIncrement_eq_sum_active (w ⟨k, hk⟩) (hw_bin ⟨k, hk⟩)]
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      rw [Measure.lintegral_compProd hf, lintegral_map hf measurable_swap, hsucc,
        Measure.compProd_map e_snoc.measurable,
        lintegral_map (f := fun p : EuclideanSpace ℝ ι_θ × _ ↦ f p.swap)
          (hf.comp measurable_swap)
          ((measurable_id (α := EuclideanSpace ℝ ι_θ)).prodMap e_snoc.measurable),
        ← Measure.map_comp _ _ e_snoc.measurable,
        lintegral_map (f := fun z ↦
            ∫⁻ b, f (z, b) ∂lgPrefixPosteriorKernel H b R w m₀ S₀ (k + 1) hk z)
          (Measurable.lintegral_kernel_prod_right' hf) e_snoc.measurable]
      have hmarg_step : ∀ (g : ((Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) ×
          (d → SensorObs (EuclideanSpace ℝ ι_y))) → ℝ≥0∞), Measurable g →
          ∫⁻ p, g p ∂((κ_past ×ₖ κ_curr) ∘ₘ multivariateGaussian m₀ S₀) =
            ∫⁻ y_past, ∫⁻ y_curr, g (y_past, y_curr)
              ∂(κ_curr ∘ₘ lgPrefixPosteriorKernel H b R w m₀ S₀ k hk_le y_past)
              ∂(κ_past ∘ₘ multivariateGaussian m₀ S₀) := fun g hg ↦ by
        rw [Measure.lintegral_bind (κ_past ×ₖ κ_curr).aemeasurable hg.aemeasurable]
        let G₁ : (Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) × EuclideanSpace ℝ ι_θ → ℝ≥0∞ :=
          fun q ↦ ∫⁻ y_curr, g (q.1, y_curr) ∂(κ_curr q.2)
        have hG₁ : Measurable G₁ :=
          Measurable.lintegral_kernel_prod_right' (κ := κ_curr.comap Prod.snd measurable_snd)
            (by fun_prop : Measurable (fun p : (_ × _) × _ ↦ g (p.1.1, p.2)))
        have hG₁_swap : Measurable (fun p : EuclideanSpace ℝ ι_θ ×
            (Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) ↦ G₁ p.swap) := hG₁.comp measurable_swap
        have h1 : ∫⁻ θ, ∫⁻ p, g p ∂((κ_past ×ₖ κ_curr) θ) ∂(multivariateGaussian m₀ S₀) =
            ∫⁻ q, G₁ q ∂(((multivariateGaussian m₀ S₀) ⊗ₘ κ_past).map Prod.swap) := by
          rw [lintegral_map hG₁ measurable_swap, Measure.lintegral_compProd hG₁_swap]
          refine lintegral_congr fun θ ↦ ?_
          rw [Kernel.prod_apply, lintegral_prod _ hg.aemeasurable]; rfl
        rw [h1, ← hih, Measure.lintegral_compProd hG₁]
        refine lintegral_congr fun y_past ↦ ?_
        have hg_sec : Measurable (fun y_curr ↦ g (y_past, y_curr)) := by fun_prop
        rw [Measure.lintegral_bind κ_curr.aemeasurable hg_sec.aemeasurable]
      let g_lhs : ((Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) ×
          (d → SensorObs (EuclideanSpace ℝ ι_y))) → ℝ≥0∞ :=
        fun a ↦ ∫⁻ θ, f (e_snoc a, θ) ∂lgPrefixPosteriorKernel H b R w m₀ S₀ (k + 1) hk (e_snoc a)
      have hg_lhs : Measurable g_lhs :=
        (Measurable.lintegral_kernel_prod_right' hf).comp e_snoc.measurable
      change ∫⁻ a, g_lhs a ∂((κ_past ×ₖ κ_curr) ∘ₘ multivariateGaussian m₀ S₀) = _
      rw [hmarg_step g_lhs hg_lhs]
      have hR_step :
          ∫⁻ p, f (e_snoc p.2, p.1) ∂((multivariateGaussian m₀ S₀) ⊗ₘ (κ_past ×ₖ κ_curr)) =
            ∫⁻ y_past, ∫⁻ θ, ∫⁻ y_curr, f (e_snoc (y_past, y_curr), θ)
              ∂(κ_curr θ) ∂(lgPrefixPosteriorKernel H b R w m₀ S₀ k hk_le y_past)
              ∂(κ_past ∘ₘ multivariateGaussian m₀ S₀) := by
        let G₂ : (Fin k → d → SensorObs (EuclideanSpace ℝ ι_y)) × EuclideanSpace ℝ ι_θ → ℝ≥0∞ :=
          fun q ↦ ∫⁻ y_curr, f (e_snoc (q.1, y_curr), q.2) ∂(κ_curr q.2)
        have hG₂ : Measurable G₂ :=
          Measurable.lintegral_kernel_prod_right' (κ := κ_curr.comap Prod.snd measurable_snd)
            (by fun_prop : Measurable (fun p : (_ × _) × _ ↦ f (e_snoc (p.1.1, p.2), p.1.2)))
        have h1 :
            ∫⁻ p, f (e_snoc p.2, p.1) ∂((multivariateGaussian m₀ S₀) ⊗ₘ (κ_past ×ₖ κ_curr)) =
              ∫⁻ q, G₂ q ∂(((multivariateGaussian m₀ S₀) ⊗ₘ κ_past).map Prod.swap) := by
          rw [lintegral_map hG₂ measurable_swap,
            Measure.lintegral_compProd (f := fun p ↦ f (e_snoc p.2, p.1)) (by fun_prop),
            Measure.lintegral_compProd (f := fun p ↦ G₂ p.swap) (hG₂.comp measurable_swap)]
          refine lintegral_congr fun θ ↦ ?_
          have hf_θ : Measurable (fun p ↦ f (e_snoc p, θ)) := by fun_prop
          rw [Kernel.prod_apply, lintegral_prod _ hf_θ.aemeasurable]; rfl
        rw [h1, ← hih, Measure.lintegral_compProd hG₂]
      dsimp only [Prod.map, Prod.swap, id]
      rw [hR_step]
      refine lintegral_congr fun y_past ↦ ?_
      set m_k := lgPrefixPosteriorMean H b R w m₀ S₀ k hk_le y_past
      have hpk : lgPrefixPosteriorKernel H b R w m₀ S₀ k hk_le y_past =
          multivariateGaussian m_k S_k :=
        lgPrefixPosteriorKernel_apply H b hR hw_nn m₀ hS₀ k hk_le y_past
      have hg_yp : Measurable (fun y_curr ↦ g_lhs (y_past, y_curr)) := by fun_prop
      rw [hpk, hcurr_map, ← Measure.map_comp _ _ measurable_embedActive,
        lintegral_map (f := fun y_curr ↦ g_lhs (y_past, y_curr)) hg_yp measurable_embedActive]
      have hsingle :
          (κ_act ∘ₘ multivariateGaussian m_k S_k) ⊗ₘ lgPosteriorKernel H' b' R' m_k S_k =
            ((multivariateGaussian m_k S_k) ⊗ₘ κ_act).map Prod.swap := by
        rw [← compProd_posterior_eq_map_swap]
        refine Measure.compProd_congr ?_
        filter_upwards [ae_posterior_lgActiveKernel_multivariateGaussian H' b' hR' m_k hS_k_pd]
          with y_act hy_act
        rw [hy_act, lgPosteriorKernel_apply H' b' hR' m_k hS_k_pd y_act]
      let φ : ({j : d // w ⟨k, hk⟩ j = 1} → EuclideanSpace ℝ ι_y) × EuclideanSpace ℝ ι_θ → ℝ≥0∞ :=
        fun p ↦ f (e_snoc (y_past, embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) p.1), p.2)
      have hφ : Measurable φ := hf.comp
        ((e_snoc.measurable.comp (measurable_const.prodMk
          (measurable_embedActive.comp measurable_fst))).prodMk measurable_snd)
      have hsingle_int :
          ∫⁻ p, φ p ∂((κ_act ∘ₘ multivariateGaussian m_k S_k) ⊗ₘ
              lgPosteriorKernel H' b' R' m_k S_k) =
            ∫⁻ p, φ p ∂(((multivariateGaussian m_k S_k) ⊗ₘ κ_act).map Prod.swap) := by
        rw [hsingle]
      rw [Measure.lintegral_compProd hφ, lintegral_map hφ measurable_swap,
        Measure.lintegral_compProd (f := fun p ↦ φ p.swap) (hφ.comp measurable_swap)] at hsingle_int
      have hLHS_eq :
          ∫⁻ y_act, ∫⁻ θ,
              f (e_snoc (y_past, embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act), θ)
            ∂(lgPrefixPosteriorKernel H b R w m₀ S₀ (k + 1) hk
              (e_snoc (y_past, embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act)))
            ∂(κ_act ∘ₘ multivariateGaussian m_k S_k) =
          ∫⁻ y_act, ∫⁻ θ, φ (y_act, θ) ∂(lgPosteriorKernel H' b' R' m_k S_k y_act)
            ∂(κ_act ∘ₘ multivariateGaussian m_k S_k) := by
        refine lintegral_congr fun y_act ↦ ?_
        have hsnoc_pt : e_snoc (y_past, embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act) =
            Fin.snoc y_past (embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act) :=
          (congrFun hsnoc_eq (y_past, embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act)).symm
        rw [lgPrefixPosteriorKernel_apply H b hR hw_nn m₀ hS₀ (k + 1) hk,
          lgPosteriorKernel_apply H' b' hR' m_k hS_k_pd y_act, hsnoc_pt,
          lgPrefixPosteriorMean_snoc H b hR w hw_bin m₀ hS₀ k hk y_past _,
          show projActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩)
              (embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩) y_act) = y_act from
            congrFun (projActive_comp_embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩)) y_act,
          hS_succ_eq, ← hsnoc_pt]
      have hRHS_eq :
          ∫⁻ θ, ∫⁻ y_curr, f (e_snoc (y_past, y_curr), θ)
            ∂((κ_act.map (embedActive (ι_y' := ι_y) (w_i := w ⟨k, hk⟩))) θ)
            ∂(multivariateGaussian m_k S_k) =
          ∫⁻ θ, ∫⁻ y_act, φ (y_act, θ) ∂(κ_act θ) ∂(multivariateGaussian m_k S_k) := by
        refine lintegral_congr fun θ ↦ ?_
        rw [Kernel.map_apply _ measurable_embedActive,
          lintegral_map (f := fun y_curr ↦ f (e_snoc (y_past, y_curr), θ)) (by fun_prop)
            measurable_embedActive]
      rw [hLHS_eq, hRHS_eq, hsingle_int]; rfl
  have hcomp_eq :
      ((prefixObsKernel κ k hk) ∘ₘ multivariateGaussian m₀ S₀) ⊗ₘ
          ((prefixObsKernel κ k hk) † (multivariateGaussian m₀ S₀)) =
        ((prefixObsKernel κ k hk) ∘ₘ multivariateGaussian m₀ S₀) ⊗ₘ
          lgPrefixPosteriorKernel H b R w m₀ S₀ k hk := by
    rw [compProd_posterior_eq_map_swap, hcomp_ind k hk]
  filter_upwards [Kernel.ae_eq_of_compProd_eq hcomp_eq] with y_past hy
  rw [hy, lgPrefixPosteriorKernel_apply H b hR hw_nn m₀ hS₀ k hk y_past]

/-- **Closed-form linear-Gaussian expected information gain**:
under binary sampling weights $w_{i, j} \in \{0, 1\}$, Gaussian prior $\mathcal{N}(m_0, \Sigma_0)$,
and positive-definite noise covariances $R_{i, j}$,
$J_{\mathrm{EIG}}(\mathcal{N}(m_0, \Sigma_0)) = \sum_{i=1}^M \frac{1}{2} \log \det(I + \Sigma_{i-1}
F_i^\Delta)$ where $\Sigma_{i-1} = (\Sigma_0^{-1} + F_{i-1})^{-1}$. -/
theorem eigObjectiveReal_lgStageObsKernel_eq_sum_log_det {M : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    eigObjectiveReal (multivariateGaussian m₀ S₀) (trajObsKernel M κ) =
      ∑ i : Fin M,
        2⁻¹ * Real.log (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
          stageFIMIncrement (w i) (H i) (R i)).det := by
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  have hstage_eq : ∀ i : Fin M,
      stageCondMI (multivariateGaussian m₀ S₀) κ i =
        ENNReal.ofReal (2⁻¹ * Real.log (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
          stageFIMIncrement (w i) (H i) (R i)).det) := fun i ↦ by
    have hS_i_pd : (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹.PosDef :=
      (posDef_inv_add_of_posSemidef hS₀ (posSemidef_accumulatedFIM H hw_nn hR i.castSucc)).inv
    rw [stageCondMI_def]
    have hae := ae_posterior_prefixObsKernel_lgStageObsKernel H b hR w hw_bin m₀ hS₀ i.1 i.isLt.le
    have hcongr :
        ∀ᵐ y_past ∂((prefixObsKernel κ i.1 i.isLt.le) ∘ₘ multivariateGaussian m₀ S₀),
          channelMutualInfo
            (((prefixObsKernel κ i.1 i.isLt.le) † (multivariateGaussian m₀ S₀)) y_past) (κ i) =
          ENNReal.ofReal (2⁻¹ * Real.log (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
            stageFIMIncrement (w i) (H i) (R i)).det) := by
      filter_upwards [hae] with y_past hy
      rw [hy]
      exact channelMutualInfo_multivariateGaussian_lgStageObsKernel (H i) (b i) (hR i) (w i)
        (hw_bin i) (mem_Icc_of_binary (hw_bin i)) _ hS_i_pd
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  have hfin : eigObjective (multivariateGaussian m₀ S₀) (trajObsKernel M κ) ≠ ∞ := by
    rw [eigObjective_trajObsKernel_eq_sum_stageCondMI]
    simp_rw [hstage_eq]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [eigObjectiveReal_trajObsKernel_eq_sum_stageCondMIReal _ _ hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS_i_pd : (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹.PosDef :=
    (posDef_inv_add_of_posSemidef hS₀ (posSemidef_accumulatedFIM H hw_nn hR i.castSucc)).inv
  have hFΔ_psd : (stageFIMIncrement (w i) (H i) (R i)).PosSemidef :=
    posSemidef_stageFIMIncrement (H i) (hw_nn i) (hR i)
  have hdet_ge_one : 1 ≤ (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
      stageFIMIncrement (w i) (H i) (R i)).det := by
    have hZ_le := tiltPartitionZ_le_one
      (multivariateGaussian m₀ (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹) m₀ hFΔ_psd
    rw [tiltPartitionZ_multivariateGaussian_eq m₀ hS_i_pd.posSemidef hFΔ_psd] at hZ_le
    have hdet_pos : 0 < (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
        stageFIMIncrement (w i) (H i) (R i)).det := by
      rw [← det_mul_inv_add_eq_det_one_add_mul hS_i_pd]
      exact mul_pos hS_i_pd.det_pos (posDef_inv_add_of_posSemidef hS_i_pd hFΔ_psd).det_pos
    by_contra hlt; push Not at hlt
    have hpow_gt : 1 < (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
        stageFIMIncrement (w i) (H i) (R i)).det ^ (-(1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hdet_pos]
      exact Real.one_lt_exp_iff.mpr
        (mul_pos_of_neg_of_neg (Real.log_neg hdet_pos hlt) (by norm_num))
    linarith
  rw [stageCondMIReal_def, hstage_eq i,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg hdet_ge_one))]

/-- **Telescoped closed-form linear-Gaussian expected information gain** (Proposition 2(1)):
$J_{\mathrm{EIG}}(\mathcal{N}(m_0, \Sigma_0)) = \frac{1}{2} \log \det(I + \Sigma_0 F_M)$. -/
theorem eigObjectiveReal_lgStageObsKernel_eq_log_det {M : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    eigObjectiveReal (multivariateGaussian m₀ S₀) (trajObsKernel M κ) =
      2⁻¹ * Real.log (1 + S₀ * accumulatedFIM w H R (Fin.last M)).det := by
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  have hP_pd : ∀ k : Fin (M + 1), (S₀⁻¹ + accumulatedFIM w H R k).PosDef := fun k ↦
    posDef_inv_add_of_posSemidef hS₀ (posSemidef_accumulatedFIM H hw_nn hR k)
  have hterm : ∀ i : Fin M,
      Real.log (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
          stageFIMIncrement (w i) (H i) (R i)).det =
        Real.log (S₀⁻¹ + accumulatedFIM w H R i.succ).det -
          Real.log (S₀⁻¹ + accumulatedFIM w H R i.castSucc).det := fun i ↦ by
    have hS_i_pd : (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹.PosDef := (hP_pd i.castSucc).inv
    have hdet_eq :
        (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
            stageFIMIncrement (w i) (H i) (R i)).det =
          (S₀⁻¹ + accumulatedFIM w H R i.succ).det /
            (S₀⁻¹ + accumulatedFIM w H R i.castSucc).det := by
      have hmul := det_mul_inv_add_eq_det_one_add_mul
        (F := stageFIMIncrement (w i) (H i) (R i)) hS_i_pd
      rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hP_pd i.castSucc).det_pos.ne'),
        add_assoc, ← accumulatedFIM_succ, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        inv_mul_eq_div] at hmul
      exact hmul.symm
    rw [hdet_eq, Real.log_div (hP_pd i.succ).det_pos.ne' (hP_pd i.castSucc).det_pos.ne']
  have htelescope : ∀ (k : ℕ) (hk : k ≤ M),
      ∑ i : Fin k,
        (Real.log (S₀⁻¹ + accumulatedFIM w H R ⟨i.1 + 1, by omega⟩).det -
         Real.log (S₀⁻¹ + accumulatedFIM w H R ⟨i.1, by omega⟩).det) =
      Real.log (S₀⁻¹ + accumulatedFIM w H R ⟨k, Nat.lt_succ_of_le hk⟩).det -
        Real.log (S₀⁻¹ + accumulatedFIM w H R 0).det := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  rw [eigObjectiveReal_lgStageObsKernel_eq_sum_log_det H b hR w hw_bin m₀ hS₀, ← Finset.mul_sum]
  congr 1
  simp_rw [hterm]
  have hsum_eq :
      (∑ i : Fin M,
        (Real.log (S₀⁻¹ + accumulatedFIM w H R i.succ).det -
         Real.log (S₀⁻¹ + accumulatedFIM w H R i.castSucc).det)) =
      Real.log (S₀⁻¹ + accumulatedFIM w H R (Fin.last M)).det -
        Real.log (S₀⁻¹ + accumulatedFIM w H R 0).det :=
    htelescope M le_rfl
  change (∑ i : Fin M,
      (Real.log (S₀⁻¹ + accumulatedFIM w H R i.succ).det -
       Real.log (S₀⁻¹ + accumulatedFIM w H R i.castSucc).det)) =
    Real.log (1 + S₀ * accumulatedFIM w H R (Fin.last M)).det
  rw [hsum_eq, accumulatedFIM_zero, add_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_inv, sub_neg_eq_add, add_comm,
    ← Real.log_mul hS₀.det_pos.ne' (hP_pd (Fin.last M)).det_pos.ne',
    det_mul_inv_add_eq_det_one_add_mul hS₀]

/-- **Linear-Gaussian exactness of the Gaussian tilting surrogate (extended-real form)**:
for a Gaussian prior $p_0 = \mathcal{N}(m_0, \Sigma_0)$ and $\theta_{\mathrm{ref}} = m_0$,
$J_{\mathrm{tilt}}(p_0) = J_{\mathrm{EIG}}(p_0)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tiltSurrogateObjective_lgStageObsKernel_eq_eigObjective {M : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    tiltSurrogateObjective (multivariateGaussian m₀ S₀) m₀ (accumulatedFIM w H R) κ =
      eigObjective (multivariateGaussian m₀ S₀) (trajObsKernel M κ) := by
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  rw [tiltSurrogateObjective_def, eigObjective_trajObsKernel_eq_sum_stageCondMI]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hF_psd := posSemidef_accumulatedFIM H hw_nn hR i.castSucc
  have hS_i_pd := (posDef_inv_add_of_posSemidef hS₀ hF_psd).inv
  rw [tiltedMeasure_multivariateGaussian_eq m₀ hS₀ hF_psd,
    channelMutualInfo_multivariateGaussian_lgStageObsKernel (H i) (b i) (hR i) (w i)
      (hw_bin i) (mem_Icc_of_binary (hw_bin i)) m₀ hS_i_pd,
    stageCondMI_def]
  have hae := ae_posterior_prefixObsKernel_lgStageObsKernel H b hR w hw_bin m₀ hS₀ i.1 i.isLt.le
  have hcongr :
      ∀ᵐ y_past ∂((prefixObsKernel κ i.1 i.isLt.le) ∘ₘ multivariateGaussian m₀ S₀),
        channelMutualInfo
          (((prefixObsKernel κ i.1 i.isLt.le) † (multivariateGaussian m₀ S₀)) y_past) (κ i) =
        ENNReal.ofReal (2⁻¹ * Real.log (1 + (S₀⁻¹ + accumulatedFIM w H R i.castSucc)⁻¹ *
          stageFIMIncrement (w i) (H i) (R i)).det) := by
    filter_upwards [hae] with y_past hy
    rw [hy]
    exact channelMutualInfo_multivariateGaussian_lgStageObsKernel (H i) (b i) (hR i) (w i)
      (hw_bin i) (mem_Icc_of_binary (hw_bin i)) _ hS_i_pd
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- **Linear-Gaussian exactness of the Gaussian tilting surrogate (real-valued form)**:
for a Gaussian prior $p_0 = \mathcal{N}(m_0, \Sigma_0)$ and $\theta_{\mathrm{ref}} = m_0$,
$J_{\mathrm{tilt}}(p_0) = J_{\mathrm{EIG}}(p_0)$. -/
theorem tiltSurrogateObjectiveReal_lgStageObsKernel_eq_eigObjectiveReal {M : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    tiltSurrogateObjectiveReal (multivariateGaussian m₀ S₀) m₀ (accumulatedFIM w H R) κ =
      eigObjectiveReal (multivariateGaussian m₀ S₀) (trajObsKernel M κ) := by
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  have hterm_fin : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      channelMutualInfo
        (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ (accumulatedFIM w H R i.castSucc))
        (κ i) ≠ ∞ := fun i _ ↦ by
    have hF_psd := posSemidef_accumulatedFIM H hw_nn hR i.castSucc
    have hS_i_pd := (posDef_inv_add_of_posSemidef hS₀ hF_psd).inv
    rw [tiltedMeasure_multivariateGaussian_eq m₀ hS₀ hF_psd,
      channelMutualInfo_multivariateGaussian_lgStageObsKernel (H i) (b i) (hR i) (w i)
        (hw_bin i) (mem_Icc_of_binary (hw_bin i)) m₀ hS_i_pd]
    exact ENNReal.ofReal_ne_top
  rw [tiltSurrogateObjectiveReal_def, ← ENNReal.toReal_sum hterm_fin, ← tiltSurrogateObjective_def,
    tiltSurrogateObjective_lgStageObsKernel_eq_eigObjective H b hR w hw_bin m₀ hS₀,
    eigObjectiveReal_def]

/-- **$2$-Wasserstein consistency of the Gaussian tilting surrogate in the linear-Gaussian
setting**: for any sequence of probability measures $(p_k)$ converging in $W_2$ to
$\mathcal{N}(m_0, \Sigma_0)$ with positive-definite $\Sigma_0$, setting
$\theta_{\mathrm{ref}} = \mathbb{E}_{p_k}[\theta]$ yields
$J_{\mathrm{tilt}}(p_k) \to J_{\mathrm{EIG}}(\mathcal{N}(m_0, \Sigma_0))$. -/
theorem tendsto_tiltSurrogateObjectiveReal_lgStageObsKernel {M : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (H : Fin M → d → Matrix ι_y ι_θ ℝ)
    (b : Fin M → d → EuclideanSpace ℝ ι_y) {R : Fin M → d → Matrix ι_y ι_y ℝ}
    (hR : ∀ i j, (R i j).PosDef) (w : Fin M → d → ℝ)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (m₀ : EuclideanSpace ℝ ι_θ) {S₀ : Matrix ι_θ ι_θ ℝ} (hS₀ : S₀.PosDef)
    {p : ℕ → Measure (EuclideanSpace ℝ ι_θ)} (hp : ∀ k, IsProbabilityMeasure (p k))
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) (multivariateGaussian m₀ S₀))
      atTop (𝓝 0)) :
    let κ : Fin M → Kernel (EuclideanSpace ℝ ι_θ) (d → SensorObs (EuclideanSpace ℝ ι_y)) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    Tendsto
      (fun k ↦ tiltSurrogateObjectiveReal (p k) (∫ θ, θ ∂(p k)) (accumulatedFIM w H R) κ)
      atTop
      (𝓝 (eigObjectiveReal (multivariateGaussian m₀ S₀) (trajObsKernel M κ))) := by
  classical
  intro κ
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ (mem_Icc_of_binary (hw_bin i) j).1
  rw [← tiltSurrogateObjectiveReal_lgStageObsKernel_eq_eigObjectiveReal H b hR w hw_bin m₀ hS₀]
  simp_rw [tiltSurrogateObjectiveReal_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  set F_i := accumulatedFIM w H R i.castSucc
  have hF_i : F_i.PosSemidef := posSemidef_accumulatedFIM H hw_nn hR i.castSucc
  let H' : {j : d // w i j = 1} → Matrix ι_y ι_θ ℝ := fun j ↦ H i j.1
  let b' : {j : d // w i j = 1} → EuclideanSpace ℝ ι_y := fun j ↦ b i j.1
  let R' : {j : d // w i j = 1} → Matrix ι_y ι_y ℝ := fun j ↦ R i j.1
  have hR' : ∀ j, (R' j).PosDef := fun j ↦ hR i j.1
  have h₀ : TauCeti.HasFiniteMoment 2 (multivariateGaussian m₀ S₀) := by
    refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
    refine (IsGaussian.memLp_two_id (μ := multivariateGaussian m₀ S₀)).congr_eNorm
      measurable_edist_right.aestronglyMeasurable (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])
  have hmom_k : ∀ᶠ k in atTop, TauCeti.HasFiniteMoment 2 (p k) := by
    refine (hW.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞))).mono fun k hk ↦ ?_
    have _ : IsProbabilityMeasure (p k) := hp k
    rw [TauCeti.wassersteinEDist_comm measurable_edist] at hk
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist h₀).2 hk.ne
  have _ : IsProbabilityMeasure (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i) :=
    isProbabilityMeasure_tiltedMeasure _ _ hF_i
  have hq₀_sq : Integrable (fun θ : EuclideanSpace ℝ ι_θ ↦ ‖θ‖ ^ 2)
      (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i) :=
    (hasFiniteMoment_tiltedMeasure _ h₀ m₀ hF_i).memLp_id.norm.integrable_sq
  have hg_conv :
      Tendsto (fun k ↦ ∫ θ, lgExpectedNegLogMarginal H' b' R'
          (tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i) θ
        ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i))
        atTop
        (𝓝 (∫ θ, lgExpectedNegLogMarginal H' b' R'
          (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i) θ
        ∂(tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i))) := by
    obtain ⟨hgu, _, _, hCg⟩ :=
      tendstoLocallyUniformly_lgExpectedNegLogMarginal_gaussian hp m₀ S₀ hW hF_i H' b' hR'
    refine tendsto_integral_tiltedMeasure_multivariateGaussian hp m₀ S₀ hW hF_i (fun k ↦ ?_) hgu hCg
    have _ : IsProbabilityMeasure (p k) := hp k
    have _ : IsProbabilityMeasure (tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i) :=
      isProbabilityMeasure_tiltedMeasure _ _ hF_i
    exact continuous_lgExpectedNegLogMarginal H' b' hR' _
  have hf_conv :
      Tendsto (fun k ↦ ∫ θ, lgExpectedNegLogLikelihood H' b' R' θ
        ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i))
        atTop
        (𝓝 (∫ θ, lgExpectedNegLogLikelihood H' b' R' θ
        ∂(tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i))) := by
    obtain ⟨_, _, hCf⟩ := exists_abs_lgExpectedNegLogLikelihood_le H' b' hR'
    have hconst_unif : TendstoLocallyUniformly
        (fun (_ : ℕ) θ ↦ lgExpectedNegLogLikelihood H' b' R' θ)
        (lgExpectedNegLogLikelihood H' b' R') atTop := fun u hu _ ↦
      ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ _ _ ↦ mem_uniformity_of_eq hu rfl⟩
    exact tendsto_integral_tiltedMeasure_multivariateGaussian hp m₀ S₀ hW hF_i
      (fun _ ↦ continuous_lgExpectedNegLogLikelihood H' b' hR') hconst_unif (fun _ ↦ hCf)
  have hlim_eq :
      (channelMutualInfo (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i) (κ i)).toReal =
        (∫ θ, lgExpectedNegLogMarginal H' b' R'
          (tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i) θ
        ∂(tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i)) -
        (∫ θ, lgExpectedNegLogLikelihood H' b' R' θ
        ∂(tiltedMeasure (multivariateGaussian m₀ S₀) m₀ F_i)) := by
    rw [channelMutualInfo_lgStageObsKernel_eq_lgActiveKernel _ (H i) (b i) (R i) (w i) (hw_bin i)
      (mem_Icc_of_binary (hw_bin i))]
    exact (toReal_channelMutualInfo_lgActiveKernel_eq_sub H' b' hR' _ hq₀_sq).2
  rw [hlim_eq]
  refine (hg_conv.sub hf_conv).congr' (hmom_k.mono fun k hk ↦ ?_)
  have _ : IsProbabilityMeasure (p k) := hp k
  have _ : IsProbabilityMeasure (tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i) :=
    isProbabilityMeasure_tiltedMeasure _ _ hF_i
  have hqk_sq : Integrable (fun θ : EuclideanSpace ℝ ι_θ ↦ ‖θ‖ ^ 2)
      (tiltedMeasure (p k) (∫ x, x ∂(p k)) F_i) :=
    (hasFiniteMoment_tiltedMeasure (p k) hk _ hF_i).memLp_id.norm.integrable_sq
  dsimp only [κ]
  rw [channelMutualInfo_lgStageObsKernel_eq_lgActiveKernel _ (H i) (b i) (R i) (w i) (hw_bin i)
    (mem_Icc_of_binary (hw_bin i))]
  exact ((toReal_channelMutualInfo_lgActiveKernel_eq_sub H' b' hR' _ hqk_sq).2).symm

end MultiStageConsistency

/-! ### Non-degenerate multi-stage linear-Gaussian consistency witness -/

section NonVacuity

/-- **Non-degenerate 2-stage, 2-sensor linear-Gaussian consistency witness**: on
`EuclideanSpace ℝ (Fin 2)` with standard Gaussian prior $\mathcal{N}(0, I_2)$, stage 0 activates
sensor 0 observing $\theta_0$ and stage 1 activates sensor 1 observing $\theta_1$ (each with unit
variance). Both parts of linear-Gaussian consistency hold with exact value $\log 2 > 0$. -/
theorem exists_twoStage_linearGaussian_consistency_witness :
    let H : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
      fun _ j ↦ Matrix.of fun _ l ↦ if l = j then (1 : ℝ) else 0
    let b : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let R : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then (1 : ℝ) else 0
    have hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1 := by
      intro i j; dsimp only [w]; split_ifs <;> simp
    let κ : Fin 2 → Kernel (EuclideanSpace ℝ (Fin 2))
        (Fin 2 → SensorObs (EuclideanSpace ℝ (Fin 1))) :=
      fun i ↦ lgStageObsKernel (H i) (b i) (R i) (w i) (mem_Icc_of_binary (hw_bin i))
    let p : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ multivariateGaussian (WithLp.toLp 2 (fun _ : Fin 2 ↦ ((k + 1 : ℝ)⁻¹)))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
    0 < eigObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (trajObsKernel 2 κ) ∧
    tiltSurrogateObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
        (accumulatedFIM w H R) κ =
      eigObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (trajObsKernel 2 κ) ∧
    eigObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (trajObsKernel 2 κ) = Real.log 2 ∧
    Tendsto (fun k ↦ tiltSurrogateObjectiveReal (p k) (∫ θ, θ ∂(p k)) (accumulatedFIM w H R) κ)
      atTop
      (𝓝 (eigObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (trajObsKernel 2 κ))) := by
  intro H b R w hw_bin κ p
  have hR : ∀ i j, (R i j).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hS₀ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  have hexact := tiltSurrogateObjectiveReal_lgStageObsKernel_eq_eigObjectiveReal
    H b hR w hw_bin 0 hS₀
  have heig_sum := eigObjectiveReal_lgStageObsKernel_eq_sum_log_det H b hR w hw_bin 0 hS₀
  have hF0 : stageFIMIncrement (w 0) (H 0) (R 0) = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [stageFIMIncrement_def, w, H, R, Matrix.mul_apply]
  have hF1 : stageFIMIncrement (w 1) (H 1) (R 1) = Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [stageFIMIncrement_def, w, H, R, Matrix.mul_apply]
  have hdet0 :
      (1 + ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + accumulatedFIM w H R (0 : Fin 2).castSucc)⁻¹ *
        stageFIMIncrement (w 0) (H 0) (R 0)).det = 2 := by
    rw [show (0 : Fin 2).castSucc = 0 from rfl, accumulatedFIM_zero, add_zero, h1inv, h1inv,
      one_mul, hF0]
    norm_num [Matrix.det_fin_two]
  have hdet1 :
      (1 + ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + accumulatedFIM w H R (1 : Fin 2).castSucc)⁻¹ *
        stageFIMIncrement (w 1) (H 1) (R 1)).det = 2 := by
    have hacc1 : accumulatedFIM w H R (1 : Fin 2).castSucc =
        Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
      change accumulatedFIM w H R (0 : Fin 2).succ = _
      rw [accumulatedFIM_succ, show (0 : Fin 2).castSucc = 0 from rfl, accumulatedFIM_zero,
        zero_add, hF0]
    have hinv_diag :
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.of ![![(1 : ℝ), 0], ![0, 0]])⁻¹ =
          Matrix.of ![![(2⁻¹ : ℝ), 0], ![0, 1]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hacc1, h1inv, hinv_diag, hF1]
    have hmul :
        Matrix.of ![![(2⁻¹ : ℝ), 0], ![0, 1]] * Matrix.of ![![(0 : ℝ), 0], ![0, 1]] =
          Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul]; norm_num [Matrix.det_fin_two]
  have heig_val :
      eigObjectiveReal (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (trajObsKernel 2 κ) = Real.log 2 := by
    rw [heig_sum, Fin.sum_univ_two, hdet0, hdet1]; ring
  have hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) atTop (𝓝 0) := by
    have hdist : ∀ k : ℕ,
        TauCeti.wassersteinEDist 2 (p k)
            (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          ENNReal.ofReal (Real.sqrt (2 * ((k + 1 : ℝ)⁻¹) ^ 2)) := fun k ↦ by
      rw [TauCeti.wassersteinEDist_two_multivariateGaussian hS₀ hS₀.posSemidef,
        TauCeti.gaussianWassersteinSq_def, sub_zero, CFC.sqrt_one, one_mul, mul_one, CFC.sqrt_one]
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ ((k + 1 : ℝ)⁻¹))‖ ^ 2 =
          2 * ((k + 1 : ℝ)⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hnorm]; congr 2; ring
    simp_rw [hdist]
    have h0 : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * ((k + 1 : ℝ)⁻¹) ^ 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((hinv.pow 2).const_mul 2).sqrt
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hconv := tendsto_tiltSurrogateObjectiveReal_lgStageObsKernel H b hR w hw_bin 0 hS₀
    (fun _ ↦ inferInstance) hW
  exact ⟨heig_val ▸ Real.log_pos one_lt_two, hexact, heig_val, hconv⟩

end NonVacuity

end Papers.arxiv_2603_26431
