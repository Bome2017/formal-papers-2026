module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28591.FeedForward

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# Critical Points of Feed-Forward Networks and Large-Ratio ResNets

Formalization of Section 4.3 of `arXiv:2603.28591v1` under standard Lean axioms, establishing
absence of critical points and resulting failure of universal approximation for non-augmented `C^1`
FNNs and MLPs as well as for non-augmented `C^1` general and canonical ResNets in the large
channel-ratio regime `α = δ / ε ≫ 1`, together with a compile-time verified counterexample to the
forward `C^1` implication in Assumption `(A3)`.

## Main declarations

- `fnn_no_critical_points`, `mlp_no_critical_points`: non-augmented `C^1` well-formed FNNs with
  full-rank layer Jacobians and MLPs with nowhere-vanishing activation derivatives and full-rank
  weight matrices have no critical points.
- `sigmaMin_jacobianMatrix_ge_of_lowerLipschitz`, `sigmaMin_le_abs_eigenvalue`: lower Lipschitz
  constant `k_f` bounds `σ_min(∂f(h))` from below, and `σ_min(A)` bounds `|μ|` for every real
  eigenvalue `μ` of `A`.
- `resnet_no_critical_points_alpha_large`, `canonical_resnet_no_critical_points_alpha_large`,
  `interDim_pos_and_le_of_sigmaMin_mul_pos`: absence of critical points in the large channel-ratio
  regime `1 / k_f < α` (resp. `1 / (ν_min * k_σ) < α`) and width constraint `0 < m_l ≤ n_hid`.
- `not_hasUniversalApprox_nonAugmentedFnn`, `not_hasUniversalApprox_nonAugmentedMlp`,
  `not_hasUniversalApprox_resnet_alpha_large`,
  `not_hasUniversalApprox_canonicalResnet_alpha_large`: universal-approximation impossibility
  corollaries on nonempty open domains `X`.
- `cubicTanh`, `erratum_assump_A3_monotone_deriv_counterexample`,
  `erratum_mlp_monotone_act_critical_point`: smooth sigmoidal activation `y ↦ tanh(y^3)` refuting
  the `C^1` converse in Assumption `(A3)` and producing an interior critical point in a 1D
  non-augmented full-rank MLP when `HasNonvanishingActDeriv` is omitted.

## Source correspondence

- `\label{th:mlp_criticalpoints}` & `\label{th:uniapprox}`: `fnn_no_critical_points`,
  `mlp_no_critical_points`, `not_hasUniversalApprox_nonAugmentedFnn`,
  `not_hasUniversalApprox_nonAugmentedMlp`.
- `\label{th:resnet_criticalpoints_alphalarge}`, and Remark 4.19:
  `sigmaMin_jacobianMatrix_ge_of_lowerLipschitz`, `sigmaMin_le_abs_eigenvalue`,
  `resnet_no_critical_points_alpha_large`, `canonical_resnet_no_critical_points_alpha_large`,
  `not_hasUniversalApprox_resnet_alpha_large`,
  `not_hasUniversalApprox_canonicalResnet_alpha_large`, `interDim_pos_and_le_of_sigmaMin_mul_pos`.
- `\label{ass:A_activation_monotone}`: `cubicTanh`,
  `erratum_assump_A3_monotone_deriv_counterexample`, `erratum_mlp_monotone_act_critical_point`.

## Formalization Notes

- Assumption `(A3)`: for `σ_l ∈ C^1(ℝ, ℝ)`, strict
  monotonicity is stated to be equivalent to `|σ_l'(y)| > 0` for all `y ∈ ℝ`. Only the reverse
  implication holds (`isActMonotone_of_hasNonvanishingActDeriv`); `cubicTanh` (`y ↦ tanh(y^3)`) is
  `C^∞` and satisfies `(A1)`–`(A3)` while `deriv cubicTanh 0 = 0`, allowing a 1D non-augmented
  full-rank MLP to have a critical point at `0` (`erratum_assump_A3_monotone_deriv_counterexample`,
  `erratum_mlp_monotone_act_critical_point`).
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2603_28591

/-! ### Auxiliary Jacobian, Cast, and Singular Value Lemmas -/

private lemma isFullRank_smul {m n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsFullRank (c • M) ↔ IsFullRank M := by
  rw [isFullRank_iff, isFullRank_iff, Matrix.rank, Matrix.rank]
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨c • v, Matrix.mulVec_smul M c v⟩
    · rintro ⟨v, rfl⟩
      exact ⟨c⁻¹ • v, by
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  rw [hrange]

private lemma differentiableAt_castVec {m n : ℕ} (h : m = n) (z : Fin n → ℝ) :
    DifferentiableAt ℝ (NeuralNetwork.castVec h) z := by
  subst h
  have heq : NeuralNetwork.castVec (rfl : m = m) = id := by
    ext y i
    simp
  rw [heq]
  exact differentiableAt_id

private lemma isFullRank_jacobianMatrix_castVec_comp {a b c : ℕ} (hbc : b = c)
    (f : (Fin b → ℝ) → (Fin a → ℝ)) (x : Fin c → ℝ)
    (hfr : IsFullRank (jacobianMatrix f (NeuralNetwork.castVec hbc x))) :
    IsFullRank (jacobianMatrix (fun y ↦ f (NeuralNetwork.castVec hbc y)) x) := by
  subst hbc
  have heq : (fun y ↦ f (NeuralNetwork.castVec rfl y)) = f := by
    ext y i
    simp [NeuralNetwork.castVec_rfl]
  simpa [heq] using hfr

private lemma isFullRank_jacobianMatrix_comp_castVec {a b c : ℕ} (hab : a = b)
    (g : (Fin c → ℝ) → (Fin b → ℝ)) (x : Fin c → ℝ)
    (hfr : IsFullRank (jacobianMatrix g x)) :
    IsFullRank (jacobianMatrix (fun y ↦ NeuralNetwork.castVec hab (g y)) x) := by
  subst hab
  have heq : (fun y ↦ NeuralNetwork.castVec rfl (g y)) = g := by
    ext y i
    simp
  simpa [heq] using hfr

private lemma continuous_euclidNorm {n : ℕ} : Continuous (euclidNorm (n := n)) := by
  have heq : (euclidNorm (n := n)) = fun y ↦ Real.sqrt (∑ i : Fin n, y i ^ 2) := by
    ext y
    rw [← Real.sqrt_sq (euclidNorm_nonneg y), euclidNorm_sq_eq_sum]
  rw [heq]
  fun_prop

/-! ### No Critical Points in Non-Augmented FNNs and MLPs -/

private lemma stateAt_dim_and_fullRank {n_in L : ℕ} {fnn : FNNArch n_in 1 L}
    (hwf : fnn.IsWellFormed 1) (hna : fnn.IsNonAugmented)
    (hfr : ∀ l : Fin (L + 2), ∀ h : Fin (inDim n_in fnn.hiddenWidth l) → ℝ,
      IsFullRank (jacobianMatrix (fun z ↦ fnn.layerFunc l z (fnn.params l)) h))
    (x : Fin n_in → ℝ) (l : Fin (L + 2)) :
    outDim 1 fnn.hiddenWidth l ≤ n_in ∧ IsFullRank (jacobianMatrix (fnn.stateAt l) x) := by
  rcases hwf with ⟨hδ, hreg⟩
  induction l using Fin.induction with
  | zero =>
    refine ⟨?_, ?_⟩
    · calc outDim 1 fnn.hiddenWidth 0 ≤ inDim n_in fnn.hiddenWidth 0 := hna 0
        _ = n_in := inDim_zero n_in fnn.hiddenWidth
    · have h0 : fnn.stateAt 0 = fun y ↦ fnn.stepParam •
          fnn.layerFunc 0 (NeuralNetwork.castVec (inDim_zero n_in fnn.hiddenWidth) y)
            (fnn.params 0) :=
        funext fun y ↦ fnn.stateAt_zero y
      rw [h0, jacobianMatrix_smul, isFullRank_smul hδ.ne']
      exact isFullRank_jacobianMatrix_castVec_comp (inDim_zero n_in fnn.hiddenWidth)
        (fun z ↦ fnn.layerFunc 0 z (fnn.params 0)) x
        (hfr 0 (NeuralNetwork.castVec (inDim_zero n_in fnn.hiddenWidth) x))
  | succ l ih =>
    rcases ih with ⟨hle_prev, hfr_prev⟩
    have hin_le : inDim n_in fnn.hiddenWidth l.succ ≤ n_in := by
      rw [inDim_succ_eq_outDim_castSucc n_in 1 fnn.hiddenWidth l]
      exact hle_prev
    refine ⟨(hna l.succ).trans hin_le, ?_⟩
    have hs : fnn.stateAt l.succ = fun y ↦ fnn.stepParam •
        fnn.layerFunc l.succ
          (NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in 1 fnn.hiddenWidth l)
            (fnn.stateAt l.castSucc y))
          (fnn.params l.succ) :=
      funext fun y ↦ fnn.stateAt_succ l y
    rw [hs, jacobianMatrix_smul, isFullRank_smul hδ.ne']
    let f : (Fin (inDim n_in fnn.hiddenWidth l.succ) → ℝ) →
        (Fin (outDim 1 fnn.hiddenWidth l.succ) → ℝ) :=
      fun z ↦ fnn.layerFunc l.succ z (fnn.params l.succ)
    let g : (Fin n_in → ℝ) → (Fin (inDim n_in fnn.hiddenWidth l.succ) → ℝ) := fun y ↦
      NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc n_in 1 fnn.hiddenWidth l)
        (fnn.stateAt l.castSucc y)
    have hf_diff : DifferentiableAt ℝ f (g x) :=
      ((hreg l.succ).differentiable one_ne_zero) (g x)
    have hg_diff : DifferentiableAt ℝ g x :=
      (differentiableAt_castVec _ (fnn.stateAt l.castSucc x)).comp x
        (((fnn.contDiff_stateAt hreg l.castSucc).differentiable one_ne_zero) x)
    change IsFullRank (jacobianMatrix (f ∘ g) x)
    rw [jacobianMatrix_comp hf_diff hg_diff]
    refine isFullRank_mul_of_ge hin_le (hna l.succ) (hfr l.succ (g x)) ?_
    exact isFullRank_jacobianMatrix_comp_castVec
      (inDim_succ_eq_outDim_castSucc n_in 1 fnn.hiddenWidth l) (fnn.stateAt l.castSucc) x hfr_prev

/-- A non-augmented `C^1` well-formed scalar FNN whose layer Jacobians all have full rank
everywhere has no critical points. -/
theorem fnn_no_critical_points {n_in L : ℕ}
    {fnn : FNNArch n_in 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : fnn.IsWellFormed 1) (hna : fnn.IsNonAugmented)
    (hfr : ∀ l : Fin (L + 2), ∀ h : Fin (inDim n_in fnn.hiddenWidth l) → ℝ,
      IsFullRank (jacobianMatrix (fun z ↦ fnn.layerFunc l z (fnn.params l)) h)) :
    ∀ x ∈ X, inputGrad (fun y ↦ fnn.eval y 0) x ≠ 0 := by
  intro x _
  obtain ⟨hle_last, hfr_last⟩ :=
    stateAt_dim_and_fullRank hwf hna hfr x (Fin.last (L + 1))
  have h1_le : 1 ≤ n_in := by
    rwa [outDim_last 1 fnn.hiddenWidth] at hle_last
  have heval_fr : IsFullRank (jacobianMatrix fnn.eval x) := by
    have heq : fnn.eval = fun y ↦
        NeuralNetwork.castVec (outDim_last 1 fnn.hiddenWidth).symm
          (fnn.stateAt (Fin.last (L + 1)) y) :=
      funext fun y ↦ fnn.eval_def y
    rw [heq]
    exact isFullRank_jacobianMatrix_comp_castVec (outDim_last 1 fnn.hiddenWidth).symm
      (fnn.stateAt (Fin.last (L + 1))) x hfr_last
  have hT_inj : Function.Injective (jacobianMatrix fnn.eval x)ᵀ.mulVecLin :=
    (isFullRank_iff_injective_of_ge h1_le (jacobianMatrix fnn.eval x)ᵀ).mp
      ((isFullRank_transpose (jacobianMatrix fnn.eval x)).mpr heval_fr)
  let pi0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hdiff0 : DifferentiableAt ℝ (fun y ↦ fnn.eval y 0) x :=
    pi0.differentiableAt.comp x (((fnn.contDiff_eval hwf.isRegular).differentiable one_ne_zero) x)
  have heta : (fun (y : Fin n_in → ℝ) (_ : Fin 1) ↦ fnn.eval y 0) = fnn.eval := by
    ext y i
    fin_cases i
    rfl
  rw [inputGrad_eq_transpose_jacobian (fun y ↦ fnn.eval y 0) x hdiff0, heta]
  intro hzero
  have h1_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h10 ↦ by
    have := congr_fun h10 0
    norm_num at this
  have hzero' : (jacobianMatrix fnn.eval x)ᵀ.mulVecLin (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.mulVecLin_apply]
    exact hzero
  exact h1_ne ((injective_iff_map_eq_zero _).mp hT_inj _ hzero')

/-- A non-augmented `C^1` well-formed scalar MLP with nowhere-vanishing activation derivatives and
full-rank weight matrices has no critical points. -/
theorem mlp_no_critical_points {n_in L : ℕ}
    {mlp : MLPArch n_in 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : mlp.IsWellFormed 1) (hna : mlp.IsNonAugmented)
    (hact : HasNonvanishingActDeriv mlp.act)
    (hW : ∀ l : Fin (L + 2), (mlp.layerParams l).HasFullRankWeights) :
    ∀ x ∈ X, inputGrad (fun y ↦ mlp.eval y 0) x ≠ 0 := by
  rw [MLPArch.eval_eq_toFNNArch_eval]
  refine fnn_no_critical_points hwf.toFNNArch hna.toFNNArch fun l h ↦ ?_
  have heq : (fun z ↦ mlp.toFNNArch.layerFunc l z (mlp.toFNNArch.params l)) =
      (mlp.layerParams l).eval (mlp.act l) :=
    funext fun z ↦ mlp.toFNNArch_layerFunc_params l z
  rw [heq]
  exact isFullRank_canonical_jacobian (hwf.2 l) (hact l) (hW l) (Or.inl (hna l)) h

/-! ### Singular Value Bounds via Lower Lipschitz Condition and Eigenvalues -/

/-- For `C^1` `f : (Fin a → ℝ) → (Fin b → ℝ)` with `0 < a`, a global lower Lipschitz constant
`k_f` bounds `sigmaMin (jacobianMatrix f h)` from below everywhere. -/
theorem sigmaMin_jacobianMatrix_ge_of_lowerLipschitz {a b : ℕ} (ha : 0 < a)
    {f : (Fin a → ℝ) → (Fin b → ℝ)} (hf : ContDiff ℝ 1 f) {k_f : ℝ}
    (hlow : ∀ y₁ y₂ : Fin a → ℝ, k_f * euclidNorm (y₁ - y₂) ≤ euclidNorm (f y₁ - f y₂))
    (h : Fin a → ℝ) : k_f ≤ sigmaMin (jacobianMatrix f h) := by
  rw [sigmaMin_eq_sInf_div ha (jacobianMatrix f h)]
  have hne : ((fun v : Fin a → ℝ ↦ euclidNorm (jacobianMatrix f h *ᵥ v) / euclidNorm v) ''
      {v | v ≠ 0}).Nonempty :=
    ⟨_, ⟨Pi.single ⟨0, ha⟩ 1, fun h0 ↦ by simpa using congr_fun h0 ⟨0, ha⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [le_div_iff₀ (euclidNorm_pos_iff.mpr hv), mulVec_jacobianMatrix]
  have hφ : HasFDerivAt (fun t : ℝ ↦ h + t • v) (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add h
  have hf_at : HasFDerivAt f (fderiv ℝ f h) (h + (0 : ℝ) • v) := by
    simpa using (hf.differentiable one_ne_zero h).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ ↦ f (h + t • v)) (fderiv ℝ f h v) 0 := by
    simpa [Function.comp_def] using (hf_at.comp 0 hφ).hasDerivAt
  have htend : Tendsto (fun μ : ℝ ↦ μ⁻¹ • (f (h + μ • v) - f h)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f h v)) := by
    simpa only [zero_add, zero_smul, add_zero] using hdir.tendsto_slope_zero_right
  have htend_norm : Tendsto (fun μ : ℝ ↦ euclidNorm (μ⁻¹ • (f (h + μ • v) - f h))) (𝓝[>] 0)
      (𝓝 (euclidNorm (fderiv ℝ f h v))) :=
    (continuous_euclidNorm.tendsto _).comp htend
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      k_f * euclidNorm v ≤ euclidNorm (μ⁻¹ • (f (h + μ • v) - f h)) := by
    refine eventually_of_mem self_mem_nhdsWithin fun μ (hμ : 0 < μ) ↦ ?_
    have hlow_μ : k_f * (μ * euclidNorm v) ≤ euclidNorm (f (h + μ • v) - f h) := by
      have h1 := hlow (h + μ • v) h
      rwa [add_sub_cancel_left, euclidNorm_smul, abs_of_pos hμ] at h1
    have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ
    have hscaled : μ⁻¹ * (k_f * (μ * euclidNorm v)) ≤
        μ⁻¹ * euclidNorm (f (h + μ • v) - f h) :=
      mul_le_mul_of_nonneg_left hlow_μ hinv_pos.le
    rw [euclidNorm_smul, abs_of_pos hinv_pos]
    calc k_f * euclidNorm v = μ⁻¹ * (k_f * (μ * euclidNorm v)) := by
          field_simp [hμ.ne']
      _ ≤ μ⁻¹ * euclidNorm (f (h + μ • v) - f h) := hscaled
  exact ge_of_tendsto htend_norm hev

/-- The smallest singular value `sigmaMin A` of a real square matrix `A` is a lower bound for
`|μ|` whenever `μ` is an eigenvalue of `A`. -/
theorem sigmaMin_le_abs_eigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (heig : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : sigmaMin A ≤ |μ| := by
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hAv : A *ᵥ v = μ • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hle : sigmaMin A * euclidNorm v ≤ |μ| * euclidNorm v := by
    calc sigmaMin A * euclidNorm v
      _ ≤ euclidNorm (A *ᵥ v) := sigmaMin_mul_euclidNorm_le A v
      _ = euclidNorm (μ • v) := by rw [hAv]
      _ = |μ| * euclidNorm v := euclidNorm_smul μ v
  exact le_of_mul_le_mul_right hle (euclidNorm_pos_iff.mpr hv.2)

/-! ### No Critical Points in Non-Augmented ResNets with Large Channel Ratio `α ≫ 1` -/

/-- A non-augmented `C^1` well-formed scalar ResNet satisfying `(C1)` whose residual maps satisfy
a uniform lower Lipschitz condition `k_f > 0` with `1 / k_f < α` has no critical points. -/
theorem resnet_no_critical_points_alpha_large {n_in n_hid L : ℕ}
    {net : ResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : net.IsWellFormed 1) (hIO : HasNonSingularIO net.inputMap net.outputMap)
    {k_f : ℝ} (hk_f : 0 < k_f)
    (hlow : ∀ l : Fin L, ∀ y₁ y₂ : Fin n_hid → ℝ,
      k_f * euclidNorm (y₁ - y₂) ≤ euclidNorm (net.resFunc l y₁ (net.params l) -
        net.resFunc l y₂ (net.params l)))
    (hα : 1 / k_f < net.channelRatio) :
    ∀ x ∈ X, inputGrad (fun y ↦ net.eval y 0) x ≠ 0 := by
  refine inputGrad_resnet_ne_zero hwf hIO fun l h heig ↦ ?_
  have hα_pos : 0 < net.channelRatio := net.channelRatio_pos hwf.1 hwf.2.1
  have hsing : k_f ≤ sigmaMin (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h) :=
    sigmaMin_jacobianMatrix_ge_of_lowerLipschitz hwf.2.2.1 (hwf.2.2.2.2.2 l) (hlow l) h
  have heig_bound :
      sigmaMin (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h) ≤
        |-(1 / net.channelRatio)| :=
    sigmaMin_le_abs_eigenvalue heig
  have habs : |-(1 / net.channelRatio)| = 1 / net.channelRatio := by
    rw [abs_neg, abs_of_pos (one_div_pos.mpr hα_pos)]
  rw [habs] at heig_bound
  have hlt : 1 / net.channelRatio < k_f := (one_div_lt hk_f hα_pos).mp hα
  linarith

/-- A canonical non-augmented `C^1` well-formed scalar ResNet satisfying `(C1)` with trajectory
derivative lower bound `k_σ ≤ |σ_l'([a_l(x)]_i)|` on `X`, uniform weight-product lower bound
`ν_min ≤ σ_min(W_l W̃_l)`, and `1 / (ν_min * k_σ) < α` has no critical points on `X`. -/
theorem canonical_resnet_no_critical_points_alpha_large {n_in n_hid L : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : cnet.IsWellFormed 1) (hIO : HasNonSingularIO cnet.inputMap cnet.outputMap)
    {k_σ ν_min : ℝ} (hk_σ : 0 < k_σ) (hν : 0 < ν_min)
    (hk_act : ∀ x ∈ X, ∀ l : Fin L, ∀ i : Fin (cnet.interDim l),
      k_σ ≤ |deriv (cnet.act l)
        ((cnet.layerParams l).preAct (cnet.toResNetArch.hiddenAt l.castSucc x) i)|)
    (hW : ∀ l : Fin L, ν_min ≤ sigmaMin ((cnet.layerParams l).W * (cnet.layerParams l).Wtilde))
    (hα : 1 / (ν_min * k_σ) < cnet.toResNetArch.channelRatio) :
    ∀ x ∈ X, inputGrad (fun y ↦ cnet.eval y 0) x ≠ 0 := by
  refine inputGrad_resnet_ne_zero_of_trajectory hwf.toResNetArch hIO fun x hx l heig ↦ ?_
  have hα_pos : 0 < cnet.toResNetArch.channelRatio :=
    cnet.toResNetArch.channelRatio_pos hwf.1 hwf.2.1
  let μ : ℝ := -(1 / cnet.toResNetArch.channelRatio)
  have hμ_ne : μ ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hα_pos.ne')
  have hμ_unit : IsUnit μ := hμ_ne.isUnit
  let h := cnet.toResNetArch.hiddenAt l.castSucc x
  let W := (cnet.layerParams l).W
  let Wtilde := (cnet.layerParams l).Wtilde
  let D : Matrix (Fin (cnet.interDim l)) (Fin (cnet.interDim l)) ℝ :=
    Matrix.diagonal fun i ↦ deriv (cnet.act l) ((cnet.layerParams l).preAct h i)
  have hJ :
      jacobianMatrix (fun z ↦ cnet.toResNetArch.resFunc l z (cnet.toResNetArch.params l)) h =
        (Wtilde * D) * W :=
    jacobianMatrix_canonicalResNet_resFunc hwf.2.2.2 l h
  let f : (Fin n_hid → ℝ) →ₗ[ℝ] (Fin (cnet.interDim l) → ℝ) := Matrix.toLin' W
  let g : (Fin (cnet.interDim l) → ℝ) →ₗ[ℝ] (Fin n_hid → ℝ) := Matrix.toLin' (Wtilde * D)
  have hgf : g ∘ₗ f = Matrix.toLin' ((Wtilde * D) * W) :=
    (Matrix.toLin'_mul (Wtilde * D) W).symm
  have hfg : f ∘ₗ g = Matrix.toLin' ((W * Wtilde) * D) := by
    rw [← Matrix.toLin'_mul W (Wtilde * D), Matrix.mul_assoc]
  rw [hJ, ← hgf] at heig
  have heig_fg : Module.End.HasEigenvalue (f ∘ₗ g) μ := by
    rw [Module.End.hasEigenvalue_iff] at heig ⊢
    intro hbot
    apply heig
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro v hv
    have hmap : Module.End.eigenspaceCompEquiv f g hμ_unit ⟨v, hv⟩ = 0 :=
      Subtype.ext (hbot _ (Module.End.eigenspaceCompEquiv f g hμ_unit ⟨v, hv⟩).2)
    exact congrArg Subtype.val
      ((Module.End.eigenspaceCompEquiv f g hμ_unit).map_eq_zero_iff.mp hmap)
  rw [hfg] at heig_fg
  obtain ⟨w, hw⟩ := heig_fg.exists_hasEigenvector
  have hMw : (W * Wtilde) *ᵥ (D *ᵥ w) = μ • w := by
    rw [Matrix.mulVec_mulVec]
    simpa only [Matrix.toLin'_apply] using hw.apply_eq_smul
  have heuc_lhs : euclidNorm ((W * Wtilde) *ᵥ (D *ᵥ w)) = |μ| * euclidNorm w := by
    rw [hMw, euclidNorm_smul]
  have hD_low : k_σ * euclidNorm w ≤ euclidNorm (D *ᵥ w) := by
    have hsq : (k_σ * euclidNorm w) ^ 2 ≤ euclidNorm (D *ᵥ w) ^ 2 := by
      rw [mul_pow, euclidNorm_sq_eq_sum, euclidNorm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdi : k_σ ^ 2 ≤
          (deriv (cnet.act l) ((cnet.layerParams l).preAct h i)) ^ 2 := by
        have h1 : k_σ ≤ |deriv (cnet.act l) ((cnet.layerParams l).preAct h i)| := hk_act x hx l i
        have h2 : k_σ ^ 2 ≤ |deriv (cnet.act l) ((cnet.layerParams l).preAct h i)| ^ 2 := by
          nlinarith
        rwa [sq_abs] at h2
      have hmul : k_σ ^ 2 * w i ^ 2 ≤
          (deriv (cnet.act l) ((cnet.layerParams l).preAct h i)) ^ 2 * w i ^ 2 :=
        mul_le_mul_of_nonneg_right hdi (sq_nonneg (w i))
      have hDw : (D *ᵥ w) i = deriv (cnet.act l) ((cnet.layerParams l).preAct h i) * w i := by
        simp [D, Matrix.mulVec_diagonal]
      simpa only [hDw, mul_pow] using hmul
    nlinarith [mul_nonneg hk_σ.le (euclidNorm_nonneg w), euclidNorm_nonneg (D *ᵥ w)]
  have heuc_rhs : (ν_min * k_σ) * euclidNorm w ≤ euclidNorm ((W * Wtilde) *ᵥ (D *ᵥ w)) := by
    calc (ν_min * k_σ) * euclidNorm w
      _ = ν_min * (k_σ * euclidNorm w) := by ring
      _ ≤ ν_min * euclidNorm (D *ᵥ w) := mul_le_mul_of_nonneg_left hD_low hν.le
      _ ≤ sigmaMin (W * Wtilde) * euclidNorm (D *ᵥ w) :=
          mul_le_mul_of_nonneg_right (hW l) (euclidNorm_nonneg (D *ᵥ w))
      _ ≤ euclidNorm ((W * Wtilde) *ᵥ (D *ᵥ w)) :=
          sigmaMin_mul_euclidNorm_le (W * Wtilde) (D *ᵥ w)
  rw [heuc_lhs] at heuc_rhs
  have hle : ν_min * k_σ ≤ |μ| :=
    le_of_mul_le_mul_right heuc_rhs (euclidNorm_pos_iff.mpr hw.2)
  have hμ_abs : |μ| = 1 / cnet.toResNetArch.channelRatio := by
    simp only [μ, abs_neg, abs_of_pos (one_div_pos.mpr hα_pos)]
  rw [hμ_abs] at hle
  have hlt : 1 / cnet.toResNetArch.channelRatio < ν_min * k_σ :=
    (one_div_lt (mul_pos hν hk_σ) hα_pos).mp hα
  linarith

/-- Strict positivity of `sigmaMin (W * W̃)` for `W ∈ ℝ^{m × n}` and `W̃ ∈ ℝ^{n × m}` forces
`0 < m` and `m ≤ n`. -/
theorem interDim_pos_and_le_of_sigmaMin_mul_pos {m n : ℕ}
    {W : Matrix (Fin m) (Fin n) ℝ} {Wtilde : Matrix (Fin n) (Fin m) ℝ}
    (hpos : 0 < sigmaMin (W * Wtilde)) : 0 < m ∧ m ≤ n := by
  obtain ⟨hm, hinj⟩ := (sigmaMin_pos_iff (W * Wtilde)).mp hpos
  have hfr : IsFullRank (W * Wtilde) :=
    (isFullRank_iff_injective_of_ge le_rfl (W * Wtilde)).mpr hinj
  rw [isFullRank_iff, min_self] at hfr
  have hle : m ≤ n := by
    calc m = (W * Wtilde).rank := hfr.symm
      _ ≤ W.rank := Matrix.rank_mul_le_left W Wtilde
      _ ≤ n := Matrix.rank_le_width W
  exact ⟨hm, hle⟩

/-! ### Universal Approximation Impossibility Corollaries -/

/-- Any family of scalar non-augmented `C^1` well-formed FNN maps with full-rank layer Jacobians
fails the universal approximation property of order `k` on any nonempty open domain `X`. -/
theorem not_hasUniversalApprox_nonAugmentedFnn (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (L : ℕ) (fnn : FNNArch n_in 1 L),
      fnn.IsWellFormed 1 ∧ fnn.IsNonAugmented ∧
      (∀ l : Fin (L + 2), ∀ h : Fin (inDim n_in fnn.hiddenWidth l) → ℝ,
        IsFullRank (jacobianMatrix (fun z ↦ fnn.layerFunc l z (fnn.params l)) h)) ∧
      Φ = fnn.eval) :
    ¬ HasUniversalApprox k X S := by
  refine not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne ?_ ?_
  · intro Φ hΦ; obtain ⟨L, fnn, hwf, -, -, rfl⟩ := hS Φ hΦ
    exact (fnn.contDiff_eval hwf.isRegular).contDiffOn
  · intro Φ hΦ; obtain ⟨L, fnn, hwf, hna, hfr, rfl⟩ := hS Φ hΦ
    exact ⟨0, fnn_no_critical_points hwf hna hfr⟩

/-- Any family of scalar non-augmented `C^1` well-formed MLP maps with nowhere-vanishing activation
derivatives and full-rank weight matrices fails universal approximation on any nonempty open `X`. -/
theorem not_hasUniversalApprox_nonAugmentedMlp (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (L : ℕ) (mlp : MLPArch n_in 1 L),
      mlp.IsWellFormed 1 ∧ mlp.IsNonAugmented ∧ HasNonvanishingActDeriv mlp.act ∧
      (∀ l : Fin (L + 2), (mlp.layerParams l).HasFullRankWeights) ∧ Φ = mlp.eval) :
    ¬ HasUniversalApprox k X S := by
  refine not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne ?_ ?_
  · intro Φ hΦ; obtain ⟨L, mlp, hwf, -, -, -, rfl⟩ := hS Φ hΦ
    exact (mlp.contDiff_eval hwf.2).contDiffOn
  · intro Φ hΦ; obtain ⟨L, mlp, hwf, hna, hact, hW, rfl⟩ := hS Φ hΦ
    exact ⟨0, mlp_no_critical_points hwf hna hact hW⟩

/-- Any family of scalar non-augmented `C^1` well-formed ResNet maps in the large channel-ratio
regime (`1 / k_f < α`) fails universal approximation on any nonempty open domain `X`. -/
theorem not_hasUniversalApprox_resnet_alpha_large (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid 1 L) (k_f : ℝ),
      net.IsWellFormed 1 ∧ HasNonSingularIO net.inputMap net.outputMap ∧ 0 < k_f ∧
      (∀ l : Fin L, ∀ y₁ y₂ : Fin n_hid → ℝ,
        k_f * euclidNorm (y₁ - y₂) ≤ euclidNorm (net.resFunc l y₁ (net.params l) -
          net.resFunc l y₂ (net.params l))) ∧
      1 / k_f < net.channelRatio ∧ Φ = net.eval) :
    ¬ HasUniversalApprox k X S := by
  refine not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne ?_ ?_
  · intro Φ hΦ; obtain ⟨n_hid, L, net, _, hwf, -, -, -, -, rfl⟩ := hS Φ hΦ
    exact (net.contDiff_eval hwf.isRegular).contDiffOn
  · intro Φ hΦ; obtain ⟨n_hid, L, net, k_f, hwf, hIO, hk_f, hlow, hα, rfl⟩ := hS Φ hΦ
    exact ⟨0, resnet_no_critical_points_alpha_large hwf hIO hk_f hlow hα⟩

/-- Any family of scalar non-augmented `C^1` well-formed canonical ResNet maps in the large
channel-ratio regime (`1 / (ν_min * k_σ) < α`) fails universal approximation on nonempty open
`X`. -/
theorem not_hasUniversalApprox_canonicalResnet_alpha_large (k : ℕ) {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin 1 → ℝ))}
    (hS : ∀ Φ ∈ S, ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid 1 L) (k_σ ν_min : ℝ),
      cnet.IsWellFormed 1 ∧ HasNonSingularIO cnet.inputMap cnet.outputMap ∧
      0 < k_σ ∧ 0 < ν_min ∧
      (∀ x ∈ X, ∀ l : Fin L, ∀ i : Fin (cnet.interDim l),
        k_σ ≤ |deriv (cnet.act l)
          ((cnet.layerParams l).preAct (cnet.toResNetArch.hiddenAt l.castSucc x) i)|) ∧
      (∀ l : Fin L, ν_min ≤ sigmaMin ((cnet.layerParams l).W * (cnet.layerParams l).Wtilde)) ∧
      1 / (ν_min * k_σ) < cnet.toResNetArch.channelRatio ∧ Φ = cnet.eval) :
    ¬ HasUniversalApprox k X S := by
  refine not_hasUniversalApprox_of_no_critical_points k hX_open hX_ne ?_ ?_
  · intro Φ hΦ; obtain ⟨n_hid, L, cnet, _, _, hwf, -, -, -, -, -, -, rfl⟩ := hS Φ hΦ
    exact (cnet.contDiff_eval hwf.2.2.2).contDiffOn
  · intro Φ hΦ; obtain ⟨n_hid, L, cnet, k_σ, ν_min, hwf, hIO, hk_σ, hν, hk_act, hW, hα, rfl⟩ :=
      hS Φ hΦ
    exact ⟨0, canonical_resnet_no_critical_points_alpha_large hwf hIO hk_σ hν hk_act hW hα⟩

/-! ### Assumption `(A3)` Converse Counterexample -/

/-- Smooth sigmoidal activation `y ↦ tanh(y^3)` witnessing that strict monotonicity of a `C^∞`
bounded Lipschitz activation does not imply nowhere-vanishing derivative. -/
noncomputable def cubicTanh (y : ℝ) : ℝ := Real.tanh (y ^ 3)
lemma cubicTanh_def (y : ℝ) : cubicTanh y = Real.tanh (y ^ 3) := rfl

private lemma hasDerivAt_cubicTanh (y : ℝ) :
    HasDerivAt cubicTanh ((1 / Real.cosh (y ^ 3) ^ 2) * (3 * y ^ 2)) y := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  exact (hasDerivAt_tanh (y ^ 3)).comp y hp

private lemma contDiff_cubicTanh {k : WithTop ℕ∞} : ContDiff ℝ k cubicTanh :=
  contDiff_tanh.comp (contDiff_id.pow 3)

/-- Counterexample to the forward implication in `(A3)` for `C^1` activations: `cubicTanh` is
`C^∞` and satisfies `IsActLipschitz _ 12`, `IsActBounded _ 1`, and `IsActMonotone`, yet
`deriv cubicTanh 0 = 0` and hence `¬ HasNonvanishingActDeriv (fun _ : Unit ↦ cubicTanh)`. -/
theorem erratum_assump_A3_monotone_deriv_counterexample :
    ContDiff ℝ ∞ cubicTanh ∧
      IsActLipschitz (fun _ : Unit ↦ cubicTanh) 12 ∧
      IsActBounded (fun _ : Unit ↦ cubicTanh) 1 ∧
      IsActMonotone (fun _ : Unit ↦ cubicTanh) ∧
      deriv cubicTanh 0 = 0 ∧
      ¬ HasNonvanishingActDeriv (fun _ : Unit ↦ cubicTanh) := by
  have h3le : ∀ y : ℝ, 3 * y ^ 2 ≤ 12 * Real.cosh (y ^ 3) ^ 2 := fun y ↦ by
    rcases le_or_gt |y| 1 with hy | hy
    · have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
      nlinarith [Real.one_le_cosh (y ^ 3)]
    · have hu1 : 1 ≤ |y| ^ 3 := one_le_pow₀ hy.le
      have hy2u : y ^ 2 ≤ |y| ^ 3 := by
        rw [← sq_abs, show |y| ^ 3 = |y| ^ 2 * |y| by ring]
        exact le_mul_of_one_le_right (sq_nonneg |y|) hy.le
      have hcosh : (|y| ^ 3 + 1) / 2 ≤ Real.cosh (y ^ 3) := by
        rw [← Real.cosh_abs, abs_pow, Real.cosh_eq]
        linarith [Real.add_one_le_exp (|y| ^ 3), Real.exp_pos (-(|y| ^ 3))]
      nlinarith [Real.cosh_pos (y ^ 3)]
  have hd0 : deriv cubicTanh 0 = 0 := by simpa using (hasDerivAt_cubicTanh 0).deriv
  refine ⟨contDiff_cubicTanh, ?_, ?_,
    fun _ ↦ Or.inl (strictMono_tanh.comp (Odd.strictMono_pow (by decide))),
    hd0, fun hnv ↦ hnv () 0 hd0⟩
  · rw [isActLipschitz_iff_supNormOn_deriv_le (fun _ ↦ contDiff_cubicTanh) (by norm_num)]
    intro _; rw [supNormOn_le_coe_iff]; refine ⟨by norm_num, fun y _ ↦ ?_⟩
    rw [(hasDerivAt_cubicTanh y).deriv, Real.norm_eq_abs]
    have hnn : 0 ≤ (1 / Real.cosh (y ^ 3) ^ 2) * (3 * y ^ 2) := by positivity
    rw [abs_of_nonneg hnn, show (1 / Real.cosh (y ^ 3) ^ 2) * (3 * y ^ 2) =
      (3 * y ^ 2) / Real.cosh (y ^ 3) ^ 2 by ring,
      div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos (y ^ 3)))]
    exact h3le y
  · rw [isActBounded_iff]
    exact ⟨one_pos, fun _ y ↦ by
      rw [cubicTanh_def, Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one (y ^ 3)).le⟩

/-- Concrete 1D non-augmented `C^1` well-formed MLP with full-rank weights whose activations
satisfy `(A1)`, `(A2)`, and `IsActMonotone`, yet whose output map has a critical point at `0`
because `deriv cubicTanh 0 = 0`. -/
theorem erratum_mlp_monotone_act_critical_point :
    ∃ mlp : MLPArch 1 1 0,
      mlp.IsWellFormed 1 ∧ mlp.IsNonAugmented ∧
      IsActLipschitz mlp.act 12 ∧ IsActBounded mlp.act 1 ∧ IsActMonotone mlp.act ∧
      (∀ l : Fin 2, (mlp.layerParams l).HasFullRankWeights) ∧
      inputGrad (fun y ↦ mlp.eval y 0) 0 = 0 := by
  let mlp : MLPArch 1 1 0 :=
    { stepParam := 1
      hiddenWidth := fun _ ↦ 1
      interDim := fun _ ↦ 1
      act := fun _ ↦ cubicTanh
      layerParams := fun _ ↦
        { W := Matrix.of fun _ _ ↦ 1, Wtilde := Matrix.of fun _ _ ↦ 1, b := 0, btilde := 0 } }
  have h1fr : ∀ {a c : ℕ} (ha : a = 1) (hc : c = 1),
      ({ W := Matrix.of fun (_ : Fin 1) (_ : Fin a) ↦ (1 : ℝ)
         Wtilde := Matrix.of fun (_ : Fin c) (_ : Fin 1) ↦ (1 : ℝ)
         b := 0, btilde := 0 } : CanonicalLayer a 1 c).HasFullRankWeights := by
    intro a c ha hc; subst ha hc; rw [CanonicalLayer.hasFullRankWeights_iff]
    have h1 : Matrix.of (fun (_ _ : Fin 1) ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [h1, isFullRank_iff_isUnit]; exact ⟨isUnit_one, isUnit_one⟩
  have hna : mlp.IsNonAugmented := by
    rw [MLPArch.isNonAugmented_iff]; intro l; rcases l with ⟨l, hl⟩; interval_cases l
    · change outDim 1 (fun _ ↦ 1) (0 : Fin 1).castSucc ≤ 1 ∧ 1 ≤ inDim 1 (fun _ ↦ 1) 0
      rw [outDim_castSucc, inDim_zero]; exact ⟨le_rfl, le_rfl⟩
    · change outDim 1 (fun _ ↦ 1) (Fin.last 1) ≤ 1 ∧ 1 ≤ inDim 1 (fun _ ↦ 1) (0 : Fin 1).succ
      rw [outDim_last, inDim_succ]; exact ⟨le_rfl, le_rfl⟩
  have hW : ∀ l : Fin 2, (mlp.layerParams l).HasFullRankWeights := by
    intro l; rcases l with ⟨l, hl⟩; interval_cases l
    · exact h1fr (inDim_zero 1 mlp.hiddenWidth) (outDim_castSucc 1 mlp.hiddenWidth 0)
    · exact h1fr (inDim_succ 1 mlp.hiddenWidth 0) (outDim_last 1 mlp.hiddenWidth)
  obtain ⟨_, hlip, hbdd, hmono, -, -⟩ := erratum_assump_A3_monotone_deriv_counterexample
  refine ⟨mlp, ⟨one_pos, fun _ ↦ contDiff_cubicTanh⟩, hna, ⟨hlip.1, fun _ ↦ hlip.2 ()⟩,
    isActBounded_iff.mpr ⟨hbdd.1, fun _ ↦ (isActBounded_iff.mp hbdd).2 ()⟩,
    fun _ ↦ hmono (), hW, ?_⟩
  have hsum : ∀ {d : ℕ} (hd : d = 1) (f : Fin 1 → ℝ),
      ∑ i : Fin d, f (Fin.cast hd i) = f 0 := by
    intro d hd f; subst hd; simp
  have heval : (fun y : Fin 1 → ℝ ↦ mlp.eval y 0) =
      fun y ↦ cubicTanh (cubicTanh (y 0)) := by
    ext y
    have h0 : mlp.toFNNArch.stateAt 0 y = fun _ ↦ cubicTanh (y 0) := by
      rw [mlp.stateAt_eq_scaledOuterAffine, MLPArch.preActAt_zero]
      ext j
      simp [mlp, MLPArch.scaledOuterAffine_def, CanonicalLayer.preAct_def, Matrix.mulVec,
        dotProduct, hsum (inDim_zero 1 mlp.hiddenWidth)]
    have h1 : mlp.toFNNArch.stateAt (Fin.last 1) y = fun _ ↦ cubicTanh (cubicTanh (y 0)) := by
      have h0' : mlp.toFNNArch.stateAt (0 : Fin 1).castSucc y = fun _ ↦ cubicTanh (y 0) := h0
      change mlp.toFNNArch.stateAt (0 : Fin 1).succ y = _
      rw [mlp.stateAt_eq_scaledOuterAffine, MLPArch.preActAt_succ, h0']
      ext j
      simp [mlp, MLPArch.scaledOuterAffine_def, CanonicalLayer.preAct_def, Matrix.mulVec,
        dotProduct, show inDim 1 (fun _ ↦ 1) 1 = 1 from rfl]
    rw [MLPArch.eval_def, FNNArch.eval_def, NeuralNetwork.castVec_apply, h1]
  have hc0 : cubicTanh 0 = 0 := by simp [cubicTanh]
  have hd1 : HasDerivAt cubicTanh 0 0 := by simpa using hasDerivAt_cubicTanh 0
  have hd1' : HasDerivAt cubicTanh 0 (cubicTanh 0) := by rwa [hc0]
  have hd2 : HasDerivAt (fun t : ℝ ↦ cubicTanh (cubicTanh t)) (0 * 0) 0 :=
    HasDerivAt.comp (h₂ := cubicTanh) (h := cubicTanh) 0 hd1' hd1
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hfd := hd2.hasFDerivAt.comp (0 : Fin 1 → ℝ) pr0.hasFDerivAt
  have hfd0 : fderiv ℝ (fun y : Fin 1 → ℝ ↦ cubicTanh (cubicTanh (y 0))) 0 =
      (ContinuousLinearMap.toSpanSingleton ℝ (0 * 0)).comp pr0 := hfd.fderiv
  rw [heval]
  ext i; simp [inputGrad_apply, hfd0]

end Papers.arxiv_2603_28591
