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
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2602_01136.StabilityProfile

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Canonical Unified Matrix Stability Theorem

This module formalizes the canonical unified matrix stability principle linking the global
matrix stability index `\mathfrak{S}(f_\theta; \mu, \nu)` to finiteness under bounded support
and `C^2` regularity, forward and attribution Lipschitz stability on convex subdomains, empirical
NTK spectral conditioning, loss-Hessian curvature bounds and local gradient-descent descent and
contraction, and a repaired quantitative converse, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01136.globalStabilityIndexENN_lt_top_of_contDiff` and
  `Papers.arxiv_2602_01136.lipschitzWith_mlpEuclidean_of_deriv_bound` — finiteness of the
  global stability index under bounded support and `C^2` activations/loss, together with global
  Lipschitz constants for locally Lipschitz activations with bounded derivatives.
* `Papers.arxiv_2602_01136.forward_lipschitz_of_convex`,
  `Papers.arxiv_2602_01136.forward_lipschitz_of_convex_of_contDiff`,
  `Papers.arxiv_2602_01136.attribution_lipschitz_of_lipschitz_jacobian`, and
  `Papers.arxiv_2602_01136.attribution_lipschitz_of_contDiff` — forward prediction and
  Jacobian-based attribution Lipschitz bounds on convex subdomains of `\mathrm{supp}(\mu)`.
* `Papers.arxiv_2602_01136.ntkGram_symmMaxEigenvalue_sample_le`,
  `Papers.arxiv_2602_01136.ntkCondNumber`, and
  `Papers.arxiv_2602_01136.ntkGram_condNumber_le_of_lower_bound` — finite-sample NTK
  spectral upper bounds and condition-number bounds under a positive Rayleigh lower bound.
* `Papers.arxiv_2602_01136.lossHessian_symmMaxEigenvalue_le_sq`,
  `Papers.arxiv_2602_01136.gdStep`,
  `Papers.arxiv_2602_01136.gdStep_descent_of_norm_hessian_le`, and
  `Papers.arxiv_2602_01136.gdStep_contraction_of_strongly_convex_ball` — curvature upper
  bounds, the smooth gradient-descent lemma, and local linear contraction to a stationary point.
* `Papers.arxiv_2602_01136.globalStabilityIndex_le_of_bounds`,
  `Papers.arxiv_2602_01136.globalStabilityIndex_le_of_secondOrder_bounds`, and
  `Papers.arxiv_2602_01136.unifiedMatrixStability_of_contDiff` — quantitative converse bounds
  on `\mathfrak{S}` and the bundled unified matrix stability theorem.
* `Papers.arxiv_2602_01136.unifiedMatrixStability_tanhWitness_unitBall` — joint
  intended-domain non-vacuity witness on the 2D continuous unit ball with `Real.tanh`
  activations and quadratic loss.

## Source correspondence

Corresponds to Section 4.2 and Appendix
`\ref{app:proofs}` (Proof of Theorem `\ref{thm:unified-matrix-stability}`) of
`preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Part (i): Finiteness of the Global Stability Index and Lipschitz bounds -/

private lemma continuous_fderiv_mlpEuclidean_param_at {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)) := by
  let F : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
    fun q ↦ mlpEuclidean A (toParameters A q.1) q.2
  have hF : ContDiff ℝ 2 F := contDiff_mlpEuclidean_param_prod A hact
  have hF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have heq : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
        fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)) =
      fun x ↦ (fderiv ℝ F (ofParameters A θ, x)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ A.ParameterIndex)
          (EuclideanSpace ℝ (Fin (A.width 0)))) := by
    funext x
    have hdiff : DifferentiableAt ℝ F (ofParameters A θ, x) :=
      (hF.differentiable (by norm_num)) (ofParameters A θ, x)
    have hcomp := hdiff.hasFDerivAt.comp (ofParameters A θ)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (ofParameters A θ) x)
    exact hcomp.fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ A.ParameterIndex)
    (EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)))
    (EuclideanSpace ℝ (Fin (A.width (Fin.last L))))).flip
      (ContinuousLinearMap.inl ℝ _ _)).continuous.comp
    (hF_cont.comp (continuous_const.prodMk continuous_id))

private lemma continuous_secondParamDeriv_at {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      fderiv ℝ (fun η ↦ fderiv ℝ (fun η' ↦ mlpEuclidean A (toParameters A η') x) η)
        (ofParameters A θ)) := by
  let G : EuclideanSpace ℝ (Fin (A.width 0)) × EuclideanSpace ℝ A.ParameterIndex →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
    fun q ↦ mlpEuclidean A (toParameters A q.2) q.1
  have hG : ContDiff ℝ 2 G :=
    (contDiff_mlpEuclidean_param_prod A hact).comp (contDiff_snd.prodMk contDiff_fst)
  exact continuous_iff_continuousAt.mpr fun _ ↦
    (TauCeti.contDiffAt_fderiv_fderiv_slice_right (n := 0) (hG.contDiffAt)).continuousAt

private lemma exists_bound_on_compact {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, f x ≤ B := by
  obtain ⟨B, hB⟩ := (hK.image hf).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

/-- **Part (i) (Finiteness of the global matrix stability index)**: under `C^2` activations,
bounded input support `\mathrm{supp}(\mu)`, and `C^2` loss with uniformly bounded first and
second derivatives along `f_\theta` on `\mathrm{supp}(\mu \otimes \nu)`, the global stability
index is finite (`globalStabilityIndexENN < ⊤`). -/
theorem globalStabilityIndexENN_lt_top_of_contDiff {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hsupp : Bornology.IsBounded μ.support)
    (hℓ_c2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x))
    {L_ℓ L_ℓ2 : ℝ} (hLℓ : 0 ≤ L_ℓ) (hLℓ2 : 0 ≤ L_ℓ2)
    (hℓ1 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x)‖ ≤ L_ℓ)
    (hℓ2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ ℓ yhat y)) (mlpEuclidean A θ x)‖ ≤ L_ℓ2) :
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ := by
  open scoped Matrix.Norms.L2Operator in
  let K : Set (EuclideanSpace ℝ (Fin (A.width 0))) := closure μ.support
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hsupp.closure
  have hf_c2 : ContDiff ℝ 2 (mlpEuclidean A θ) := contDiff_mlpEuclidean A θ hact
  obtain ⟨B_in, _, hBin⟩ := exists_bound_on_compact hK
    (hf_c2.continuous_fderiv (by norm_num)).norm
  obtain ⟨B_g, _, hBg⟩ := exists_bound_on_compact hK
    (continuous_fderiv_mlpEuclidean_param_at A θ hact).norm
  obtain ⟨B_f2, _, hBf2⟩ := exists_bound_on_compact hK
    (continuous_secondParamDeriv_at A θ hact).norm
  let B_K : ℝ := Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs))
  let B_H : ℝ := Real.sqrt (L_ℓ2 * B_g ^ 2 + L_ℓ * B_f2)
  let B : ℝ := max (max B_in B_g) (max B_K B_H)
  rw [globalStabilityIndexENN_def]
  refine lt_of_le_of_lt (sSup_le ?_) (ENNReal.ofReal_lt_top (r := B))
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hxK : x ∈ K := subset_closure (support_prod_subset μ ν hxy).1
  have h1 : ‖inputJacobian A θ x‖ ≤ B_in := by
    rw [l2_opNorm_inputJacobian]; exact hBin x hxK
  have h2 : ‖paramJacobian A θ x‖ ≤ B_g := by
    rw [l2_opNorm_paramJacobian]; exact hBg x hxK
  have hH_norm : ‖lossHessian A θ ℓ x y‖ ≤ L_ℓ2 * B_g ^ 2 + L_ℓ * B_f2 := by
    have hmlp : ContDiffAt ℝ 2 (fun η ↦ mlpEuclidean A (toParameters A η) x)
        (ofParameters A θ) := (contDiff_mlpEuclidean_param A hact x).contDiffAt
    refine (l2_opNorm_lossHessian_le A θ ℓ x y (hℓ_c2 x y hxy) hmlp).trans ?_
    have hℓ1xy := hℓ1 x y hxy
    have hℓ2xy := hℓ2 x y hxy
    have hf2xy := hBf2 x hxK
    have hpj0 : 0 ≤ ‖paramJacobian A θ x‖ := norm_nonneg _
    gcongr
  have h4 : Real.sqrt (symmMaxEigenvalue (lossHessian A θ ℓ x y)) ≤ B_H :=
    Real.sqrt_le_sqrt ((symmMaxEigenvalue_le_l2_opNorm (lossHessian A θ ℓ x y)).trans hH_norm)
  rw [pointwiseStabilityScale_def]
  exact max_le
    (le_max_of_le_left (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))))
    (le_max_of_le_right (max_le (le_max_left _ _) (h4.trans (le_max_right _ _))))

private theorem lipschitzWith_of_locallyLipschitz_of_abs_deriv_le {σ : ℝ → ℝ}
    (hσ : LocallyLipschitz σ) {M : ℝ} (hM : 0 ≤ M) (hderiv : ∀ t : ℝ, |deriv σ t| ≤ M) :
    LipschitzWith M.toNNReal σ := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.coe_toNNReal M hM, Real.dist_eq, Real.dist_eq]
  wlog hab : a ≤ b
  · rw [abs_sub_comm (σ a) (σ b), abs_sub_comm a b]
    exact this hσ hM hderiv b a (le_of_not_ge hab)
  obtain ⟨K, hK⟩ := hσ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hAC : AbsolutelyContinuousOnInterval σ a b := hK.absolutelyContinuousOnInterval
  rw [← Real.norm_eq_abs, norm_sub_rev, ← hAC.integral_deriv_eq_sub]
  calc ‖∫ t in a..b, deriv σ t‖
      ≤ ∫ t in a..b, ‖deriv σ t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _t in a..b, M :=
        intervalIntegral.integral_mono_on hab hAC.intervalIntegrable_deriv.norm
          intervalIntegrable_const fun t _ ↦ by simpa [Real.norm_eq_abs] using hderiv t
    _ = M * |a - b| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hab), mul_comm]

private theorem lipschitzWith_coordinatewise_of_lipschitzWith {ι : Type*} [Fintype ι]
    {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    LipschitzWith K (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun o ↦ σ (v o))) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (fun o ↦ σ (u o)) - WithLp.toLp 2 (fun o ↦ σ (v o))‖ ^ 2 ≤
      ((K : ℝ) * ‖u - v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    have ho : |σ (u o) - σ (v o)| ≤ (K : ℝ) * |u o - v o| := by
      simpa [Real.dist_eq] using hσ.dist_le_mul (u o) (v o)
    have hsqo := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg K.coe_nonneg (abs_nonneg _))).2 ho
    simpa [Real.norm_eq_abs, mul_pow] using hsqo
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).1 hsq

private theorem lipschitzWith_evalPrefixEuclidean_of_deriv_bound {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin (L - 1), ∀ t : ℝ, |deriv (A.activation j) t| ≤ M)
    (k : Fin (L + 1)) :
    open scoped Matrix.Norms.L2Operator in
    LipschitzWith
      (∏ j : Fin L, if j.castSucc < k then
        (if j.val + 1 < L then M.toNNReal else 1) * ‖(θ j).1‖₊
      else 1)
      (evalPrefixEuclidean A θ k) := by
  open scoped Matrix.Norms.L2Operator in
  induction k using Fin.induction with
  | zero =>
    have h0 : evalPrefixEuclidean A θ 0 = id := funext (evalPrefixEuclidean_zero A θ)
    have hprod : (∏ j : Fin L, if j.castSucc < (0 : Fin (L + 1)) then
        (if j.val + 1 < L then M.toNNReal else 1) * ‖(θ j).1‖₊ else 1) = 1 := by simp
    rw [h0, hprod]
    exact LipschitzWith.id
  | succ i ih =>
    have haff : LipschitzWith (‖(θ i).1‖₊ * ∏ j : Fin L, if j.castSucc < i.castSucc then
        (if j.val + 1 < L then M.toNNReal else 1) * ‖(θ j).1‖₊ else 1)
        (fun x ↦ preActivation A θ x i) := by
      have hadd : LipschitzWith 1
          (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦ v + WithLp.toLp 2 (θ i).2) :=
        LipschitzWith.mk_one fun u v ↦ by simp [dist_eq_norm]
      have hlin : LipschitzWith ‖(θ i).1‖₊ (θ i).1.toEuclideanLin.toContinuousLinearMap := by
        simpa [Matrix.l2_opNorm_def, nnNorm] using
          (θ i).1.toEuclideanLin.toContinuousLinearMap.lipschitzWith
      have heq : (fun x ↦ preActivation A θ x i) =
          (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦ v + WithLp.toLp 2 (θ i).2) ∘
            (θ i).1.toEuclideanLin.toContinuousLinearMap ∘
            evalPrefixEuclidean A θ i.castSucc :=
        funext fun x ↦ preActivation_eq_toEuclideanLin A θ x i
      rw [heq]
      simpa only [one_mul] using hadd.comp (hlin.comp ih)
    have hlayer : LipschitzWith (if i.val + 1 < L then M.toNNReal else 1)
        (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
          WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o))) := by
      by_cases hlt : i.val + 1 < L
      · simp only [hlt, ↓reduceIte]
        have heq_act : A.layerActivation i = A.activation ⟨i.val, Nat.lt_pred_iff.mpr hlt⟩ :=
          A.layerActivation_of_lt i hlt
        exact lipschitzWith_coordinatewise_of_lipschitzWith
          (lipschitzWith_of_locallyLipschitz_of_abs_deriv_le
            (heq_act ▸ hact ⟨i.val, Nat.lt_pred_iff.mpr hlt⟩) hM
            (fun t ↦ by rw [heq_act]; exact hbound ⟨i.val, Nat.lt_pred_iff.mpr hlt⟩ t))
      · simp only [hlt, ↓reduceIte]
        have heq_id : (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
            WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o))) = id := by
          ext v o; simp [A.layerActivation_of_val_add_one_eq i (by omega)]
        rw [heq_id]
        exact LipschitzWith.id
    have heval : evalPrefixEuclidean A θ i.succ =
        (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
          WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o))) ∘
          fun x ↦ preActivation A θ x i :=
      funext fun x ↦ evalPrefixEuclidean_succ A θ x i
    have hprod_eq :
        (∏ j : Fin L, if j.castSucc < i.succ then
          (if j.val + 1 < L then M.toNNReal else 1) * ‖(θ j).1‖₊ else 1) =
        (if i.val + 1 < L then M.toNNReal else 1) *
          (‖(θ i).1‖₊ * ∏ j : Fin L, if j.castSucc < i.castSucc then
            (if j.val + 1 < L then M.toNNReal else 1) * ‖(θ j).1‖₊ else 1) := by
      rw [← mul_assoc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Fin.castSucc_lt_succ, ↓reduceIte]
      congr 1
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hiff : j.castSucc < i.succ ↔ j.castSucc < i.castSucc := by
        rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, lt_iff_le_and_ne]
        simp [hne]
      simp [hiff]
    rw [heval, hprod_eq]
    exact hlayer.comp haff

open scoped Matrix.Norms.L2Operator in
/-- Global Lipschitz bound for `mlpEuclidean A θ` when hidden activations are locally Lipschitz
with uniformly bounded derivatives `|deriv (A.activation j) t| ≤ M`, without `C^2` regularity. -/
theorem lipschitzWith_mlpEuclidean_of_deriv_bound {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin (L - 1), ∀ t : ℝ, |deriv (A.activation j) t| ≤ M) :
    LipschitzWith (M.toNNReal ^ (L - 1) * ∏ i : Fin L, ‖(θ i).1‖₊) (mlpEuclidean A θ) := by
  have hlast := lipschitzWith_evalPrefixEuclidean_of_deriv_bound A θ hact hM hbound (Fin.last L)
  have heq : mlpEuclidean A θ = evalPrefixEuclidean A θ (Fin.last L) :=
    funext (mlpEuclidean_def A θ)
  rw [heq]
  convert hlast using 1
  have hlt : ∀ j : Fin L, j.castSucc < Fin.last L := Fin.castSucc_lt_last
  simp only [hlt, ↓reduceIte, Finset.prod_mul_distrib]
  congr 1
  cases L with
  | zero => simp
  | succ L =>
    rw [Fin.prod_univ_castSucc]
    simp

open scoped Matrix.Norms.L2Operator in
/-- Direct `ℓ²` operator-norm bound on `inputJacobian A θ x` for locally Lipschitz activations
with uniformly bounded derivatives, without `C^2` regularity. -/
theorem l2_opNorm_inputJacobian_le_of_deriv_bound {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin (L - 1), ∀ t : ℝ, |deriv (A.activation j) t| ≤ M)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ‖inputJacobian A θ x‖ ≤ M ^ (L - 1) * ∏ i : Fin L, ‖(θ i).1‖ := by
  have hlip := lipschitzWith_mlpEuclidean_of_deriv_bound A θ hact hM hbound
  have hnorm := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  rw [l2_opNorm_inputJacobian]
  refine hnorm.trans_eq ?_
  push_cast
  simp [Real.coe_toNNReal M hM]

open scoped Matrix.Norms.L2Operator in
/-- Almost-everywhere product factorization and uniform `ℓ²` operator-norm bound for locally
Lipschitz activations with uniformly bounded derivatives, without `C^2` regularity. -/
theorem ae_inputJacobian_eq_productJacobian_le_of_deriv_bound {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ j : Fin (L - 1), ∀ t : ℝ, |deriv (A.activation j) t| ≤ M) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
      inputJacobian A θ x = productJacobian A θ x ∧
        ‖inputJacobian A θ x‖ ≤ M ^ (L - 1) * ∏ i : Fin L, ‖(θ i).1‖ := by
  filter_upwards [ae_inputJacobian_eq_productJacobian A θ hact] with x hx
  exact ⟨hx, hx ▸ l2_opNorm_productJacobian_le_of_global_bound A θ x hM hbound⟩

/-! ### Part (ii): Forward and attribution stability on convex domains -/

/-- **Part (ii) (Forward stability on convex domains, pointwise differentiable form)**: on any
convex subset `S ⊆ \mathrm{supp}(\mu)` where every hidden activation is differentiable at the
pre-activations on `S`, `mlpEuclidean A θ` is globally `𝔖`-Lipschitz on `S`. -/
theorem forward_lipschitz_of_convex {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))} (hS_sub : S ⊆ μ.support)
    (hS_conv : Convex ℝ S)
    (hdiff : ∀ x ∈ S, ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    ∀ x ∈ S, ∀ x' ∈ S,
      ‖mlpEuclidean A θ x - mlpEuclidean A θ x'‖ ≤
        globalStabilityIndex A θ ℓ xs μ ν * ‖x - x'‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨y₀, hy₀⟩ := hν
  have hderiv : ∀ z ∈ S, DifferentiableAt ℝ (mlpEuclidean A θ) z := fun z hz ↦
    differentiableAt_mlpEuclidean_of_differentiableAt A θ z (hdiff z hz)
  have hbound : ∀ z ∈ S, ‖fderiv ℝ (mlpEuclidean A θ) z‖ ≤
      globalStabilityIndex A θ ℓ xs μ ν := fun z hz ↦ by
    have hmem : (z, y₀) ∈ (μ.prod ν).support := by
      rw [support_prod_eq_of_sfinite μ ν]
      exact ⟨hS_sub hz, hy₀⟩
    rw [← l2_opNorm_inputJacobian]
    exact inputJacobian_norm_le_globalStabilityIndex A θ ℓ xs hfin hmem
  intro x hx x' hx'
  exact hS_conv.norm_image_sub_le_of_norm_fderiv_le hderiv hbound hx' hx

/-- **Part (ii) (Forward stability on convex domains, `C^1` form)**: on any convex subset
`S ⊆ \mathrm{supp}(\mu)` with `C^1` hidden activations, `mlpEuclidean A θ` is `𝔖`-Lipschitz
on `S`. -/
theorem forward_lipschitz_of_convex_of_contDiff {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))} (hS_sub : S ⊆ μ.support)
    (hS_conv : Convex ℝ S) (hact : ∀ j : Fin (L - 1), ContDiff ℝ 1 (A.activation j)) :
    ∀ x ∈ S, ∀ x' ∈ S,
      ‖mlpEuclidean A θ x - mlpEuclidean A θ x'‖ ≤
        globalStabilityIndex A θ ℓ xs μ ν * ‖x - x'‖ :=
  forward_lipschitz_of_convex A θ ℓ xs hν hfin hS_sub hS_conv fun _ _ i hi _ ↦
    ((hact ⟨i.val, Nat.lt_pred_iff.mpr hi⟩).differentiable one_ne_zero _)

open scoped Matrix.Norms.L2Operator in
/-- Under `C^2` hidden activations, `inputJacobian A θ` is Lipschitz on any bounded convex
set `S`. -/
theorem lipschitzOnWith_inputJacobian_of_contDiff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))}
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S) :
    ∃ L_J : ℝ≥0, LipschitzOnWith L_J (inputJacobian A θ) S := by
  let K : Set (EuclideanSpace ℝ (Fin (A.width 0))) := closure S
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hS_bdd.closure
  have hf : ContDiff ℝ 2 (mlpEuclidean A θ) := contDiff_mlpEuclidean A θ hact
  have hfd : ContDiff ℝ 1 (fderiv ℝ (mlpEuclidean A θ)) :=
    hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := exists_bound_on_compact hK (hfd.continuous_fderiv one_ne_zero).norm
  refine ⟨B.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal B hB0]
  have hsub : (inputJacobian A θ x - inputJacobian A θ x').toEuclideanLin.toContinuousLinearMap =
      fderiv ℝ (mlpEuclidean A θ) x - fderiv ℝ (mlpEuclidean A θ) x' := by
    ext v i
    change ((inputJacobian A θ x - inputJacobian A θ x').toEuclideanLin v) i = _
    rw [map_sub]
    simp
  have hnorm_eq : ‖inputJacobian A θ x - inputJacobian A θ x'‖ =
      ‖fderiv ℝ (mlpEuclidean A θ) x - fderiv ℝ (mlpEuclidean A θ) x'‖ := by
    rw [Matrix.l2_opNorm_def]
    exact congrArg norm hsub
  rw [hnorm_eq]
  exact hS_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hfd.differentiable one_ne_zero z)
    (fun z hz ↦ hB z (subset_closure hz)) hx' hx

open scoped Matrix.Norms.L2Operator in
/-- **Part (ii) (Attribution stability from Lipschitz Jacobian)**: for an attribution map
`x ↦ Ψ (inputJacobian A θ x)` with `K_Ψ`-Lipschitz `Ψ` and `L_J`-Lipschitz `inputJacobian` on
`S`, the attribution map is `(K_Ψ * L_J)`-Lipschitz on `S`. -/
theorem attribution_lipschitz_of_lipschitz_jacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {E_attr : Type*} [SeminormedAddCommGroup E_attr]
    (Ψ : Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ → E_attr)
    {K_Ψ L_J : ℝ≥0} (hΨ : LipschitzWith K_Ψ Ψ)
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))}
    (hJ : LipschitzOnWith L_J (inputJacobian A θ) S) :
    ∀ x ∈ S, ∀ x' ∈ S,
      ‖Ψ (inputJacobian A θ x) - Ψ (inputJacobian A θ x')‖ ≤
        (K_Ψ : ℝ) * (L_J : ℝ) * ‖x - x'‖ := by
  intro x hx x' hx'
  have hcomp := (hΨ.comp_lipschitzOnWith hJ).dist_le_mul x hx x' hx'
  simpa only [Function.comp_apply, dist_eq_norm, NNReal.coe_mul, mul_assoc] using hcomp

open scoped Matrix.Norms.L2Operator in
/-- **Part (ii) (Attribution stability under `C^2` activations on bounded convex sets)**: for
`C^2` activations on a bounded convex set `S`, any `K_Ψ`-Lipschitz attribution map
`x ↦ Ψ (inputJacobian A θ x)` is `(K_Ψ * L_J)`-Lipschitz on `S`. -/
theorem attribution_lipschitz_of_contDiff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))}
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    {E_attr : Type*} [SeminormedAddCommGroup E_attr]
    (Ψ : Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ → E_attr)
    {K_Ψ : ℝ≥0} (hΨ : LipschitzWith K_Ψ Ψ) :
    ∃ L_J : ℝ≥0, ∀ x ∈ S, ∀ x' ∈ S,
      ‖Ψ (inputJacobian A θ x) - Ψ (inputJacobian A θ x')‖ ≤
        (K_Ψ : ℝ) * (L_J : ℝ) * ‖x - x'‖ := by
  obtain ⟨L_J, hJ⟩ := lipschitzOnWith_inputJacobian_of_contDiff A θ hact hS_bdd hS_conv
  exact ⟨L_J, attribution_lipschitz_of_lipschitz_jacobian A θ Ψ hΨ hJ⟩

open scoped Matrix.Norms.L2Operator in
/-- Attribution Lipschitz bound scaled explicitly by `globalStabilityIndex` on bounded convex
subdomains `S ⊆ \mathrm{supp}(\mu)` (remaining valid even when `globalStabilityIndex = 0`). -/
theorem attribution_lipschitz_mul_globalStabilityIndex_of_contDiff {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))} (hS_sub : S ⊆ μ.support)
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    {E_attr : Type*} [SeminormedAddCommGroup E_attr]
    (Ψ : Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ → E_attr)
    {K_Ψ : ℝ≥0} (hΨ : LipschitzWith K_Ψ Ψ) :
    ∃ C_attr : ℝ, 0 ≤ C_attr ∧ ∀ x ∈ S, ∀ x' ∈ S,
      ‖Ψ (inputJacobian A θ x) - Ψ (inputJacobian A θ x')‖ ≤
        C_attr * globalStabilityIndex A θ ℓ xs μ ν * ‖x - x'‖ := by
  let 𝔖 := globalStabilityIndex A θ ℓ xs μ ν
  have h𝔖0 : 0 ≤ 𝔖 := globalStabilityIndex_nonneg A θ ℓ xs μ ν
  rcases h𝔖0.eq_or_lt with h0 | hpos
  · refine ⟨1, zero_le_one, fun x hx x' hx' ↦ ?_⟩
    obtain ⟨y₀, hy₀⟩ := hν
    have hmem : ∀ z ∈ S, (z, y₀) ∈ (μ.prod ν).support := fun z hz ↦ by
      rw [support_prod_eq_of_sfinite μ ν]
      exact ⟨hS_sub hz, hy₀⟩
    have hzero : ∀ z ∈ S, inputJacobian A θ z = 0 := fun z hz ↦ by
      have hle := inputJacobian_norm_le_globalStabilityIndex A θ ℓ xs hfin (hmem z hz)
      change ‖inputJacobian A θ z‖ ≤ 𝔖 at hle
      rw [← h0] at hle
      exact norm_le_zero_iff.mp hle
    rw [hzero x hx, hzero x' hx', sub_self, norm_zero]
    positivity
  · obtain ⟨L_J, hLJ⟩ := attribution_lipschitz_of_contDiff A θ hact hS_bdd hS_conv Ψ hΨ
    refine ⟨max 1 ((K_Ψ : ℝ) * (L_J : ℝ) / 𝔖), le_max_of_le_left zero_le_one, fun x hx x' hx' ↦ ?_⟩
    have h2 : (K_Ψ : ℝ) * (L_J : ℝ) ≤ max 1 ((K_Ψ : ℝ) * (L_J : ℝ) / 𝔖) * 𝔖 := by
      nth_rw 1 [← div_mul_cancel₀ ((K_Ψ : ℝ) * (L_J : ℝ)) hpos.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    exact (hLJ x hx x' hx').trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-! ### Part (iii): NTK conditioning -/

/-- **Part (iii) (Sample NTK spectral upper bound)**: for any finite sample `xs'` in
`\mathrm{supp}(\mu)`, `symmMaxEigenvalue (ntkGram A θ xs') ≤ m * min(C, p) * 𝔖^2`. -/
theorem ntkGram_symmMaxEigenvalue_sample_le {L n m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤) (hν : ν.support.Nonempty)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0)))
    (hxs' : ∀ i : Fin m, xs' i ∈ μ.support) :
    symmMaxEigenvalue (ntkGram A θ xs') ≤
      (m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) *
        globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef A θ xs')]
  exact l2_opNorm_ntkGram_sample_le A θ ℓ xs hfin hν xs' hxs'

/-- **Part (iii) (Scalar-output sample NTK upper bound)**: when `A.width (Fin.last L) = 1`,
`symmMaxEigenvalue (ntkGram A θ xs') ≤ m * 𝔖^2`. -/
theorem ntkGram_symmMaxEigenvalue_sample_le_of_width_one {L n m : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤) (hν : ν.support.Nonempty)
    (hw : A.width (Fin.last L) = 1)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0)))
    (hxs' : ∀ i : Fin m, xs' i ∈ μ.support) :
    symmMaxEigenvalue (ntkGram A θ xs') ≤
      (m : ℝ) * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  refine (ntkGram_symmMaxEigenvalue_sample_le A θ ℓ xs hfin hν xs' hxs').trans ?_
  have hmin : (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) ≤ 1 := by
    rw [hw]; exact_mod_cast min_le_left 1 (Fintype.card A.ParameterIndex)
  have hle : (m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) *
      globalStabilityIndex A θ ℓ xs μ ν ^ 2 ≤
      (m : ℝ) * 1 * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by gcongr
  simpa only [mul_one] using hle

/-- Spectral condition number `\lambda_{\max}(K_\theta) / \lambda_{\min}(K_\theta)` of the
empirical NTK Gram matrix `ntkGram A θ xs'`, guarded to `0` when `m = 0` or `\lambda_{\min} ≤ 0`. -/
noncomputable def ntkCondNumber {L m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) : ℝ :=
  if hm : 0 < m then
    let hK := ntkGram_isHermitian A θ xs'
    let hpos : 0 < Fintype.card (Fin m) := by simpa using hm
    let lmin := hK.eigenvalues₀ ⟨Fintype.card (Fin m) - 1, Nat.sub_lt hpos Nat.one_pos⟩
    if 0 < lmin then hK.eigenvalues₀ ⟨0, hpos⟩ / lmin else 0
  else 0

/-- Defining equation for `ntkCondNumber`. -/
theorem ntkCondNumber_def {L m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) :
    ntkCondNumber A θ xs' =
      if hm : 0 < m then
        let hK := ntkGram_isHermitian A θ xs'
        let hpos : 0 < Fintype.card (Fin m) := by simpa using hm
        let lmin := hK.eigenvalues₀ ⟨Fintype.card (Fin m) - 1, Nat.sub_lt hpos Nat.one_pos⟩
        if 0 < lmin then hK.eigenvalues₀ ⟨0, hpos⟩ / lmin else 0
      else 0 := rfl

/-- `ntkCondNumber` is always nonnegative. -/
theorem ntkCondNumber_nonneg {L m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) :
    0 ≤ ntkCondNumber A θ xs' := by
  rw [ntkCondNumber_def]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    split_ifs with hl
    · let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      have h0 := (ntkGram_posSemidef A θ xs').eigenvalues₀_nonneg ⟨0, by simpa using hm⟩
      exact div_nonneg h0 hl.le
    · exact le_rfl
  · simp [hm]

private lemma ntkGram_eigenvalues₀_last_ge_of_lower_bound {L m : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) (hm : 0 < m)
    {γ : ℝ} (hγ_lb : ∀ v : EuclideanSpace ℝ (Fin m),
      γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ) :
    let hK := ntkGram_isHermitian A θ xs'
    let hpos : 0 < Fintype.card (Fin m) := by simpa using hm
    γ ≤ hK.eigenvalues₀ ⟨Fintype.card (Fin m) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
  intro hK hpos
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let hT : (ntkGram A θ xs').toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hK
  let i_last : Fin (Fintype.card (Fin m)) :=
    ⟨Fintype.card (Fin m) - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let v := b i_last
  have hv_norm : ‖v‖ = 1 := b.orthonormal.norm_eq_one i_last
  have hv_eig : (ntkGram A θ xs').toEuclideanLin v =
      (hT.eigenvalues finrank_euclideanSpace i_last) • v :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace i_last
  have hinner : ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ = hK.eigenvalues₀ i_last := by
    rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]; rfl
  have hlb := hγ_lb v
  rwa [hv_norm, one_pow, mul_one, hinner] at hlb

/-- Under a positive Rayleigh lower bound `γ`, `ntkCondNumber A θ xs' ≤ ‖ntkGram A θ xs'‖ / γ`. -/
theorem ntkCondNumber_le_l2_opNorm_div_of_lower_bound {L m : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) (hm : 0 < m)
    {γ : ℝ} (hγ : 0 < γ)
    (hγ_lb : ∀ v : EuclideanSpace ℝ (Fin m),
      γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ntkCondNumber A θ xs' ≤ ‖ntkGram A θ xs'‖ / γ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hlmin_ge := ntkGram_eigenvalues₀_last_ge_of_lower_bound A θ xs' hm hγ_lb
  have hlmin_pos : 0 < (ntkGram_isHermitian A θ xs').eigenvalues₀
      ⟨Fintype.card (Fin m) - 1, Nat.sub_lt (by simpa using hm) Nat.one_pos⟩ :=
    lt_of_lt_of_le hγ hlmin_ge
  have htop : (ntkGram_isHermitian A θ xs').eigenvalues₀ ⟨0, by simpa using hm⟩ =
      ‖ntkGram A θ xs'‖ :=
    ((ntkGram_posSemidef A θ xs').l2_opNorm_eq_eigenvalues₀_zero).symm
  rw [ntkCondNumber_def]
  simp only [hm, ↓reduceDIte, hlmin_pos, htop]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hγ hlmin_ge

/-- **Part (iii) (NTK condition-number bound)**: under `0 < m`, finite global stability index,
and positive Rayleigh lower bound `γ`, both `ntkCondNumber A θ xs'` and `‖ntkGram A θ xs'‖ / γ`
are bounded by `(m * min(C, p) / γ) * 𝔖^2`. -/
theorem ntkGram_condNumber_le_of_lower_bound {L n m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) (hm : 0 < m)
    (hxs' : ∀ i : Fin m, xs' i ∈ μ.support) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lb : ∀ v : EuclideanSpace ℝ (Fin m),
      γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ntkCondNumber A θ xs' ≤ ‖ntkGram A θ xs'‖ / γ ∧
      ‖ntkGram A θ xs'‖ / γ ≤
        ((m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) / γ) *
          globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨ntkCondNumber_le_l2_opNorm_div_of_lower_bound A θ xs' hm hγ hγ_lb, ?_⟩
  have hnorm := l2_opNorm_ntkGram_sample_le A θ ℓ xs hfin hν xs' hxs'
  calc ‖ntkGram A θ xs'‖ / γ
      ≤ ((m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) *
          globalStabilityIndex A θ ℓ xs μ ν ^ 2) / γ :=
        div_le_div_of_nonneg_right hnorm hγ.le
    _ = ((m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) / γ) *
          globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by ring

/-- **Part (iii) (Scalar-output NTK condition-number bound)**: when `A.width (Fin.last L) = 1`,
`ntkCondNumber A θ xs' ≤ ‖ntkGram A θ xs'‖ / γ ≤ (m / γ) * 𝔖^2`. -/
theorem ntkGram_condNumber_le_of_lower_bound_of_width_one {L n m : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    (hw : A.width (Fin.last L) = 1)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))) (hm : 0 < m)
    (hxs' : ∀ i : Fin m, xs' i ∈ μ.support) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lb : ∀ v : EuclideanSpace ℝ (Fin m),
      γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ntkCondNumber A θ xs' ≤ ‖ntkGram A θ xs'‖ / γ ∧
      ‖ntkGram A θ xs'‖ / γ ≤ ((m : ℝ) / γ) * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨h1, h2⟩ := ntkGram_condNumber_le_of_lower_bound A θ ℓ xs hν hfin xs' hm hxs' hγ hγ_lb
  refine ⟨h1, h2.trans ?_⟩
  have hmin : (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) ≤ 1 := by
    rw [hw]; exact_mod_cast min_le_left 1 (Fintype.card A.ParameterIndex)
  have hle : ((m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) / γ) *
      globalStabilityIndex A θ ℓ xs μ ν ^ 2 ≤
      ((m : ℝ) * 1 / γ) * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by gcongr
  simpa only [mul_one] using hle

/-! ### Part (iv): Curvature control and local gradient-descent stability -/

/-- **Part (iv) (Loss-Hessian curvature bound)**: for every
`(x, y) ∈ \mathrm{supp}(\mu \otimes \nu)`,
`symmMaxEigenvalue (lossHessian A θ ℓ x y) ≤ 𝔖^2`. -/
theorem lossHessian_symmMaxEigenvalue_le_sq {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    symmMaxEigenvalue (lossHessian A θ ℓ x y) ≤ globalStabilityIndex A θ ℓ xs μ ν ^ 2 :=
  lossHessian_symmMaxEigenvalue_le_globalStabilityIndex_sq A θ ℓ xs hfin hxy

open scoped Matrix.Norms.L2Operator in
/-- When `lossHessian A θ ℓ x y` is positive semidefinite on
`(x, y) ∈ \mathrm{supp}(\mu \otimes \nu)`, its full `ℓ²` operator norm is bounded by `𝔖^2`. -/
theorem l2_opNorm_lossHessian_le_sq_of_posSemidef {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support)
    (hpsd : (lossHessian A θ ℓ x y).PosSemidef) :
    ‖lossHessian A θ ℓ x y‖ ≤ globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  rw [← symmMaxEigenvalue_posSemidef_eq_l2_opNorm hpsd]
  exact lossHessian_symmMaxEigenvalue_le_sq A θ ℓ xs hfin hxy

/-- Single gradient-descent step `η - α • ∇F(η)` with step size `α`. -/
noncomputable def gdStep {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] (F : P → ℝ) (α : ℝ) (η : P) : P :=
  η - α • gradient F η

/-- Definitional equation for `gdStep`. -/
theorem gdStep_def {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] (F : P → ℝ) (α : ℝ) (η : P) :
    gdStep F α η = η - α • gradient F η := rfl

private theorem sub_sub_deriv_le_of_second_deriv_le_unit {g g' g'' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc 0 1) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, g'' t ≤ C) : g 1 ≤ g 0 + g' 0 + C / 2 := by
  let φ : ℝ → ℝ := fun t ↦ g 0 + g' 0 * t + C / 2 * t ^ 2 - g t
  let φ' : ℝ → ℝ := fun t ↦ g' 0 + C * t - g' t
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht ↦
    ((by simpa using ((hasDerivAt_id t).const_mul (g' 0)).const_add (g 0) :
      HasDerivAt (fun r : ℝ ↦ g 0 + g' 0 * r) (g' 0) t).add
      (by convert (hasDerivAt_pow 2 t).const_mul (C / 2) using 1; push_cast; ring :
        HasDerivAt (fun r : ℝ ↦ C / 2 * r ^ 2) (C * t) t)).hasDerivWithinAt.sub (hg t ht)
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (C - g'' t) (Icc 0 1) t := fun t ht ↦
    (by simpa using ((hasDerivAt_id t).const_mul C).const_add (g' 0) :
      HasDerivAt (fun r : ℝ ↦ g' 0 + C * r) C t).hasDerivWithinAt.sub (hg' t ht)
  have hφ'_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ' t ht).continuousWithinAt)
    (fun t ht ↦ (hφ' t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ sub_nonneg.2 (hC t (interior_subset ht))
  have h01 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ t ht).continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).mono interior_subset) (fun t ht ↦ by
      simpa [φ'] using hφ'_mono (left_mem_Icc.2 zero_le_one) (interior_subset ht)
        (interior_subset ht).1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [φ] at h01
  linarith

private theorem quad_upper_bound_on_ball_of_hessian_inner_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hcurv : ∀ z ∈ ball η₀ r, ∀ v : P, ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {η η' : P} (hη : η ∈ ball η₀ r) (hη' : η' ∈ ball η₀ r) :
    F η' ≤ F η + ⟪gradient F η, η' - η⟫_ℝ + M / 2 * ‖η' - η‖ ^ 2 := by
  have hmaps : MapsTo (AffineMap.lineMap η η' : ℝ → P) (Icc (0 : ℝ) 1) (ball η₀ r) :=
    (convex_ball η₀ r).mapsTo_lineMap hη hη'
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ F (AffineMap.lineMap η η' s))
        ⟪gradient F (AffineMap.lineMap η η' t), η' - η⟫_ℝ (Icc 0 1) t := fun t ht ↦ by
    have hF := ((hdiff _ (hmaps ht)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (x := t))
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hF.hasDerivWithinAt
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ ⟪gradient F (AffineMap.lineMap η η' s), η' - η⟫_ℝ)
        ⟪fderiv ℝ (gradient F) (AffineMap.lineMap η η' t) (η' - η), η' - η⟫_ℝ
        (Icc 0 1) t := fun t ht ↦ by
    have hG := (innerSL ℝ (η' - η)).hasFDerivAt.comp_hasDerivAt t
      ((hgrad _ (hmaps ht)).hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (x := t)))
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      hG.hasDerivWithinAt
  have hle := sub_sub_deriv_le_of_second_deriv_le_unit h1 h2 fun t ht ↦
    hcurv (AffineMap.lineMap η η' t) (hmaps ht) (η' - η)
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hle
  linarith

/-- **Part (iv) (Smoothness descent lemma for gradient descent)**: if
`‖fderiv ℝ (gradient F) z‖ ≤ M` on `ball η₀ r` containing both `η` and `gdStep F α η`, then
`F (gdStep F α η) ≤ F η - α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2`. -/
theorem gdStep_descent_of_norm_hessian_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M α : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hM : ∀ z ∈ ball η₀ r, ‖fderiv ℝ (gradient F) z‖ ≤ M)
    {η : P} (hη : η ∈ ball η₀ r) (hstep : gdStep F α η ∈ ball η₀ r) :
    F (gdStep F α η) ≤ F η - α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2 := by
  have hcurv : ∀ z ∈ ball η₀ r, ∀ v : P, ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 :=
    fun z hz v ↦ by
      calc ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ
          ≤ ‖fderiv ℝ (gradient F) z v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient F) z‖ * ‖v‖) * ‖v‖ := by
            gcongr; exact (fderiv ℝ (gradient F) z).le_opNorm v
        _ ≤ (M * ‖v‖) * ‖v‖ := by gcongr; exact hM z hz
        _ = M * ‖v‖ ^ 2 := by ring
  have hquad := quad_upper_bound_on_ball_of_hessian_inner_le hdiff hgrad hcurv hη hstep
  have hsub : gdStep F α η - η = -(α • gradient F η) := by rw [gdStep_def]; abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  linarith

/-- Nonincreasing gradient-descent step `F (gdStep F α η) ≤ F η` for `0 < α < 2 / M`
(with `0 < M`) when `‖fderiv ℝ (gradient F) z‖ ≤ M` on `ball η₀ r` containing `η` and
`gdStep F α η`. -/
theorem gdStep_nonincreasing_of_norm_hessian_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M α : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hM : ∀ z ∈ ball η₀ r, ‖fderiv ℝ (gradient F) z‖ ≤ M)
    (hM_pos : 0 < M) (hα0 : 0 < α) (hα : α < 2 / M)
    {η : P} (hη : η ∈ ball η₀ r) (hstep : gdStep F α η ∈ ball η₀ r) :
    F (gdStep F α η) ≤ F η := by
  have hdesc := gdStep_descent_of_norm_hessian_le hdiff hgrad hM hη hstep
  have hMα : M * α < 2 := (lt_div_iff₀' hM_pos).1 hα
  have hpos : 0 ≤ α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα0.le (by linarith)) (sq_nonneg _)
  linarith

/-- Smoothness descent for `exampleLossParam A ℓ x y` with curvature constant `𝔖^2` whenever
`lossHessian` is positive semidefinite along `ball η₀ r` and its global stability index stays
at most `S_bound`. -/
theorem gdStep_descent_exampleLossParam_of_posSemidef {L n : ℕ} (A : MLPSpec ℝ L)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support)
    {η₀ : EuclideanSpace ℝ A.ParameterIndex} {r S_bound α : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (exampleLossParam A ℓ x y) z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient (exampleLossParam A ℓ x y)) z)
    (hfin : ∀ z ∈ ball η₀ r, globalStabilityIndexENN A (toParameters A z) ℓ xs μ ν < ⊤)
    (hS : ∀ z ∈ ball η₀ r, globalStabilityIndex A (toParameters A z) ℓ xs μ ν ≤ S_bound)
    (hpsd : ∀ z ∈ ball η₀ r, (lossHessian A (toParameters A z) ℓ x y).PosSemidef)
    {η : EuclideanSpace ℝ A.ParameterIndex}
    (hη : η ∈ ball η₀ r) (hstep : gdStep (exampleLossParam A ℓ x y) α η ∈ ball η₀ r) :
    exampleLossParam A ℓ x y (gdStep (exampleLossParam A ℓ x y) α η) ≤
      exampleLossParam A ℓ x y η -
        α * (1 - S_bound ^ 2 * α / 2) * ‖gradient (exampleLossParam A ℓ x y) η‖ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  refine gdStep_descent_of_norm_hessian_le hdiff hgrad (fun z hz ↦ ?_) hη hstep
  have hnorm_eq : ‖fderiv ℝ (gradient (exampleLossParam A ℓ x y)) z‖ =
      ‖lossHessian A (toParameters A z) ℓ x y‖ := by
    rw [l2_opNorm_lossHessian, ofParameters_toParameters]
  rw [hnorm_eq]
  have h1 := l2_opNorm_lossHessian_le_sq_of_posSemidef A (toParameters A z) ℓ xs (hfin z hz)
    hxy (hpsd z hz)
  have h2 : globalStabilityIndex A (toParameters A z) ℓ xs μ ν ^ 2 ≤ S_bound ^ 2 :=
    pow_le_pow_left₀ (globalStabilityIndex_nonneg _ _ _ _ _ _) (hS z hz) 2
  exact h1.trans h2

private lemma opNorm_le_of_isSymmetric_abs_inner_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (A : P →L[ℝ] P) (hA : (A : P →ₗ[ℝ] P).IsSymmetric)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ v : P, |⟪A v, v⟫_ℝ| ≤ q * ‖v‖ ^ 2) : ‖A‖ ≤ q := by
  refine ContinuousLinearMap.opNorm_le_bound A hq0 fun v ↦ ?_
  by_cases hv : A v = 0
  · simp [hv, mul_nonneg hq0 (norm_nonneg v)]
  have hAv_pos : 0 < ‖A v‖ := norm_pos_iff.mpr hv
  have hv_pos : 0 < ‖v‖ := by
    by_contra h0
    have hv0 : v = 0 := norm_le_zero_iff.mp (le_of_not_gt h0)
    simp [hv0] at hv
  let u : P := ‖v‖⁻¹ • v
  let w : P := ‖A v‖⁻¹ • A v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ hv_pos.ne']
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hAv_pos.ne']
  have hpol : 4 * ⟪A u, w⟫_ℝ = ⟪A (u + w), u + w⟫_ℝ - ⟪A (u - w), u - w⟫_ℝ := by
    have hsymm : ⟪A w, u⟫_ℝ = ⟪A u, w⟫_ℝ := by simpa [real_inner_comm] using (hA u w).symm
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hsymm]
    ring
  have hpar : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u w
  have h4 : 4 * |⟪A u, w⟫_ℝ| ≤ 4 * q := by
    have habs : |4 * ⟪A u, w⟫_ℝ| = 4 * |⟪A u, w⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    rw [← habs, hpol]
    calc |⟪A (u + w), u + w⟫_ℝ - ⟪A (u - w), u - w⟫_ℝ|
        ≤ |⟪A (u + w), u + w⟫_ℝ| + |⟪A (u - w), u - w⟫_ℝ| := abs_sub _ _
      _ ≤ q * ‖u + w‖ ^ 2 + q * ‖u - w‖ ^ 2 := add_le_add (hq _) (hq _)
      _ = q * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
      _ = q * (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) := by rw [hpar]
      _ = 4 * q := by rw [hu, hw]; ring
  have huw : ⟪A u, w⟫_ℝ ≤ q := (le_abs_self _).trans (by linarith)
  have hinner_val : ⟪A u, w⟫_ℝ = ‖A v‖ / ‖v‖ := by
    simp only [u, w, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne', hAv_pos.ne']
  rwa [hinner_val, div_le_iff₀ hv_pos] at huw

/-- **Part (iv) (Local GD contraction and exponential convergence on a strongly convex ball)**:
if `η_star` is stationary (`gradient F η_star = 0`) and on `ball η_star r` (`0 < r`) the Hessian
`fderiv ℝ (gradient F)` satisfies `γ ‖v‖^2 ≤ ⟪H z v, v⟫ ≤ M ‖v‖^2` with `0 < γ ≤ M`, then for
`0 < α < 2 / M` the contraction factor `q := max |1 - α * γ| |1 - α * M|` satisfies `q < 1`,
every iterate `(gdStep F α)^[k] η` starting in `ball η_star r` stays in `ball η_star r`, decays as
`‖(gdStep F α)^[k] η - η_star‖ ≤ q ^ k * ‖η - η_star‖`, and converges to `η_star`. -/
theorem gdStep_contraction_of_strongly_convex_ball {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η_star : P} {r γ M α : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hγM : γ ≤ M)
    (hstat : gradient F η_star = 0)
    (hdiff : ∀ z ∈ ball η_star r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η_star r, DifferentiableAt ℝ (gradient F) z)
    (hbracket : ∀ z ∈ ball η_star r, ∀ v : P,
      γ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ∧
        ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hα0 : 0 < α) (hα : α < 2 / M) :
    let q : ℝ := max |1 - α * γ| |1 - α * M|
    q < 1 ∧
      (∀ η ∈ ball η_star r,
        ‖gdStep F α η - η_star‖ ≤ q * ‖η - η_star‖ ∧
          (η ≠ η_star → ‖gdStep F α η - η_star‖ < ‖η - η_star‖)) ∧
      (∀ η ∈ ball η_star r, ∀ k : ℕ,
        (gdStep F α)^[k] η ∈ ball η_star r ∧
          ‖(gdStep F α)^[k] η - η_star‖ ≤ q ^ k * ‖η - η_star‖) ∧
      (∀ η ∈ ball η_star r,
        Tendsto (fun k : ℕ ↦ (gdStep F α)^[k] η) atTop (𝓝 η_star)) := by
  intro q
  have hM_pos : 0 < M := lt_of_lt_of_le hγ hγM
  have hαM : α * M < 2 := (lt_div_iff₀ hM_pos).1 hα
  have hαM_pos : 0 < α * M := mul_pos hα0 hM_pos
  have hαγ_pos : 0 < α * γ := mul_pos hα0 hγ
  have hαγ_lt : α * γ < 2 := by nlinarith
  have hq_lt : q < 1 :=
    max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hq0 : 0 ≤ q := le_max_of_le_left (abs_nonneg _)
  have hgd_fderiv : ∀ z ∈ ball η_star r, HasFDerivAt (gdStep F α)
      (ContinuousLinearMap.id ℝ P - α • fderiv ℝ (gradient F) z) z := fun z hz ↦
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub ((hgrad z hz).hasFDerivAt.const_smul α)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [gdStep_def])
  have hderiv_step : ∀ z ∈ ball η_star r, ‖fderiv ℝ (gdStep F α) z‖ ≤ q := fun z hz ↦ by
    have hH_symm : (fderiv ℝ (gradient F) z : P →ₗ[ℝ] P).IsSymmetric :=
      TauCeti.isSymmetric_of_hasFDerivAt_gradient
        (eventually_of_mem (isOpen_ball.mem_nhds hz) hdiff) (hgrad z hz).hasFDerivAt
    let Tlin : P →L[ℝ] P := ContinuousLinearMap.id ℝ P - α • fderiv ℝ (gradient F) z
    have hT_symm : (Tlin : P →ₗ[ℝ] P).IsSymmetric := fun u w ↦ by
      change ⟪u - α • fderiv ℝ (gradient F) z u, w⟫_ℝ =
        ⟪u, w - α • fderiv ℝ (gradient F) z w⟫_ℝ
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (fun t ↦ ⟪u, w⟫_ℝ - α * t) (hH_symm u w)
    rw [(hgd_fderiv z hz).fderiv]
    refine opNorm_le_of_isSymmetric_abs_inner_le Tlin hT_symm hq0 fun v ↦ ?_
    obtain ⟨hlb, hub⟩ := hbracket z hz v
    have hval : ⟪Tlin v, v⟫_ℝ = ‖v‖ ^ 2 - α * ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ := by
      change ⟪v - α • fderiv ℝ (gradient F) z v, v⟫_ℝ = _
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hneg_q_le1 : -q ≤ 1 - α * M := by
      have h1 : -(1 - α * M) ≤ q :=
        (le_abs_self (-(1 - α * M))).trans (by rw [abs_neg]; exact le_max_right _ _)
      linarith
    have hle_q1 : 1 - α * γ ≤ q := (le_abs_self (1 - α * γ)).trans (le_max_left _ _)
    rw [hval, abs_le]
    exact ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩
  have hstep_fix : gdStep F α η_star = η_star := by
    rw [gdStep_def, hstat, smul_zero, sub_zero]
  have hcontract : ∀ η ∈ ball η_star r,
      ‖gdStep F α η - η_star‖ ≤ q * ‖η - η_star‖ ∧
        (η ≠ η_star → ‖gdStep F α η - η_star‖ < ‖η - η_star‖) := fun η hη ↦ by
    have hmv := (convex_ball η_star r).norm_image_sub_le_of_norm_fderiv_le (f := gdStep F α)
      (fun z hz ↦ (hgd_fderiv z hz).differentiableAt) hderiv_step (mem_ball_self hr) hη
    rw [hstep_fix] at hmv
    exact ⟨hmv, fun hne ↦ hmv.trans_lt (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hq_lt)⟩
  have hiter : ∀ η ∈ ball η_star r, ∀ k : ℕ,
      (gdStep F α)^[k] η ∈ ball η_star r ∧
        ‖(gdStep F α)^[k] η - η_star‖ ≤ q ^ k * ‖η - η_star‖ := fun η hη k ↦ by
    induction k with
    | zero => simpa using hη
    | succ k ih =>
      obtain ⟨hk_mem, hk_norm⟩ := ih
      have hsucc := (hcontract _ hk_mem).1
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hk_lt : ‖(gdStep F α)^[k] η - η_star‖ < r := by
          simpa [mem_ball, dist_eq_norm] using hk_mem
        exact hsucc.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hq_lt.le).trans_lt hk_lt)
      · calc ‖gdStep F α ((gdStep F α)^[k] η) - η_star‖
            ≤ q * ‖(gdStep F α)^[k] η - η_star‖ := hsucc
          _ ≤ q * (q ^ k * ‖η - η_star‖) := mul_le_mul_of_nonneg_left hk_norm hq0
          _ = q ^ (k + 1) * ‖η - η_star‖ := by rw [pow_succ']; ring
  refine ⟨hq_lt, hcontract, hiter, fun η hη ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hiter η hη k).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq_lt).mul_const ‖η - η_star‖

/-! ### Part (5): Repaired Quantitative Converse and Unified Theorem -/

/-- **Repaired quantitative converse**: given a local forward Lipschitz constant `L_f` at the
differentiable points of `\mathrm{supp}(\mu)`, a parameter-Jacobian bound `B_g` on
`\mathrm{supp}(\mu)`, and a symmetric-Hessian upper bound `B_H` on
`\mathrm{supp}(\mu \otimes \nu)`, the global stability index is finite and bounded by
`max (max L_f B_g) (max (Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs))) (Real.sqrt B_H))`. -/
theorem globalStabilityIndex_le_of_bounds {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y)
    {L_f B_g B_H : ℝ} (hLf0 : 0 ≤ L_f)
    (hLf : ∀ x ∈ μ.support, DifferentiableAt ℝ (mlpEuclidean A θ) x →
      ∃ s ∈ 𝓝 x, LipschitzOnWith L_f.toNNReal (mlpEuclidean A θ) s)
    (hBg : open scoped Matrix.Norms.L2Operator in ∀ x ∈ μ.support, ‖paramJacobian A θ x‖ ≤ B_g)
    (hBH : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      symmMaxEigenvalue (lossHessian A θ ℓ x y) ≤ B_H) :
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ ∧
      globalStabilityIndex A θ ℓ xs μ ν ≤
        max (max L_f B_g)
          (max (Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs))) (Real.sqrt B_H)) := by
  open scoped Matrix.Norms.L2Operator in
  let B : ℝ := max (max L_f B_g)
    (max (Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs))) (Real.sqrt B_H))
  have hB0 : 0 ≤ B := le_max_of_le_left (le_max_of_le_left hLf0)
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y),
      (x, y) ∈ (μ.prod ν).support → pointwiseStabilityScale A θ ℓ xs x y ≤ B := fun x y hxy ↦ by
    have hxμ : x ∈ μ.support := (support_prod_subset μ ν hxy).1
    have h1 : ‖inputJacobian A θ x‖ ≤ L_f := by
      rw [l2_opNorm_inputJacobian]
      by_cases hdiff : DifferentiableAt ℝ (mlpEuclidean A θ) x
      · obtain ⟨s, hs, hlip⟩ := hLf x hxμ hdiff
        have hnorm := norm_fderiv_le_of_lipschitzOn ℝ hs hlip
        rwa [Real.coe_toNNReal L_f hLf0] at hnorm
      · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
        exact hLf0
    have h2 : ‖paramJacobian A θ x‖ ≤ B_g := hBg x hxμ
    have h4 : Real.sqrt (symmMaxEigenvalue (lossHessian A θ ℓ x y)) ≤ Real.sqrt B_H :=
      Real.sqrt_le_sqrt (hBH x y hxy)
    rw [pointwiseStabilityScale_def]
    exact max_le
      (le_max_of_le_left (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))))
      (le_max_of_le_right (max_le (le_max_left _ _) (h4.trans (le_max_right _ _))))
  have hle : globalStabilityIndexENN A θ ℓ xs μ ν ≤ ENNReal.ofReal B := by
    rw [globalStabilityIndexENN_def]
    refine sSup_le ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hpt x y hxy)
  refine ⟨lt_of_le_of_lt hle (ENNReal.ofReal_lt_top (r := B)), ?_⟩
  rw [globalStabilityIndex_def]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hB0] at hreal

/-- Second-order converse variant deriving the Hessian bound `B_H = L_ℓ2 * B_g ^ 2 + L_ℓ * B_f2`
directly from loss and second-order MLP bounds `(L_ℓ, L_ℓ2, B_g, B_f2)`. -/
theorem globalStabilityIndex_le_of_secondOrder_bounds {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hℓ_c2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x))
    {L_f B_g L_ℓ L_ℓ2 B_f2 : ℝ} (hLf0 : 0 ≤ L_f) (hLℓ : 0 ≤ L_ℓ) (hLℓ2 : 0 ≤ L_ℓ2)
    (hLf : ∀ x ∈ μ.support, DifferentiableAt ℝ (mlpEuclidean A θ) x →
      ∃ s ∈ 𝓝 x, LipschitzOnWith L_f.toNNReal (mlpEuclidean A θ) s)
    (hBg : open scoped Matrix.Norms.L2Operator in ∀ x ∈ μ.support, ‖paramJacobian A θ x‖ ≤ B_g)
    (hℓ1 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x)‖ ≤ L_ℓ)
    (hℓ2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ ℓ yhat y)) (mlpEuclidean A θ x)‖ ≤ L_ℓ2)
    (hf2 : ∀ x ∈ μ.support,
      ‖fderiv ℝ (fun η ↦ fderiv ℝ (fun η' ↦ mlpEuclidean A (toParameters A η') x) η)
        (ofParameters A θ)‖ ≤ B_f2) :
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ ∧
      globalStabilityIndex A θ ℓ xs μ ν ≤
        max (max L_f B_g)
          (max (Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs)))
            (Real.sqrt (L_ℓ2 * B_g ^ 2 + L_ℓ * B_f2))) := by
  open scoped Matrix.Norms.L2Operator in
  refine globalStabilityIndex_le_of_bounds A θ ℓ xs μ ν hLf0 hLf hBg fun x y hxy ↦ ?_
  refine (symmMaxEigenvalue_le_l2_opNorm (lossHessian A θ ℓ x y)).trans ?_
  have hmlp : ContDiffAt ℝ 2 (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ) :=
    (contDiff_mlpEuclidean_param A hact x).contDiffAt
  refine (l2_opNorm_lossHessian_le A θ ℓ x y (hℓ_c2 x y hxy) hmlp).trans ?_
  have hpj := hBg x (support_prod_subset μ ν hxy).1
  have hℓ1xy := hℓ1 x y hxy
  have hℓ2xy := hℓ2 x y hxy
  have hf2x := hf2 x (support_prod_subset μ ν hxy).1
  have hpj0 : 0 ≤ ‖paramJacobian A θ x‖ := norm_nonneg _
  gcongr

/-- **Canonical Unified Matrix Stability Theorem (forward direction)**: assembling finite global
stability index, forward and attribution Lipschitz stability on convex subdomains, empirical NTK
spectral and condition-number bounds, and loss-Hessian curvature control with smooth
gradient-descent step-size stability. -/
theorem unifiedMatrixStability_of_contDiff {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) [SFinite ν]
    (hν : ν.support.Nonempty)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hsupp : Bornology.IsBounded μ.support)
    (hℓ_c2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x))
    {L_ℓ L_ℓ2 : ℝ} (hLℓ : 0 ≤ L_ℓ) (hLℓ2 : 0 ≤ L_ℓ2)
    (hℓ1 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x)‖ ≤ L_ℓ)
    (hℓ2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ ℓ yhat y)) (mlpEuclidean A θ x)‖ ≤ L_ℓ2)
    (S : Set (EuclideanSpace ℝ (Fin (A.width 0)))) (hS_sub : S ⊆ μ.support)
    (hS_conv : Convex ℝ S)
    {E_attr : Type*} [SeminormedAddCommGroup E_attr]
    (Ψ : (open scoped Matrix.Norms.L2Operator in
      Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ) → E_attr)
    {K_Ψ : ℝ≥0} (hΨ : open scoped Matrix.Norms.L2Operator in LipschitzWith K_Ψ Ψ) :
    let 𝔖 := globalStabilityIndex A θ ℓ xs μ ν
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ ∧
      (∀ x ∈ S, ∀ x' ∈ S, ‖mlpEuclidean A θ x - mlpEuclidean A θ x'‖ ≤ 𝔖 * ‖x - x'‖) ∧
      (∃ C_attr : ℝ, 0 ≤ C_attr ∧
        ∀ x ∈ S, ∀ x' ∈ S,
          ‖Ψ (inputJacobian A θ x) - Ψ (inputJacobian A θ x')‖ ≤ C_attr * 𝔖 * ‖x - x'‖) ∧
      (∀ (m : ℕ) (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))),
        (∀ i : Fin m, xs' i ∈ μ.support) →
          symmMaxEigenvalue (ntkGram A θ xs') ≤
            (m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) *
              𝔖 ^ 2) ∧
      (∀ (m : ℕ) (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0))), 0 < m →
        (∀ i : Fin m, xs' i ∈ μ.support) → ∀ γ : ℝ, 0 < γ →
          (∀ v : EuclideanSpace ℝ (Fin m),
            γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs').toEuclideanLin v⟫_ℝ) →
          ntkCondNumber A θ xs' ≤
            ((m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) / γ) *
              𝔖 ^ 2) ∧
      (∀ x y, (x, y) ∈ (μ.prod ν).support →
        symmMaxEigenvalue (lossHessian A θ ℓ x y) ≤ 𝔖 ^ 2) ∧
      (∀ (F : EuclideanSpace ℝ A.ParameterIndex → ℝ)
        (η₀ η : EuclideanSpace ℝ A.ParameterIndex) (r α : ℝ),
        (∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z) →
        (∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z) →
        (∀ z ∈ ball η₀ r, ‖fderiv ℝ (gradient F) z‖ ≤ 𝔖 ^ 2) →
        0 < 𝔖 → 0 < α → α < 2 / 𝔖 ^ 2 →
        η ∈ ball η₀ r → gdStep F α η ∈ ball η₀ r → F (gdStep F α η) ≤ F η) := by
  open scoped Matrix.Norms.L2Operator in
  intro 𝔖
  have hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ :=
    globalStabilityIndexENN_lt_top_of_contDiff A θ ℓ xs μ ν hact hsupp hℓ_c2 hLℓ hLℓ2 hℓ1 hℓ2
  have hfwd := forward_lipschitz_of_convex_of_contDiff A θ ℓ xs hν hfin hS_sub hS_conv
    (fun j ↦ (hact j).of_le one_le_two)
  have hattr := attribution_lipschitz_mul_globalStabilityIndex_of_contDiff A θ ℓ xs hν hfin
    hact hS_sub (hsupp.subset hS_sub) hS_conv Ψ hΨ
  refine ⟨hfin, hfwd, hattr, ?_, ?_, ?_, ?_⟩
  · intro m xs' hxs'
    exact ntkGram_symmMaxEigenvalue_sample_le A θ ℓ xs hfin hν xs' hxs'
  · intro m xs' hm hxs' γ hγ hγ_lb
    exact (ntkGram_condNumber_le_of_lower_bound A θ ℓ xs hν hfin xs' hm hxs' hγ hγ_lb).1.trans
      (ntkGram_condNumber_le_of_lower_bound A θ ℓ xs hν hfin xs' hm hxs' hγ hγ_lb).2
  · intro x y hxy
    exact lossHessian_symmMaxEigenvalue_le_sq A θ ℓ xs hfin hxy
  · intro F η₀ η r α hdiff hgrad hM h𝔖_pos hα0 hα hη hstep
    exact gdStep_nonincreasing_of_norm_hessian_le hdiff hgrad hM (sq_pos_of_pos h𝔖_pos) hα0 hα
      hη hstep

/-! ### Joint intended-domain non-vacuity witness -/

/-- The support of Lebesgue measure restricted to the closed unit ball in `ℝ^d` is the whole
closed unit ball. -/
theorem support_volume_restrict_closedBall_zero_one (d : ℕ) :
    (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).support =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Measure.support_restrict_subset.trans
      (Set.inter_subset_left.trans isClosed_closedBall.closure_eq.subset)
  · have hopen : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).support := by
      have hint : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
          interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
      refine hint.trans ?_
      have hsub := Measure.interior_inter_support
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      simpa only [Measure.support_eq_univ, Set.inter_univ] using hsub
    have hclos := closure_mono hopen
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero,
      Measure.isClosed_support.closure_eq] at hclos

private lemma quadLoss1D_eq (yhat y : EuclideanSpace ℝ (Fin 1)) :
    quadLoss1D yhat y = (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 := rfl

private lemma tanhWitnessSample_mem_closedBall (i : Fin 2) :
    tanhWitnessSample i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  fin_cases i <;> rw [Metric.mem_closedBall, dist_zero_right]
  · change ‖tanhWitnessInput0‖ ≤ 1
    have h00 : tanhWitnessInput0 0 = 1 := rfl
    have h01 : tanhWitnessInput0 1 = 0 := rfl
    have hsq : ‖tanhWitnessInput0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h00, h01]
    nlinarith [norm_nonneg tanhWitnessInput0]
  · change ‖tanhWitnessInput1‖ ≤ 1
    have h10 : tanhWitnessInput1 0 = 0 := rfl
    have h11 : tanhWitnessInput1 1 = 1 := rfl
    have hsq : ‖tanhWitnessInput1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h10, h11]
    nlinarith [norm_nonneg tanhWitnessInput1]

private lemma norm_mlpEuclidean_tanhWitness_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖mlpEuclidean tanhWitnessSpec tanhWitnessParams x‖ ≤ 6 := by
  let yhat : EuclideanSpace ℝ (Fin 1) := mlpEuclidean tanhWitnessSpec tanhWitnessParams x
  have hsq : ‖yhat‖ ^ 2 = |yhat 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
  have hnorm : ‖yhat‖ = |yhat 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
  have heval : ∀ j : Fin 2, |evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams
      (Fin.last 1).castSucc x j| ≤ 1 := fun j ↦ by
    have hpre : evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x j =
        Real.tanh (preActivation tanhWitnessSpec tanhWitnessParams x 0 j) := by
      change evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.succ 0) x j = _
      rw [evalPrefixEuclidean_succ]
      simp [tanhWitnessSpec.layerActivation_of_lt (0 : Fin 2) (by decide)]
    rw [hpre]
    exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  have hval : yhat 0 = 2 * evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams
        (Fin.last 1).castSucc x 0 -
      3 * evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x 1 + 1 := by
    have hw0 : (tanhWitnessParams 1).1 0 0 = 2 := rfl
    have hw1 : (tanhWitnessParams 1).1 0 1 = -3 := rfl
    have hb0 : (tanhWitnessParams 1).2 0 = 1 := rfl
    change mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0 = _
    rw [mlpEuclidean_succ]
    simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, evalPrefixEuclidean_apply]
    change ∑ i : Fin 2, (tanhWitnessParams 1).1 0 i *
        evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x i +
        (tanhWitnessParams 1).2 0 = _
    rw [Fin.sum_univ_two, hw0, hw1, hb0]
    simp only [evalPrefixEuclidean_apply]
    ring
  rw [show ‖mlpEuclidean tanhWitnessSpec tanhWitnessParams x‖ = ‖yhat‖ from rfl, hnorm, hval]
  let a := 2 * evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x 0
  let b := 3 * evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x 1
  calc |a - b + 1| ≤ |a - b| + |1| := abs_add_le _ _
    _ ≤ |a| + |b| + |1| := add_le_add (abs_sub a b) le_rfl
    _ ≤ 2 * 1 + 3 * 1 + 1 := by
        dsimp only [a, b]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_one]
        gcongr <;> [exact heval 0; exact heval 1]
    _ = 6 := by norm_num

private lemma quadLoss1D_fderiv (yhat y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u ↦ quadLoss1D u y) yhat = innerSL ℝ (yhat - y) := by
  have heq : (fun u ↦ quadLoss1D u y) = fun u ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2 :=
    funext fun u ↦ quadLoss1D_eq u y
  have hd : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2) (innerSL ℝ (yhat - y)) yhat := by
    convert (TauCeti.hasFDerivAt_norm_sq_sub y yhat).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [innerSL_apply_apply]
  rw [heq, hd.fderiv]

private lemma quadLoss1D_second_fderiv (yhat y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (fun u ↦ quadLoss1D u y)) yhat =
      (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) := by
  have heq : fderiv ℝ (fun u ↦ quadLoss1D u y) =
      fun u ↦ (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) u - innerSL ℝ y := by
    ext u v; rw [quadLoss1D_fderiv]; simp
  rw [heq]
  exact (((innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
    StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt (x := yhat)).sub_const
      (innerSL ℝ y)).fderiv

private lemma paramJacobian_tanhWitness_bias_entry_eq_one (x : EuclideanSpace ℝ (Fin 2)) :
    paramJacobian tanhWitnessSpec tanhWitnessParams x 0 ⟨1, .inr 0⟩ = 1 := by
  let p₀ : tanhWitnessSpec.ParameterIndex := ⟨1, .inr 0⟩
  let η₀ := ofParameters tanhWitnessSpec tanhWitnessParams
  have hdiff : DifferentiableAt ℝ
      (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀ :=
    (contDiff_mlpEuclidean_param tanhWitnessSpec
      (fun _ ↦ Real.contDiff_tanh) x).differentiable one_ne_zero η₀
  have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • EuclideanSpace.single p₀ 1)
      (EuclideanSpace.single p₀ 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p₀ (1 : ℝ))).const_add η₀
  have hd0 : HasFDerivAt
      (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x)
      (fderiv ℝ (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀)
      (η₀ + (0 : ℝ) • EuclideanSpace.single p₀ 1) := by simpa using hdiff.hasFDerivAt
  have hcoord : HasDerivAt (fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec
      (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)) x 0)
      (fderiv ℝ (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀
        (EuclideanSpace.single p₀ 1) 0) 0 := by
    simpa [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt 0
        (hd0.comp_hasDerivAt 0 hline)
  have hval : (fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec
      (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)) x 0) =
      fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0 + t := by
    ext t
    have h0w : toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1) 0 =
        tanhWitnessParams 0 := by
      ext o j
      · rw [toParameters_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ofParameters_apply_inl,
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) (by simp [p₀])]; ring
      · rw [toParameters_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ofParameters_apply_inr,
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) (by simp [p₀])]; ring
    have h1w : (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)
        (Fin.last 1)).1 = (tanhWitnessParams (Fin.last 1)).1 := by
      ext o j
      have hne : (⟨Fin.last 1, Sum.inl (o, j)⟩ : tanhWitnessSpec.ParameterIndex) ≠ p₀ := fun h ↦ by
        have h' : (⟨(1 : Fin 2), Sum.inl (o, j)⟩ : tanhWitnessSpec.ParameterIndex) = p₀ := h
        simp [p₀] at h'
      rw [toParameters_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ofParameters_apply_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
    have h1b : (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)
        (Fin.last 1)).2 0 = (tanhWitnessParams (Fin.last 1)).2 0 + t := by
      rw [toParameters_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ofParameters_apply_inr]
      have h1 : (⟨Fin.last 1, Sum.inr 0⟩ : tanhWitnessSpec.ParameterIndex) = p₀ := rfl
      simp only [h1, ↓reduceIte, mul_one]
    have hpref : evalPrefixEuclidean tanhWitnessSpec
        (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1))
          (Fin.last 1).castSucc x =
        evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x := by
      ext j; rw [evalPrefixEuclidean_apply, evalPrefixEuclidean_apply]
      have hc := tanhWitnessSpec.evalPrefix_congr x.ofLp (Fin.last 1).castSucc
        (θ := toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1))
        (θ' := tanhWitnessParams) fun i hi ↦ by fin_cases i <;> [exact h0w; simp at hi]
      exact congrFun hc j
    rw [mlpEuclidean_succ, mlpEuclidean_succ]
    simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hpref]
    change ((toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)
        (Fin.last 1)).1 *ᵥ (evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams
        (Fin.last 1).castSucc x).ofLp) 0 +
        (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1) (Fin.last 1)).2 0 = _
    rw [h1w, h1b]; ring
  rw [hval] at hcoord
  have haff : HasDerivAt (fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0 + t)
      1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add _
  rw [paramJacobian_apply]
  exact hcoord.unique haff

/-- **Joint intended-domain non-vacuity witness**: instantiates every hypothesis of
`unifiedMatrixStability_of_contDiff` on `tanhWitnessSpec`, `tanhWitnessParams`, `quadLoss1D`,
`S = closedBall 0 1` in `ℝ^2`, and continuous restricted Lebesgue measures `μ` and `ν` on the
unit balls of `ℝ^2` and `ℝ^1`, verifying `0 < 𝔖 < ⊤`, forward and attribution Lipschitz bounds,
NTK spectral bounds, and local gradient-descent step-size descent. -/
theorem unifiedMatrixStability_tanhWitness_unitBall :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let 𝔖 := globalStabilityIndex tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν
    let η₀ := ofParameters tanhWitnessSpec tanhWitnessParams
    let F := exampleLossParam tanhWitnessSpec quadLoss1D tanhWitnessInput0 (tanhWitnessTargets 0)
    μ.support = S ∧
      ν.support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      globalStabilityIndexENN tanhWitnessSpec tanhWitnessParams quadLoss1D
        tanhWitnessSample μ ν < ⊤ ∧
      0 < 𝔖 ∧
      (∀ x ∈ S, ∀ x' ∈ S,
        ‖mlpEuclidean tanhWitnessSpec tanhWitnessParams x -
            mlpEuclidean tanhWitnessSpec tanhWitnessParams x'‖ ≤ 𝔖 * ‖x - x'‖) ∧
      (∃ C_attr : ℝ, 0 ≤ C_attr ∧
        ∀ x ∈ S, ∀ x' ∈ S,
          (open scoped Matrix.Norms.L2Operator in
            ‖inputJacobian tanhWitnessSpec tanhWitnessParams x -
              inputJacobian tanhWitnessSpec tanhWitnessParams x'‖) ≤ C_attr * 𝔖 * ‖x - x'‖) ∧
      (symmMaxEigenvalue (ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample) ≤
        2 * 𝔖 ^ 2) ∧
      (0 < symmMaxEigenvalue (ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample)) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 0 < α → α < 2 / M →
        ∀ η ∈ Metric.ball η₀ 1, gdStep F α η ∈ Metric.ball η₀ 1 → F (gdStep F α η) ≤ F η) ∧
      (∀ (G : EuclideanSpace ℝ tanhWitnessSpec.ParameterIndex → ℝ)
        (η₁ η : EuclideanSpace ℝ tanhWitnessSpec.ParameterIndex) (r α : ℝ),
        (∀ z ∈ Metric.ball η₁ r, DifferentiableAt ℝ G z) →
        (∀ z ∈ Metric.ball η₁ r, DifferentiableAt ℝ (gradient G) z) →
        (∀ z ∈ Metric.ball η₁ r, ‖fderiv ℝ (gradient G) z‖ ≤ 𝔖 ^ 2) →
        0 < α → α < 2 / 𝔖 ^ 2 →
        η ∈ Metric.ball η₁ r → gdStep G α η ∈ Metric.ball η₁ r → G (gdStep G α η) ≤ G η) := by
  open scoped Matrix.Norms.L2Operator in
  intro μ ν S 𝔖 η₀ F
  have hsupp_μ : μ.support = S := support_volume_restrict_closedBall_zero_one 2
  have hsupp_ν : ν.support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    support_volume_restrict_closedBall_zero_one 1
  let _ : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top⟩
  have hν_ne : ν.support.Nonempty := ⟨0, by rw [hsupp_ν]; exact mem_closedBall_self zero_le_one⟩
  have hact : ∀ j : Fin (2 - 1), ContDiff ℝ 2 (tanhWitnessSpec.activation j) := fun _ ↦
    Real.contDiff_tanh
  have hsupp_bdd : Bornology.IsBounded μ.support := by rw [hsupp_μ]; exact isBounded_closedBall
  have hquad_c2 : ∀ y : EuclideanSpace ℝ (Fin 1), ContDiff ℝ 2 (fun yhat ↦ quadLoss1D yhat y) :=
    fun y ↦ by
      have heq : (fun yhat : EuclideanSpace ℝ (Fin 1) ↦ quadLoss1D yhat y) =
          fun yhat ↦ (1 / 2 : ℝ) * ⟪yhat - y, yhat - y⟫_ℝ :=
        funext fun yhat ↦ by rw [quadLoss1D_eq, real_inner_self_eq_norm_sq]
      rw [heq]; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
        (contDiff_id.sub contDiff_const))
  have hℓ_c2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ quadLoss1D yhat y)
        (mlpEuclidean tanhWitnessSpec tanhWitnessParams x) := fun _ y _ ↦ (hquad_c2 y).contDiffAt
  have hℓ1 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ quadLoss1D yhat y) (mlpEuclidean tanhWitnessSpec tanhWitnessParams x)‖ ≤
        (7 : ℝ) := fun x y hxy ↦ by
    have hy : ‖y‖ ≤ 1 := by
      have hy_mem := (support_prod_subset μ ν hxy).2
      rwa [hsupp_ν, mem_closedBall, dist_zero_right] at hy_mem
    let yhat : EuclideanSpace ℝ (Fin 1) := mlpEuclidean tanhWitnessSpec tanhWitnessParams x
    change ‖fderiv ℝ (fun u ↦ quadLoss1D u y) yhat‖ ≤ 7
    rw [quadLoss1D_fderiv, innerSL_apply_norm]
    calc ‖yhat - y‖ ≤ ‖yhat‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 6 + 1 := add_le_add (norm_mlpEuclidean_tanhWitness_le x) hy
      _ = 7 := by norm_num
  have hℓ2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ quadLoss1D yhat y))
        (mlpEuclidean tanhWitnessSpec tanhWitnessParams x)‖ ≤ (1 : ℝ) := fun x y _ ↦ by
    let yhat : EuclideanSpace ℝ (Fin 1) := mlpEuclidean tanhWitnessSpec tanhWitnessParams x
    change ‖fderiv ℝ (fderiv ℝ (fun u ↦ quadLoss1D u y)) yhat‖ ≤ 1
    rw [quadLoss1D_second_fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [innerSL_apply_norm, one_mul]
  obtain ⟨hfin, hfwd, hattr, hntk, _, _, hgd⟩ :=
    unifiedMatrixStability_of_contDiff tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν hν_ne hact hsupp_bdd hℓ_c2 (by norm_num) (by norm_num) hℓ1 hℓ2
      S hsupp_μ.symm.subset (convex_closedBall 0 1) id LipschitzWith.id
  have h0_prod : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      (μ.prod ν).support := by
    rw [support_prod_eq_of_sfinite μ ν, hsupp_μ, hsupp_ν]
    exact ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
  have hntk_pos : 0 < symmMaxEigenvalue (ntkGram tanhWitnessSpec tanhWitnessParams
      tanhWitnessSample) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hform : ⟪e₀, (ntkGram tanhWitnessSpec tanhWitnessParams
        tanhWitnessSample).toEuclideanLin e₀⟫_ℝ =
        ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample 0 0 := by
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_single]
    have h00 : 1 ≤ ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample 0 0 := by
      simp only [ntkGram_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      change 1 ≤ ∑ i : Fin 1, ∑ p : tanhWitnessSpec.ParameterIndex,
        paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) i p *
          paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) i p
      rw [Fin.sum_univ_one]
      have hsingle : (paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0
          ⟨1, .inr 0⟩) ^ 2 ≤ ∑ p : tanhWitnessSpec.ParameterIndex,
            paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p *
              paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p := by
        simpa only [← sq] using Finset.single_le_sum (f := fun p ↦
          paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p *
            paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p)
          (fun p _ ↦ mul_self_nonneg _) (Finset.mem_univ (⟨1, .inr 0⟩ : _))
      rwa [paramJacobian_tanhWitness_bias_entry_eq_one, one_pow] at hsingle
    have hbound := inner_toEuclideanLin_le_symmMaxEigenvalue
      (ntkGram_isSymm tanhWitnessSpec tanhWitnessParams tanhWitnessSample) e₀
    rw [hform, he₀, one_pow, mul_one] at hbound; linarith
  have h𝔖_pos : 0 < 𝔖 := by
    have hle := l2_opNorm_ntkGram_le_globalStabilityIndex_sq tanhWitnessSpec tanhWitnessParams
      quadLoss1D tanhWitnessSample hfin h0_prod
    rw [← symmMaxEigenvalue_posSemidef_eq_l2_opNorm
      (ntkGram_posSemidef tanhWitnessSpec tanhWitnessParams tanhWitnessSample)] at hle
    nlinarith [globalStabilityIndex_nonneg tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν]
  have hntk_bound : symmMaxEigenvalue
      (ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample) ≤ 2 * 𝔖 ^ 2 := by
    have h := hntk 2 tanhWitnessSample (fun i ↦ hsupp_μ ▸ tanhWitnessSample_mem_closedBall i)
    have hmin : (min (tanhWitnessSpec.width (Fin.last 2))
        (Fintype.card tanhWitnessSpec.ParameterIndex) : ℝ) ≤ 1 := by
      have hw : tanhWitnessSpec.width (Fin.last 2) = 1 := rfl
      rw [hw]; exact_mod_cast min_le_left 1 (Fintype.card tanhWitnessSpec.ParameterIndex)
    exact h.trans ((by gcongr : (2 : ℝ) * (min (tanhWitnessSpec.width (Fin.last 2))
      (Fintype.card tanhWitnessSpec.ParameterIndex) : ℝ) * 𝔖 ^ 2 ≤
        (2 : ℝ) * 1 * 𝔖 ^ 2).trans_eq (by ring))
  have hF_c2 : ContDiff ℝ 2 F := (hquad_c2 (tanhWitnessTargets 0)).comp
    (contDiff_mlpEuclidean_param tanhWitnessSpec hact tanhWitnessInput0)
  have hF_ball : ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 0 < α → α < 2 / M →
      ∀ η ∈ Metric.ball η₀ 1, gdStep F α η ∈ Metric.ball η₀ 1 → F (gdStep F α η) ≤ F η := by
    obtain ⟨B, _, hB⟩ := exists_bound_on_compact (isCompact_closedBall η₀ 1)
      ((hF_c2.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).norm
    exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun α hα0 hα η hη hstep ↦
      gdStep_nonincreasing_of_norm_hessian_le
        (fun z _ ↦ hF_c2.differentiable (by norm_num) z)
        (fun z _ ↦ (hF_c2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero z)
        (fun z hz ↦ (hB z (ball_subset_closedBall hz)).trans (le_max_left _ _))
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hα0 hα hη hstep⟩
  refine ⟨hsupp_μ, hsupp_ν, hfin, h𝔖_pos, hfwd, hattr, hntk_bound, hntk_pos, hF_ball,
    fun G η₁ η r α hdiff hgrad hM hα0 hα hη hstep ↦
      hgd G η₁ η r α hdiff hgrad hM h𝔖_pos hα0 hα hη hstep⟩

end Papers.arxiv_2602_01136
