module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.GaussianTests

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Validity and Power of Chi-Squared, Subspace, and Intrinsic Projection Tests (`arXiv:2608.10155`)

This module specializes the master positive-semidefinite quadratic Gaussian test bounds from
`GaussianTests.lean` to the concrete test procedures $\psi_{\chi^2}$ (Lemma C.1),
$\psi_{\mathrm{Proj}}$, $\psi_{\mathrm{Proj}^\perp}$, $\psi_{\mathrm{Int}}$, and their Bonferroni
aggregations from Sections 3–5 and Appendices C–E of `arXiv:2608.10155`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2608_10155.chiSqTest_isValidTest`,
  `Papers.arxiv_2608_10155.chiSqTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.lemma_chi_squared_test`: Lemma C.1.
* `Papers.arxiv_2608_10155.projTest_isValidTest`,
  `Papers.arxiv_2608_10155.projTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.orthProjTest_isValidTest`,
  `Papers.arxiv_2608_10155.orthProjTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.adaptiveStdProjTest_isValidTest`: standard and orthogonal-complement
  subspace projection tests and their Bonferroni union.
* `Papers.arxiv_2608_10155.intrinsicProjTest_isValidTest`,
  `Papers.arxiv_2608_10155.intrinsicProjTest_worstCaseTypeIIError_le`,
  `Papers.arxiv_2608_10155.adaptiveIntrinsicProjTest_isValidTest`: intrinsic projection test and
  its Bonferroni union with $\psi_{\chi^2}$.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{lemma:chi_squared_test}`, `\label{eq:chi_squared_test_rate}`
  - `\label{eq:projection_test}`,
    `\label{eq:bonferroni_test_with_standard_projection}`
  - `\label{eq:intrinsic_projection_test}`, `\label{eq:bonferroni_test_with_intrinsic_projection}`
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Set Submodule
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Chi-Squared Test and Lemma C.1 -/

private lemma chiSqStat_eq_quadStat (d n : ℕ) :
    chiSqStat d n = quadStat n (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext x
  simp only [chiSqStat_apply, quadStat_apply]
  congr 1
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- The chi-squared test $\psi_{\chi^2}^\alpha$ is valid at level $\alpha \in (0, 1)$. -/
theorem chiSqTest_isValidTest (d n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (chiSqTest d n α) := by
  rw [chiSqTest_def, chiSqStat_eq_quadStat]
  exact quadStat_quantileTest_isValidTest n 1 hα0 hα1

/-- General type-II error bound for $\psi_{\chi^2}^\alpha$ over $\{P_\theta : \theta \in S\}$ when
every $\theta \in S$ satisfies $\|\theta\|_2 \ge \epsilon > 0$ and
$n \epsilon^2 \ge C_{\mathrm{quad}}(\alpha, \beta) \sqrt{d}$. -/
theorem chiSqTest_worstCaseTypeIIError_le {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {α β ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hε : 0 < ε)
    (hNorm : ∀ θ ∈ S, ε ≤ ‖θ‖)
    (hn : quadPowerConst α β * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε ^ 2) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (chiSqTest d n α) ≤ β := by
  by_cases hd : d = 0
  · subst hd
    have hEmpty : S = ∅ := by
      ext θ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hθ
      have h0 : ‖θ‖ = 0 := by simp [Subsingleton.elim θ 0]
      linarith [hNorm θ hθ]
    rw [hEmpty, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ.le
  · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    rw [chiSqTest_def, chiSqStat_eq_quadStat]
    have hTr : ((1 : Matrix (Fin d) (Fin d) ℝ) * 1).trace = (d : ℝ) := by simp
    refine quadStat_quantileTest_worstCaseTypeIIError_le Matrix.PosSemidef.one
      Matrix.l2_opNorm_one_le (by rw [hTr]; exact_mod_cast hd_pos) hα0 hα1 hβ
      (sq_pos_of_pos hε) ?_ (by rw [hTr]; exact hn)
    intro θ hθ
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg θ]) (hNorm θ hθ)

/-- **Lemma C.1**: there exists $C > 0$ depending only on
$\alpha \in (0, 1)$ and $\beta > 0$ such that for any $d, m, n$, predictions $\hat{\theta}$,
accuracies $r$, and separation $\epsilon > 0$, whenever $n \ge C \sqrt{d} / \epsilon^2$,
$\psi_{\chi^2}^\alpha$ is valid at level $\alpha$ and powerful at level $\beta$ against
$\mathcal{P}(\epsilon, r)$. -/
theorem lemma_chi_squared_test {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m n : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
      (r : Fin m → ℝ≥0) {ε : ℝ}, 0 < ε →
      C * (Real.sqrt (d : ℝ) / ε ^ 2) ≤ (n : ℝ) →
        IsPowerfulTest α β {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)
          (chiSqTest d n α) := by
  refine ⟨quadPowerConst α β, quadPowerConst_pos hα0 hβ,
    fun {d m n} θHat r {ε} hε hn ↦ ?_⟩
  rw [isPowerfulTest_iff, oracleAltMeasures_def]
  refine ⟨chiSqTest_isValidTest d n hα0 hα1, ?_⟩
  have hn' : quadPowerConst α β * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε ^ 2 := by
    have hMul := mul_le_mul_of_nonneg_right hn (sq_pos_of_pos hε).le
    rwa [mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at hMul
  exact chiSqTest_worstCaseTypeIIError_le hα0 hα1 hβ hε
    (fun θ hθ ↦ (mem_altParamSet_iff.mp hθ).1) hn'

/-! ### 2. Subspace Projection Tests ($\psi_{\mathrm{Proj}}$, $\psi_{\mathrm{Proj}^\perp}$) -/

private lemma matrix_mul_toEuclideanLin_apply' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul e e e, LinearMap.comp_apply,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]

private def subspaceProjMatrix {d : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm K.starProjection.toLinearMap

private lemma subspaceProjMatrix_props {d : ℕ} (n : ℕ)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (∀ x, (n : ℝ) * ‖K.starProjection x‖ ^ 2 = quadStat n (subspaceProjMatrix K) x) ∧
      (subspaceProjMatrix K).PosSemidef ∧
      ‖subspaceProjMatrix K‖ ≤ 1 ∧
      (subspaceProjMatrix K * subspaceProjMatrix K).trace = (Module.finrank ℝ K : ℝ) := by
  set P := subspaceProjMatrix K
  have hLin : P.toEuclideanLin = K.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hInner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, P.toEuclideanLin x⟫ = ‖K.starProjection x‖ ^ 2 := by
    intro x
    rw [hLin, ContinuousLinearMap.coe_coe]
    calc
      ⟪x, K.starProjection x⟫ = ⟪K.starProjection x, K.starProjection x⟫ := by
        conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr
          (Submodule.starProjection_apply_mem K x)]
        exact (Submodule.inner_starProjection_left_eq_right (K := K) x (K.starProjection x)).symm
      _ = ‖K.starProjection x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hHerm : P.IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff, hLin]
    exact Submodule.starProjection_isSymmetric (K := K)
  have hIdem : P * P = P := by
    apply Matrix.toEuclideanLin.injective
    ext x
    rw [matrix_mul_toEuclideanLin_apply', hLin, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K x)]
  have hPSD : P.PosSemidef := by
    have hConj : Pᴴ * P = P := by rw [hHerm.eq, hIdem]
    rw [← hConj]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have hNorm : ‖P‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    have hCLM : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).trans
        LinearMap.toContinuousLinearMap P) = K.starProjection := by
      ext x
      simp [hLin]
    rw [hCLM]
    exact K.starProjection_norm_le
  have hTrace : (P * P).trace = (Module.finrank ℝ K : ℝ) := by
    rw [hIdem]
    have hMean1 := (quadStat_mean_and_variance (d := d) (n := 1) zero_lt_one hHerm 0).1
    have hStd : gaussianSeqMeasure d 1 0 = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      simp [gaussianSeqMeasure_def, multivariateGaussian_zero_one]
    rw [hStd] at hMean1
    simp only [Nat.cast_one, inner_zero_left, mul_zero, add_zero] at hMean1
    have hEqFun : quadStat 1 P = fun x ↦ ‖K.starProjection x‖ ^ 2 := by
      ext x
      simp [quadStat_apply, hInner x]
    rw [hEqFun] at hMean1
    have hLaw := K.map_norm_sq_starProjection_stdGaussian
    have hChiProb :
        IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    have hMap := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (φ := fun x ↦ ‖K.starProjection x‖ ^ 2) (by fun_prop) (f := fun y : ℝ ↦ y) (by fun_prop)
    rw [hLaw, TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg _)] at hMap
    linarith
  exact ⟨fun x ↦ by simp [quadStat_apply, hInner x], hPSD, hNorm, hTrace⟩

/-- The standard span-projection test $\psi_{\mathrm{Proj}}^\alpha$ is valid at level
$\alpha \in (0, 1)$. -/
theorem projTest_isValidTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (projTest n θHat α) := by
  obtain ⟨hEq, _, _, _⟩ := subspaceProjMatrix_props n (predSpan θHat)
  have hStat : projStat n θHat = quadStat n (subspaceProjMatrix (predSpan θHat)) :=
    funext fun x ↦ by rw [projStat_apply, predProj_apply, hEq x]
  rw [projTest_def, hStat]
  exact quadStat_quantileTest_isValidTest n _ hα0 hα1

/-- Type-II error bound for $\psi_{\mathrm{Proj}}^\alpha$: if every $\theta \in S$ satisfies
$\|\Pi_{\hat{U}} \theta\|_2^2 \ge q > 0$ and
$n q \ge C_{\mathrm{quad}}(\alpha, \beta) \sqrt{\mathrm{rank}\,\hat{U}}$, then
`worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (projTest n θHat α) ≤ β`. -/
theorem projTest_worstCaseTypeIIError_le {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {α β q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q)
    (hLower : ∀ θ ∈ S, q ≤ ‖predProj θHat θ‖ ^ 2)
    (hn : quadPowerConst α β * Real.sqrt (Module.finrank ℝ (predSpan θHat) : ℝ) ≤ (n : ℝ) * q) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (projTest n θHat α) ≤ β := by
  by_cases hSne : S.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hSne
    have hK_nt : Nontrivial (predSpan θHat) := by
      refine ⟨⟨(predSpan θHat).starProjection θ₀, Submodule.starProjection_apply_mem _ _⟩, 0, ?_⟩
      intro h0
      have hNorm0 : ‖predProj θHat θ₀‖ = 0 := by
        rw [predProj_apply]
        simpa using congrArg (fun z : predSpan θHat ↦ ‖(z : EuclideanSpace ℝ (Fin d))‖) h0
      have hq0 := hLower θ₀ hθ₀
      rw [hNorm0, zero_pow two_ne_zero] at hq0
      linarith
    have hRankPos : 1 ≤ Module.finrank ℝ (predSpan θHat) :=
      Nat.succ_le_of_lt Module.finrank_pos
    obtain ⟨hEq, hPSD, hNorm, hTr⟩ := subspaceProjMatrix_props n (predSpan θHat)
    have hStat : projStat n θHat = quadStat n (subspaceProjMatrix (predSpan θHat)) :=
      funext fun x ↦ by rw [projStat_apply, predProj_apply, hEq x]
    rw [projTest_def, hStat]
    refine quadStat_quantileTest_worstCaseTypeIIError_le hPSD hNorm
      (by rw [hTr]; exact_mod_cast hRankPos) hα0 hα1 hβ hq ?_ (by rw [hTr]; exact hn)
    intro θ hθ
    have hOne := (subspaceProjMatrix_props 1 (predSpan θHat)).1 θ
    have hInner : ⟪θ, (subspaceProjMatrix (predSpan θHat)).toEuclideanLin θ⟫ =
        ‖predProj θHat θ‖ ^ 2 := by
      rw [predProj_apply]
      simpa [quadStat_apply] using hOne.symm
    rw [hInner]
    exact hLower θ hθ
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ.le

/-- The orthogonal-complement projection test $\psi_{\mathrm{Proj}^\perp}^\alpha$ is valid at level
$\alpha \in (0, 1)$. -/
theorem orthProjTest_isValidTest {d m : ℕ} (n : ℕ) (θHat : Fin m → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (orthProjTest n θHat α) := by
  obtain ⟨hEq, _, _, _⟩ := subspaceProjMatrix_props n (predSpan θHat)ᗮ
  have hStat : orthProjStat n θHat = quadStat n (subspaceProjMatrix (predSpan θHat)ᗮ) :=
    funext fun x ↦ by rw [orthProjStat_apply, predOrthProj_apply, hEq x]
  rw [orthProjTest_def, hStat]
  exact quadStat_quantileTest_isValidTest n _ hα0 hα1

/-- Type-II error bound for $\psi_{\mathrm{Proj}^\perp}^\alpha$: if every $\theta \in S$ satisfies
$\|\Pi_{\hat{U}^\perp} \theta\|_2^2 \ge q > 0$ and
$n q \ge C_{\mathrm{quad}}(\alpha, \beta) \sqrt{\mathrm{finrank}(\mathrm{span}(\hat{U})^\perp)}$,
then `worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (orthProjTest n θHat α) ≤ β`. -/
theorem orthProjTest_worstCaseTypeIIError_le {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {α β q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q)
    (hLower : ∀ θ ∈ S, q ≤ ‖predOrthProj θHat θ‖ ^ 2)
    (hn : quadPowerConst α β * Real.sqrt (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ) ≤
      (n : ℝ) * q) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (orthProjTest n θHat α) ≤ β := by
  by_cases hSne : S.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hSne
    have hK_nt : Nontrivial (predSpan θHat)ᗮ := by
      refine ⟨⟨(predSpan θHat)ᗮ.starProjection θ₀, Submodule.starProjection_apply_mem _ _⟩, 0, ?_⟩
      intro h0
      have hNorm0 : ‖predOrthProj θHat θ₀‖ = 0 := by
        rw [predOrthProj_apply]
        simpa using congrArg (fun z : (predSpan θHat)ᗮ ↦ ‖(z : EuclideanSpace ℝ (Fin d))‖) h0
      have hq0 := hLower θ₀ hθ₀
      rw [hNorm0, zero_pow two_ne_zero] at hq0
      linarith
    have hRankPos : 1 ≤ Module.finrank ℝ (predSpan θHat)ᗮ :=
      Nat.succ_le_of_lt Module.finrank_pos
    obtain ⟨hEq, hPSD, hNorm, hTr⟩ := subspaceProjMatrix_props n (predSpan θHat)ᗮ
    have hStat : orthProjStat n θHat = quadStat n (subspaceProjMatrix (predSpan θHat)ᗮ) :=
      funext fun x ↦ by rw [orthProjStat_apply, predOrthProj_apply, hEq x]
    rw [orthProjTest_def, hStat]
    refine quadStat_quantileTest_worstCaseTypeIIError_le hPSD hNorm
      (by rw [hTr]; exact_mod_cast hRankPos) hα0 hα1 hβ hq ?_ (by rw [hTr]; exact hn)
    intro θ hθ
    have hOne := (subspaceProjMatrix_props 1 (predSpan θHat)ᗮ).1 θ
    have hInner : ⟪θ, (subspaceProjMatrix (predSpan θHat)ᗮ).toEuclideanLin θ⟫ =
        ‖predOrthProj θHat θ‖ ^ 2 := by
      rw [predOrthProj_apply]
      simpa [quadStat_apply] using hOne.symm
    rw [hInner]
    exact hLower θ hθ
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ.le

/-- The Bonferroni standard-projection adaptive test `adaptiveStdProjTest` is valid at level
$\alpha \in (0, 1)$. -/
theorem adaptiveStdProjTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (adaptiveStdProjTest n θHat α) := by
  rw [adaptiveStdProjTest_def]
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  have hEq : α * (1 / 2 : ℝ) = α / 2 ∧ α * (1 - (1 / 2 : ℝ)) = α / 2 := ⟨by ring, by ring⟩
  refine bonferroniTest_isValidTest (fun P hP ↦ by rcases hP with rfl; infer_instance)
    (C := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
  · rw [hEq.1]; exact projTest_isValidTest n θHat hHalf0 hHalf1
  · rw [hEq.2]; exact orthProjTest_isValidTest n θHat hHalf0 hHalf1

/-! ### 3. Intrinsic Projection Test ($\psi_{\mathrm{Int}}$) -/

private def intrinsicQuadMatrix {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (‖predDirMatrix θHat‖ ^ 2)⁻¹ • (predDirMatrix θHat * (predDirMatrix θHat)ᵀ)

private lemma intrinsicQuadMatrix_props {d m : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      intrinsicProjStat n θHat x = quadStat n (intrinsicQuadMatrix θHat) x) ∧
      (intrinsicQuadMatrix θHat).PosSemidef ∧
      ‖intrinsicQuadMatrix θHat‖ ≤ 1 ∧
      (predDirMatrix θHat ≠ 0 →
        1 ≤ predIntrinsicDim θHat ∧
          (intrinsicQuadMatrix θHat * intrinsicQuadMatrix θHat).trace = predIntrinsicDim θHat) := by
  set U := predDirMatrix θHat
  set B := intrinsicQuadMatrix θHat
  have hInnerU : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, (U * Uᵀ).toEuclideanLin x⟫ = ‖Uᵀ.toEuclideanLin x‖ ^ 2 := by
    intro x
    have hAdj : U.toEuclideanLin = Uᵀ.toEuclideanLin.adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint Uᵀ
    have hMul : (U * Uᵀ).toEuclideanLin x = U.toEuclideanLin (Uᵀ.toEuclideanLin x) := by
      let eD := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      let eM := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul eD eM eD,
        LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
        ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hMul, hAdj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hStat : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      intrinsicProjStat n θHat x = quadStat n B x := by
    intro n x
    simp only [intrinsicProjStat_apply, intrinsicProjNormSq_def, quadStat_apply, B,
      intrinsicQuadMatrix]
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, hInnerU x, div_eq_inv_mul]
  have hUUT_psd : (U * Uᵀ).PosSemidef := by
    have hConj : (Uᵀ)ᴴ * Uᵀ = U * Uᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← hConj]
    exact Matrix.posSemidef_conjTranspose_mul_self Uᵀ
  have hPSD : B.PosSemidef := hUUT_psd.smul (by positivity)
  have hNormUUT : ‖U * Uᵀ‖ = ‖U‖ ^ 2 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Uᵀ
    have h2 : ‖Uᵀ‖ = ‖U‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose U
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, h2, sq] using h1
  have hNorm : ‖B‖ ≤ 1 := by
    dsimp only [B, intrinsicQuadMatrix]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hNormUUT]
    by_cases hU0 : ‖U‖ = 0
    · simp [hU0]
    · rw [inv_mul_cancel₀ (pow_ne_zero 2 hU0)]
  refine ⟨hStat, hPSD, hNorm, fun hU_ne ↦ ?_⟩
  have hNormPos : 0 < ‖U‖ := norm_pos_iff.mpr hU_ne
  set Sig := predCosineMatrix θHat
  have hSig_def : Sig = Uᵀ * U := predCosineMatrix_def θHat
  have hSig_herm : Sig.IsHermitian := by
    rw [hSig_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self U
  have hSig2_psd : (Sig * Sig).PosSemidef := by
    have hConj : Sigᴴ * Sig = Sig * Sig := by rw [hSig_herm.eq]
    rw [← hConj]
    exact Matrix.posSemidef_conjTranspose_mul_self Sig
  have hNormSig : ‖Sig‖ = ‖U‖ ^ 2 := by
    rw [hSig_def]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
      Matrix.l2_opNorm_conjTranspose_mul_self U
  have hNormSig2 : ‖Sig * Sig‖ = ‖U‖ ^ 4 := by
    have hConj : Sigᴴ * Sig = Sig * Sig := by rw [hSig_herm.eq]
    rw [← hConj, Matrix.l2_opNorm_conjTranspose_mul_self, hNormSig]
    ring
  have hSig2_ne : Sig * Sig ≠ 0 := by
    intro h0
    have hN0 : ‖Sig * Sig‖ = 0 := by simp [h0]
    rw [hNormSig2] at hN0
    exact (pow_ne_zero 4 hNormPos.ne') hN0
  have hOneLe : 1 ≤ predIntrinsicDim θHat := by
    rw [predIntrinsicDim_def]
    exact hSig2_psd.one_le_intrinsicDim_of_ne_zero hSig2_ne
  have hTrEq : (B * B).trace = predIntrinsicDim θHat := by
    rw [predIntrinsicDim_def, Matrix.intrinsicDim_def, hNormSig2]
    dsimp only [B, intrinsicQuadMatrix]
    rw [smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hInv : (‖U‖ ^ 2)⁻¹ * (‖U‖ ^ 2)⁻¹ = (‖U‖ ^ 4)⁻¹ := by
      field_simp [hNormPos.ne']
    have hCyc : (U * Uᵀ * (U * Uᵀ)).trace = (Sig * Sig).trace := by
      calc
        (U * Uᵀ * (U * Uᵀ)).trace = (U * (Uᵀ * (U * Uᵀ))).trace := by
          simp [Matrix.mul_assoc]
        _ = (Uᵀ * (U * Uᵀ) * U).trace := Matrix.trace_mul_comm U (Uᵀ * (U * Uᵀ))
        _ = (Sig * Sig).trace := by simp [hSig_def, Matrix.mul_assoc]
    rw [hInv, hCyc, div_eq_inv_mul]
  exact ⟨hOneLe, hTrEq⟩

/-- The intrinsic projection test $\psi_{\mathrm{Int}}^\alpha$ is valid at level
$\alpha \in (0, 1)$. -/
theorem intrinsicProjTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (intrinsicProjTest n θHat α) := by
  obtain ⟨hStat, _, _, _⟩ := intrinsicQuadMatrix_props θHat
  rw [intrinsicProjTest_def, funext (hStat n)]
  exact quadStat_quantileTest_isValidTest n _ hα0 hα1

/-- Type-II error bound for $\psi_{\mathrm{Int}}^\alpha$: if every $\theta \in S$ satisfies
$\|\Pi^{\mathrm{Int}}_{\hat{U}} \theta\|_2^2 \ge q > 0$ and
$n q \ge C_{\mathrm{quad}}(\alpha, \beta) \sqrt{\mathrm{Int}\,\Sigma^2}$, then
`worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (intrinsicProjTest n θHat α) ≤ β`. -/
theorem intrinsicProjTest_worstCaseTypeIIError_le {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {α β q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hq : 0 < q)
    (hLower : ∀ θ ∈ S, q ≤ intrinsicProjNormSq θHat θ)
    (hn : quadPowerConst α β * Real.sqrt (predIntrinsicDim θHat) ≤ (n : ℝ) * q) :
    worstCaseTypeIIError (gaussianSeqMeasure d n '' S) (intrinsicProjTest n θHat α) ≤ β := by
  by_cases hSne : S.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hSne
    have hU_ne : predDirMatrix θHat ≠ 0 := by
      intro hU0
      have hq0 := hLower θ₀ hθ₀
      rw [intrinsicProjNormSq_def, hU0] at hq0
      simp at hq0
      linarith
    obtain ⟨hStat, hPSD, hNorm, hIntProps⟩ := intrinsicQuadMatrix_props θHat
    obtain ⟨hOneLe, hTrEq⟩ := hIntProps hU_ne
    rw [intrinsicProjTest_def, funext (hStat n)]
    refine quadStat_quantileTest_worstCaseTypeIIError_le hPSD hNorm
      (by rw [hTrEq]; exact hOneLe) hα0 hα1 hβ hq ?_ (by rw [hTrEq]; exact hn)
    intro θ hθ
    have hOne := hStat 1 θ
    have hInner : ⟪θ, (intrinsicQuadMatrix θHat).toEuclideanLin θ⟫ =
        intrinsicProjNormSq θHat θ := by
      simpa [intrinsicProjStat_apply, quadStat_apply] using hOne.symm
    rw [hInner]
    exact hLower θ hθ
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.image_empty, worstCaseTypeIIError_empty]
    exact hβ.le

/-- The Bonferroni intrinsic-projection adaptive test `adaptiveIntrinsicProjTest` is valid at level
$\alpha \in (0, 1)$. -/
theorem adaptiveIntrinsicProjTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (adaptiveIntrinsicProjTest n θHat α) := by
  rw [adaptiveIntrinsicProjTest_def]
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  have hEq : α * (1 / 2 : ℝ) = α / 2 ∧ α * (1 - (1 / 2 : ℝ)) = α / 2 := ⟨by ring, by ring⟩
  refine bonferroniTest_isValidTest (fun P hP ↦ by rcases hP with rfl; infer_instance)
    (C := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
  · rw [hEq.1]; exact intrinsicProjTest_isValidTest n θHat hHalf0 hHalf1
  · rw [hEq.2]; exact chiSqTest_isValidTest d n hHalf0 hHalf1

end Papers.arxiv_2608_10155
