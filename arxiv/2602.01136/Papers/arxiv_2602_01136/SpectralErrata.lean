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

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.SpectralEntropy
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_01136.AttributionAnisotropy
public import Papers.arxiv_2602_01136.Errata
public import Papers.arxiv_2602_01136.UnifiedStability

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Source Discrepancy Counterexamples for NTK Conditioning, Curvature, Converse, and Spectral Entropy

This module formalizes Lean 4 counterexamples, under standard Lean axioms, to the NTK
conditioning, curvature/gradient-descent stability, and converse claims in Theorem 4.1, the
spectral entropy sensitivity claim in Theorem 5.1
(`\label{thm:entropy}`, `\eqref{eq:entropy-sensitivity}`), the NTK amplification corollary, and
the entropy–anisotropy proposition in Section 5.4 of
`preprint.tex` (`arXiv:2602.01136v1`).

## Main declarations

* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_ntk_duplicate_singular` and
  `Papers.arxiv_2602_01136.thm_unified_matrix_stability_ntk_conditioning_counterexample` —
  singularity on duplicate samples and unbounded NTK condition number `\kappa(K_\theta^{(n)})` on
  distinct `2`-point samples in `[-1, 1]`.
* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_gd_instability_counterexample` and
  `Papers.arxiv_2602_01136.thm_unified_matrix_stability_gd_local_instability_counterexample` —
  gradient-descent step-doubling and local divergence arbitrarily close to a stationary point
  despite `H_\theta = 0` (`\lambda_{\max}(H_\theta) = 0`).
* `Papers.arxiv_2602_01136.thm_unified_matrix_stability_converse_counterexample` — converse
  failure where `J_f = 0`, `\kappa(K) = 1`, `H_\theta = 0`, and `\ell \equiv 0` hold while
  `\mathfrak{S}(f_\theta; \mu, \nu) \to \infty`.
* `Papers.arxiv_2602_01136.thm_entropy_missing_jacobian_norm_counterexample`,
  `Papers.arxiv_2602_01136.thm_entropy_nonlinear_remainder_counterexample`, and
  `Papers.arxiv_2602_01136.thm_entropy_jensen_gap_counterexample` — counterexamples to the
  missing `\|J_f\|_2^2` factor, missing nonlinear remainder, and reversed Jensen inequality.
* `Papers.arxiv_2602_01136.cor_ntk_entropy_trace_amplification_counterexample` and
  `Papers.arxiv_2602_01136.cor_ntk_entropy_worst_case_amplification_counterexample` — NTK
  entropy trace-sum concavity reversal and worst-case eigenvalue amplification inversion.
* `Papers.arxiv_2602_01136.prop_entropy_anisotropy_tradeoff_counterexample` — attribution
  condition number inversion under fixed rank, fixed trace, and majorization.

## Source correspondence

Addresses `\label{thm:unified-matrix-stability}` Parts (iii), (iv) and Converse,
`\label{thm:entropy}` (`\eqref{eq:entropy-sensitivity}`), and
Proposition (Entropy-anisotropy trade-off) in Section 4.2–Section 5.4 and Appendix A of
`preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Shared helpers -/

private lemma quadLoss1D_eq' (yhat y : EuclideanSpace ℝ (Fin 1)) :
    quadLoss1D yhat y = (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 := rfl

private lemma l2_opNorm_le_of_sq_sum_le' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ i : m, ∑ j : n, M i j ^ 2 ≤ B ^ 2) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) ≤ B := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := Matrix.l2_opNorm_sq_le_sum_sq_singularValuesFin M
  rw [Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq] at h1
  have h2 : ∑ a : m, ∑ b : n, ‖M a b‖ ^ 2 = ∑ a : m, ∑ b : n, M a b ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg M) hB).mp ((h1.trans_eq h2).trans hsum)

private lemma l2_opNorm_fin_one_row_ge' {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (Fin 1) p ℝ) (k : p) :
    |M 0 k| ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M 0 k

private lemma paramJacobian_apply_eq_fderiv_coord' {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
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
  exact congrArg (· (EuclideanSpace.single p 1))
    (hproj.comp (ofParameters A θ) hd.hasFDerivAt).fderiv.symm

private lemma hasGradientAt_half_sq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {grad_g : E} {η : E}
    (hg : HasGradientAt g grad_g η) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * g z ^ 2) (g η • grad_g) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hg.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, map_smul]; ring

private lemma norm_fderiv_gradient_half_sq_le' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {grad_g : E → E}
    {η₀ : E} {dg : E →L[ℝ] E}
    (hg : ∀ᶠ η in 𝓝 η₀, HasGradientAt g (grad_g η) η) (hdg : HasFDerivAt grad_g dg η₀) :
    ‖fderiv ℝ (gradient (fun η ↦ (1 / 2 : ℝ) * g η ^ 2)) η₀‖ ≤
      ‖grad_g η₀‖ ^ 2 + |g η₀| * ‖dg‖ := by
  have hev : gradient (fun η ↦ (1 / 2 : ℝ) * g η ^ 2) =ᶠ[𝓝 η₀] fun η ↦ g η • grad_g η :=
    hg.mono fun _ h ↦ (hasGradientAt_half_sq' h).gradient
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

private lemma globalStabilityIndex_le_of_pointwise' {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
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

private lemma posSemidef_diagonal_of_nonneg' {n : Type*} [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef where
  left := Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun _ ↦ rfl)
  right x := Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ by
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, star_trivial]
      rw [show x i * d i * x i = d i * (x i * x i) by ring]
      exact mul_nonneg (hd i) (mul_self_nonneg _)
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma eigenvalues₀_diagonal_of_nonneg_antitone {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) (i : Fin (Fintype.card (Fin n))) :
    (posSemidef_diagonal_of_nonneg' hd).isHermitian.eigenvalues₀ i =
      d (finCongr (Fintype.card_fin n) i) := by
  have hpsd := posSemidef_diagonal_of_nonneg' hd
  let j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin n))) :=
    finCongr (min_self (Fintype.card (Fin n))).symm i
  have h1 := hpsd.singularValuesFin_apply_eq_eigenvalues₀ j
  have h2 := congrFun (Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) d hd hanti) j
  rw [show finCongr (min_self (Fintype.card (Fin n))) j = i from by simp [j]] at h1
  change (Matrix.diagonal fun k ↦ (d k : ℝ)).singularValuesFin j = _ at h2
  rw [← h1, h2]; rfl

/-- Symmetric two-point perturbation measure `(1/2) δ_{!₂[ε]} + (1/2) δ_{!₂[-ε]}` on `ℝ`. -/
noncomputable def symmDiracPerturb (ε : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![ε])) +
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![-ε]))

private lemma symmDiracPerturb_isProbabilityMeasure (ε : ℝ) :
    IsProbabilityMeasure (symmDiracPerturb ε) where
  measure_univ := by
    simp only [symmDiracPerturb, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma symmDiracPerturb_moments (ε : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    (∫ δ, δ ∂(symmDiracPerturb ε) = 0) ∧
      (∫ δ, ‖δ‖ ^ 2 ∂(symmDiracPerturb ε) = ε ^ 2) ∧
      (∫ δ, ⟪u, δ⟫_ℝ * ⟪v, δ⟫_ℝ ∂(symmDiracPerturb ε) = ε ^ 2 * ⟪u, v⟫_ℝ) := by
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![ε])
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![-ε])
  have hint_vec : ∀ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)), Continuous f →
      ∫ δ, f δ ∂(symmDiracPerturb ε) =
        (1 / 2 : ℝ) • f (WithLp.toLp 2 ![ε]) + (1 / 2 : ℝ) • f (WithLp.toLp 2 ![-ε]) := by
    intro f hf
    change ∫ δ, f δ ∂(μ₁ + μ₂) = _
    rw [integral_add_measure (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))
      (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))]
    simp only [integral_smul_measure, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [integral_dirac' (hfm := hf.stronglyMeasurable),
      integral_dirac' (hfm := hf.stronglyMeasurable)]
  have hint_real : ∀ (f : EuclideanSpace ℝ (Fin 1) → ℝ), Continuous f →
      ∫ δ, f δ ∂(symmDiracPerturb ε) =
        (1 / 2 : ℝ) * f (WithLp.toLp 2 ![ε]) + (1 / 2 : ℝ) * f (WithLp.toLp 2 ![-ε]) := by
    intro f hf
    change ∫ δ, f δ ∂(μ₁ + μ₂) = _
    rw [integral_add_measure (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))
      (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))]
    simp only [integral_smul_measure, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    rw [integral_dirac' (hfm := hf.stronglyMeasurable),
      integral_dirac' (hfm := hf.stronglyMeasurable)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hint_vec (fun δ ↦ δ) continuous_id]; ext i; fin_cases i; simp
  · rw [hint_real (fun δ ↦ ‖δ‖ ^ 2) (continuous_norm.pow 2)]
    simp [PiLp.norm_eq_of_L2, Real.sq_sqrt (sq_nonneg _)]; ring
  · rw [hint_real (fun δ ↦ ⟪u, δ⟫_ℝ * ⟪v, δ⟫_ℝ)
      ((continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id))]
    simp [PiLp.inner_apply]; ring

/-! ### 1. NTK conditioning failures -/

/-- `1 → 1` linear MLP specification with all layer widths definitionally `1`. -/
abbrev linSpec1 : MLPSpec ℝ 1 where
  width _ := 1
  activation _ := id

/-- Unit-weight zero-bias parameters for `linSpec1`. -/
def linParams1 : linSpec1.Parameters := fun _ ↦ (1, 0)

private noncomputable def linFeat1 (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ linSpec1.ParameterIndex :=
  WithLp.toLp 2 fun p ↦ match p.2 with | .inl _ => x 0 | .inr _ => 1

private noncomputable def linParamCLM1 (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ WithLp.toLp 2 fun _ ↦ ⟪linFeat1 x, η⟫_ℝ
      map_add' := fun _ _ ↦ by ext; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext; simp [inner_smul_right] }

private lemma mlpEuclidean_linSpec1_eq_inner (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) (o : Fin 1) :
    mlpEuclidean linSpec1 (toParameters linSpec1 η) x o = ⟪linFeat1 x, η⟫_ℝ := by
  fin_cases o; rw [mlpEuclidean_depth_one]
  simp [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    toParameters_apply_fst, toParameters_apply_snd, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, linFeat1, Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma hasFDerivAt_mlpEuclidean_linSpec1 (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    HasFDerivAt (fun η' ↦ mlpEuclidean linSpec1 (toParameters linSpec1 η') x)
      (linParamCLM1 x) η := by
  have heq : (fun η' ↦ mlpEuclidean linSpec1 (toParameters linSpec1 η') x) = linParamCLM1 x := by
    ext η' o; exact mlpEuclidean_linSpec1_eq_inner x η' o
  rw [heq]; exact (linParamCLM1 x).hasFDerivAt

private lemma paramJacobian_linSpec1 (θ : linSpec1.Parameters)
    (x : EuclideanSpace ℝ (Fin 1)) (o : Fin 1) (p : linSpec1.ParameterIndex) :
    paramJacobian linSpec1 θ x o p = linFeat1 x p := by
  fin_cases o; rw [paramJacobian_apply, (hasFDerivAt_mlpEuclidean_linSpec1 x _).fderiv]
  simp [linParamCLM1, PiLp.inner_apply, EuclideanSpace.single]

private lemma ntkGram_linSpec1 {N : ℕ} (θ : linSpec1.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin 1)) (i j : Fin N) :
    ntkGram linSpec1 θ xs i j = ⟪xs i, xs j⟫_ℝ + 1 := by
  rw [ntkGram_apply, Matrix.trace]
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, paramJacobian_linSpec1,
    linFeat1, Fintype.sum_sigma, Fintype.sum_sum_type, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, add_comm, mul_comm]

/-- Two-point sample `![0, ε]` for `linSpec1`. -/
noncomputable def ntkSampleEps (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![0, WithLp.toLp 2 ![ε]]

/-- Singularity of `ntkGram` on any duplicate `2`-point sample. -/
theorem thm_unified_matrix_stability_ntk_duplicate_singular (x₀ : EuclideanSpace ℝ (Fin 1)) :
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![x₀, x₀]
    (ntkGram linSpec1 linParams1 xs).det = 0 ∧
      ¬ (ntkGram linSpec1 linParams1 xs).PosDef ∧
      (ntkGram_isHermitian linSpec1 linParams1 xs).eigenvalues₀ ⟨1, by simp⟩ = 0 := by
  intro xs
  have hK : ∀ i j : Fin 2, ntkGram linSpec1 linParams1 xs i j = ⟪x₀, x₀⟫_ℝ + 1 := fun i j ↦ by
    rw [ntkGram_linSpec1]; fin_cases i <;> fin_cases j <;> rfl
  have hdet : (ntkGram linSpec1 linParams1 xs).det = 0 := by
    rw [Matrix.det_fin_two, hK 0 0, hK 1 1, hK 0 1, hK 1 0]; ring
  refine ⟨hdet, fun hpd ↦ (hpd.det_pos).ne' hdet, ?_⟩
  have hH := ntkGram_isHermitian linSpec1 linParams1 xs
  have hprod : ∏ j : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ j =
      (ntkGram linSpec1 linParams1 xs).det := by
    rw [hH.det_eq_prod_eigenvalues]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 2))
      hH.eigenvalues₀
      (fun i ↦ hH.eigenvalues i)
      (fun j ↦ (hH.eigenvalues_apply_equivOfCardEq j).symm)
  have hprod2 : hH.eigenvalues₀ ⟨0, by simp⟩ * hH.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    have h2 : ∏ i : Fin 2, hH.eigenvalues₀ ((finCongr (Fintype.card_fin 2)).symm i) = 0 := by
      rw [Fintype.prod_equiv (finCongr (Fintype.card_fin 2)).symm
        (fun i ↦ hH.eigenvalues₀ ((finCongr (Fintype.card_fin 2)).symm i))
        hH.eigenvalues₀ (fun _ ↦ rfl), hprod, hdet]
    rw [Fin.prod_univ_two] at h2
    exact h2
  have h0_pos : 0 < hH.eigenvalues₀ ⟨0, by simp⟩ := by
    rw [← symmMaxEigenvalue_eq_eigenvalues₀ hH]
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hle := inner_toEuclideanLin_le_symmMaxEigenvalue (ntkGram_isSymm linSpec1 linParams1 xs) e0
    have hform : ⟪e0, (ntkGram linSpec1 linParams1 xs).toEuclideanLin e0⟫_ℝ = ⟪x₀, x₀⟫_ℝ + 1 := by
      have h1 : ⟪e0, (ntkGram linSpec1 linParams1 xs).toEuclideanLin e0⟫_ℝ =
          ntkGram linSpec1 linParams1 xs 0 0 := by
        simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          Matrix.mulVec_single]
      rw [h1, hK 0 0]
    have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    rw [hform, he0_norm, one_pow, mul_one] at hle
    linarith [real_inner_self_nonneg (x := x₀)]
  exact (mul_eq_zero.mp hprod2).resolve_left h0_pos.ne'

private lemma linSpec1_globalStabilityIndex_le {xs : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    (hxs : ∀ i, xs i ∈ Metric.closedBall 0 1) :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.closedBall 0 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    globalStabilityIndexENN linSpec1 linParams1 quadLoss1D xs μ ν < ⊤ ∧
      globalStabilityIndex linSpec1 linParams1 quadLoss1D xs μ ν ≤ 2 := by
  intro μ ν
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hsupp_sub : (μ.prod ν).support ⊆ Metric.closedBall 0 1 ×ˢ ({0} : Set _) := by
    rw [support_prod_eq_of_sfinite μ ν, support_volume_restrict_closedBall_zero_one,
      Measure.support_dirac, closure_singleton]
  have hlin_sq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ 1 → ‖linFeat1 x‖ ^ 2 ≤ 2 := fun x hx ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hnt := ntkGram_linSpec1 linParams1 ![x] 0 0
    rw [ntkGram_apply, Matrix.trace] at hnt
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      paramJacobian_linSpec1, Matrix.cons_val_zero] at hnt
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hnt, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
  have hPJac_le : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (open scoped Matrix.Norms.L2Operator in ‖paramJacobian linSpec1 linParams1 x‖) ≤
        Real.sqrt 2 := fun x hx ↦ by
    have hsq := Real.le_sqrt_of_sq_le (hlin_sq x
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
    rw [l2_opNorm_paramJacobian, (hasFDerivAt_mlpEuclidean_linSpec1 x _).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hnorm : ‖linParamCLM1 x v‖ = |⟪linFeat1 x, v⟫_ℝ| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [linParamCLM1, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  refine globalStabilityIndex_le_of_pointwise' linSpec1 linParams1 quadLoss1D xs
    hsupp_sub (by norm_num) fun x y hxy ↦ ?_
  have hy0 : y = 0 := by simpa using hxy.2
  subst hy0
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxy.1
  have hJac :
      (open scoped Matrix.Norms.L2Operator in ‖inputJacobian linSpec1 linParams1 x‖) ≤ 2 := by
    rw [inputJacobian_eq_productJacobian_of_differentiableAt _ _ _
      (fun _ _ _ ↦ differentiableAt_id), productJacobian_depth_one]
    exact (l2_opNorm_le_of_sq_sum_le' _ (B := 2) (by norm_num)
      (by simp [linParams1])).trans (by norm_num)
  have hPJ : (open scoped Matrix.Norms.L2Operator in ‖paramJacobian linSpec1 linParams1 x‖) ≤ 2 :=
    (hPJac_le x hxy.1).trans (by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num))
  have hNtk : Real.sqrt (symmMaxEigenvalue (ntkGram linSpec1 linParams1 xs)) ≤ 2 := by
    rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef _ _ _)]
    have hle := l2_opNorm_ntkGram_le_card_mul_sq_of_width_one linSpec1 linParams1 xs rfl
      (B := Real.sqrt 2) fun i ↦ hPJac_le _ (hxs i)
    simp only [Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hle
    exact (Real.sqrt_le_sqrt hle).trans_eq (by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  have hHess :
      Real.sqrt (symmMaxEigenvalue (lossHessian linSpec1 linParams1 quadLoss1D x 0)) ≤ 2 := by
    have heq_loss : exampleLossParam linSpec1 quadLoss1D x 0 =
        fun η ↦ (1 / 2 : ℝ) * ⟪linFeat1 x, η⟫_ℝ ^ 2 := by
      ext η
      rw [exampleLossParam_def, quadLoss1D_eq', sub_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
      rw [mlpEuclidean_linSpec1_eq_inner]
    have hg : ∀ η, HasGradientAt (fun z ↦ ⟪linFeat1 x, z⟫_ℝ) (linFeat1 x) η := fun η ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ (linFeat1 x)).hasFDerivAt
    have hb : ‖fderiv ℝ (gradient (exampleLossParam linSpec1 quadLoss1D x 0))
        (ofParameters linSpec1 linParams1)‖ ≤ 2 := by
      rw [heq_loss]
      have h0 := norm_fderiv_gradient_half_sq_le' (Eventually.of_forall hg)
        (hasFDerivAt_const (linFeat1 x) (ofParameters linSpec1 linParams1))
      rw [norm_zero, mul_zero, add_zero] at h0
      exact h0.trans (hlin_sq x hx1)
    have hsymm := symmMaxEigenvalue_le_l2_opNorm (lossHessian linSpec1 linParams1 quadLoss1D x 0)
    rw [l2_opNorm_lossHessian] at hsymm
    exact (Real.sqrt_le_sqrt (hsymm.trans (hb.trans (by norm_num : (2 : ℝ) ≤ 4)))).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [pointwiseStabilityScale_def]; exact max_le (max_le hJac hPJ) (max_le hNtk hHess)

/-- Unbounded NTK condition number `\kappa(K_\theta^{(n)}) \to \infty` on distinct
`2`-point samples inside convex `[-1, 1]` while `\mathfrak{S} \le 2`. -/
theorem thm_unified_matrix_stability_ntk_conditioning_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (Metric.closedBall 0 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    (μ.support = Metric.closedBall 0 1 ∧ Convex ℝ μ.support ∧ Bornology.IsBounded μ.support) ∧
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (∀ i, ntkSampleEps ε i ∈ μ.support) ∧
      ntkSampleEps ε 0 ≠ ntkSampleEps ε 1 ∧
      (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).det = ε ^ 2 ∧
      (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).PosDef ∧
      globalStabilityIndexENN linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν < ⊤ ∧
      globalStabilityIndex linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν ≤ 2 ∧
      0 < (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩ ∧
      2 / ε ^ 2 ≤
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨0, by simp⟩ /
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩) ∧
    Tendsto (fun ε : ℝ ↦
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨0, by simp⟩ /
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩)
      (𝓝[>] 0) atTop ∧
    (∀ C₂ : ℝ, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).PosDef ∧
      C₂ * globalStabilityIndex linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν ^ 2 <
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨0, by simp⟩ /
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩) := by
  intro μ ν
  have hsupp_μ : μ.support = Metric.closedBall 0 1 := support_volume_restrict_closedBall_zero_one 1
  have hpt_eps : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      (∀ i, ntkSampleEps ε i ∈ μ.support) ∧
      ntkSampleEps ε 0 ≠ ntkSampleEps ε 1 ∧
      (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).det = ε ^ 2 ∧
      (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).PosDef ∧
      globalStabilityIndexENN linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν < ⊤ ∧
      globalStabilityIndex linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν ≤ 2 ∧
      0 < (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩ ∧
      2 / ε ^ 2 ≤
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨0, by simp⟩ /
        (ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)).eigenvalues₀ ⟨1, by simp⟩ := by
    rintro ε ⟨hε0, hε1⟩
    have hK : ∀ i j : Fin 2, ntkGram linSpec1 linParams1 (ntkSampleEps ε) i j =
        if i = 1 ∧ j = 1 then 1 + ε ^ 2 else 1 := fun i j ↦ by
      rw [ntkGram_linSpec1]
      fin_cases i <;> fin_cases j <;>
        simp [ntkSampleEps, PiLp.norm_eq_of_L2, Real.sq_sqrt (sq_nonneg ε), add_comm]
    have h00 := hK 0 0; have h01 := hK 0 1; have h10 := hK 1 0; have h11 := hK 1 1
    simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte, and_self,
      and_false] at h00 h01 h10 h11
    have hmem : ∀ i, ntkSampleEps ε i ∈ μ.support := fun i ↦ by
      rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      fin_cases i
      · simp [ntkSampleEps]
      · simpa [ntkSampleEps, Real.sqrt_sq_eq_abs, abs_of_pos hε0] using hε1
    have hne : ntkSampleEps ε 0 ≠ ntkSampleEps ε 1 := fun h ↦ by
      have h0 : (0 : ℝ) = ε := by
        simpa [ntkSampleEps] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      exact hε0.ne h0
    have hdet : (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).det = ε ^ 2 := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
    have hpd : (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).PosDef := by
      refine ⟨ntkGram_isHermitian _ _ _, fun v hv ↦ ?_⟩
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; apply hv; ext i; fin_cases i
        · exact h.1
        · exact h.2
      have hsum_v : (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * ntkGram linSpec1 linParams1 (ntkSampleEps ε) i j * xj) =
          ∑ i : Fin 2, ∑ j : Fin 2,
            star (v i) * ntkGram linSpec1 linParams1 (ntkSampleEps ε) i j * v j := by
        rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
        exact Finset.sum_congr rfl fun i _ ↦
          Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
      rw [hsum_v]
      simp only [Fin.sum_univ_two, star_trivial]
      rw [h00, h01, h10, h11]
      have hpos : 0 < (v 0 + v 1) ^ 2 + ε ^ 2 * v 1 ^ 2 := by
        rcases eq_or_ne (v 1) 0 with h1z | h1nz
        · have h0nz : v 0 ≠ 0 := hv_ne.resolve_right (not_not.mpr h1z)
          rw [h1z]; simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero]
          positivity
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (mul_pos (sq_pos_of_pos hε0) (sq_pos_of_ne_zero h1nz))
      linarith
    have hidx := linSpec1_globalStabilityIndex_le (xs := ntkSampleEps ε) fun i ↦ by
      simpa [hsupp_μ] using hmem i
    have hH := ntkGram_isHermitian linSpec1 linParams1 (ntkSampleEps ε)
    have hlam1_pos : 0 < hH.eigenvalues₀ ⟨1, by simp⟩ :=
      (hH.eigenvalues_apply_equivOfCardEq ⟨1, by simp⟩) ▸ hpd.eigenvalues_pos _
    have hlam0_ge : 1 ≤ hH.eigenvalues₀ ⟨0, by simp⟩ := by
      rw [← symmMaxEigenvalue_eq_eigenvalues₀ hH]
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have hle := inner_toEuclideanLin_le_symmMaxEigenvalue
        (ntkGram_isSymm linSpec1 linParams1 (ntkSampleEps ε)) e0
      have hform :
          ⟪e0, (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).toEuclideanLin e0⟫_ℝ = 1 := by
        trans ntkGram linSpec1 linParams1 (ntkSampleEps ε) 0 0
        · simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
            Matrix.mulVec_single]
        · exact h00
      have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      rw [hform, he0_norm, one_pow, mul_one] at hle; exact hle
    have hlam1_le : hH.eigenvalues₀ ⟨1, by simp⟩ ≤ ε ^ 2 / 2 := by
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (1 : ℝ)]
      have hv_norm : ‖v‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; norm_num
      have hv_form :
          ⟪v, (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).toEuclideanLin v⟫_ℝ = ε ^ 2 := by
        simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01,
          h10, h11, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
      let b := hT.eigenvectorBasis finrank_euclideanSpace
      have hray : hH.eigenvalues₀ ⟨1, by simp⟩ * ‖v‖ ^ 2 ≤
          ⟪v, (ntkGram linSpec1 linParams1 (ntkSampleEps ε)).toEuclideanLin v⟫_ℝ := by
        have hspec := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
        simp only [RCLike.re_to_real] at hspec
        have hsum_norm : ∑ i : Fin (Fintype.card (Fin 2)), ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
          have hb := congrArg (· ^ 2) (b.repr.norm_map v)
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb
          exact hb
        rw [real_inner_comm, hspec, ← hsum_norm, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (by simpa using i.isLt))))
          (sq_nonneg _)
      rw [hv_norm, hv_form] at hray; linarith
    have hratio : 2 / ε ^ 2 ≤ hH.eigenvalues₀ ⟨0, by simp⟩ / hH.eigenvalues₀ ⟨1, by simp⟩ :=
      ((div_le_div_iff₀ (sq_pos_of_pos hε0) hlam1_pos).mpr (by linarith)).trans
        (div_le_div_of_nonneg_right hlam0_ge hlam1_pos.le)
    exact ⟨hmem, hne, hdet, hpd, hidx.1, hidx.2, hlam1_pos, hratio⟩
  refine ⟨⟨hsupp_μ, hsupp_μ ▸ convex_closedBall 0 1, hsupp_μ ▸ isBounded_closedBall⟩,
    hpt_eps, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun M ↦ ?_
    let δ : ℝ := min 1 (1 / Real.sqrt (max M 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
    refine eventually_nhdsWithin_iff.mpr
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun ε hεd hε0 ↦ ?_⟩)
    have hε_lt : ε < δ := by simpa [Real.dist_eq, abs_of_pos hε0] using hεd
    have hratio := (hpt_eps ε ⟨hε0, hε_lt.le.trans (min_le_left _ _)⟩).2.2.2.2.2.2.2
    have hε_sq : ε ^ 2 ≤ 1 / max M 1 := by
      have h2 := pow_le_pow_left₀ hε0.le (hε_lt.le.trans (min_le_right _ _)) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    have hM_le : max M 1 ≤ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have := mul_le_mul_of_nonneg_left hε_sq (by positivity : 0 ≤ max M 1)
      rw [mul_one_div_cancel (by positivity)] at this; linarith
    exact (le_max_left M 1).trans (hM_le.trans hratio)
  · intro C₂
    let ε : ℝ := min 1 (1 / Real.sqrt (4 * (|C₂| + 1)))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
    obtain ⟨_, _, _, hpd, _, hS2, _, hratio⟩ := hpt_eps ε ⟨hε0, min_le_left _ _⟩
    have hS_nn := globalStabilityIndex_nonneg linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν
    have hε_sq : ε ^ 2 ≤ 1 / (4 * (|C₂| + 1)) := by
      have h2 := pow_le_pow_left₀ hε0.le (min_le_right 1 (1 / Real.sqrt (4 * (|C₂| + 1)))) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    have h4 : 4 * (|C₂| + 1) ≤ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have := mul_le_mul_of_nonneg_left hε_sq (by positivity : 0 ≤ 4 * (|C₂| + 1))
      rw [mul_one_div_cancel (by positivity)] at this; linarith
    have hC2 : C₂ * globalStabilityIndex linSpec1 linParams1 quadLoss1D (ntkSampleEps ε) μ ν ^ 2 ≤
        |C₂| * 4 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C₂))
    exact ⟨ε, ⟨hε0, min_le_left _ _⟩, hpd, by linarith⟩

/-! ### 2. Curvature step-size and quantitative converse failures -/

/-- Quartic single-example loss `(1 / 4) * ‖yhat - y‖ ^ 4` on `ℝ`. -/
noncomputable def quarticLoss1D (yhat y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 4 : ℝ) * ‖yhat - y‖ ^ 4

/-- Negative quartic single-example loss `-(1 / 4) * ‖yhat - y‖ ^ 4` on `ℝ`. -/
noncomputable def negQuarticLoss1D (yhat y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 4 : ℝ) * ‖yhat - y‖ ^ 4

/-- Zero single-example loss `0` on `ℝ`. -/
def zeroLoss1D (_yhat _y : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

/-- Degenerate depth-2 `tanh` parameters `W₁ = 0, b₁ = 1, W₂ = M, b₂ = 0`. -/
noncomputable def flatTanhParams (M : ℝ) : tanh1DSpec.Parameters :=
  fun i ↦ match i with
    | ⟨0, _⟩ => (0, fun _ ↦ 1)
    | ⟨1, _⟩ => (Matrix.of fun _ _ ↦ M, 0)

private noncomputable abbrev fW1 : tanh1DSpec.ParameterIndex := ⟨0, .inl (0, 0)⟩
private noncomputable abbrev fB1 : tanh1DSpec.ParameterIndex := ⟨0, .inr 0⟩
private noncomputable abbrev fW2 : tanh1DSpec.ParameterIndex := ⟨1, .inl (0, 0)⟩
private noncomputable abbrev fB2 : tanh1DSpec.ParameterIndex := ⟨1, .inr 0⟩

private lemma sum_flatTanh_params (f : tanh1DSpec.ParameterIndex → ℝ) :
    ∑ p, f p = f fW1 + f fB1 + f fW2 + f fB2 := by
  simp only [Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]; ring

private lemma mlpEuclidean_flatTanh_toParameters (η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η) x 0 =
      η fW2 * Real.tanh (η fW1 * x 0 + η fB1) + η fB2 := by
  rw [mlpEuclidean_succ]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, toParameters_apply_fst, toParameters_apply_snd]
  have h1 : evalPrefixEuclidean tanh1DSpec (toParameters tanh1DSpec η) (Fin.last 1).castSucc x 0 =
      Real.tanh (η fW1 * x 0 + η fB1) := by
    change evalPrefixEuclidean tanh1DSpec (toParameters tanh1DSpec η) (Fin.succ 0) x 0 = _
    rw [evalPrefixEuclidean_succ, PiLp.toLp_apply,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, MLPSpec.layerActivation_castSucc]
    simp [preActivation_apply, Matrix.mulVec, dotProduct]
  rw [h1]; rfl

private noncomputable def signedQuarticLoss1D (s : ℝ) (yhat y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (s / 4 : ℝ) * ‖yhat - y‖ ^ 4

private abbrev lB : linSpec1.ParameterIndex := ⟨0, .inr 0⟩

private lemma linSpec1_signedQuartic_setup (s : ℝ) :
    let θ₀ : linSpec1.Parameters := fun _ ↦ (0, 0)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let L := exampleLossParam linSpec1 (signedQuarticLoss1D s) 0 0
    lossHessian linSpec1 θ₀ (signedQuarticLoss1D s) 0 0 = 0 ∧
    symmMaxEigenvalue (lossHessian linSpec1 θ₀ (signedQuarticLoss1D s) 0 0) = 0 ∧
    globalStabilityIndexENN linSpec1 θ₀ (signedQuarticLoss1D s) xs μ ν < ⊤ ∧
    globalStabilityIndex linSpec1 θ₀ (signedQuarticLoss1D s) xs μ ν ≤ 1 ∧
    (∀ η : EuclideanSpace ℝ linSpec1.ParameterIndex,
      gradient L η = (s * (η lB) ^ 3) • EuclideanSpace.single lB 1) := by
  intro θ₀ μ ν xs L
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hL_eq : L = fun η : EuclideanSpace ℝ linSpec1.ParameterIndex ↦ (s / 4 : ℝ) * (η lB) ^ 4 := by
    ext η
    rw [show L = exampleLossParam linSpec1 (signedQuarticLoss1D s) 0 0 from rfl,
      exampleLossParam_def,
      signedQuarticLoss1D, sub_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    have h0 : mlpEuclidean linSpec1 (toParameters linSpec1 η) 0 0 = η lB := by
      rw [mlpEuclidean_linSpec1_eq_inner, PiLp.inner_apply]
      simp [linFeat1, Fintype.sum_sigma, Fintype.sum_sum_type]
    rw [h0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  let πb := PiLp.proj (𝕜 := ℝ) 2 (fun _ : linSpec1.ParameterIndex ↦ ℝ) lB
  have hgrad : ∀ η : EuclideanSpace ℝ linSpec1.ParameterIndex,
      gradient L η = (s * (η lB) ^ 3) • EuclideanSpace.single lB 1 := fun η ↦ by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, hL_eq]
    refine (((πb.hasFDerivAt (x := η)).pow 4).const_mul (s / 4 : ℝ)).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, map_smul, πb,
      PiLp.proj_apply]
    rw [PiLp.inner_apply, Fintype.sum_eq_single lB (fun q hq ↦ by simp [hq])]
    simp; ring
  have h0_param : ofParameters linSpec1 θ₀ = 0 := by
    ext ⟨i, ⟨o, j⟩ | k⟩
    · change linSpec1.parameterEquiv.symm θ₀ ⟨i, .inl (o, j)⟩ = 0
      rw [MLPSpec.parameterEquiv_symm_apply_inl]; simp [θ₀]
    · change linSpec1.parameterEquiv.symm θ₀ ⟨i, .inr k⟩ = 0
      rw [MLPSpec.parameterEquiv_symm_apply_inr]; simp [θ₀]
  have hgrad0 : fderiv ℝ (gradient L) (ofParameters linSpec1 θ₀) = 0 := by
    rw [h0_param]
    have hf : HasFDerivAt (gradient L) (0 : EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ]
        EuclideanSpace ℝ linSpec1.ParameterIndex) 0 := by
      have hcub : HasFDerivAt (fun η : EuclideanSpace ℝ linSpec1.ParameterIndex ↦ s * (η lB) ^ 3)
          (0 : EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ] ℝ) 0 := by
        simpa [πb] using
          ((πb.hasFDerivAt (x := (0 : EuclideanSpace ℝ linSpec1.ParameterIndex))).pow 3).const_mul s
      refine (hcub.smul_const (EuclideanSpace.single lB (1 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall hgrad) |>.congr_fderiv ?_
      ext v p; simp
    exact hf.fderiv
  have hhess0 : lossHessian linSpec1 θ₀ (signedQuarticLoss1D s) 0 0 = 0 := by
    ext p q; rw [lossHessian_apply]; change fderiv ℝ (gradient L) (ofParameters linSpec1 θ₀) _ _ = 0
    rw [hgrad0]; simp
  have hsupp_sub : (μ.prod ν).support ⊆ ({0} : Set _) ×ˢ ({0} : Set _) := by
    simp [μ, ν, support_prod_eq_of_sfinite]
  have hPJ0 : (open scoped Matrix.Norms.L2Operator in ‖paramJacobian linSpec1 θ₀ 0‖) ≤ 1 := by
    refine l2_opNorm_le_of_sq_sum_le' _ (by norm_num) ?_
    simp [paramJacobian_linSpec1, linFeat1, Fintype.sum_sigma, Fintype.sum_sum_type]
  have hsymm0 :
      symmMaxEigenvalue (0 : Matrix linSpec1.ParameterIndex linSpec1.ParameterIndex ℝ) = 0 := by
    rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm Matrix.PosSemidef.zero]
    open scoped Matrix.Norms.L2Operator in exact norm_zero
  have hidx := globalStabilityIndex_le_of_pointwise' linSpec1 θ₀ (signedQuarticLoss1D s) xs
    hsupp_sub (C := 1) (by norm_num) fun x y hxy ↦ by
      have hx0 : x = 0 := by simpa using hxy.1
      have hy0 : y = 0 := by simpa using hxy.2
      subst hx0 hy0
      have hJac : (open scoped Matrix.Norms.L2Operator in ‖inputJacobian linSpec1 θ₀ 0‖) ≤ 1 := by
        rw [inputJacobian_eq_productJacobian_of_differentiableAt _ _ _
          (fun _ _ _ ↦ differentiableAt_id), productJacobian_depth_one]
        exact l2_opNorm_le_of_sq_sum_le' _ (by norm_num) (by simp [θ₀])
      have hNtk : Real.sqrt (symmMaxEigenvalue (ntkGram linSpec1 θ₀ xs)) ≤ 1 := by
        rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef _ _ _)]
        have hle := l2_opNorm_ntkGram_le_card_mul_sq_of_width_one linSpec1 θ₀ xs rfl
          (B := 1) fun i ↦ by
            have hxsi : xs i = 0 := by fin_cases i; rfl
            rw [hxsi]; exact hPJ0
        simp only [Nat.cast_one, one_pow, mul_one] at hle
        exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one
      have hHess_eig :
          Real.sqrt (symmMaxEigenvalue (lossHessian linSpec1 θ₀ (signedQuarticLoss1D s) 0 0)) ≤
            1 := by
        rw [hhess0, hsymm0, Real.sqrt_zero]; exact zero_le_one
      rw [pointwiseStabilityScale_def]
      exact max_le (max_le hJac hPJ0) (max_le hNtk hHess_eig)
  exact ⟨hhess0, by rw [hhess0, hsymm0], hidx.1, hidx.2, hgrad⟩

/-- Gradient-descent step-doubling at `‖η₀‖ ^ 2 = 3 / η` despite vanishing loss Hessian
`\lambda_{\max}(H_\theta) = 0` at the stationary point `θ₀ = 0`. -/
theorem thm_unified_matrix_stability_gd_instability_counterexample :
    let θ₀ : linSpec1.Parameters := fun _ ↦ (0, 0)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let L := exampleLossParam linSpec1 quarticLoss1D 0 0
    lossHessian linSpec1 θ₀ quarticLoss1D 0 0 = 0 ∧
    symmMaxEigenvalue (lossHessian linSpec1 θ₀ quarticLoss1D 0 0) = 0 ∧
    globalStabilityIndexENN linSpec1 θ₀ quarticLoss1D xs μ ν < ⊤ ∧
    globalStabilityIndex linSpec1 θ₀ quarticLoss1D xs μ ν ≤ 1 ∧
    (∀ η : ℝ, 0 < η → ∃ η₀ : EuclideanSpace ℝ linSpec1.ParameterIndex,
      0 < ‖η₀‖ ∧ ‖η₀‖ ^ 2 = 3 / η ∧
      ‖gdStep L η η₀‖ = 2 * ‖η₀‖) := by
  intro θ₀ μ ν xs L
  have hloss : quarticLoss1D = signedQuarticLoss1D 1 := rfl
  obtain ⟨hhess0, hsymm0, hfin, hle1, hgrad⟩ := linSpec1_signedQuartic_setup 1
  rw [← hloss] at hhess0 hsymm0 hfin hle1 hgrad
  refine ⟨hhess0, hsymm0, hfin, hle1, fun η hη ↦ ?_⟩
  let t : ℝ := Real.sqrt (3 / η)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 3 / η := Real.sq_sqrt (by positivity)
  let η₀ : EuclideanSpace ℝ linSpec1.ParameterIndex := t • EuclideanSpace.single lB 1
  have hη₀_norm : ‖η₀‖ = t := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hstep : gdStep L η η₀ = (-2 * t) • EuclideanSpace.single lB 1 := by
    rw [gdStep_def, hgrad η₀]
    have hpb : η₀ lB = t := by simp [η₀]
    rw [hpb]
    have hηt : η * t ^ 3 = 3 * t := by
      calc η * t ^ 3 = (η * t ^ 2) * t := by ring
        _ = (η * (3 / η)) * t := by rw [ht_sq]
        _ = 3 * t := by rw [mul_div_cancel₀ _ hη.ne']
    ext p; simp only [η₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hp : p = lB
    · subst hp; simp only [↓reduceIte, one_mul, mul_one]; rw [hηt]; ring
    · simp only [hp, ↓reduceIte, mul_zero, sub_self]
  refine ⟨η₀, by rw [hη₀_norm]; exact ht_pos, by rw [hη₀_norm, ht_sq], ?_⟩
  rw [hstep, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (by linarith), hη₀_norm]; ring

/-- Local gradient-descent instability arbitrarily close to a stationary point despite vanishing
loss Hessian `H_\theta = 0` (`\lambda_{\max}(H_\theta) = 0`) and `\mathfrak{S} \le 1`: for
`negQuarticLoss1D` at `θ₀ = 0`, every `η > 0` and `r > 0` admit `η₀ ∈ Metric.ball 0 r` with
`η₀ ≠ 0` such that `‖gdStep L η η₀‖ > ‖η₀‖` and the iterates never converge to `0`. -/
theorem thm_unified_matrix_stability_gd_local_instability_counterexample :
    let θ₀ : linSpec1.Parameters := fun _ ↦ (0, 0)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let L := exampleLossParam linSpec1 negQuarticLoss1D 0 0
    lossHessian linSpec1 θ₀ negQuarticLoss1D 0 0 = 0 ∧
    symmMaxEigenvalue (lossHessian linSpec1 θ₀ negQuarticLoss1D 0 0) = 0 ∧
    globalStabilityIndexENN linSpec1 θ₀ negQuarticLoss1D xs μ ν < ⊤ ∧
    globalStabilityIndex linSpec1 θ₀ negQuarticLoss1D xs μ ν ≤ 1 ∧
    gradient L 0 = 0 ∧
    (∀ η : ℝ, 0 < η → ∀ r : ℝ, 0 < r →
      ∃ η₀ ∈ Metric.ball (0 : EuclideanSpace ℝ linSpec1.ParameterIndex) r,
        η₀ ≠ 0 ∧ ‖η₀‖ < ‖gdStep L η η₀‖ ∧
        ¬ Tendsto (fun k : ℕ ↦ (gdStep L η)^[k] η₀) atTop (𝓝 0)) := by
  intro θ₀ μ ν xs L
  have hloss : negQuarticLoss1D = signedQuarticLoss1D (-1) := by
    ext yhat y; simp [negQuarticLoss1D, signedQuarticLoss1D]; ring
  obtain ⟨hhess0, hsymm0, hfin, hle1, hgrad⟩ := linSpec1_signedQuartic_setup (-1)
  rw [← hloss] at hhess0 hsymm0 hfin hle1 hgrad
  have hgrad_zero : gradient L 0 = 0 := by rw [hgrad 0]; simp
  refine ⟨hhess0, hsymm0, hfin, hle1, hgrad_zero, fun η hη r hr ↦ ?_⟩
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr
  have ht_lt : t < r := half_lt_self hr
  let η₀ : EuclideanSpace ℝ linSpec1.ParameterIndex := t • EuclideanSpace.single lB 1
  have hη₀_norm : ‖η₀‖ = t := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hη₀_mem : η₀ ∈ Metric.ball (0 : EuclideanSpace ℝ linSpec1.ParameterIndex) r := by
    rw [Metric.mem_ball, dist_zero_right, hη₀_norm]; exact ht_lt
  have hη₀_ne : η₀ ≠ 0 := fun h ↦ ht_pos.ne' (by simpa [hη₀_norm] using congrArg norm h)
  have hstep_rule : ∀ c : ℝ, gdStep L η (c • EuclideanSpace.single lB 1) =
      (c + η * c ^ 3) • EuclideanSpace.single lB 1 := fun c ↦ by
    rw [gdStep_def, hgrad]
    have hpb : (c • EuclideanSpace.single lB (1 : ℝ)) lB = c := by simp
    rw [hpb]
    ext p; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hp : p = lB
    · subst hp; simp only [↓reduceIte, mul_one]; ring
    · simp only [hp, ↓reduceIte, mul_zero, sub_self]
  let c : ℕ → ℝ := Nat.rec t (fun _ ck ↦ ck + η * ck ^ 3)
  have hc_ge : ∀ k : ℕ, t ≤ c k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk_pos : 0 < c k := lt_of_lt_of_le ht_pos ih
      change t ≤ c k + η * c k ^ 3
      linarith [mul_pos hη (pow_pos hk_pos 3)]
  have hiter : ∀ k : ℕ, (gdStep L η)^[k] η₀ = c k • EuclideanSpace.single lB 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_rule]
  have hstep1 : ‖η₀‖ < ‖gdStep L η η₀‖ := by
    rw [show gdStep L η η₀ = (t + η * t ^ 3) • EuclideanSpace.single lB 1 from hstep_rule t,
      hη₀_norm, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (add_pos ht_pos (mul_pos hη (pow_pos ht_pos 3)))]
    linarith [mul_pos hη (pow_pos ht_pos 3)]
  refine ⟨η₀, hη₀_mem, hη₀_ne, hstep1, fun htend ↦ ?_⟩
  have hnorm_tend := htend.norm
  rw [norm_zero] at hnorm_tend
  have hge_t : ∀ k : ℕ, t ≤ ‖(gdStep L η)^[k] η₀‖ := fun k ↦ by
    rw [hiter k, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le ht_pos (hc_ge k))]
    exact hc_ge k
  have ht_le0 : t ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_tend hge_t
  linarith

/-- Failure of the quantitative converse: for `flatTanhParams M` with `zeroLoss1D`,
`J_f \equiv 0`, `\kappa(K_\theta^{(1)}) = 1`, and `H_\theta \equiv 0` hold with `M`-independent
constants while `\mathfrak{S}(f_{\theta_M}; \mu, \nu) \ge M / \cosh(1)^2 \to \infty`. -/
theorem thm_unified_matrix_stability_converse_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    (∀ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      inputJacobian tanh1DSpec (flatTanhParams M) x = 0) ∧
    (∀ M : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 1),
      lossHessian tanh1DSpec (flatTanhParams M) zeroLoss1D x y = 0) ∧
    (∀ M : ℝ, (ntkGram tanh1DSpec (flatTanhParams M) xs).PosDef ∧
      ntkCondNumber tanh1DSpec (flatTanhParams M) xs = 1) ∧
    (∀ M : ℝ, 1 ≤ M →
      globalStabilityIndexENN tanh1DSpec (flatTanhParams M) zeroLoss1D xs μ ν < ⊤ ∧
      M / Real.cosh 1 ^ 2 ≤
        globalStabilityIndex tanh1DSpec (flatTanhParams M) zeroLoss1D xs μ ν) ∧
    Tendsto (fun M : ℝ ↦
        globalStabilityIndex tanh1DSpec (flatTanhParams M) zeroLoss1D xs μ ν)
      atTop atTop := by
  intro μ ν xs
  have : SFinite ν := by dsimp [ν]; infer_instance
  have hJ : ∀ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      inputJacobian tanh1DSpec (flatTanhParams M) x = 0 := fun M x ↦ by
    rw [inputJacobian_eq_productJacobian_of_differentiableAt _ _ _
      (fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt), productJacobian_succ]
    ext i j; fin_cases i; fin_cases j
    change ((flatTanhParams M 1).1 * (layerDerivDiag tanh1DSpec (flatTanhParams M) x 0 *
      (flatTanhParams M 0).1 *
        prefixProductJacobian tanh1DSpec (flatTanhParams M) x (Fin.castSucc 0))) 0 0 = 0
    rw [Fin.castSucc_zero, prefixProductJacobian_zero, Matrix.mul_one]
    simp [flatTanhParams, Matrix.mul_apply]
  have hH : ∀ M : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 1),
      lossHessian tanh1DSpec (flatTanhParams M) zeroLoss1D x y = 0 := fun M x y ↦ by
    have hex : exampleLossParam tanh1DSpec zeroLoss1D x y = fun _ ↦ 0 := rfl
    have hg : gradient (fun _ : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦ (0 : ℝ)) = 0 :=
      funext fun x ↦ gradient_const x (0 : ℝ)
    ext p q; rw [lossHessian_apply, hex, hg, fderiv_zero]; simp
  let π := fun p ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : tanh1DSpec.ParameterIndex ↦ ℝ) p
  have hgrad0 : ∀ M : ℝ, HasFDerivAt
      (fun η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦
        mlpEuclidean tanh1DSpec (toParameters tanh1DSpec η) 0 0)
      ((M / Real.cosh 1 ^ 2) • π fB1 + Real.tanh 1 • π fW2 + π fB2)
      (ofParameters tanh1DSpec (flatTanhParams M)) := fun M ↦ by
    let η₀ := ofParameters tanh1DSpec (flatTanhParams M)
    have hη₀ : η₀ fW1 = 0 ∧ η₀ fB1 = 1 ∧ η₀ fW2 = M ∧ η₀ fB2 = 0 := by
      simp [η₀, flatTanhParams]
    have hu : HasFDerivAt (fun η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦
        η fW1 * (0 : EuclideanSpace ℝ (Fin 1)) 0 + η fB1) (π fB1) η₀ :=
      (((π fW1).hasFDerivAt.mul_const _).add (π fB1).hasFDerivAt).congr_fderiv
        (by ext v; simp)
    have htanh : HasFDerivAt (fun η : EuclideanSpace ℝ tanh1DSpec.ParameterIndex ↦
        Real.tanh (η fW1 * (0 : EuclideanSpace ℝ (Fin 1)) 0 + η fB1))
        ((1 / Real.cosh 1 ^ 2) • π fB1) η₀ := by
      have h1 := (Real.hasDerivAt_tanh
        (η₀ fW1 * (0 : EuclideanSpace ℝ (Fin 1)) 0 + η₀ fB1)).comp_hasFDerivAt η₀ hu
      rw [hη₀.1, zero_mul, zero_add, hη₀.2.1] at h1
      exact h1
    have hmul := ((π fW2).hasFDerivAt (x := η₀)).mul htanh
    simp only [π, PiLp.proj_apply, hη₀.2.2.1, hη₀.1, zero_mul, zero_add, hη₀.2.1] at hmul
    refine ((hmul.add (π fB2).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ mlpEuclidean_flatTanh_toParameters η 0)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, π, PiLp.proj_apply]; ring
  have hpj_entry : ∀ M : ℝ,
      paramJacobian tanh1DSpec (flatTanhParams M) 0 0 fB1 = M / Real.cosh 1 ^ 2 ∧
      paramJacobian tanh1DSpec (flatTanhParams M) 0 0 fW2 = Real.tanh 1 ∧
      paramJacobian tanh1DSpec (flatTanhParams M) 0 0 fB2 = 1 ∧
      paramJacobian tanh1DSpec (flatTanhParams M) 0 0 fW1 = 0 := fun M ↦ by
    have hd := (contDiff_mlpEuclidean_param tanh1DSpec (n := 1)
      (fun _ ↦ Real.contDiff_tanh) 0).differentiable one_ne_zero
      (ofParameters tanh1DSpec (flatTanhParams M))
    have hdisj : fW1 ≠ fB1 ∧ fW1 ≠ fW2 ∧ fW1 ≠ fB2 ∧ fB1 ≠ fW2 ∧ fB1 ≠ fB2 ∧ fW2 ≠ fB2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [paramJacobian_apply_eq_fderiv_coord' _ _ _ _ hd, (hgrad0 M).fderiv]
      simp [π, PiLp.proj_apply, hdisj, hdisj.1.symm, hdisj.2.1.symm,
        hdisj.2.2.1.symm, hdisj.2.2.2.1.symm, hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.symm]
  have hntk : ∀ M : ℝ, (ntkGram tanh1DSpec (flatTanhParams M) xs).PosDef ∧
      ntkCondNumber tanh1DSpec (flatTanhParams M) xs = 1 := fun M ↦ by
    have h00 : ntkGram tanh1DSpec (flatTanhParams M) xs 0 0 =
        (M / Real.cosh 1 ^ 2) ^ 2 + Real.tanh 1 ^ 2 + 1 := by
      rw [ntkGram_apply, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        xs, Matrix.cons_val_zero, sum_flatTanh_params, hpj_entry M]
      ring
    have h00_pos : 0 < ntkGram tanh1DSpec (flatTanhParams M) xs 0 0 := by rw [h00]; positivity
    have hpd : (ntkGram tanh1DSpec (flatTanhParams M) xs).PosDef := by
      refine ⟨ntkGram_isHermitian _ _ _, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
      have hsum_v : (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * ntkGram tanh1DSpec (flatTanhParams M) xs i j * xj) =
          ∑ i : Fin 1, ∑ j : Fin 1,
            star (v i) * ntkGram tanh1DSpec (flatTanhParams M) xs i j * v j := by
        rw [Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
        exact Finset.sum_congr rfl fun i _ ↦
          Finsupp.sum_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
      rw [hsum_v]
      simp only [Fin.sum_univ_one, star_trivial]
      rw [show v 0 * ntkGram tanh1DSpec (flatTanhParams M) xs 0 0 * v 0 =
        ntkGram tanh1DSpec (flatTanhParams M) xs 0 0 * v 0 ^ 2 by ring]
      exact mul_pos h00_pos (sq_pos_of_ne_zero hv0)
    have hH_ntk := ntkGram_isHermitian tanh1DSpec (flatTanhParams M) xs
    have hcond : ntkCondNumber tanh1DSpec (flatTanhParams M) xs = 1 := by
      have h0 : hH_ntk.eigenvalues₀ ⟨0, by simp⟩ =
          ntkGram tanh1DSpec (flatTanhParams M) xs 0 0 := by
        have hdet := hH_ntk.det_eq_prod_eigenvalues
        simp only [Fin.prod_univ_one, RCLike.ofReal_real_eq_id, id_eq, Matrix.det_fin_one] at hdet
        dsimp only [Matrix.IsHermitian.eigenvalues] at hdet
        have hsub : ∀ a b : Fin (Fintype.card (Fin 1)), a = b := fun a b ↦
          Fin.ext (by have := a.2; have := b.2; simp at *; omega)
        rw [hsub ((Fintype.equivOfCardEq _).symm 0) ⟨0, by simp⟩] at hdet
        exact hdet.symm
      simp only [ntkCondNumber_def, Fintype.card_fin, Nat.reduceSub, Nat.zero_lt_one, h0, h00_pos,
        ↓reduceIte, ↓reduceDIte, div_self h00_pos.ne']
    exact ⟨hpd, hcond⟩
  have hS : ∀ M : ℝ, 1 ≤ M →
      globalStabilityIndexENN tanh1DSpec (flatTanhParams M) zeroLoss1D xs μ ν < ⊤ ∧
      M / Real.cosh 1 ^ 2 ≤
        globalStabilityIndex tanh1DSpec (flatTanhParams M) zeroLoss1D xs μ ν := fun M hM ↦ by
    have hsupp_sub : (μ.prod ν).support ⊆ ({0} : Set _) ×ˢ ({0} : Set _) := by
      simp [μ, ν, support_prod_eq_of_sfinite]
    have hfin := (globalStabilityIndex_le_of_pointwise' tanh1DSpec (flatTanhParams M) zeroLoss1D xs
      hsupp_sub
      (le_max_left 0 (pointwiseStabilityScale tanh1DSpec (flatTanhParams M) zeroLoss1D xs 0 0))
      fun x y hxy ↦ by
        have hx0 : x = 0 := by simpa using hxy.1
        have hy0 : y = 0 := by simpa using hxy.2
        subst hx0 hy0; exact le_max_right _ _).1
    have hmem :
        ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈ (μ.prod ν).support := by
      simp [μ, ν, support_prod_eq_of_sfinite]
    have hp := paramJacobian_norm_le_globalStabilityIndex tanh1DSpec (flatTanhParams M)
      zeroLoss1D xs hfin hmem
    have hge := l2_opNorm_fin_one_row_ge' (paramJacobian tanh1DSpec (flatTanhParams M) 0) fB1
    rw [(hpj_entry M).1, abs_of_nonneg (by positivity)] at hge
    exact ⟨hfin, hge.trans hp⟩
  refine ⟨hJ, hH, hntk, hS, tendsto_atTop.mpr fun B ↦ ?_⟩
  let M₀ : ℝ := max 1 (B * Real.cosh 1 ^ 2)
  refine eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hMB : B * Real.cosh 1 ^ 2 ≤ M := (le_max_right _ _).trans hM
  have hdiv : B ≤ M / Real.cosh 1 ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos 1))).mpr hMB
  exact hdiv.trans (hS M hM1).2

/-! ### 3. Spectral entropy sensitivity counterexamples -/

/-- Scaled linear parameters `W₁ = [[c]], b₁ = 0` for `linSpec1`. -/
noncomputable def scaledLinParams (c : ℝ) : linSpec1.Parameters :=
  fun _ ↦ (Matrix.of fun _ _ ↦ c, 0)

/-- Counterexample to Eq. `(5.1)` (`\eqref{eq:entropy-sensitivity}`) with dimension-only constant
`K`: scaling `f_c(x) = c x` keeps `H_{\mathrm{nuc}}(J_{f_c}(0)) = 0` fixed while
`\mathbb{E}_\delta \|f_c(\delta) - f_c(0)\|_2^2 = c^2 \varepsilon^2 \to \infty`. -/
theorem thm_entropy_missing_jacobian_norm_counterexample :
    ∀ K : ℝ, ∃ c : ℝ, 0 < c ∧
      IsProbabilityMeasure (symmDiracPerturb 1) ∧
      IsIsotropicSecondMoment (symmDiracPerturb 1) 1 ∧
      (inputJacobian linSpec1 (scaledLinParams c) 0).nuclearSpectralEntropy = 0 ∧
      K * (1 : ℝ) ^ 2 *
          Real.exp (inputJacobian linSpec1 (scaledLinParams c) 0).nuclearSpectralEntropy <
        ∫ δ, ‖mlpEuclidean linSpec1 (scaledLinParams c) (0 + δ) -
          mlpEuclidean linSpec1 (scaledLinParams c) 0‖ ^ 2 ∂(symmDiracPerturb 1) := by
  intro K
  let c : ℝ := Real.sqrt (|K| + 1) + 1
  have hc : 0 < c := by positivity
  have hJ_eq : inputJacobian linSpec1 (scaledLinParams c) 0 = Matrix.of fun _ _ ↦ c := by
    rw [inputJacobian_eq_productJacobian_of_differentiableAt _ _ _
      (fun _ _ _ ↦ differentiableAt_id), productJacobian_depth_one]
    rfl
  have hH0 : (inputJacobian linSpec1 (scaledLinParams c) 0).nuclearSpectralEntropy = 0 :=
    (Matrix.nuclearSpectralEntropy_eq_zero_iff _).mpr
      (le_trans (Matrix.rank_le_card_height _) (by simp))
  have hiso : IsIsotropicSecondMoment (symmDiracPerturb 1) 1 := by
    intro i j; fin_cases i; fin_cases j
    refine ⟨?_, ?_⟩
    · convert Integrable.smul_measure (c := (1 / 2 : ℝ≥0∞))
        (f := fun δ : EuclideanSpace ℝ (Fin 1) ↦ δ 0 * δ 0)
        (Integrable.add_measure
          (integrable_dirac (a := WithLp.toLp 2 ![1]) eNorm_lt_top)
          (integrable_dirac (a := WithLp.toLp 2 ![-1]) eNorm_lt_top)) (hc := by simp)
      simp only [symmDiracPerturb, smul_add]
    · simp_rw [← sq]
      have hm := (symmDiracPerturb_moments 1 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)).2.1
      simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (sq_nonneg _)] using hm
  have hint_eq :
      ∫ δ, ‖mlpEuclidean linSpec1 (scaledLinParams c) (0 + δ) -
        mlpEuclidean linSpec1 (scaledLinParams c) 0‖ ^ 2 ∂(symmDiracPerturb 1) = c ^ 2 := by
    have hsub : ∀ δ : EuclideanSpace ℝ (Fin 1),
        ‖mlpEuclidean linSpec1 (scaledLinParams c) (0 + δ) -
          mlpEuclidean linSpec1 (scaledLinParams c) 0‖ ^ 2 =
        ‖(Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ c).toEuclideanLin δ‖ ^ 2 := fun δ ↦ by
      congr 2; ext i; fin_cases i
      simp [mlpEuclidean_depth_one, scaledLinParams, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    simp_rw [hsub]
    rw [integral_mulVec_sq_norm_eq _ hiso,
      ← Matrix.sum_sq_singularValuesFin_eq_frobenius_norm_sq,
      Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq]
    simp
  refine ⟨c, hc, symmDiracPerturb_isProbabilityMeasure 1, hiso, hH0, ?_⟩
  rw [hH0, Real.exp_zero, one_pow, mul_one, mul_one, hint_eq]
  have hsq : |K| + 1 ≤ c ^ 2 := by
    have h0 := Real.sq_sqrt (by positivity : 0 ≤ |K| + 1)
    nlinarith [Real.sqrt_nonneg (|K| + 1)]
  linarith [le_abs_self K]

private lemma fin_sum_of_card_one
    (f : Fin (min (Fintype.card (Fin 1)) (Fintype.card (Fin 1))) → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

/-- Counterexample to the exact linearized variance identity in Appendix A.2 (`\eqref{app:proofs}`):
for `tanh1DSpec` with unit weights at `x = 0` and `\varepsilon > 0`,
`\mathbb{E}_\delta \|f(\delta) - f(0)\|_2^2 = \tanh(\varepsilon)^2 < \varepsilon^2`. -/
theorem thm_entropy_nonlinear_remainder_counterexample {ε : ℝ} (hε : 0 < ε) :
    let θ : tanh1DSpec.Parameters := fun _ ↦ (1, 0)
    (productJacobian tanh1DSpec θ 0).singularValuesFin ⟨0, by decide⟩ = 1 ∧
    ∫ δ, ‖mlpEuclidean tanh1DSpec θ (0 + δ) - mlpEuclidean tanh1DSpec θ 0‖ ^ 2
        ∂(symmDiracPerturb ε) = Real.tanh ε ^ 2 ∧
    ∫ δ, ‖mlpEuclidean tanh1DSpec θ (0 + δ) - mlpEuclidean tanh1DSpec θ 0‖ ^ 2
        ∂(symmDiracPerturb ε) <
      ε ^ 2 * (∑ i, (productJacobian tanh1DSpec θ 0).singularValuesFin i ^ 2) / 1 := by
  intro θ
  have hP : productJacobian tanh1DSpec θ 0 = 1 := by
    calc productJacobian tanh1DSpec θ 0
        = (θ (Fin.last 1)).1 * prefixProductJacobian tanh1DSpec θ 0 (0 : Fin 2).succ :=
          productJacobian_succ tanh1DSpec θ 0
      _ = (θ (Fin.last 1)).1 *
            (layerDerivDiag tanh1DSpec θ 0 (0 : Fin 2) * (θ (0 : Fin 2)).1) := by
          rw [prefixProductJacobian_succ, Fin.castSucc_zero, prefixProductJacobian_zero,
            Matrix.mul_one]
      _ = 1 := by
          ext i j; fin_cases i; fin_cases j
          simp only [θ, Matrix.mul_apply, layerDerivDiag_apply, Fin.sum_univ_one,
            Fin.reduceLast, Fin.succ_one_eq_two, Fin.isValue, Fin.castSucc_one,
            Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.zero_eta, Matrix.one_apply_eq, one_mul,
            mul_one]
          rw [show tanh1DSpec.layerActivation 0 = Real.tanh from
            MLPSpec.layerActivation_of_lt tanh1DSpec 0 (by decide), Real.deriv_tanh]
          simp
  have hsv : (productJacobian tanh1DSpec θ 0).singularValuesFin ⟨0, by decide⟩ = 1 := by
    have h1 := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![(1 : ℝ)]
      (fun i ↦ by fin_cases i; exact zero_le_one) (fun i j _ ↦ by fin_cases i; fin_cases j; simp)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have hdiag : (Matrix.diagonal fun i : Fin 1 ↦ ![(1 : ℝ)] i) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag] at h1
    have h1_0 : (1 : Matrix (Fin 1) (Fin 1) ℝ).singularValuesFin ⟨0, by decide⟩ = 1 := by
      have := congrFun h1 ⟨0, by simp⟩
      simpa using this
    exact (congrFun (congrArg Matrix.singularValuesFin hP) ⟨0, by decide⟩).trans h1_0
  have hint_eq :
      ∫ δ, ‖mlpEuclidean tanh1DSpec θ (0 + δ) - mlpEuclidean tanh1DSpec θ 0‖ ^ 2
        ∂(symmDiracPerturb ε) = Real.tanh ε ^ 2 := by
    have hf : ∀ δ : EuclideanSpace ℝ (Fin 1),
        mlpEuclidean tanh1DSpec θ δ 0 = Real.tanh (δ 0) := fun δ ↦ by
      have h := mlpEuclidean_flatTanh_toParameters (ofParameters tanh1DSpec θ) δ
      rw [toParameters_ofParameters] at h; simpa [θ] using h
    have hf0 : mlpEuclidean tanh1DSpec θ 0 0 = 0 := by rw [hf 0]; simp
    have hsub : ∀ δ : EuclideanSpace ℝ (Fin 1),
        ‖mlpEuclidean tanh1DSpec θ (0 + δ) - mlpEuclidean tanh1DSpec θ 0‖ ^ 2 =
          Real.tanh (δ 0) ^ 2 := fun δ ↦ by
      rw [zero_add, PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, hf δ, hf0, sub_zero,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
    simp_rw [hsub]
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![ε])
    let μ₂ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![-ε])
    change ∫ δ, Real.tanh (δ 0) ^ 2 ∂(μ₁ + μ₂) = _
    rw [integral_add_measure (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))
      (Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by simp))]
    simp only [integral_smul_measure, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hcont : Continuous (fun δ : EuclideanSpace ℝ (Fin 1) ↦ Real.tanh (δ 0) ^ 2) :=
      (Real.continuous_tanh.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).pow 2
    rw [integral_dirac' (hfm := hcont.stronglyMeasurable),
      integral_dirac' (hfm := hcont.stronglyMeasurable)]
    simp [Real.tanh_neg]; ring
  have htanh_lt : Real.tanh ε < ε := by
    have hderiv_lt : ∀ t ∈ Set.Ioo (0 : ℝ) ε, deriv Real.tanh t < 1 := fun t ht ↦ by
      rw [Real.deriv_tanh, one_div, inv_lt_one_iff₀]
      right
      have hcosh_gt : 1 < Real.cosh t := by
        have h1 : Real.cosh 0 < Real.cosh t :=
          Real.cosh_strictMonoOn (by norm_num) ht.1.le ht.1
        simpa using h1
      nlinarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope Real.tanh hε
      Real.continuous_tanh.continuousOn
      (fun t _ ↦ (Real.hasDerivAt_tanh t).differentiableAt.differentiableWithinAt)
    simp only [Real.tanh_zero, sub_zero] at hc_eq
    rw [eq_div_iff hε.ne'] at hc_eq
    have hd := hderiv_lt c hc_mem
    nlinarith
  have htanh_pos : 0 < Real.tanh ε := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hε) (Real.cosh_pos ε)
  refine ⟨hsv, hint_eq, ?_⟩
  rw [hint_eq, fin_sum_of_card_one, hsv, one_pow, mul_one, div_one]
  exact sq_lt_sq.mpr (by rw [abs_of_pos htanh_pos, abs_of_pos hε]; exact htanh_lt)

private lemma fin_sum_of_card_three
    (f : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

/-- Counterexample to the reversed Jensen direction in Appendix A.2: for
`M = \mathrm{diag}(2, 1, 1)`,
`\exp(-H_{\mathrm{nuc}}(M)) < \sum_k p_k^{\mathrm{nuc}}(M)^2 = 3/8`. -/
theorem thm_entropy_jensen_gap_counterexample :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, (1 : ℝ)]
    (∑ i, M.nuclearSpectralWeights i ^ 2) = 3 / 8 ∧
    Real.exp (-M.nuclearSpectralEntropy) < ∑ i, M.nuclearSpectralWeights i ^ 2 := by
  intro M
  have hsv : ∀ i, M.singularValuesFin i = ![2, 1, (1 : ℝ)] ⟨i.1, i.2⟩ := by
    have h := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![2, 1, (1 : ℝ)]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    intro i; exact congrFun h i
  have hsum_sv : ∑ j, M.singularValuesFin j = 4 := by
    rw [fin_sum_of_card_three]; simp only [hsv]; dsimp; norm_num
  have hw : ∀ i, M.nuclearSpectralWeights i = ![1 / 2, 1 / 4, (1 / 4 : ℝ)] ⟨i.1, i.2⟩ := by
    intro i; rw [Matrix.nuclearSpectralWeights_apply, hsum_sv, hsv]
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · simp; norm_num
    · simp
    · simp
    · exact absurd hi (by simp)
  have hsq_sum : (∑ i, M.nuclearSpectralWeights i ^ 2) = 3 / 8 := by
    rw [fin_sum_of_card_three]; simp only [hw]; dsimp; norm_num
  have hH : M.nuclearSpectralEntropy = (3 / 2 : ℝ) * Real.log 2 := by
    rw [Matrix.nuclearSpectralEntropy_def, fin_sum_of_card_three]
    simp only [hw, Real.negMulLog]; dsimp; norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_div one_ne_zero (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨hsq_sum, ?_⟩
  rw [hsq_sum, hH]
  have hpow : Real.exp (-((3 / 2 : ℝ) * Real.log 2)) ^ 2 < (3 / 8 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * -((3 / 2 : ℝ) * Real.log 2) =
      (3 : ℕ) * (-Real.log 2) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact lt_of_abs_lt ((sq_lt_sq.mp hpow).trans_eq (abs_of_pos (by norm_num)))

/-! ### 4. NTK spectral entropy amplification counterexamples -/

/-- Counterexample to the global convexity claim in Appendix A.4:
at `t = 1` and fixed trace `4`, `K_1 = \mathrm{diag}(2, 2)` is majorized by
`K_2 = \mathrm{diag}(4, 0)` and has strictly higher nuclear spectral entropy, yet strictly larger
trace amplification `\sum_k (1 - e^{-\lambda_k t})^2`. -/
theorem cor_ntk_entropy_trace_amplification_counterexample :
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (2 : ℝ)]
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, (0 : ℝ)]
    ∃ (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef),
      K₁.trace = K₂.trace ∧
      TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀ ∧
      K₂.nuclearSpectralEntropy < K₁.nuclearSpectralEntropy ∧
      ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₂.isHermitian.eigenvalues k)) ^ 2 <
        ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₁.isHermitian.eigenvalues k)) ^ 2 := by
  intro K₁ K₂
  have hK₁ : K₁.PosSemidef := posSemidef_diagonal_of_nonneg' fun i ↦ by fin_cases i <;> norm_num
  have hK₂ : K₂.PosSemidef := posSemidef_diagonal_of_nonneg' fun i ↦ by fin_cases i <;> norm_num
  have htr : K₁.trace = K₂.trace := by simp [K₁, K₂, Matrix.trace, Fin.sum_univ_two]; norm_num
  have heig₁ : ∀ i : Fin (Fintype.card (Fin 2)),
      hK₁.isHermitian.eigenvalues₀ i = ![2, (2 : ℝ)] (finCongr (Fintype.card_fin 2) i) :=
    eigenvalues₀_diagonal_of_nonneg_antitone ![2, (2 : ℝ)]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have heig₂ : ∀ i : Fin (Fintype.card (Fin 2)),
      hK₂.isHermitian.eigenvalues₀ i = ![4, (0 : ℝ)] (finCongr (Fintype.card_fin 2) i) :=
    eigenvalues₀_diagonal_of_nonneg_antitone ![4, (0 : ℝ)]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have hsum_eig : ∑ i, hK₁.isHermitian.eigenvalues₀ i = ∑ i, hK₂.isHermitian.eigenvalues₀ i := by
    simp only [heig₁, heig₂]
    rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _ ![2, (2 : ℝ)] (fun _ ↦ rfl),
      Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _ ![4, (0 : ℝ)] (fun _ ↦ rfl)]
    simp [Fin.sum_univ_two]; norm_num
  have hmaj : TauCeti.MajorizedBy hK₁.isHermitian.eigenvalues₀ hK₂.isHermitian.eigenvalues₀ := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_iff_forall_fin]
    refine ⟨fun k ↦ ?_, hsum_eig⟩
    rw [TauCeti.decSort_eq_self_of_antitone hK₁.isHermitian.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone hK₂.isHermitian.eigenvalues₀_antitone]
    rcases k with ⟨_ | _ | _, hk⟩
    · have hIic : Finset.Iic (⟨0, hk⟩ : Fin (Fintype.card (Fin 2))) = {⟨0, hk⟩} := by
        ext ⟨j, hj⟩; simp
      rw [hIic, Finset.sum_singleton, Finset.sum_singleton, heig₁, heig₂]
      dsimp; norm_num
    · have hIic : Finset.Iic (⟨1, hk⟩ : Fin (Fintype.card (Fin 2))) = Finset.univ := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_Iic, Fin.mk_le_mk, Finset.mem_univ, iff_true]
        exact Nat.le_of_lt_succ hj
      rw [hIic]; exact hsum_eig.le
    · simp at hk
  have hH₂ : K₂.nuclearSpectralEntropy = 0 := (Matrix.nuclearSpectralEntropy_eq_zero_iff K₂).mpr
    (by rw [show K₂ = Matrix.vecMulVec ![4, (0 : ℝ)] ![1, (0 : ℝ)] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [K₂, Matrix.vecMulVec]]
        exact Matrix.rank_vecMulVec_le _ _)
  have hH₁_pos : 0 < K₁.nuclearSpectralEntropy := by
    refine (Matrix.nuclearSpectralEntropy_nonneg K₁).lt_of_ne' fun h0 ↦ ?_
    have hr := (Matrix.nuclearSpectralEntropy_eq_zero_iff K₁).mp h0
    have hsv := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![2, (2 : ℝ)]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have hrank2 : K₁.rank = 2 := by
      rw [K₁.rank_eq_card_pos_singularValuesFin, show (Finset.univ.filter fun i :
          Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
            0 < K₁.singularValuesFin i) = Finset.univ by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hi_eq := congrFun hsv idx
        rcases idx with ⟨_ | _ | _, hi⟩
        · simp at hi_eq ⊢; linarith
        · simp at hi_eq ⊢; linarith
        · simp at hi, Finset.card_fin]; simp
    omega
  refine ⟨hK₁, hK₂, htr, hmaj, by rwa [hH₂], ?_⟩
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (Fintype.equivOfCardEq (Fintype.card_fin 2)).symm
  have hsum₂ : ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₂.isHermitian.eigenvalues k)) ^ 2 =
      (1 - Real.exp (-4)) ^ 2 := by
    change ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₂.isHermitian.eigenvalues₀ (e k))) ^ 2 = _
    rw [Fintype.sum_equiv e _
      (fun i ↦ (1 - Real.exp (-(1 : ℝ) * hK₂.isHermitian.eigenvalues₀ i)) ^ 2) (fun _ ↦ rfl)]
    simp only [heig₂]
    rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _
      (fun j ↦ (1 - Real.exp (-(1 : ℝ) * ![4, (0 : ℝ)] j)) ^ 2) (fun _ ↦ rfl),
      Fin.sum_univ_two]
    simp
  have hsum₁ : ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₁.isHermitian.eigenvalues k)) ^ 2 =
      2 * (1 - Real.exp (-2)) ^ 2 := by
    change ∑ k : Fin 2, (1 - Real.exp (-(1 : ℝ) * hK₁.isHermitian.eigenvalues₀ (e k))) ^ 2 = _
    rw [Fintype.sum_equiv e _
      (fun i ↦ (1 - Real.exp (-(1 : ℝ) * hK₁.isHermitian.eigenvalues₀ i)) ^ 2) (fun _ ↦ rfl)]
    simp only [heig₁]
    rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _
      (fun j ↦ (1 - Real.exp (-(1 : ℝ) * ![2, (2 : ℝ)] j)) ^ 2) (fun _ ↦ rfl),
      Fin.sum_univ_two]
    simp; ring
  rw [hsum₂, hsum₁]
  let x : ℝ := Real.exp (-2)
  have hx_pos : 0 < x := Real.exp_pos (-2)
  have hx_lt : x < 1 / 3 := by
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); norm_num at h; exact h
    rw [show x = (Real.exp 2)⁻¹ by simp [x, Real.exp_neg], one_div]
    exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3) hexp2
  have h4_eq : Real.exp (-4) = x ^ 2 := by
    rw [show (-4 : ℝ) = (-2) + (-2) by norm_num, Real.exp_add]; ring
  rw [h4_eq]
  have hfac : (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 := by ring
  rw [hfac]
  have h1x_pos : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith)
  have h1px_lt : (1 + x) ^ 2 < 2 := by nlinarith
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- Counterexample to Corollary 5.3 without majorization: at fixed
trace `5` and `t = 1`, `K_2 = \mathrm{diag}(5/2, 5/2, 0)` has strictly lower nuclear spectral
entropy than `K_1 = \mathrm{diag}(3, 1, 1)` yet strictly smaller worst-case label amplification
`(1 - e^{-\|K\|})^2`. -/
theorem cor_ntk_entropy_worst_case_amplification_counterexample :
    let K₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 1, (1 : ℝ)]
    let K₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5 / 2, 5 / 2, (0 : ℝ)]
    ∃ (_hK₁ : K₁.PosSemidef) (_hK₂ : K₂.PosSemidef),
      K₁.trace = K₂.trace ∧
      K₂.nuclearSpectralEntropy < K₁.nuclearSpectralEntropy ∧
      (1 - Real.exp (-(1 : ℝ) * ‖K₂‖)) ^ 2 < (1 - Real.exp (-(1 : ℝ) * ‖K₁‖)) ^ 2 := by
  intro K₁ K₂
  have hK₁ : K₁.PosSemidef :=
    posSemidef_diagonal_of_nonneg' fun i ↦ by fin_cases i <;> dsimp <;> norm_num
  have hK₂ : K₂.PosSemidef :=
    posSemidef_diagonal_of_nonneg' fun i ↦ by fin_cases i <;> dsimp <;> norm_num
  have htr : K₁.trace = K₂.trace := by simp [K₁, K₂, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hsv₁ : ∀ i, K₁.singularValuesFin i = ![3, 1, (1 : ℝ)] ⟨i.1, i.2⟩ := by
    have h := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![3, 1, (1 : ℝ)]
      (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    intro i; exact congrFun h i
  have hsv₂ : ∀ i, K₂.singularValuesFin i = ![5 / 2, 5 / 2, (0 : ℝ)] ⟨i.1, i.2⟩ := by
    have h := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![5 / 2, 5 / 2, (0 : ℝ)]
      (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)
    intro i; exact congrFun h i
  have hH₂ : K₂.nuclearSpectralEntropy = Real.log 2 := by
    have hsum : ∑ j, K₂.singularValuesFin j = 5 := by
      rw [fin_sum_of_card_three]; simp only [hsv₂]; dsimp; norm_num
    have hw : ∀ i, K₂.nuclearSpectralWeights i = ![1 / 2, 1 / 2, (0 : ℝ)] ⟨i.1, i.2⟩ := by
      intro i; rw [Matrix.nuclearSpectralWeights_apply, hsum, hsv₂]
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · simp; norm_num
      · simp; norm_num
      · simp
      · exact absurd hi (by simp)
    rw [Matrix.nuclearSpectralEntropy_def, fin_sum_of_card_three]
    simp only [hw, Real.negMulLog]; dsimp; norm_num
    rw [one_div, Real.log_inv]; ring
  have hH₁ : K₁.nuclearSpectralEntropy = Real.log 5 - (3 / 5 : ℝ) * Real.log 3 := by
    have hsum : ∑ j, K₁.singularValuesFin j = 5 := by
      rw [fin_sum_of_card_three]; simp only [hsv₁]; dsimp; norm_num
    have hw : ∀ i, K₁.nuclearSpectralWeights i = ![3 / 5, 1 / 5, (1 / 5 : ℝ)] ⟨i.1, i.2⟩ := by
      intro i; rw [Matrix.nuclearSpectralWeights_apply, hsum, hsv₁]
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · simp
      · simp
      · simp
      · exact absurd hi (by simp)
    rw [Matrix.nuclearSpectralEntropy_def, fin_sum_of_card_three]
    simp only [hw, Real.negMulLog]; dsimp; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), one_div, Real.log_inv]; ring
  have hH_lt : K₂.nuclearSpectralEntropy < K₁.nuclearSpectralEntropy := by
    rw [hH₂, hH₁]
    have hlog : Real.log (2 ^ 5) < Real.log (5 ^ 5 / 3 ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hnorm₁ : ‖K₁‖ = 3 := by
    rw [← Matrix.singularValuesFin_zero_eq_l2_opNorm (by decide) K₁, hsv₁]; rfl
  have hnorm₂ : ‖K₂‖ = 5 / 2 := by
    rw [← Matrix.singularValuesFin_zero_eq_l2_opNorm (by decide) K₂, hsv₂]; rfl
  refine ⟨hK₁, hK₂, htr, hH_lt, ?_⟩
  rw [hnorm₁, hnorm₂]
  have hexp_lt : Real.exp (-(1 : ℝ) * 3) < Real.exp (-(1 : ℝ) * (5 / 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp_le1 : Real.exp (-(1 : ℝ) * (5 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact pow_lt_pow_left₀ (sub_lt_sub_left hexp_lt 1) (sub_nonneg.mpr hexp_le1) two_ne_zero

/-! ### 5. Attribution condition number majorization inversion -/

/-- Counterexample to Proposition (Entropy-anisotropy trade-off) in Section 5.4: for fixed rank
`3` and trace `10`, `M_1 = \mathrm{diag}(4, 3, 3)` is majorized by `M_2 = \mathrm{diag}(5, 4, 1)`
and has strictly higher nuclear spectral entropy, yet strictly larger attribution condition number
`\kappa_{\mathrm{attr}}(M_1) = 4 / 3 > 5 / 4 = \kappa_{\mathrm{attr}}(M_2)`. -/
theorem prop_entropy_anisotropy_tradeoff_counterexample :
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 3, (3 : ℝ)]
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5, 4, (1 : ℝ)]
    M₁.rank = 3 ∧ M₂.rank = 3 ∧
    M₁.trace = 10 ∧ M₂.trace = 10 ∧
    TauCeti.MajorizedBy M₁.singularValuesFin M₂.singularValuesFin ∧
    M₂.nuclearSpectralEntropy < M₁.nuclearSpectralEntropy ∧
    matrixAttrCondNumber M₁ = 4 / 3 ∧ matrixAttrCondNumber M₂ = 5 / 4 ∧
    matrixAttrCondNumber M₂ < matrixAttrCondNumber M₁ := by
  intro M₁ M₂
  have hsv₁ : ∀ i, M₁.singularValuesFin i = ![4, 3, (3 : ℝ)] ⟨i.1, i.2⟩ := by
    have h := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![4, 3, (3 : ℝ)]
      (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)
    intro i; exact congrFun h i
  have hsv₂ : ∀ i, M₂.singularValuesFin i = ![5, 4, (1 : ℝ)] ⟨i.1, i.2⟩ := by
    have h := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![5, 4, (1 : ℝ)]
      (fun i ↦ by fin_cases i <;> dsimp <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)
    intro i; exact congrFun h i
  have hr₁ : M₁.rank = 3 := by
    rw [M₁.rank_eq_card_pos_singularValuesFin, show (Finset.univ.filter fun i :
        Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) ↦
          0 < M₁.singularValuesFin i) = Finset.univ by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hsv₁]
      rcases idx with ⟨_ | _ | _ | _, hi⟩
      · simp
      · simp
      · simp
      · exact absurd hi (by simp), Finset.card_fin]; simp
  have hr₂ : M₂.rank = 3 := by
    rw [M₂.rank_eq_card_pos_singularValuesFin, show (Finset.univ.filter fun i :
        Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) ↦
          0 < M₂.singularValuesFin i) = Finset.univ by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hsv₂]
      rcases idx with ⟨_ | _ | _ | _, hi⟩
      · simp
      · simp
      · simp
      · exact absurd hi (by simp), Finset.card_fin]; simp
  have htr₁ : M₁.trace = 10 := by simp [M₁, Matrix.trace, Fin.sum_univ_three]; norm_num
  have htr₂ : M₂.trace = 10 := by simp [M₂, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hsum_sv_eq : ∑ i, M₁.singularValuesFin i = ∑ i, M₂.singularValuesFin i := by
    rw [fin_sum_of_card_three, fin_sum_of_card_three]
    simp only [hsv₁, hsv₂]; dsimp; norm_num
  have hmaj : TauCeti.MajorizedBy M₁.singularValuesFin M₂.singularValuesFin := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_iff_forall_fin]
    refine ⟨fun k ↦ ?_, hsum_sv_eq⟩
    rw [TauCeti.decSort_eq_self_of_antitone M₁.singularValuesFin_antitone,
      TauCeti.decSort_eq_self_of_antitone M₂.singularValuesFin_antitone]
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · have hIic : Finset.Iic (⟨0, hk⟩ : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3)))) =
          {⟨0, hk⟩} := by ext ⟨j, hj⟩; simp
      rw [hIic, Finset.sum_singleton, Finset.sum_singleton, hsv₁, hsv₂]; dsimp; norm_num
    · have hIic : Finset.Iic (⟨1, hk⟩ : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3)))) =
          insert ⟨0, by omega⟩ {⟨1, hk⟩} := by ext ⟨j, hj⟩; simp; omega
      rw [hIic, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [hsv₁, hsv₂]; dsimp; norm_num
    · have hIic : Finset.Iic (⟨2, hk⟩ : Fin (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3)))) =
          Finset.univ := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_Iic, Fin.mk_le_mk, Finset.mem_univ, iff_true]
        exact Nat.le_of_lt_succ hj
      rw [hIic]; exact hsum_sv_eq.le
    · exact absurd hk (by simp)
  have hH_le : M₂.nuclearSpectralEntropy ≤ M₁.nuclearSpectralEntropy :=
    (prop_entropy_anisotropy_tradeoff hmaj).1
  have hH_ne : M₂.nuclearSpectralEntropy ≠ M₁.nuclearSpectralEntropy := by
    intro heq
    have hsum₁ : ∑ j, M₁.singularValuesFin j = 10 := by
      rw [fin_sum_of_card_three]; simp only [hsv₁]; dsimp; norm_num
    have hsum₂ : ∑ j, M₂.singularValuesFin j = 10 := by
      rw [fin_sum_of_card_three]; simp only [hsv₂]; dsimp; norm_num
    have hw₁ : ∀ i, M₁.nuclearSpectralWeights i = ![4 / 10, 3 / 10, (3 / 10 : ℝ)] ⟨i.1, i.2⟩ := by
      intro i; rw [Matrix.nuclearSpectralWeights_apply, hsum₁, hsv₁]
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · simp
      · simp
      · simp
      · exact absurd hi (by simp)
    have hw₂ : ∀ i, M₂.nuclearSpectralWeights i = ![5 / 10, 4 / 10, (1 / 10 : ℝ)] ⟨i.1, i.2⟩ := by
      intro i; rw [Matrix.nuclearSpectralWeights_apply, hsum₂, hsv₂]
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · simp
      · simp
      · simp
      · exact absurd hi (by simp)
    have h10 : 10 * M₁.nuclearSpectralEntropy = 10 * M₂.nuclearSpectralEntropy := by rw [heq]
    rw [Matrix.nuclearSpectralEntropy_def, Matrix.nuclearSpectralEntropy_def,
      fin_sum_of_card_three, fin_sum_of_card_three] at h10
    simp only [hw₁, hw₂, Real.negMulLog] at h10
    dsimp at h10; norm_num at h10
    have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog10] at h10
    have hlog_eq : Real.log (5 ^ 5) = Real.log (3 ^ 6) := by
      rw [Real.log_pow, Real.log_pow]; push_cast; linarith
    have hnum_eq : (5 : ℝ) ^ 5 = 3 ^ 6 :=
      (Real.log_injOn_pos (by norm_num) (by norm_num)) hlog_eq
    norm_num at hnum_eq
  have hmed₁ : medianFin M₁.singularValuesFin = 3 := by
    simp only [medianFin_antitone_eq M₁.singularValuesFin_antitone, hsv₁]; rfl
  have hmed₂ : medianFin M₂.singularValuesFin = 4 := by
    simp only [medianFin_antitone_eq M₂.singularValuesFin_antitone, hsv₂]; rfl
  have hc₁ : matrixAttrCondNumber M₁ = 4 / 3 := by
    rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M₁ (by decide), hmed₁, hsv₁]; rfl
  have hc₂ : matrixAttrCondNumber M₂ = 5 / 4 := by
    rw [matrixAttrCondNumber_eq_singularValuesFin_zero_div M₂ (by decide), hmed₂, hsv₂]; rfl
  refine ⟨hr₁, hr₂, htr₁, htr₂, hmaj, lt_of_le_of_ne hH_le hH_ne, hc₁, hc₂, ?_⟩
  rw [hc₁, hc₂]; norm_num

end Papers.arxiv_2602_01136
