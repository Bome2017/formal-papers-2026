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

public import PaperLib.Analysis.Matrix.SpectralEntropy
public import Papers.arxiv_2602_01136.SpectralErrata
public import Papers.arxiv_2602_01136.UnifiedStability

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Spectral Observables and Complete Joint Stability Witnesses

Paper-namespace recalls for normalized singular-value weights `p_k(A)`, spectral entropy
`H_S(A)` (Section 2 Eq. `(2.6)`), and top-`\alpha` spectral concentration `SC_A(\alpha)`
(Section 3 Definition 3.1 Eq. `(3.1)`) backed by `PaperLib.Analysis.Matrix.SpectralEntropy`,
together with end-to-end non-degenerate witnesses for spectral concentration and Theorem 4.1
Parts `(iii)`, `(iv)` contraction, and the second-order quantitative converse.

## Main declarations

* `Papers.arxiv_2602_01136.spectralWeights` — normalized singular-value weights `p_k(A)`.
* `Papers.arxiv_2602_01136.spectralEntropy` — nuclear spectral entropy `H_S(A)`.
* `Papers.arxiv_2602_01136.spectralConcentration` — top-`\alpha` spectral concentration
  `SC_A(\alpha)`.
* `Papers.arxiv_2602_01136.spectralConcentration_fin2_witness` — `Fin 2` witness on `diag(3, 1)`.
* `Papers.arxiv_2602_01136.unifiedStability_conditioning_contraction_converse_witness` —
  non-degenerate witness for NTK conditioning, loss-Hessian curvature, local GD contraction, and
  the second-order converse.

## Source correspondence

Corresponds to Section 2 (`\eqref{eq:spectral-entropy1}`), Section 3 Definition 3.1
(`\eqref{eq:sc-def}`), and Section 4.2 Theorem 4.1 of
`preprint.tex` (`arXiv:2602.01136v1`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### 1. Spectral weights, spectral entropy, and spectral concentration -/

/-- Normalized linear singular-value weights `p_k(A) = σ_k(A) / ∑_j σ_j(A)` (`0` when `A = 0`). -/
noncomputable abbrev spectralWeights {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :=
  Matrix.nuclearSpectralWeights A

/-- Pointwise evaluation of `spectralWeights`. -/
theorem spectralWeights_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    spectralWeights A i = A.singularValuesFin i / ∑ j, A.singularValuesFin j :=
  Matrix.nuclearSpectralWeights_apply A i

/-- For any nonzero matrix `A`, the normalized spectral weights sum to `1`. -/
theorem sum_spectralWeights_eq_one {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) : ∑ i, spectralWeights A i = 1 :=
  Matrix.sum_nuclearSpectralWeights_eq_one hA

/-- Every normalized spectral weight is nonnegative. -/
theorem spectralWeights_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : 0 ≤ spectralWeights A i :=
  Matrix.nuclearSpectralWeights_nonneg A i

/-- Spectral entropy `H_S(A) = -∑_k p_k(A) log p_k(A)` (Section 2 Eq. `(2.6)`). -/
noncomputable abbrev spectralEntropy {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :=
  Matrix.nuclearSpectralEntropy A

/-- Definitional formula for `spectralEntropy`. -/
theorem spectralEntropy_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    spectralEntropy A = ∑ i, Real.negMulLog (spectralWeights A i) :=
  Matrix.nuclearSpectralEntropy_def A

/-- Spectral entropy of the zero matrix vanishes. -/
theorem spectralEntropy_zero {m n : Type*} [Fintype m] [Fintype n] :
    spectralEntropy (0 : Matrix m n ℝ) = 0 :=
  Matrix.nuclearSpectralEntropy_zero

/-- Spectral entropy is always nonnegative. -/
theorem spectralEntropy_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ spectralEntropy A :=
  Matrix.nuclearSpectralEntropy_nonneg A

/-- Spectral entropy is bounded above by `Real.log (min |m| |n|)`. -/
theorem spectralEntropy_le_log_min_card {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    spectralEntropy A ≤ Real.log ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) :=
  Matrix.nuclearSpectralEntropy_le_log_min_card A

/-- Schur-concavity of spectral entropy under majorization of spectral weights. -/
theorem spectralEntropy_ge_of_majorizedBy {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ}
    (hmaj : TauCeti.MajorizedBy (spectralWeights A) (spectralWeights B)) :
    spectralEntropy B ≤ spectralEntropy A :=
  Matrix.nuclearSpectralEntropy_ge_of_majorizedBy hmaj

/-- Top-`α` spectral concentration `SC_A(α)` (Section 3 Definition 3.1 Eq. `(3.1)`). -/
noncomputable abbrev spectralConcentration {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) :=
  Matrix.prefixSingularConcentration A α

/-- Definitional formula for `spectralConcentration`. -/
theorem spectralConcentration_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (α : ℝ) :
    spectralConcentration A α =
      (∑ i : Fin (min (Fintype.card m) (Fintype.card n)) with
        i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)),
        A.singularValuesFin i) / ∑ j, A.singularValuesFin j :=
  Matrix.prefixSingularConcentration_def A α

/-- Expression of `spectralConcentration` as a prefix sum of `spectralWeights`. -/
theorem spectralConcentration_eq_sum_spectralWeights {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) :
    spectralConcentration A α =
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)) with
        i.val < Nat.ceil (α * (min (Fintype.card m) (Fintype.card n) : ℝ)),
        spectralWeights A i :=
  Matrix.prefixSingularConcentration_eq_sum_nuclearSpectralWeights A α

/-- Spectral concentration is always nonnegative. -/
theorem spectralConcentration_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (α : ℝ) : 0 ≤ spectralConcentration A α :=
  Matrix.prefixSingularConcentration_nonneg A α

/-- Spectral concentration is always at most `1`. -/
theorem spectralConcentration_le_one {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (α : ℝ) : spectralConcentration A α ≤ 1 :=
  Matrix.prefixSingularConcentration_le_one A α

/-- For nonzero `A` and `1 ≤ α`, `spectralConcentration A α = 1`. -/
theorem spectralConcentration_eq_one_of_one_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) {α : ℝ} (hα : 1 ≤ α) :
    spectralConcentration A α = 1 :=
  Matrix.prefixSingularConcentration_eq_one_of_one_le hA hα

/-- Spectral concentration is monotone in `α`. -/
theorem spectralConcentration_mono_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    spectralConcentration A α ≤ spectralConcentration A β :=
  Matrix.prefixSingularConcentration_mono_right A hαβ

/-- For nonzero `A` and `0 < α`, `min 1 α ≤ spectralConcentration A α`. -/
theorem spectralConcentration_ge_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) {α : ℝ} (hα : 0 < α) :
    min 1 α ≤ spectralConcentration A α :=
  Matrix.prefixSingularConcentration_ge_of_ne_zero hA hα

/-- Concrete non-degenerate witness for `spectralConcentration` and `spectralEntropy` on
`M = Matrix.diagonal ![3, (1 : ℝ)]`. -/
theorem spectralConcentration_fin2_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (1 : ℝ)]
    spectralConcentration M (1 / 2) = 3 / 4 ∧
      spectralConcentration M 1 = 1 ∧ 0 < spectralEntropy M := by
  intro M
  have hM_ne : M ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [M] at h00
  have hsv := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![3, (1 : ℝ)]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have hs0 : M.singularValuesFin ⟨0, by decide⟩ = 3 := by
    simpa [M] using congrFun hsv ⟨0, by decide⟩
  have hs1 : M.singularValuesFin ⟨1, by decide⟩ = 1 := by
    simpa [M] using congrFun hsv ⟨1, by decide⟩
  have hmin : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
  have hsum : ∑ j, M.singularValuesFin j = 4 := by
    rw [← Equiv.sum_comp (finCongr hmin.symm), Fin.sum_univ_two]
    change M.singularValuesFin ⟨0, by decide⟩ + M.singularValuesFin ⟨1, by decide⟩ = 4
    rw [hs0, hs1]; norm_num
  have hconc_half : spectralConcentration M (1 / 2) = 3 / 4 := by
    rw [spectralConcentration_def, hsum]
    have hceil :
        Nat.ceil ((1 / 2 : ℝ) * (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ)) = 1 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat, min_self]; norm_num
    have hfilt :
        (Finset.univ.filter fun i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
          i.val < Nat.ceil
            ((1 / 2 : ℝ) * (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℝ))) =
        {⟨0, by decide⟩} := by
      rw [hceil]; ext ⟨k, hk⟩
      have hk2 : k < 2 := by rw [← hmin]; exact hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, hs0]
  have hent_pos : 0 < spectralEntropy M := by
    refine (spectralEntropy_nonneg M).lt_of_ne' fun h0 ↦ ?_
    have hle := (Matrix.nuclearSpectralEntropy_eq_zero_iff M).mp h0
    have hgt := (M.singularValuesFin_pos_iff_lt_rank ⟨1, by decide⟩).mp (by rw [hs1]; exact one_pos)
    exact absurd hgt (not_lt_of_ge hle)
  exact ⟨hconc_half, spectralConcentration_eq_one_of_one_le hM_ne le_rfl, hent_pos⟩

/-! ### 2. Joint witness for Theorem 4.1 Parts (iii), (iv) contraction, and converse -/

private abbrev linW : linSpec1.ParameterIndex := ⟨0, .inl (0, 0)⟩
private abbrev linB : linSpec1.ParameterIndex := ⟨0, .inr 0⟩

private lemma sum_linSpec1_param (f : linSpec1.ParameterIndex → ℝ) :
    ∑ p, f p = f linW + f linB := by
  simp only [Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_sum_type, Fintype.sum_prod_type]

private lemma norm_sq_linSpec1_param (v : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    ‖v‖ ^ 2 = v linW ^ 2 + v linB ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sum_linSpec1_param]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private noncomputable def linFeat (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ linSpec1.ParameterIndex :=
  WithLp.toLp 2 fun p ↦ match p.2 with | .inl _ => x 0 | .inr _ => 1

private lemma inner_linFeat (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    ⟪linFeat x, η⟫_ℝ = η linW * x 0 + η linB := by
  rw [PiLp.inner_apply, sum_linSpec1_param]
  simp only [RCLike.inner_apply, conj_trivial, linFeat, PiLp.toLp_apply]; ring

private lemma mlpEuclidean_linSpec1_eq (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    mlpEuclidean linSpec1 (toParameters linSpec1 η) x =
      WithLp.toLp 2 fun _ ↦ ⟪linFeat x, η⟫_ℝ := by
  ext o; fin_cases o; rw [mlpEuclidean_depth_one, inner_linFeat]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma mlpEuclidean_linParams1_eq_id : mlpEuclidean linSpec1 linParams1 = id := by
  funext x
  ext o
  fin_cases o
  rw [mlpEuclidean_depth_one]
  change ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
    WithLp.toLp 2 (0 : Fin 1 → ℝ)) 0 = x 0
  simp [Matrix.toEuclideanLin]

private noncomputable def linParamCLM (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ WithLp.toLp 2 fun _ ↦ ⟪linFeat x, η⟫_ℝ
      map_add' := fun _ _ ↦ by ext; simp [inner_add_right]
      map_smul' := fun _ _ ↦ by ext; simp [inner_smul_right] }

private lemma fderiv_mlpEuclidean_linSpec1 (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    fderiv ℝ (fun η' ↦ mlpEuclidean linSpec1 (toParameters linSpec1 η') x) η = linParamCLM x := by
  have heq : (fun η' ↦ mlpEuclidean linSpec1 (toParameters linSpec1 η') x) = linParamCLM x :=
    funext fun η' ↦ mlpEuclidean_linSpec1_eq x η'
  rw [heq]; exact (linParamCLM x).hasFDerivAt.fderiv

private lemma paramJacobian_linSpec1 (θ : linSpec1.Parameters) (x : EuclideanSpace ℝ (Fin 1))
    (p : linSpec1.ParameterIndex) : paramJacobian linSpec1 θ x 0 p = linFeat x p := by
  rw [paramJacobian_apply, fderiv_mlpEuclidean_linSpec1]
  change ⟪linFeat x, EuclideanSpace.single p (1 : ℝ)⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_eq_single p (fun q hq ↦ by simp [hq])]; simp

private noncomputable def hessCLM (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ]
      EuclideanSpace ℝ linSpec1.ParameterIndex :=
  (innerSL ℝ (linFeat x)).smulRight (linFeat x)

private lemma hasGradientAt_exampleLossParam_linSpec1 (x : EuclideanSpace ℝ (Fin 1))
    (η : EuclideanSpace ℝ linSpec1.ParameterIndex) :
    HasGradientAt (exampleLossParam linSpec1 quadLoss1D x 0) (hessCLM x η) η := by
  have heq : exampleLossParam linSpec1 quadLoss1D x 0 =
      fun z ↦ (1 / 2 : ℝ) * ⟪linFeat x, z⟫_ℝ ^ 2 := by
    ext z
    rw [exampleLossParam_def]
    change (1 / 2 : ℝ) * ‖mlpEuclidean linSpec1 (toParameters linSpec1 z) x - 0‖ ^ 2 = _
    rw [sub_zero, mlpEuclidean_linSpec1_eq, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (((innerSL ℝ (linFeat x)).hasFDerivAt (x := η)).pow 2 |>.const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [hessCLM, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]
  ring

private lemma gradient_exampleLossParam_linSpec1 (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (exampleLossParam linSpec1 quadLoss1D x 0) = hessCLM x :=
  funext fun η ↦ (hasGradientAt_exampleLossParam_linSpec1 x η).gradient

private lemma inner_self_hessCLM (x : EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ linSpec1.ParameterIndex) : ⟪hessCLM x v, v⟫_ℝ = ⟪linFeat x, v⟫_ℝ ^ 2 := by
  simp only [hessCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, sq]

private lemma quadLoss1D_fderiv (yhat y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u ↦ quadLoss1D u y) yhat = innerSL ℝ (yhat - y) := by
  have heq : (fun u ↦ quadLoss1D u y) = fun u ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2 := rfl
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

/-- Complete non-vacuity witness for Theorem 4.1 Parts `(iii)` (NTK conditioning), `(iv)`
(loss-Hessian curvature and local gradient-descent contraction on a strongly convex ball), and the
second-order quantitative converse (`globalStabilityIndex_le_of_secondOrder_bounds`). -/
theorem unifiedStability_conditioning_contraction_converse_witness :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 1) := ntkSampleEps 1
    let 𝔖 : ℝ := globalStabilityIndex linSpec1 linParams1 quadLoss1D xs μ ν
    let F : EuclideanSpace ℝ linSpec1.ParameterIndex → ℝ := fun η ↦
      exampleLossParam linSpec1 quadLoss1D (xs 0) 0 η +
        exampleLossParam linSpec1 quadLoss1D (xs 1) 0 η
    let q : ℝ := max |1 - (1 / 2 : ℝ) * (1 / 3)| |1 - (1 / 2 : ℝ) * 3|
    xs 0 ≠ xs 1 ∧
      globalStabilityIndexENN linSpec1 linParams1 quadLoss1D xs μ ν < ⊤ ∧
      0 < 𝔖 ∧ 𝔖 ≤ 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram linSpec1 linParams1 xs).toEuclideanLin v⟫_ℝ) ∧
      1 < ntkCondNumber linSpec1 linParams1 xs ∧
      ntkCondNumber linSpec1 linParams1 xs ≤ (2 / (1 / 3 : ℝ)) * 𝔖 ^ 2 ∧
      0 < symmMaxEigenvalue (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0) ∧
      symmMaxEigenvalue (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0) ≤ 𝔖 ^ 2 ∧
      gradient F 0 = 0 ∧ q < 1 ∧
      (∀ η ∈ Metric.ball 0 1,
        ‖gdStep F (1 / 2) η‖ ≤ q * ‖η‖ ∧ (η ≠ 0 → ‖gdStep F (1 / 2) η‖ < ‖η‖)) ∧
      (∀ η ∈ Metric.ball 0 1, ∀ k : ℕ,
        (gdStep F (1 / 2))^[k] η ∈ Metric.ball 0 1 ∧ ‖(gdStep F (1 / 2))^[k] η‖ ≤ q ^ k * ‖η‖) ∧
      (∀ η ∈ Metric.ball 0 1,
        Tendsto (fun k : ℕ ↦ (gdStep F (1 / 2))^[k] η) atTop (𝓝 0)) := by
  open scoped Matrix.Norms.L2Operator in
  intro μ ν xs 𝔖 F q
  have hsupp_μ : μ.support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    support_volume_restrict_closedBall_zero_one 1
  have hsupp_ν : ν.support = ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
    simp only [ν, Measure.support_dirac, closure_singleton]
  have hν_ne : ν.support.Nonempty := ⟨0, by rw [hsupp_ν]; exact Set.mem_singleton 0⟩
  have hxs_supp : ∀ i : Fin 2, xs i ∈ μ.support := fun i ↦ by
    rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    change Real.sqrt (‖(![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![1]] i) 0‖ ^ 2) ≤ 1
    fin_cases i <;> simp
  have hxs_ne : xs 0 ≠ xs 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have hBg : ∀ x ∈ μ.support, ‖paramJacobian linSpec1 linParams1 x‖ ≤ Real.sqrt 2 := fun x hx ↦ by
    rw [hsupp_μ, Metric.mem_closedBall, dist_zero_right] at hx
    have hx0 : |x 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
    have h1 := Matrix.l2_opNorm_sq_le_sum_sq_singularValuesFin (paramJacobian linSpec1 linParams1 x)
    rw [Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq] at h1
    have hsum_sq : ∑ o : Fin 1, ∑ p : linSpec1.ParameterIndex,
        ‖paramJacobian linSpec1 linParams1 x o p‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      simp only [Fin.sum_univ_one, paramJacobian_linSpec1, sum_linSpec1_param, Real.norm_eq_abs,
        sq_abs, linFeat, PiLp.toLp_apply, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg (x 0), abs_le.mp hx0]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (h1.trans hsum_sq)
  have hBK : ‖ntkGram linSpec1 linParams1 xs‖ ≤ 4 := by
    have hle := l2_opNorm_ntkGram_le_card_mul_sq_of_width_one linSpec1 linParams1 xs rfl
      (B := Real.sqrt 2) fun i ↦ hBg (xs i) (hxs_supp i)
    simp only [Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hle
    exact hle.trans (by norm_num)
  have hquad_c2 : ∀ y : EuclideanSpace ℝ (Fin 1), ContDiff ℝ 2 (fun yhat ↦ quadLoss1D yhat y) :=
    fun y ↦ by
      have heq : (fun yhat : EuclideanSpace ℝ (Fin 1) ↦ quadLoss1D yhat y) =
          fun yhat ↦ (1 / 2 : ℝ) * ⟪yhat - y, yhat - y⟫_ℝ :=
        funext fun yhat ↦ by
          change (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 = _
          rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact contDiff_const.mul
        ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  have hconv := globalStabilityIndex_le_of_secondOrder_bounds linSpec1 linParams1 quadLoss1D xs μ ν
    (fun j ↦ j.elim0) (fun _ y _ ↦ (hquad_c2 y).contDiffAt)
    (L_f := 1) (B_g := Real.sqrt 2) (L_ℓ := 1) (L_ℓ2 := 1) (B_f2 := 0)
    zero_le_one zero_le_one zero_le_one
    (fun x _ _ ↦ ⟨Set.univ, Filter.univ_mem, by
      rw [mlpEuclidean_linParams1_eq_id,
        Real.toNNReal_one]; exact LipschitzWith.id.lipschitzOnWith⟩)
    hBg
    (fun x y hxy ↦ by
      have hx : ‖x‖ ≤ 1 := by
        have hxμ := (support_prod_subset μ ν hxy).1
        rwa [hsupp_μ, Metric.mem_closedBall, dist_zero_right] at hxμ
      have hy : y = 0 := by
        have hyν := (support_prod_subset μ ν hxy).2
        rwa [hsupp_ν, Set.mem_singleton_iff] at hyν
      subst hy
      rw [mlpEuclidean_linParams1_eq_id, id_eq, quadLoss1D_fderiv, sub_zero, innerSL_apply_norm]
      exact hx)
    (fun x y _ ↦ by
      rw [quadLoss1D_second_fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [innerSL_apply_norm, one_mul])
    (fun x _ ↦ by
      have heq :
          (fun η ↦ fderiv ℝ (fun η' ↦ mlpEuclidean linSpec1 (toParameters linSpec1 η') x) η) =
          Function.const _ (linParamCLM x) := funext fun η ↦ fderiv_mlpEuclidean_linSpec1 x η
      rw [heq]; simp only [fderiv_const, Pi.zero_apply, norm_zero, le_rfl])
  have hfin : globalStabilityIndexENN linSpec1 linParams1 quadLoss1D xs μ ν < ⊤ := hconv.1
  have h𝔖_le : 𝔖 ≤ 2 := by
    refine hconv.2.trans ?_
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hntk_sqrt : Real.sqrt (symmMaxEigenvalue (ntkGram linSpec1 linParams1 xs)) ≤ 2 := by
      rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef _ _ _)]
      exact (Real.sqrt_le_sqrt hBK).trans_eq (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hterm : Real.sqrt (1 * Real.sqrt 2 ^ 2 + 1 * 0) = Real.sqrt 2 := by
      simp only [one_mul, mul_zero, add_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hterm]
    exact max_le (max_le (by norm_num) hsqrt2) (max_le hntk_sqrt hsqrt2)
  have hK_entry : ∀ i j : Fin 2, ntkGram linSpec1 linParams1 xs i j = xs i 0 * xs j 0 + 1 :=
    fun i j ↦ by
      rw [ntkGram_apply, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        paramJacobian_linSpec1, sum_linSpec1_param]
      simp [linFeat]
  have hrayleigh : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram linSpec1 linParams1 xs).toEuclideanLin v⟫_ℝ := fun v ↦ by
    have hv_norm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    have hv_quad : ⟪v, (ntkGram linSpec1 linParams1 xs).toEuclideanLin v⟫_ℝ =
        (v 0 + v 1) ^ 2 + v 1 ^ 2 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hK_entry]
      have hx0 : xs 0 0 = 0 := rfl
      have hx1 : xs 1 0 = 1 := rfl
      rw [hx0, hx1]; ring
    rw [hv_norm, hv_quad]
    have hpos : 0 ≤ 2 * (v 0 + 3 / 2 * v 1) ^ 2 + 1 / 2 * v 1 ^ 2 := by positivity
    linarith
  obtain ⟨hcond_le, hcond_bound⟩ := ntkGram_condNumber_le_of_lower_bound linSpec1 linParams1
    quadLoss1D xs hν_ne hfin xs (by decide) hxs_supp (by norm_num) hrayleigh
  have hcond_𝔖 : ntkCondNumber linSpec1 linParams1 xs ≤ (2 / (1 / 3 : ℝ)) * 𝔖 ^ 2 := by
    refine hcond_le.trans (hcond_bound.trans_eq ?_)
    simp [𝔖]
  have hcond_gt : 1 < ntkCondNumber linSpec1 linParams1 xs := by
    obtain ⟨_, _, _, _, _, _, hlmin_pos, hratio⟩ :=
      (thm_unified_matrix_stability_ntk_conditioning_counterexample).2.1 1 ⟨zero_lt_one, le_rfl⟩
    rw [ntkCondNumber_def]
    have hlmin : 0 < (ntkGram_isHermitian linSpec1 linParams1 xs).eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ := hlmin_pos
    have hrat : 2 ≤ (ntkGram_isHermitian linSpec1 linParams1 xs).eigenvalues₀ ⟨0, by simp⟩ /
        (ntkGram_isHermitian linSpec1 linParams1 xs).eigenvalues₀
          ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ := by
      simpa using hratio
    simp only [Nat.ofNat_pos, ↓reduceDIte, hlmin, ↓reduceIte]; linarith
  have hxy0 : (xs 0, (0 : EuclideanSpace ℝ (Fin 1))) ∈ (μ.prod ν).support := by
    rw [support_prod_eq_of_sfinite μ ν]
    exact ⟨hxs_supp 0, by rw [hsupp_ν]; exact Set.mem_singleton 0⟩
  have hhess_le : symmMaxEigenvalue (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0) ≤
      𝔖 ^ 2 :=
    lossHessian_symmMaxEigenvalue_le_sq linSpec1 linParams1 quadLoss1D xs hfin hxy0
  have hhess_pos : 0 < symmMaxEigenvalue (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0) := by
    have hsymm : (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0).IsSymm :=
      lossHessian_isSymm linSpec1 linParams1 quadLoss1D (xs 0) 0
        (Eventually.of_forall fun η ↦
          (hasGradientAt_exampleLossParam_linSpec1 (xs 0) η).differentiableAt)
        (by rw [gradient_exampleLossParam_linSpec1]; exact (hessCLM (xs 0)).differentiableAt)
    let v0 : EuclideanSpace ℝ linSpec1.ParameterIndex := EuclideanSpace.single linB 1
    have hv0_norm : ‖v0‖ = 1 := by simp [v0, PiLp.norm_single]
    have hform : ⟪v0, (lossHessian linSpec1 linParams1 quadLoss1D (xs 0) 0).toEuclideanLin v0⟫_ℝ =
        1 := by
      rw [toEuclideanLin_lossHessian]
      change ⟪v0, fderiv ℝ (gradient (exampleLossParam linSpec1 quadLoss1D (xs 0) 0))
        (ofParameters linSpec1 linParams1) v0⟫_ℝ = 1
      rw [gradient_exampleLossParam_linSpec1, (hessCLM (xs 0)).hasFDerivAt.fderiv, real_inner_comm,
        inner_self_hessCLM, inner_linFeat]
      have h0 : xs 0 0 = 0 := rfl
      simp [v0, h0]
    have hle := inner_toEuclideanLin_le_symmMaxEigenvalue hsymm v0
    rw [hform, hv0_norm, one_pow, mul_one] at hle; linarith
  have h𝔖_pos : 0 < 𝔖 := by
    have hsq_pos : 0 < 𝔖 ^ 2 := lt_of_lt_of_le hhess_pos hhess_le
    exact (globalStabilityIndex_nonneg linSpec1 linParams1 quadLoss1D xs μ ν).lt_of_ne' fun h0 ↦ by
      change 𝔖 = 0 at h0; rw [h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
  have hF_grad : ∀ η : EuclideanSpace ℝ linSpec1.ParameterIndex,
      HasGradientAt F (hessCLM (xs 0) η + hessCLM (xs 1) η) η := fun η ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_exampleLossParam_linSpec1 (xs 0) η).hasFDerivAt.add
      (hasGradientAt_exampleLossParam_linSpec1 (xs 1) η).hasFDerivAt
  have hF_grad_eq : gradient F =
      ((hessCLM (xs 0) + hessCLM (xs 1) :
        EuclideanSpace ℝ linSpec1.ParameterIndex →L[ℝ]
          EuclideanSpace ℝ linSpec1.ParameterIndex) :
        EuclideanSpace ℝ linSpec1.ParameterIndex →
          EuclideanSpace ℝ linSpec1.ParameterIndex) :=
    funext fun η ↦ (hF_grad η).gradient
  have hF_stat : gradient F 0 = 0 := by
    rw [hF_grad_eq]; exact (hessCLM (xs 0) + hessCLM (xs 1)).map_zero
  have hF_bracket : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ linSpec1.ParameterIndex) 1,
      ∀ v : EuclideanSpace ℝ linSpec1.ParameterIndex,
        (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ∧
          ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ 3 * ‖v‖ ^ 2 := fun z _ v ↦ by
    rw [hF_grad_eq, (hessCLM (xs 0) + hessCLM (xs 1)).hasFDerivAt.fderiv]
    have hquad : ⟪(hessCLM (xs 0) + hessCLM (xs 1)) v, v⟫_ℝ =
        v linB ^ 2 + (v linW + v linB) ^ 2 := by
      rw [add_apply, inner_add_left, inner_self_hessCLM, inner_self_hessCLM,
        inner_linFeat, inner_linFeat]
      have hx0 : xs 0 0 = 0 := rfl
      have hx1 : xs 1 0 = 1 := rfl
      rw [hx0, hx1]; ring
    rw [hquad, norm_sq_linSpec1_param]
    have hlow : 0 ≤ 2 * (v linW + 3 / 2 * v linB) ^ 2 + 1 / 2 * v linB ^ 2 := by positivity
    have hhigh : 0 ≤ 2 * (v linW - 1 / 2 * v linB) ^ 2 + 1 / 2 * v linB ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hq_lt, hcontract, hiter, htend⟩ :=
    gdStep_contraction_of_strongly_convex_ball (F := F) (η_star := 0) (r := 1)
      (γ := 1 / 3) (M := 3) (α := 1 / 2) zero_lt_one (by norm_num) (by norm_num) hF_stat
      (fun z _ ↦ (hF_grad z).differentiableAt)
      (fun z _ ↦ by rw [hF_grad_eq]; exact (hessCLM (xs 0) + hessCLM (xs 1)).differentiableAt)
      hF_bracket (by norm_num) (by norm_num)
  simp only [sub_zero] at hcontract hiter
  exact ⟨hxs_ne, hfin, h𝔖_pos, h𝔖_le, hrayleigh, hcond_gt, hcond_𝔖, hhess_pos, hhess_le,
    hF_stat, hq_lt, hcontract, hiter, htend⟩

end Papers.arxiv_2602_01136
