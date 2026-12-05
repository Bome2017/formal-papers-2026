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

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Residual Neural Networks, Critical Points, and Universal Approximation

Foundational definitions, structural assumptions, and input-gradient theory for residual neural
networks (ResNets) and canonical ResNets (Sections 2.1–2.4 of `arXiv:2603.28591v1`).

## Main declarations

- `euclidNorm`, `matInfNorm`, `matL2Norm`, `sigmaMax`, `sigmaMin`, `supNormOn`, `IsFullRank`,
  `jacobianMatrix`: vector/matrix norms, singular values, extended-real sup-norm, and Jacobians.
- `HasUniversalApprox`, `HasUniversalApproxFamily`, `HasUniversalEmbedding`,
  `HasUniversalEmbeddingFamily`, `inputGrad`, `quadraticTarget`,
  `not_hasUniversalApprox_of_no_critical_points`: universal approximation and gradient barrier.
- `ResNetArch`, `CanonicalLayer`, `CanonicalResNetArch`, `resnetClass`,
  `canonicalResnetClass`, `nonAugmentedResnetClass`, `augmentedResnetClass`,
  `nonAugmentedCanonicalResnetClass`, `augmentedCanonicalResnetClass`: ResNet architectures and
  function classes with `NeuralNetwork.AffineLayer` and `NeuralNetwork.multidimAct` bridges.
- `IsActLipschitz`, `IsActBounded`, `IsActMonotone`, `HasNonvanishingActDeriv`,
  `sigmoid_assumptions`, `tanh_assumptions`, `deriv_tanh_pos`, `HasNonSingularIO`,
  `hasNonSingularIO_of_canonical`: structural assumptions and `Real.sigmoid` / `Real.tanh`
  benchmarks.
- `ResNetArch.layerStepJacobian`, `ResNetArch.hiddenChainJacobian`, `inputGrad_resnet_eval`,
  `jacobianMatrix_canonicalResNet_resFunc`, `isFullRank_layerStepJacobian_iff`,
  `inputGrad_resnet_ne_zero_of_trajectory`, `inputGrad_resnet_ne_zero`: ResNet input gradient and
  eigenvalue criterion for absence of critical points.

## Source correspondence

- Universal approximation & embedding definitions (`Section 2.1`): `HasUniversalApprox`,
  `HasUniversalApproxFamily`, `HasUniversalEmbedding`, `HasUniversalEmbeddingFamily`,
  `HasUniversalEmbedding.hasUniversalApprox`.
- `\label{eq:Psi_y}` & `\label{th:uniapprox}`: `quadraticTarget`,
  `exists_compact_quadraticTarget_lower_bound`, `not_hasUniversalApprox_of_no_critical_points`.
- `\label{def:resnet}` & `\label{def:resnet_classes}`: `ResNetArch`, `CanonicalLayer`,
  `CanonicalResNetArch`, `resnetClass`, `canonicalResnetClass`, `nonAugmentedResnetClass`,
  `augmentedResnetClass`, `nonAugmentedCanonicalResnetClass`, `augmentedCanonicalResnetClass`.
- `\label{ass:A_activation_lipschitz}`–`\label{ass:C_input_output}` & `\label{rem:lambda_typical}`:
  `IsActLipschitz`, `isActLipschitz_iff_supNormOn_deriv_le`, `IsActBounded`, `IsActMonotone`,
  `HasNonvanishingActDeriv`, `isActMonotone_of_hasNonvanishingActDeriv`, `sigmoid_assumptions`,
  `tanh_assumptions`, `CanonicalLayer.BoundedInf`, `CanonicalLayer.BoundedL2`,
  `CanonicalLayer.HasFullRankWeights`, `HasNonSingularIO`, `hasNonSingularIO_of_canonical`.
- `\label{prop:resnet_gradient}`, and
  `\label{prop:resnet_nonaugmented}`: `inputGrad_resnet_eval`,
  `jacobianMatrix_canonicalResNet_resFunc`, `isFullRank_layerStepJacobian_iff`,
  `inputGrad_resnet_ne_zero_of_trajectory`, `inputGrad_resnet_ne_zero`.
- `\label{eq:singularvalues}`: `sigmaMax`, `sigmaMin`, `sigmaMin_eq_sInf_div`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2603_28591

/-! ### Euclidean Norm, Matrix Operator Norms, and Singular Values -/

/-- Euclidean `ℓ²` norm on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (y : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 y‖
lemma euclidNorm_def {n : ℕ} (y : Fin n → ℝ) : euclidNorm y = ‖WithLp.toLp 2 y‖ := rfl
@[simp, grind =] lemma euclidNorm_zero {n : ℕ} : euclidNorm (0 : Fin n → ℝ) = 0 := by
  simp [euclidNorm]
lemma euclidNorm_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ euclidNorm y := norm_nonneg _
@[simp, grind =] lemma euclidNorm_eq_zero_iff {n : ℕ} {y : Fin n → ℝ} :
    euclidNorm y = 0 ↔ y = 0 := by simp [euclidNorm]
lemma euclidNorm_pos_iff {n : ℕ} {y : Fin n → ℝ} : 0 < euclidNorm y ↔ y ≠ 0 := by
  simp [euclidNorm]
@[simp, grind =] lemma euclidNorm_neg {n : ℕ} (y : Fin n → ℝ) :
    euclidNorm (-y) = euclidNorm y := by simp [euclidNorm]
lemma euclidNorm_smul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    euclidNorm (c • y) = |c| * euclidNorm y := by simp [euclidNorm, norm_smul]
lemma euclidNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  simpa [euclidNorm] using norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
lemma euclidNorm_sq_eq_sum {n : ℕ} (y : Fin n → ℝ) :
    euclidNorm y ^ 2 = ∑ i : Fin n, y i ^ 2 := by
  simpa [euclidNorm, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y)

/-- Induced `ℓ^∞` matrix operator norm `‖A‖_∞ = max_i ∑_j |A_{i,j}|`. -/
noncomputable def matInfNorm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ := by
  open scoped Matrix.Norms.Operator in exact ‖A‖
lemma matInfNorm_def {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    matInfNorm A = ((Finset.univ : Finset (Fin a)).sup fun i ↦ ∑ j : Fin b, ‖A i j‖₊ : ℝ≥0) := by
  open scoped Matrix.Norms.Operator in exact Matrix.linfty_opNorm_def A
@[simp, grind =] lemma matInfNorm_zero {a b : ℕ} :
    matInfNorm (0 : Matrix (Fin a) (Fin b) ℝ) = 0 := by
  open scoped Matrix.Norms.Operator in exact norm_zero
lemma matInfNorm_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matInfNorm A := by
  open scoped Matrix.Norms.Operator in exact norm_nonneg A
lemma norm_mulVec_le_matInfNorm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    ‖A *ᵥ x‖ ≤ matInfNorm A * ‖x‖ := by
  open scoped Matrix.Norms.Operator in exact Matrix.linfty_opNorm_mulVec A x
lemma matInfNorm_mul_le {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  open scoped Matrix.Norms.Operator in exact Matrix.linfty_opNorm_mul A B
@[simp, grind =] lemma matInfNorm_diagonal {n : ℕ} (v : Fin n → ℝ) :
    matInfNorm (Matrix.diagonal v) = ‖v‖ := by
  open scoped Matrix.Norms.Operator in exact Matrix.linfty_opNorm_diagonal v

/-- Induced Euclidean `ℓ²` matrix operator norm `‖A‖₂`. -/
noncomputable def matL2Norm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ := by
  open scoped Matrix.Norms.L2Operator in exact ‖A‖
lemma matL2Norm_def {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    matL2Norm A = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin a) (n := Fin b)).trans
      LinearMap.toContinuousLinearMap A‖ := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_def A
@[simp, grind =] lemma matL2Norm_zero {a b : ℕ} :
    matL2Norm (0 : Matrix (Fin a) (Fin b) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in exact norm_zero
lemma matL2Norm_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matL2Norm A := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg A
lemma euclidNorm_mulVec_le_matL2Norm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    euclidNorm (A *ᵥ x) ≤ matL2Norm A * euclidNorm x := by
  open scoped Matrix.Norms.L2Operator in
  simpa [euclidNorm, matL2Norm] using A.l2_opNorm_mulVec (WithLp.toLp 2 x)
lemma matL2Norm_mul_le {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    matL2Norm (A * B) ≤ matL2Norm A * matL2Norm B := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mul A B
@[simp, grind =] lemma matL2Norm_diagonal {n : ℕ} (v : Fin n → ℝ) :
    matL2Norm (Matrix.diagonal v) = ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_diagonal v

/-- Largest singular value `σ_max(A)` of a real matrix `A`, given by `Matrix.maxSingularValue A`
and equal to its `ℓ²` operator norm `matL2Norm A`. -/
noncomputable def sigmaMax {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  PaperLib.Matrix.maxSingularValue A
lemma sigmaMax_def {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    sigmaMax A = PaperLib.Matrix.maxSingularValue A := rfl
lemma sigmaMax_eq_matL2Norm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    sigmaMax A = matL2Norm A := by
  open scoped Matrix.Norms.L2Operator in exact PaperLib.Matrix.maxSingularValue_eq_l2OpNorm A
lemma sigmaMax_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ sigmaMax A :=
  PaperLib.Matrix.maxSingularValue_nonneg A
lemma euclidNorm_mulVec_le_sigmaMax {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    euclidNorm (A *ᵥ x) ≤ sigmaMax A * euclidNorm x := by
  rw [sigmaMax_eq_matL2Norm]; exact euclidNorm_mulVec_le_matL2Norm A x
/-- Largest singular value `sigmaMax A` equals `(Matrix.toEuclideanLin A).singularValues 0`. -/
theorem sigmaMax_eq_singularValues_zero {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    sigmaMax A = (Matrix.toEuclideanLin A).singularValues 0 :=
  PaperLib.Matrix.maxSingularValue_def A
/-- For `0 < n`, `sigmaMax A` agrees with the top singular value indexed by `⟨0, hn⟩ : Fin n`. -/
theorem sigmaMax_eq_singularValues_fin_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    sigmaMax A = (Matrix.toEuclideanLin A).singularValues (⟨0, hn⟩ : Fin n) :=
  sigmaMax_eq_singularValues_zero A

/-- Smallest singular value `σ_min(A)` of a real `a × b` matrix `A`, given by
`Matrix.minSingularValue A` (`0` when `b = 0`). -/
noncomputable def sigmaMin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  A.minSingularValue
lemma sigmaMin_def {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    sigmaMin A = A.minSingularValue := rfl
lemma sigmaMin_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ sigmaMin A :=
  A.minSingularValue_nonneg

/-- Lower bound `σ_min(A) ‖v‖₂ ≤ ‖A v‖₂`, valid for all `v : Fin b → ℝ` (including `b = 0`). -/
theorem sigmaMin_mul_euclidNorm_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    sigmaMin A * euclidNorm v ≤ euclidNorm (A *ᵥ v) :=
  A.minSingularValue_mul_norm_le (WithLp.toLp 2 v)

/-- Rayleigh-quotient characterization `σ_min(A) = inf_{v ≠ 0} (‖A v‖₂ / ‖v‖₂)` for `0 < b`. -/
theorem sigmaMin_eq_sInf_div {a b : ℕ} (hb : 0 < b) (A : Matrix (Fin a) (Fin b) ℝ) :
    sigmaMin A =
      sInf ((fun v : Fin b → ℝ ↦ euclidNorm (A *ᵥ v) / euclidNorm v) '' {v | v ≠ 0}) := by
  have hne : ({v : Fin b → ℝ | v ≠ 0}).Nonempty :=
    ⟨Pi.single ⟨0, hb⟩ 1, fun h ↦ by simpa using congr_fun h ⟨0, hb⟩⟩
  have hbdd : BddBelow ((fun v : Fin b → ℝ ↦ euclidNorm (A *ᵥ v) / euclidNorm v) ''
      {v | v ≠ 0}) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact div_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)⟩
  apply le_antisymm
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [le_div_iff₀ (euclidNorm_pos_iff.mpr hv)]
    exact sigmaMin_mul_euclidNorm_le A v
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) = b := by simp
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin b))) := ⟨b - 1, by omega⟩
    let u₀ : EuclideanSpace ℝ (Fin b) := A.toEuclideanLin.rightSingularBasis i₀
    have hu₀_norm : ‖u₀‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have : ‖u₀‖ = 0 := by simpa [euclidNorm_def] using euclidNorm_eq_zero_iff.mpr h0
      linarith
    have hval : euclidNorm (A *ᵥ u₀.ofLp) / euclidNorm u₀.ofLp = sigmaMin A := by
      have h1 : euclidNorm u₀.ofLp = 1 := by simpa [euclidNorm_def] using hu₀_norm
      have hlin : Matrix.toEuclideanLin A u₀ = WithLp.toLp 2 (A *ᵥ u₀.ofLp) := rfl
      have hnorm : ‖Matrix.toEuclideanLin A u₀‖ = A.toEuclideanLin.singularValues i₀ :=
        A.toEuclideanLin.norm_apply_rightSingularBasis i₀
      rw [h1, div_one, euclidNorm_def, ← hlin, hnorm, sigmaMin_def, Matrix.minSingularValue_def]
      simp [i₀]
    rw [← hval]
    exact csInf_le hbdd ⟨u₀.ofLp, hu₀_ne, rfl⟩

/-- Strict positivity of `sigmaMin A` forces `0 < b`, `b ≤ a`, and full rank of `A`. -/
theorem sigmaMin_pos_iff {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    0 < sigmaMin A ↔ 0 < b ∧ Function.Injective A.mulVecLin := by
  rw [sigmaMin_def, A.minSingularValue_pos_iff]
  refine and_congr Fin.pos_iff_nonempty.symm ?_
  constructor
  · intro hinj x y hxy
    have h1 := hinj (by
      apply WithLp.ofLp_injective 2
      simpa using hxy)
    exact congrArg WithLp.ofLp h1
  · intro hinj x y hxy
    apply WithLp.ofLp_injective 2
    exact hinj (by simpa using congrArg (WithLp.ofLp (p := 2)) hxy)


/-! ### Extended-Real Supremum Norm, Full-Rank Matrices, and Jacobians -/

/-- Extended-real supremum norm `‖f‖_{∞, D}` of `f : α → β` over `D : Set α`. -/
noncomputable def supNormOn {α β : Type*} [Norm β] (D : Set α) (f : α → β) : EReal :=
  ENNReal.toEReal (⨆ x ∈ D, ENNReal.ofReal ‖f x‖)
lemma supNormOn_def {α β : Type*} [Norm β] (D : Set α) (f : α → β) :
    supNormOn D f = ENNReal.toEReal (⨆ x ∈ D, ENNReal.ofReal ‖f x‖) := rfl
lemma supNormOn_eq_nnnorm {α β : Type*} [SeminormedAddCommGroup β] (D : Set α) (f : α → β) :
    supNormOn D f = ENNReal.toEReal (⨆ x ∈ D, (‖f x‖₊ : ℝ≥0∞)) := by
  simp only [supNormOn, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
@[simp, grind =] lemma supNormOn_empty {α β : Type*} [Norm β] (f : α → β) :
    supNormOn (∅ : Set α) f = 0 := by simp [supNormOn]
lemma supNormOn_nonneg {α β : Type*} [Norm β] (D : Set α) (f : α → β) : 0 ≤ supNormOn D f :=
  EReal.coe_ennreal_nonneg _
lemma norm_le_supNormOn {α β : Type*} [SeminormedAddCommGroup β] {D : Set α} {f : α → β}
    {x : α} (hx : x ∈ D) : (‖f x‖ : EReal) ≤ supNormOn D f := by
  rw [supNormOn_eq_nnnorm, ← coe_nnNorm, ← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_biSup (fun y ↦ (‖f y‖₊ : ℝ≥0∞)) hx)
@[simp, grind =] lemma supNormOn_le_coe_iff {α β : Type*} [SeminormedAddCommGroup β]
    {D : Set α} {f : α → β} {C : ℝ} :
    supNormOn D f ≤ (C : EReal) ↔ 0 ≤ C ∧ ∀ x ∈ D, ‖f x‖ ≤ C := by
  constructor
  · intro h
    have hC0 : (0 : EReal) ≤ (C : EReal) := (supNormOn_nonneg D f).trans h
    exact ⟨by exact_mod_cast hC0, fun x hx ↦ by
      exact_mod_cast (norm_le_supNormOn hx).trans h⟩
  · rintro ⟨hC, hD⟩
    have hEq : (C : EReal) = (ENNReal.ofReal C : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC]
    rw [supNormOn_def, hEq, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hD x hx)
lemma supNormOn_mono {α β : Type*} [Norm β] {D₁ D₂ : Set α} (hD : D₁ ⊆ D₂) (f : α → β) :
    supNormOn D₁ f ≤ supNormOn D₂ f := by
  rw [supNormOn_def, supNormOn_def, EReal.coe_ennreal_le_coe_ennreal_iff]; exact biSup_mono hD
lemma supNormOn_add_le {α β : Type*} [SeminormedAddCommGroup β] (D : Set α) (f g : α → β) :
    supNormOn D (fun x ↦ f x + g x) ≤ supNormOn D f + supNormOn D g := by
  rw [supNormOn_eq_nnnorm, supNormOn_eq_nnnorm, supNormOn_eq_nnnorm, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup₂_le fun x hx ↦ ?_
  calc (‖f x + g x‖₊ : ℝ≥0∞) ≤ (‖f x‖₊ : ℝ≥0∞) + (‖g x‖₊ : ℝ≥0∞) := by
        exact_mod_cast nnNorm_add_le (f x) (g x)
    _ ≤ (⨆ y ∈ D, (‖f y‖₊ : ℝ≥0∞)) + (⨆ y ∈ D, (‖g y‖₊ : ℝ≥0∞)) :=
      add_le_add (le_biSup (fun y ↦ (‖f y‖₊ : ℝ≥0∞)) hx)
        (le_biSup (fun y ↦ (‖g y‖₊ : ℝ≥0∞)) hx)

/-- On compact `K`, continuous `f` has `supNormOn K f < ε` iff `0 < ε` and `∀ x ∈ K, ‖f x‖ < ε`. -/
theorem supNormOn_lt_coe_iff_of_isCompact {α β : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup β] {K : Set α} (hK : IsCompact K) {f : α → β}
    (hf : ContinuousOn f K) {ε : ℝ} :
    supNormOn K f < (ε : EReal) ↔ 0 < ε ∧ ∀ x ∈ K, ‖f x‖ < ε := by
  constructor
  · intro hlt
    have hε0 : (0 : EReal) < (ε : EReal) := (supNormOn_nonneg K f).trans_lt hlt
    exact ⟨by exact_mod_cast hε0, fun x hx ↦ by
      exact_mod_cast (norm_le_supNormOn hx).trans_lt hlt⟩
  · rintro ⟨hε, hpt⟩
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simpa using hε
    · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne hf.norm
      have hle : supNormOn K f ≤ (‖f x₀‖ : EReal) := by
        rw [supNormOn_le_coe_iff]; exact ⟨norm_nonneg _, fun x hx ↦ hx₀max hx⟩
      exact hle.trans_lt (by exact_mod_cast hpt x₀ hx₀K)

/-- Full-rank property `rank(W) = min(a, b)` for a real `a × b` matrix `W`. -/
def IsFullRank {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ) : Prop := W.rank = min a b
lemma isFullRank_def {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ) :
    IsFullRank W ↔ W.rank = min a b := Iff.rfl
@[simp, grind =] lemma isFullRank_iff {a b : ℕ} {W : Matrix (Fin a) (Fin b) ℝ} :
    IsFullRank W ↔ W.rank = min a b := Iff.rfl
/-- For `a ≤ b`, `W : Matrix (Fin a) (Fin b) ℝ` has full rank iff `W.mulVecLin` is surjective. -/
theorem isFullRank_iff_surjective_of_le {a b : ℕ} (hab : a ≤ b)
    (W : Matrix (Fin a) (Fin b) ℝ) : IsFullRank W ↔ Function.Surjective W.mulVecLin := by
  rw [isFullRank_iff, min_eq_left hab, Matrix.rank, ← LinearMap.range_eq_top]
  have hfin : Module.finrank ℝ (Fin a → ℝ) = a := by simp
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hfin.symm),
    fun h ↦ by rw [h, finrank_top, hfin]⟩
/-- For `b ≤ a`, `W : Matrix (Fin a) (Fin b) ℝ` has full rank iff `W.mulVecLin` is injective. -/
theorem isFullRank_iff_injective_of_ge {a b : ℕ} (hba : b ≤ a)
    (W : Matrix (Fin a) (Fin b) ℝ) : IsFullRank W ↔ Function.Injective W.mulVecLin := by
  rw [isFullRank_iff, min_eq_right hba, Matrix.rank]
  have hdim := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have hdom : Module.finrank ℝ (Fin b → ℝ) = b := by simp
  rw [hdom] at hdim; rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega
/-- A square matrix `W : Matrix (Fin n) (Fin n) ℝ` has full rank iff it is invertible. -/
theorem isFullRank_iff_isUnit {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsFullRank W ↔ IsUnit W := by
  rw [isFullRank_iff_injective_of_ge le_rfl]
  constructor
  · intro hinj; rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := ((LinearMap.hasEigenvalue_zero_tfae W.toLin').out 4 6).mp
      (by simpa [LinearMap.det_toLin'] using hdet)
    exact hv_ne (hinj (by simpa using hv0))
  · exact Matrix.mulVec_injective_of_isUnit
/-- A matrix transpose `Wᵀ` has full rank iff `W` has full rank. -/
theorem isFullRank_transpose {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ) :
    IsFullRank Wᵀ ↔ IsFullRank W := by
  rw [isFullRank_iff, isFullRank_iff, Matrix.rank_transpose, min_comm]

/-- Jacobian matrix `∂g(x) ∈ ℝ^{b × a}` of `g : (Fin a → ℝ) → (Fin b → ℝ)` at `x`. -/
noncomputable def jacobianMatrix {a b : ℕ} (g : (Fin a → ℝ) → (Fin b → ℝ)) (x : Fin a → ℝ) :
    Matrix (Fin b) (Fin a) ℝ := fun i j ↦ fderiv ℝ g x (Pi.single j 1) i
lemma jacobianMatrix_def {a b : ℕ} (g : (Fin a → ℝ) → (Fin b → ℝ)) (x : Fin a → ℝ) :
    jacobianMatrix g x = fun i j ↦ fderiv ℝ g x (Pi.single j 1) i := rfl
@[simp, grind =] lemma jacobianMatrix_apply {a b : ℕ} (g : (Fin a → ℝ) → (Fin b → ℝ))
    (x : Fin a → ℝ) (i : Fin b) (j : Fin a) :
    jacobianMatrix g x i j = fderiv ℝ g x (Pi.single j 1) i := rfl
/-- Multiplying the Jacobian matrix by a vector `v` evaluates `fderiv ℝ g x v`. -/
@[simp, grind =] theorem mulVec_jacobianMatrix {a b : ℕ} (g : (Fin a → ℝ) → (Fin b → ℝ))
    (x v : Fin a → ℝ) : jacobianMatrix g x *ᵥ v = fderiv ℝ g x v := by
  ext i
  have hv : v = ∑ j : Fin a, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply, map_smul, mul_comm]
/-- Chain rule for Jacobian matrices of composable maps at a point of differentiability. -/
theorem jacobianMatrix_comp {a b c : ℕ} {f : (Fin b → ℝ) → (Fin c → ℝ)}
    {g : (Fin a → ℝ) → (Fin b → ℝ)} {x : Fin a → ℝ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    jacobianMatrix (f ∘ g) x = jacobianMatrix f (g x) * jacobianMatrix g x := by
  ext i j
  have hcomp : fderiv ℝ (f ∘ g) x = (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := fderiv_comp x hf hg
  have hcol : (fun k ↦ jacobianMatrix g x k j) = fderiv ℝ g x (Pi.single j 1) := rfl
  have hmul := congr_fun (mulVec_jacobianMatrix f (g x) (fderiv ℝ g x (Pi.single j 1))) i
  simpa [jacobianMatrix_apply, hcomp, Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol] using
    hmul.symm
/-- Linearity of the Jacobian matrix under pointwise addition of differentiable maps. -/
theorem jacobianMatrix_add {a b : ℕ} {f g : (Fin a → ℝ) → (Fin b → ℝ)} {x : Fin a → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacobianMatrix (fun y ↦ f y + g y) x = jacobianMatrix f x + jacobianMatrix g x := by
  ext i j; simp [jacobianMatrix_apply, fderiv_fun_add hf hg]
/-- Linearity of the Jacobian matrix under scalar multiplication. -/
theorem jacobianMatrix_smul {a b : ℕ} (c : ℝ) (f : (Fin a → ℝ) → (Fin b → ℝ)) (x : Fin a → ℝ) :
    jacobianMatrix (fun y ↦ c • f y) x = c • jacobianMatrix f x := by
  ext i j
  change fderiv ℝ (c • f) x (Pi.single j 1) i = c * fderiv ℝ f x (Pi.single j 1) i
  rw [fderiv_const_smul_field]; rfl
@[simp, grind =] theorem jacobianMatrix_id {n : ℕ} (x : Fin n → ℝ) :
    jacobianMatrix (fun y : Fin n → ℝ ↦ y) x = 1 := by
  ext i j; simp [jacobianMatrix_apply, Matrix.one_apply, Pi.single_apply]

/-! ### Section 2.1: Universal Approximation, Universal Embedding, and Critical Points -/

/-- Universal approximation property of a set `S` with respect to `(C^k(X, ℝ^{n_out}), ‖·‖)`. -/
def HasUniversalApprox (k : ℕ) {n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : Set (Fin n_in → ℝ), K ⊆ X → IsCompact K →
    ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
      ∃ Φ ∈ S, supNormOn K (fun x ↦ Φ x - Ψ x) < (ε : EReal)
lemma hasUniversalApprox_def (k : ℕ) {n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))) :
    HasUniversalApprox k X S ↔
      ∀ ε : ℝ, 0 < ε → ∀ K : Set (Fin n_in → ℝ), K ⊆ X → IsCompact K →
        ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
          ∃ Φ ∈ S, supNormOn K (fun x ↦ Φ x - Ψ x) < (ε : EReal) := Iff.rfl

/-- Parameterized universal approximation property for a family `Φ` indexed by `θ ∈ Θ`. -/
def HasUniversalApproxFamily (k : ℕ) {p n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (Θ : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)) : Prop :=
  HasUniversalApprox k X (Φ '' Θ)
lemma hasUniversalApproxFamily_def (k : ℕ) {p n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (Θ : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)) :
    HasUniversalApproxFamily k X Θ Φ ↔ HasUniversalApprox k X (Φ '' Θ) := Iff.rfl
@[simp, grind =] lemma hasUniversalApproxFamily_iff {k p n_in n_out : ℕ} {X : Set (Fin n_in → ℝ)}
    {Θ : Set (Fin p → ℝ)} {Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    HasUniversalApproxFamily k X Θ Φ ↔
      ∀ ε : ℝ, 0 < ε → ∀ K : Set (Fin n_in → ℝ), K ⊆ X → IsCompact K →
        ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
          ∃ θ ∈ Θ, supNormOn K (fun x ↦ Φ θ x - Ψ x) < (ε : EReal) := by
  simp [HasUniversalApproxFamily, HasUniversalApprox]

/-- Universal embedding property of a set `S` of maps with respect to `C^k(X, ℝ^{n_out})`. -/
def HasUniversalEmbedding (k : ℕ) {n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))) : Prop :=
  ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
    ∃ Φ ∈ S, ∀ x ∈ X, Φ x = Ψ x
lemma hasUniversalEmbedding_def (k : ℕ) {n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))) :
    HasUniversalEmbedding k X S ↔
      ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
        ∃ Φ ∈ S, ∀ x ∈ X, Φ x = Ψ x := Iff.rfl

/-- Parameterized universal embedding property for a family `Φ` indexed by `θ ∈ Θ`. -/
def HasUniversalEmbeddingFamily (k : ℕ) {p n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (Θ : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)) : Prop :=
  HasUniversalEmbedding k X (Φ '' Θ)
lemma hasUniversalEmbeddingFamily_def (k : ℕ) {p n_in n_out : ℕ} (X : Set (Fin n_in → ℝ))
    (Θ : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)) :
    HasUniversalEmbeddingFamily k X Θ Φ ↔ HasUniversalEmbedding k X (Φ '' Θ) := Iff.rfl
@[simp, grind =] lemma hasUniversalEmbeddingFamily_iff {k p n_in n_out : ℕ}
    {X : Set (Fin n_in → ℝ)} {Θ : Set (Fin p → ℝ)}
    {Φ : (Fin p → ℝ) → (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    HasUniversalEmbeddingFamily k X Θ Φ ↔
      ∀ Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ), ContDiffOn ℝ k Ψ X →
        ∃ θ ∈ Θ, ∀ x ∈ X, Φ θ x = Ψ x := by
  simp [HasUniversalEmbeddingFamily, HasUniversalEmbedding]

/-- Universal embedding implies universal approximation on every set `X`. -/
theorem HasUniversalEmbedding.hasUniversalApprox {k n_in n_out : ℕ} {X : Set (Fin n_in → ℝ)}
    {S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))} (h : HasUniversalEmbedding k X S) :
    HasUniversalApprox k X S := by
  intro ε hε K hKX _hK Ψ hΨ; obtain ⟨Φ, hΦS, hEq⟩ := h Ψ hΨ; refine ⟨Φ, hΦS, ?_⟩
  have hle : supNormOn K (fun x ↦ Φ x - Ψ x) ≤ ((0 : ℝ) : EReal) := by
    rw [supNormOn_le_coe_iff]; exact ⟨le_rfl, fun x hx ↦ by simp [hEq x (hKX hx)]⟩
  exact hle.trans_lt (by exact_mod_cast hε)

/-- Input gradient `∇_x Φ(x) ∈ ℝ^{n_in}` of a scalar map `Φ : (Fin n_in → ℝ) → ℝ` at `x`. -/
noncomputable def inputGrad {n_in : ℕ} (Φ : (Fin n_in → ℝ) → ℝ) (x : Fin n_in → ℝ) : Fin n_in → ℝ :=
  fun j ↦ fderiv ℝ Φ x (Pi.single j 1)
lemma inputGrad_def {n_in : ℕ} (Φ : (Fin n_in → ℝ) → ℝ) (x : Fin n_in → ℝ) :
    inputGrad Φ x = fun j ↦ fderiv ℝ Φ x (Pi.single j 1) := rfl
@[simp, grind =] lemma inputGrad_apply {n_in : ℕ} (Φ : (Fin n_in → ℝ) → ℝ) (x : Fin n_in → ℝ)
    (j : Fin n_in) : inputGrad Φ x j = fderiv ℝ Φ x (Pi.single j 1) := rfl
/-- The input gradient at `x` vanishes iff the Fréchet derivative `fderiv ℝ Φ x` is `0`. -/
@[simp, grind =] theorem inputGrad_eq_zero_iff {n_in : ℕ} {Φ : (Fin n_in → ℝ) → ℝ}
    {x : Fin n_in → ℝ} : inputGrad Φ x = 0 ↔ fderiv ℝ Φ x = 0 := by
  constructor
  · intro h; ext v
    have hv : v = ∑ j : Fin n_in, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congr_fun h j; simp [inputGrad_apply] at hj; simp [map_smul, hj]
  · intro h; ext j; simp [inputGrad_apply, h]
/-- Expresses `inputGrad Φ x` as the transpose of the `1 × n_in` Jacobian applied to `1`. -/
theorem inputGrad_eq_transpose_jacobian {n_in : ℕ} (Φ : (Fin n_in → ℝ) → ℝ)
    (x : Fin n_in → ℝ) (hΦ : DifferentiableAt ℝ Φ x) :
    inputGrad Φ x =
      (jacobianMatrix (fun (y : Fin n_in → ℝ) (_ : Fin 1) ↦ Φ y) x)ᵀ *ᵥ (fun _ ↦ 1) := by
  ext j
  have hf : fderiv ℝ (fun (y : Fin n_in → ℝ) (_ : Fin 1) ↦ Φ y) x =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ fderiv ℝ Φ x := fderiv_pi fun _ ↦ hΦ
  simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply, hf]
/-- One-dimensional bridge identifying `inputGrad Φ x 0` with scalar `deriv`. -/
theorem inputGrad_fin_one_apply (Φ : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    inputGrad Φ x 0 = deriv (fun t : ℝ ↦ Φ (fun _ ↦ t)) (x 0) := by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  by_cases hΦ : DifferentiableAt ℝ Φ x
  · have hx : L (x 0) = x := by ext i; fin_cases i; rfl
    have hcomp : HasFDerivAt (Φ ∘ L) ((fderiv ℝ Φ x).comp L) (x 0) := by
      rw [← hx] at hΦ; simpa [hx] using hΦ.hasFDerivAt.comp (x 0) L.hasFDerivAt
    have hd : deriv (Φ ∘ L) (x 0) = ((fderiv ℝ Φ x).comp L) 1 := hcomp.hasDerivAt.deriv
    have hsingle : L 1 = Pi.single 0 1 := by ext i; fin_cases i; rfl
    simpa [Function.comp_def, L, hsingle] using hd.symm
  · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Φ (fun _ ↦ t)) (x 0) := by
      intro hd; let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have heq : Φ = (fun t : ℝ ↦ Φ (fun _ ↦ t)) ∘ P := by ext y; congr 1; ext i; fin_cases i; rfl
      rw [heq] at hΦ; exact hΦ (hd.comp x P.differentiableAt)
    simp [inputGrad_apply, fderiv_zero_of_not_differentiableAt hΦ,
      deriv_zero_of_not_differentiableAt hnd]

/-- Quadratic test target `Ψ_z(x) = ∑_{j=1}^{n_in} (x_j - z_j)^2` centered at `z`. -/
def quadraticTarget {n_in : ℕ} (z x : Fin n_in → ℝ) : ℝ := ∑ j : Fin n_in, (x j - z j) ^ 2
lemma quadraticTarget_def {n_in : ℕ} (z x : Fin n_in → ℝ) :
    quadraticTarget z x = ∑ j : Fin n_in, (x j - z j) ^ 2 := rfl
@[simp, grind =] lemma quadraticTarget_self {n_in : ℕ} (z : Fin n_in → ℝ) :
    quadraticTarget z z = 0 := by simp [quadraticTarget]
lemma quadraticTarget_nonneg {n_in : ℕ} (z x : Fin n_in → ℝ) : 0 ≤ quadraticTarget z x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
lemma contDiff_quadraticTarget {n_in : ℕ} {k : WithTop ℕ∞} (z : Fin n_in → ℝ) :
    ContDiff ℝ k (quadraticTarget z) := by unfold quadraticTarget; fun_prop

private lemma r_sq_le_quadraticTarget_of_mem_sphere {n_in : ℕ} (hn : 0 < n_in)
    {z x : Fin n_in → ℝ} {r : ℝ} (hx : x ∈ Metric.sphere z r) : r ^ 2 ≤ quadraticTarget z x := by
  have hnorm : ‖x - z‖ = r := by simpa [dist_eq_norm] using hx
  have : Nonempty (Fin n_in) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖(x - z) j‖₊)
  have hsup : ‖x - z‖ = |x j₀ - z j₀| := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj₀]; simp [Real.norm_eq_abs]
  rw [show r ^ 2 = (x j₀ - z j₀) ^ 2 by rw [← hnorm, hsup, sq_abs], quadraticTarget_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - z j)) (Finset.mem_univ j₀)

/-- Scalar lower bound on uniform approximation of `quadraticTarget z` by maps without critical
points: on any nonempty open `X ⊆ ℝ^{n_in}` with `0 < n_in`, there exist compact `K ⊆ X`,
`z ∈ interior K`, and `μ > 0` with `(μ : EReal) ≤ supNormOn K (Φ - Ψ_z)`. -/
theorem exists_compact_quadraticTarget_lower_bound {n_in : ℕ} (hn : 0 < n_in)
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty) :
    ∃ (K : Set (Fin n_in → ℝ)) (z : Fin n_in → ℝ) (μ : ℝ),
      K ⊆ X ∧ IsCompact K ∧ (interior K).Nonempty ∧ z ∈ interior K ∧ 0 < μ ∧
      ∀ Φ : (Fin n_in → ℝ) → ℝ, ContDiffOn ℝ 1 Φ X →
        (∀ x ∈ X, inputGrad Φ x ≠ 0) →
        (μ : EReal) ≤ supNormOn K (fun x ↦ Φ x - quadraticTarget z x) := by
  obtain ⟨z, hzX⟩ := hX_ne
  obtain ⟨R, hRpos, hball⟩ := Metric.isOpen_iff.mp hX_open z hzX
  set r : ℝ := R / 2; have hrpos : 0 < r := half_pos hRpos
  set K : Set (Fin n_in → ℝ) := Metric.closedBall z r
  have hKX : K ⊆ X := (Metric.closedBall_subset_ball (half_lt_self hRpos)).trans hball
  have hK_comp : IsCompact K := isCompact_closedBall z r
  have hintK : z ∈ interior K := by
    rw [interior_closedBall z hrpos.ne']; exact Metric.mem_ball_self hrpos
  refine ⟨K, z, r ^ 2 / 2, hKX, hK_comp, ⟨z, hintK⟩, hintK, half_pos (sq_pos_of_pos hrpos), ?_⟩
  intro Φ hΦ_diff hΦ_grad; by_contra hlt; push Not at hlt
  have hΦ_cont : ContinuousOn Φ K := (hΦ_diff.continuousOn).mono hKX
  have hdiff_cont : ContinuousOn (fun x ↦ Φ x - quadraticTarget z x) K :=
    hΦ_cont.sub (contDiff_quadraticTarget (k := (1 : WithTop ℕ∞)) z).continuous.continuousOn
  rw [supNormOn_lt_coe_iff_of_isCompact hK_comp hdiff_cont] at hlt
  obtain ⟨_, hpt⟩ := hlt
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_comp.exists_isMinOn ⟨z, Metric.mem_closedBall_self hrpos.le⟩
    hΦ_cont
  have hx₀_not_int : x₀ ∉ Metric.ball z r := fun hx₀_ball ↦
    hΦ_grad x₀ (hKX hx₀K) <| inputGrad_eq_zero_iff.mpr <|
      (hx₀min.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀_ball)
        Metric.ball_subset_closedBall)).fderiv_eq_zero
  have hx₀_sphere : x₀ ∈ Metric.sphere z r := Metric.mem_sphere.mpr
    (le_antisymm hx₀K (not_lt.mp (by simpa [Metric.mem_ball] using hx₀_not_int)))
  have hQ_ge := r_sq_le_quadraticTarget_of_mem_sphere hn hx₀_sphere
  have hz_bound : |Φ z - quadraticTarget z z| < r ^ 2 / 2 := by
    simpa [Real.norm_eq_abs] using hpt z (Metric.mem_closedBall_self hrpos.le)
  have hx₀_bound : |Φ x₀ - quadraticTarget z x₀| < r ^ 2 / 2 := by
    simpa [Real.norm_eq_abs] using hpt x₀ hx₀K
  rw [quadraticTarget_self, sub_zero] at hz_bound
  have hmin_le : Φ x₀ ≤ Φ z := hx₀min (Metric.mem_closedBall_self hrpos.le)
  linarith [(abs_lt.mp hz_bound).2, (abs_lt.mp hx₀_bound).1]

/-- Maps in `C^1(X, ℝ^{n_out})` on a nonempty open domain `X ⊆ ℝ^{n_in}` whose every member has at
least one output component without critical points on `X` cannot possess the `C^k` universal
approximation property for any `k ≥ 0`. -/
theorem not_hasUniversalApprox_of_no_critical_points (k : ℕ) {n_in n_out : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {S : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ))} (hS_reg : ∀ Φ ∈ S, ContDiffOn ℝ 1 Φ X)
    (hS_grad : ∀ Φ ∈ S, ∃ i : Fin n_out, ∀ x ∈ X, inputGrad (fun y ↦ Φ y i) x ≠ 0) :
    ¬ HasUniversalApprox k X S := by
  intro hUA; by_cases hout : 0 < n_out
  · by_cases hin : 0 < n_in
    · obtain ⟨K, z, μ, hKX, hK_comp, -, -, hμ, hbound⟩ :=
        exists_compact_quadraticTarget_lower_bound hin hX_open hX_ne
      let Ψ : (Fin n_in → ℝ) → (Fin n_out → ℝ) := fun x _ ↦ quadraticTarget z x
      have hΨ : ContDiffOn ℝ k Ψ X :=
        (contDiff_pi.mpr fun _ ↦ contDiff_quadraticTarget z).contDiffOn
      obtain ⟨Φ, hΦS, happrox⟩ := hUA μ hμ K hKX hK_comp Ψ hΨ
      obtain ⟨i, hi_grad⟩ := hS_grad Φ hΦS
      let pi_i : (Fin n_out → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hΦi_reg : ContDiffOn ℝ 1 (fun y ↦ Φ y i) X :=
        pi_i.contDiff.comp_contDiffOn (hS_reg Φ hΦS)
      have hle_comp : supNormOn K (fun x ↦ Φ x i - quadraticTarget z x) ≤
          supNormOn K (fun x ↦ Φ x - Ψ x) := by
        rw [supNormOn_def, supNormOn_def, EReal.coe_ennreal_le_coe_ennreal_iff]
        refine iSup₂_le fun x hx ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
          (le_biSup (fun y ↦ ENNReal.ofReal ‖Φ y - Ψ y‖) hx)
        simpa [Ψ] using norm_le_pi_norm (Φ x - Ψ x) i
      exact not_lt_of_ge ((hbound (fun y ↦ Φ y i) hΦi_reg hi_grad).trans hle_comp) happrox
    · have hin0 : n_in = 0 := Nat.eq_zero_of_not_pos hin; subst hin0
      obtain ⟨x₀, hx₀⟩ := hX_ne
      obtain ⟨Φ, hΦS, -⟩ := hUA 1 one_pos ∅ (Set.empty_subset _) isCompact_empty 0 contDiffOn_const
      obtain ⟨i, hi_grad⟩ := hS_grad Φ hΦS
      exact hi_grad x₀ hx₀ (by ext j; exact Fin.elim0 j)
  · have hout0 : n_out = 0 := Nat.eq_zero_of_not_pos hout; subst hout0
    obtain ⟨Φ, hΦS, -⟩ := hUA 1 one_pos ∅ (Set.empty_subset _) isCompact_empty 0 contDiffOn_const
    obtain ⟨i, -⟩ := hS_grad Φ hΦS; exact Fin.elim0 i

/-! ### Section 2.2: Residual Neural Networks and Canonical ResNets -/

/-- General residual neural network architecture with `L` hidden layers of width `n_hid`. -/
@[ext]
structure ResNetArch (n_in n_hid n_out L : ℕ) where
  /-- Skip connection scaling parameter `ε`. -/
  skipParam : ℝ
  /-- Residual channel scaling parameter `δ`. -/
  resParam : ℝ
  /-- Parameter dimension `p_l` of each hidden layer `l`. -/
  paramDim : Fin L → ℕ
  /-- Input transformation `λ : ℝ^{n_in} → ℝ^{n_hid}`. -/
  inputMap : (Fin n_in → ℝ) → (Fin n_hid → ℝ)
  /-- Output transformation `λ̃ : ℝ^{n_hid} → ℝ^{n_out}`. -/
  outputMap : (Fin n_hid → ℝ) → (Fin n_out → ℝ)
  /-- Layer residual functions `f_l : ℝ^{n_hid} × ℝ^{p_l} → ℝ^{n_hid}`. -/
  resFunc : (l : Fin L) → (Fin n_hid → ℝ) → (Fin (paramDim l) → ℝ) → (Fin n_hid → ℝ)
  /-- Chosen layer parameter vectors `θ_l ∈ ℝ^{p_l}`. -/
  params : (l : Fin L) → (Fin (paramDim l) → ℝ)

namespace ResNetArch

/-- Channel ratio `α = δ / ε` of a residual neural network. -/
noncomputable def channelRatio {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) : ℝ := net.resParam / net.skipParam
lemma channelRatio_def {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L) :
    net.channelRatio = net.resParam / net.skipParam := rfl
lemma channelRatio_pos {n_in n_hid n_out L : ℕ} {net : ResNetArch n_in n_hid n_out L}
    (hε : 0 < net.skipParam) (hδ : 0 < net.resParam) : 0 < net.channelRatio := div_pos hδ hε

/-- Iterative hidden-state map `h_l(h_0)` for `l : Fin (L + 1)`. -/
def hiddenState {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L) :
    Fin (L + 1) → (Fin n_hid → ℝ) → (Fin n_hid → ℝ) :=
  Fin.induction (fun h₀ ↦ h₀) (fun l prev h₀ ↦
    net.skipParam • prev h₀ + net.resParam • net.resFunc l (prev h₀) (net.params l))
lemma hiddenState_def {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L) :
    net.hiddenState = Fin.induction (fun h₀ ↦ h₀) (fun l prev h₀ ↦
      net.skipParam • prev h₀ + net.resParam • net.resFunc l (prev h₀) (net.params l)) := rfl
@[simp, grind =] lemma hiddenState_zero {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (h₀ : Fin n_hid → ℝ) : net.hiddenState 0 h₀ = h₀ := rfl
@[simp, grind =] lemma hiddenState_succ {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin L) (h₀ : Fin n_hid → ℝ) :
    net.hiddenState l.succ h₀ = net.skipParam • net.hiddenState l.castSucc h₀ +
      net.resParam • net.resFunc l (net.hiddenState l.castSucc h₀) (net.params l) := by
  simp [hiddenState]

/-- Hidden state `h_l(λ(x))` at layer `l : Fin (L + 1)` evaluated at network input `x`. -/
def hiddenAt {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L)
    (l : Fin (L + 1)) (x : Fin n_in → ℝ) : Fin n_hid → ℝ :=
  net.hiddenState l (net.inputMap x)
lemma hiddenAt_def {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L)
    (l : Fin (L + 1)) (x : Fin n_in → ℝ) :
    net.hiddenAt l x = net.hiddenState l (net.inputMap x) := rfl
@[simp, grind =] lemma hiddenAt_zero {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    net.hiddenAt 0 x = net.inputMap x := rfl
@[simp, grind =] lemma hiddenAt_succ {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin L) (x : Fin n_in → ℝ) :
    net.hiddenAt l.succ x = net.skipParam • net.hiddenAt l.castSucc x +
      net.resParam • net.resFunc l (net.hiddenAt l.castSucc x) (net.params l) := by
  simp [hiddenAt]

/-- Input-output map `Φ(x) = λ̃(h_L(λ(x)))` realized by `net`. -/
def eval {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    Fin n_out → ℝ := net.outputMap (net.hiddenAt (Fin.last L) x)
lemma eval_def {n_in n_hid n_out L : ℕ} (net : ResNetArch n_in n_hid n_out L)
    (x : Fin n_in → ℝ) : net.eval x = net.outputMap (net.hiddenAt (Fin.last L) x) := rfl

/-- `C^k` smoothness of the input map, output map, and layer residual functions. -/
def IsRegular {n_in n_hid n_out L : ℕ} (k : ℕ) (net : ResNetArch n_in n_hid n_out L) : Prop :=
  ContDiff ℝ k net.inputMap ∧ ContDiff ℝ k net.outputMap ∧
    ∀ l : Fin L, ContDiff ℝ k (fun h ↦ net.resFunc l h (net.params l))
lemma isRegular_def {n_in n_hid n_out L : ℕ} (k : ℕ) (net : ResNetArch n_in n_hid n_out L) :
    net.IsRegular k ↔ ContDiff ℝ k net.inputMap ∧ ContDiff ℝ k net.outputMap ∧
      ∀ l : Fin L, ContDiff ℝ k (fun h ↦ net.resFunc l h (net.params l)) := Iff.rfl

/-- Well-formedness of a `C^k` ResNet (`ε, δ > 0`, `0 < n_hid`, and `IsRegular k`). -/
def IsWellFormed {n_in n_hid n_out L : ℕ} (k : ℕ) (net : ResNetArch n_in n_hid n_out L) : Prop :=
  0 < net.skipParam ∧ 0 < net.resParam ∧ 0 < n_hid ∧ net.IsRegular k
lemma isWellFormed_def {n_in n_hid n_out L : ℕ} (k : ℕ) (net : ResNetArch n_in n_hid n_out L) :
    net.IsWellFormed k ↔ 0 < net.skipParam ∧ 0 < net.resParam ∧ 0 < n_hid ∧ net.IsRegular k :=
  Iff.rfl
lemma IsWellFormed.isRegular {n_in n_hid n_out L : ℕ} {k : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (h : net.IsWellFormed k) : net.IsRegular k := h.2.2.2

/-- Every hidden-state map `net.hiddenState m` is `C^k` when the residual functions are `C^k`. -/
theorem contDiff_hiddenState {n_in n_hid n_out L : ℕ} {k : ℕ}
    {net : ResNetArch n_in n_hid n_out L}
    (hf : ∀ l : Fin L, ContDiff ℝ k (fun h ↦ net.resFunc l h (net.params l))) (m : Fin (L + 1)) :
    ContDiff ℝ k (net.hiddenState m) := by
  induction m using Fin.induction with
  | zero => exact (show net.hiddenState 0 = fun h₀ ↦ h₀ from rfl) ▸ contDiff_id
  | succ l ih =>
    have hstep : net.hiddenState l.succ = fun h₀ ↦
        net.skipParam • net.hiddenState l.castSucc h₀ +
          net.resParam • net.resFunc l (net.hiddenState l.castSucc h₀) (net.params l) := by
      ext h₀ i; simp
    rw [hstep]
    exact (ih.const_smul net.skipParam).add (((hf l).comp ih).const_smul net.resParam)

/-- Every hidden layer `net.hiddenAt m` is `C^k` for a `C^k`-regular ResNet. -/
theorem contDiff_hiddenAt {n_in n_hid n_out L : ℕ} {k : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hreg : net.IsRegular k) (m : Fin (L + 1)) :
    ContDiff ℝ k (net.hiddenAt m) := (net.contDiff_hiddenState hreg.2.2 m).comp hreg.1

/-- The input-output map `net.eval` of a `C^k`-regular ResNet is `C^k` on `ℝ^{n_in}`. -/
theorem contDiff_eval {n_in n_hid n_out L : ℕ} {k : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hreg : net.IsRegular k) : ContDiff ℝ k net.eval :=
  hreg.2.1.comp (net.contDiff_hiddenAt hreg (Fin.last L))

/-- Non-augmented classification (`n_hid ≤ n_in`) for a ResNet architecture. -/
def IsNonAugmented {n_in n_hid n_out L : ℕ} (_net : ResNetArch n_in n_hid n_out L) : Prop :=
  n_hid ≤ n_in
@[simp, grind =] lemma isNonAugmented_iff {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} : net.IsNonAugmented ↔ n_hid ≤ n_in := Iff.rfl

/-- Augmented classification (`n_in < n_hid`) for a ResNet architecture. -/
def IsAugmented {n_in n_hid n_out L : ℕ} (_net : ResNetArch n_in n_hid n_out L) : Prop :=
  n_in < n_hid
@[simp, grind =] lemma isAugmented_iff {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} : net.IsAugmented ↔ n_in < n_hid := Iff.rfl

end ResNetArch

/-- Parameter tuple `θ = (W, W̃, b, b̃)` of a canonical two-affine block. -/
@[ext]
structure CanonicalLayer (a m c : ℕ) where
  /-- Inner weight matrix `W ∈ ℝ^{m × a}`. -/
  W : Matrix (Fin m) (Fin a) ℝ
  /-- Outer weight matrix `W̃ ∈ ℝ^{c × m}`. -/
  Wtilde : Matrix (Fin c) (Fin m) ℝ
  /-- Inner bias vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Outer bias vector `b̃ ∈ ℝ^c`. -/
  btilde : Fin c → ℝ

namespace CanonicalLayer

/-- Pre-activated state `a(h) = W h + b ∈ ℝ^m`. -/
def preAct {a m c : ℕ} (θ : CanonicalLayer a m c) (h : Fin a → ℝ) : Fin m → ℝ :=
  θ.W *ᵥ h + θ.b
lemma preAct_def {a m c : ℕ} (θ : CanonicalLayer a m c) (h : Fin a → ℝ) :
    θ.preAct h = θ.W *ᵥ h + θ.b := rfl
@[simp, grind =] lemma preAct_apply {a m c : ℕ} (θ : CanonicalLayer a m c) (h : Fin a → ℝ)
    (i : Fin m) : θ.preAct h i = (θ.W *ᵥ h) i + θ.b i := rfl

/-- Canonical layer realization `f(h, θ) = W̃ σ(W h + b) + b̃` using `NeuralNetwork.multidimAct`. -/
def eval {a m c : ℕ} (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (h : Fin a → ℝ) : Fin c → ℝ :=
  θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h) + θ.btilde
lemma eval_def {a m c : ℕ} (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (h : Fin a → ℝ) :
    θ.eval σ h = θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h) + θ.btilde := rfl
@[simp, grind =] lemma eval_apply {a m c : ℕ} (σ : ℝ → ℝ) (θ : CanonicalLayer a m c)
    (h : Fin a → ℝ) (i : Fin c) :
    θ.eval σ h i = (θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h)) i + θ.btilde i := rfl

/-- Inner affine map `(W, b)` viewed as a `NeuralNetwork.AffineLayer a m`. -/
def toAffineLayerInner {a m c : ℕ} (θ : CanonicalLayer a m c) : NeuralNetwork.AffineLayer a m :=
  ⟨θ.W, θ.b⟩
/-- Outer affine map `(W̃, b̃)` viewed as a `NeuralNetwork.AffineLayer m c`. -/
def toAffineLayerOuter {a m c : ℕ} (θ : CanonicalLayer a m c) : NeuralNetwork.AffineLayer m c :=
  ⟨θ.Wtilde, θ.btilde⟩
lemma preAct_eq_affineLayer_eval {a m c : ℕ} (θ : CanonicalLayer a m c) (h : Fin a → ℝ) :
    θ.preAct h = θ.toAffineLayerInner.eval h := rfl
lemma eval_eq_affineLayer {a m c : ℕ} (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (h : Fin a → ℝ) :
    θ.eval σ h =
      θ.toAffineLayerOuter.eval (NeuralNetwork.multidimAct σ (θ.toAffineLayerInner.eval h)) :=
  rfl

lemma contDiff_preAct {a m c : ℕ} {k : WithTop ℕ∞} (θ : CanonicalLayer a m c) :
    ContDiff ℝ k θ.preAct := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun h : Fin a → ℝ ↦ (∑ j : Fin a, θ.W i j * h j) + θ.b i; fun_prop

/-- If `σ : ℝ → ℝ` is `C^k`, then the canonical block `θ.eval σ` is `C^k`. -/
theorem contDiff_eval {a m c : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (θ : CanonicalLayer a m c) : ContDiff ℝ k (θ.eval σ) := by
  have hact : ContDiff ℝ k (fun y : Fin m → ℝ ↦ NeuralNetwork.multidimAct σ y) :=
    contDiff_pi.mpr fun i ↦ hσ.comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i)
  have hlin : ContDiff ℝ k (fun z : Fin m → ℝ ↦ θ.Wtilde *ᵥ z + θ.btilde) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ k fun z : Fin m → ℝ ↦ (∑ j : Fin m, θ.Wtilde i j * z j) + θ.btilde i
    fun_prop
  exact hlin.comp (hact.comp θ.contDiff_preAct)

private lemma jacobianMatrix_affine {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (v : Fin q → ℝ)
    (x : Fin p → ℝ) : jacobianMatrix (fun y : Fin p → ℝ ↦ M *ᵥ y + v) x = M := by
  let L : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ) := Matrix.mulVecLin M |>.toContinuousLinearMap
  have hf : fderiv ℝ (fun y : Fin p → ℝ ↦ M *ᵥ y + v) x = L := (L.hasFDerivAt.add_const v).fderiv
  ext i j; simp [jacobianMatrix_apply, hf, L, Matrix.mulVec_single]

private lemma jacobianMatrix_multidimAct {m : ℕ} {σ : ℝ → ℝ} {z : Fin m → ℝ}
    (hσ : ∀ i : Fin m, DifferentiableAt ℝ σ (z i)) :
    jacobianMatrix (NeuralNetwork.multidimAct σ) z =
      Matrix.diagonal (fun i : Fin m ↦ deriv σ (z i)) := by
  have hpi : HasFDerivAt (NeuralNetwork.multidimAct σ)
      (ContinuousLinearMap.pi fun i : Fin m ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv σ (z i))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)) z :=
    hasFDerivAt_pi.mpr fun i ↦ (hσ i).hasDerivAt.hasFDerivAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
  ext i j; simp [jacobianMatrix_apply, hpi.fderiv, Matrix.diagonal_apply, Pi.single_apply]

/-- Explicit Jacobian `∂_h(θ.eval σ)(h) = W̃ diag(σ'(W h + b)) W` under pointwise
differentiability of `σ` at `θ.preAct h`. -/
theorem jacobianMatrix_eval_of_differentiableAt {a m c : ℕ} {σ : ℝ → ℝ}
    (θ : CanonicalLayer a m c) (h : Fin a → ℝ)
    (hσ : ∀ i : Fin m, DifferentiableAt ℝ σ (θ.preAct h i)) :
    jacobianMatrix (θ.eval σ) h =
      θ.Wtilde * Matrix.diagonal (fun i ↦ deriv σ (θ.preAct h i)) * θ.W := by
  let g₁ : (Fin a → ℝ) → (Fin m → ℝ) := θ.preAct
  let g₂ : (Fin m → ℝ) → (Fin m → ℝ) := NeuralNetwork.multidimAct σ
  let g₃ : (Fin m → ℝ) → (Fin c → ℝ) := fun z ↦ θ.Wtilde *ᵥ z + θ.btilde
  have hg₁ : DifferentiableAt ℝ g₁ h :=
    (θ.contDiff_preAct (k := (1 : WithTop ℕ∞))).differentiable one_ne_zero h
  have hg₂ : DifferentiableAt ℝ g₂ (g₁ h) :=
    differentiableAt_pi.mpr fun i ↦ (hσ i).comp (g₁ h) (differentiableAt_apply i (g₁ h))
  have hg₃ : DifferentiableAt ℝ g₃ (g₂ (g₁ h)) :=
    ((Matrix.mulVecLin θ.Wtilde |>.toContinuousLinearMap).differentiableAt
      (x := g₂ (g₁ h))).add_const θ.btilde
  rw [show θ.eval σ = (g₃ ∘ g₂) ∘ g₁ from rfl, jacobianMatrix_comp (hg₃.comp (g₁ h) hg₂) hg₁,
    jacobianMatrix_comp hg₃ hg₂]
  change jacobianMatrix (fun z ↦ θ.Wtilde *ᵥ z + θ.btilde) _ *
      jacobianMatrix (NeuralNetwork.multidimAct σ) (θ.preAct h) *
      jacobianMatrix (fun y ↦ θ.W *ᵥ y + θ.b) h = _
  rw [jacobianMatrix_affine, jacobianMatrix_multidimAct hσ, jacobianMatrix_affine]

/-- Explicit Jacobian `∂_h(θ.eval σ)(h) = W̃ diag(σ'(W h + b)) W` for `σ ∈ C^1(ℝ, ℝ)`. -/
theorem jacobianMatrix_eval {a m c : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (θ : CanonicalLayer a m c) (h : Fin a → ℝ) :
    jacobianMatrix (θ.eval σ) h =
      θ.Wtilde * Matrix.diagonal (fun i ↦ deriv σ (θ.preAct h i)) * θ.W :=
  θ.jacobianMatrix_eval_of_differentiableAt h fun i ↦
    (hσ.differentiable one_ne_zero) (θ.preAct h i)

/-- Flattens `CanonicalLayer a m c` into `Fin (m * a + c * m + m + c) → ℝ`. -/
def flatten {a m c : ℕ} (θ : CanonicalLayer a m c) : Fin (m * a + c * m + m + c) → ℝ :=
  Fin.append (Fin.append (Fin.append
    (fun k : Fin (m * a) ↦ θ.W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun k : Fin (c * m) ↦ θ.Wtilde (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) θ.b)
    θ.btilde

/-- Reconstructs `CanonicalLayer a m c` from a flattened coordinate vector. -/
def unflatten {a m c : ℕ} (v : Fin (m * a + c * m + m + c) → ℝ) : CanonicalLayer a m c where
  W i j := v (Fin.castAdd c (Fin.castAdd m (Fin.castAdd (c * m) (finProdFinEquiv (i, j)))))
  Wtilde i j := v (Fin.castAdd c (Fin.castAdd m (Fin.natAdd (m * a) (finProdFinEquiv (i, j)))))
  b i := v (Fin.castAdd c (Fin.natAdd (m * a + c * m) i))
  btilde i := v (Fin.natAdd (m * a + c * m + m) i)

@[simp, grind =] lemma unflatten_flatten {a m c : ℕ} (θ : CanonicalLayer a m c) :
    unflatten (θ.flatten) = θ := by
  have hsymm {p q : ℕ} (i : Fin p) (j : Fin q) :
      finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) :=
    finProdFinEquiv.symm_apply_apply (i, j)
  ext i j <;> simp only [flatten, unflatten, Fin.append_left, Fin.append_right, hsymm]

end CanonicalLayer

/-- Canonical ResNet architecture with two-affine residual blocks. -/
@[ext]
structure CanonicalResNetArch (n_in n_hid n_out L : ℕ) where
  /-- Skip connection scaling parameter `ε`. -/
  skipParam : ℝ
  /-- Residual channel scaling parameter `δ`. -/
  resParam : ℝ
  /-- Intermediate pre-activation dimensions `m_l` for `l : Fin L`. -/
  interDim : Fin L → ℕ
  /-- Input transformation `λ : ℝ^{n_in} → ℝ^{n_hid}`. -/
  inputMap : (Fin n_in → ℝ) → (Fin n_hid → ℝ)
  /-- Output transformation `λ̃ : ℝ^{n_hid} → ℝ^{n_out}`. -/
  outputMap : (Fin n_hid → ℝ) → (Fin n_out → ℝ)
  /-- Scalar activation functions `σ_l : ℝ → ℝ` applied coordinatewise at layer `l`. -/
  act : Fin L → ℝ → ℝ
  /-- Layer weights and biases `θ_l = (W_l, W̃_l, b_l, b̃_l)`. -/
  layerParams : (l : Fin L) → CanonicalLayer n_hid (interDim l) n_hid

namespace CanonicalResNetArch

/-- Embeds a `CanonicalResNetArch` into a general `ResNetArch` via parameter flattening. -/
def toResNetArch {n_in n_hid n_out L : ℕ} (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    ResNetArch n_in n_hid n_out L where
  skipParam := cnet.skipParam
  resParam := cnet.resParam
  paramDim l := cnet.interDim l * n_hid + n_hid * cnet.interDim l + cnet.interDim l + n_hid
  inputMap := cnet.inputMap
  outputMap := cnet.outputMap
  resFunc l h v := (CanonicalLayer.unflatten v).eval (cnet.act l) h
  params l := (cnet.layerParams l).flatten

@[simp, grind =] lemma toResNetArch_skipParam {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.toResNetArch.skipParam = cnet.skipParam := rfl
@[simp, grind =] lemma toResNetArch_resParam {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.toResNetArch.resParam = cnet.resParam := rfl
@[simp, grind =] lemma toResNetArch_inputMap {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.toResNetArch.inputMap = cnet.inputMap := rfl
@[simp, grind =] lemma toResNetArch_outputMap {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.toResNetArch.outputMap = cnet.outputMap := rfl
@[simp, grind =] lemma toResNetArch_resFunc_params {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (l : Fin L) (h : Fin n_hid → ℝ) :
    cnet.toResNetArch.resFunc l h (cnet.toResNetArch.params l) =
      (cnet.layerParams l).eval (cnet.act l) h := by simp [toResNetArch]
@[simp, grind =] lemma toResNetArch_channelRatio {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.toResNetArch.channelRatio = cnet.resParam / cnet.skipParam := rfl
@[simp, grind =] lemma toResNetArch_paramDim {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (l : Fin L) :
    cnet.toResNetArch.paramDim l =
      cnet.interDim l * n_hid + n_hid * cnet.interDim l + cnet.interDim l + n_hid := rfl

/-- Input-output map realized by a canonical ResNet. -/
def eval {n_in n_hid n_out L : ℕ} (cnet : CanonicalResNetArch n_in n_hid n_out L)
    (x : Fin n_in → ℝ) : Fin n_out → ℝ := cnet.toResNetArch.eval x
lemma eval_def {n_in n_hid n_out L : ℕ} (cnet : CanonicalResNetArch n_in n_hid n_out L)
    (x : Fin n_in → ℝ) : cnet.eval x = cnet.toResNetArch.eval x := rfl
@[simp, grind =] lemma eval_eq_toResNetArch_eval {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) : cnet.eval = cnet.toResNetArch.eval := rfl

/-- `C^k` regularity of a canonical ResNet (`λ, λ̃ ∈ C^k` and `σ_l ∈ C^k(ℝ, ℝ)`). -/
def IsRegular {n_in n_hid n_out L : ℕ} (k : ℕ)
    (cnet : CanonicalResNetArch n_in n_hid n_out L) : Prop :=
  ContDiff ℝ k cnet.inputMap ∧ ContDiff ℝ k cnet.outputMap ∧ ∀ l : Fin L, ContDiff ℝ k (cnet.act l)
lemma isRegular_def {n_in n_hid n_out L : ℕ} (k : ℕ)
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.IsRegular k ↔ ContDiff ℝ k cnet.inputMap ∧ ContDiff ℝ k cnet.outputMap ∧
      ∀ l : Fin L, ContDiff ℝ k (cnet.act l) := Iff.rfl

/-- Well-formedness of a `C^k` canonical ResNet (`ε, δ > 0`, `0 < n_hid`, and `IsRegular k`). -/
def IsWellFormed {n_in n_hid n_out L : ℕ} (k : ℕ)
    (cnet : CanonicalResNetArch n_in n_hid n_out L) : Prop :=
  0 < cnet.skipParam ∧ 0 < cnet.resParam ∧ 0 < n_hid ∧ cnet.IsRegular k
lemma isWellFormed_def {n_in n_hid n_out L : ℕ} (k : ℕ)
    (cnet : CanonicalResNetArch n_in n_hid n_out L) :
    cnet.IsWellFormed k ↔ 0 < cnet.skipParam ∧ 0 < cnet.resParam ∧ 0 < n_hid ∧ cnet.IsRegular k :=
  Iff.rfl

theorem IsRegular.toResNetArch {n_in n_hid n_out L : ℕ} {k : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} (h : cnet.IsRegular k) :
    cnet.toResNetArch.IsRegular k :=
  ⟨h.1, h.2.1, fun l ↦ by simpa using (cnet.layerParams l).contDiff_eval (h.2.2 l)⟩
theorem IsWellFormed.toResNetArch {n_in n_hid n_out L : ℕ} {k : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} (h : cnet.IsWellFormed k) :
    cnet.toResNetArch.IsWellFormed k := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.toResNetArch⟩
/-- The input-output map `cnet.eval` of a `C^k`-regular canonical ResNet is `C^k` on `ℝ^{n_in}`. -/
theorem contDiff_eval {n_in n_hid n_out L : ℕ} {k : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} (h : cnet.IsRegular k) :
    ContDiff ℝ k cnet.eval :=
  cnet.toResNetArch.contDiff_eval h.toResNetArch

/-- Non-augmented classification (`n_hid ≤ n_in`) for a canonical ResNet. -/
def IsNonAugmented {n_in n_hid n_out L : ℕ}
    (_cnet : CanonicalResNetArch n_in n_hid n_out L) : Prop := n_hid ≤ n_in
@[simp, grind =] lemma isNonAugmented_iff {n_in n_hid n_out L : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} : cnet.IsNonAugmented ↔ n_hid ≤ n_in := Iff.rfl

/-- Augmented classification (`n_in < n_hid`) for a canonical ResNet. -/
def IsAugmented {n_in n_hid n_out L : ℕ} (_cnet : CanonicalResNetArch n_in n_hid n_out L) : Prop :=
  n_in < n_hid
@[simp, grind =] lemma isAugmented_iff {n_in n_hid n_out L : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} : cnet.IsAugmented ↔ n_in < n_hid := Iff.rfl

end CanonicalResNetArch

/-- Class `RN^k_{ε, δ}(ℝ^{n_in}, ℝ^{n_out})` of input-output maps realized by `C^k` ResNets. -/
def resnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) : Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ net.skipParam = ε ∧ net.resParam = δ ∧ net.IsRegular k ∧ Φ = net.eval}
@[simp, grind =] lemma mem_resnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ resnetClass k ε δ n_in n_out ↔ ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
      0 < n_hid ∧ net.skipParam = ε ∧ net.resParam = δ ∧ net.IsRegular k ∧ Φ = net.eval := Iff.rfl

/-- Class `RN^k_{ε, δ, σ}(ℝ^{n_in}, ℝ^{n_out})` of maps realized by `C^k` canonical ResNets. -/
def canonicalResnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧ cnet.IsRegular k ∧ Φ = cnet.eval}
@[simp, grind =] lemma mem_canonicalResnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ canonicalResnetClass k ε δ n_in n_out ↔
      ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
        0 < n_hid ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧ cnet.IsRegular k ∧ Φ = cnet.eval :=
  Iff.rfl

/-- Class `RN^k_{ε, δ, N}(ℝ^{n_in}, ℝ^{n_out})` of non-augmented (`n_hid ≤ n_in`) `C^k` ResNets. -/
def nonAugmentedResnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ net.IsNonAugmented ∧ net.skipParam = ε ∧ net.resParam = δ ∧
      net.IsRegular k ∧ Φ = net.eval}
@[simp, grind =] lemma mem_nonAugmentedResnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nonAugmentedResnetClass k ε δ n_in n_out ↔
      ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
        0 < n_hid ∧ net.IsNonAugmented ∧ net.skipParam = ε ∧ net.resParam = δ ∧
          net.IsRegular k ∧ Φ = net.eval := Iff.rfl

/-- Class `RN^k_{ε, δ, A}(ℝ^{n_in}, ℝ^{n_out})` of augmented (`n_in < n_hid`) `C^k` ResNets. -/
def augmentedResnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ net.IsAugmented ∧ net.skipParam = ε ∧ net.resParam = δ ∧
      net.IsRegular k ∧ Φ = net.eval}
@[simp, grind =] lemma mem_augmentedResnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ augmentedResnetClass k ε δ n_in n_out ↔
      ∃ (n_hid L : ℕ) (net : ResNetArch n_in n_hid n_out L),
        0 < n_hid ∧ net.IsAugmented ∧ net.skipParam = ε ∧ net.resParam = δ ∧
          net.IsRegular k ∧ Φ = net.eval := Iff.rfl

/-- Class `RN^k_{ε, δ, σ, N}(ℝ^{n_in}, ℝ^{n_out})` of non-augmented `C^k` canonical ResNets. -/
def nonAugmentedCanonicalResnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ cnet.IsNonAugmented ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧
      cnet.IsRegular k ∧ Φ = cnet.eval}
@[simp, grind =] lemma mem_nonAugmentedCanonicalResnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ nonAugmentedCanonicalResnetClass k ε δ n_in n_out ↔
      ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
        0 < n_hid ∧ cnet.IsNonAugmented ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧
          cnet.IsRegular k ∧ Φ = cnet.eval := Iff.rfl

/-- Class `RN^k_{ε, δ, σ, A}(ℝ^{n_in}, ℝ^{n_out})` of augmented `C^k` canonical ResNets. -/
def augmentedCanonicalResnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    Set ((Fin n_in → ℝ) → (Fin n_out → ℝ)) :=
  {Φ | ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
    0 < n_hid ∧ cnet.IsAugmented ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧
      cnet.IsRegular k ∧ Φ = cnet.eval}
@[simp, grind =] lemma mem_augmentedCanonicalResnetClass_iff {k : ℕ} {ε δ : ℝ} {n_in n_out : ℕ}
    {Φ : (Fin n_in → ℝ) → (Fin n_out → ℝ)} :
    Φ ∈ augmentedCanonicalResnetClass k ε δ n_in n_out ↔
      ∃ (n_hid L : ℕ) (cnet : CanonicalResNetArch n_in n_hid n_out L),
        0 < n_hid ∧ cnet.IsAugmented ∧ cnet.skipParam = ε ∧ cnet.resParam = δ ∧
          cnet.IsRegular k ∧ Φ = cnet.eval := Iff.rfl

/-- Every `C^k` canonical ResNet map belongs to `resnetClass`. -/
theorem canonicalResnetClass_subset_resnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    canonicalResnetClass k ε δ n_in n_out ⊆ resnetClass k ε δ n_in n_out := by
  rintro Φ ⟨n_hid, L, cnet, hnhid, hε, hδ, hreg, rfl⟩
  exact ⟨n_hid, L, cnet.toResNetArch, hnhid, hε, hδ, hreg.toResNetArch, rfl⟩

/-- Every non-augmented `C^k` ResNet map belongs to `resnetClass`. -/
theorem nonAugmentedResnetClass_subset_resnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    nonAugmentedResnetClass k ε δ n_in n_out ⊆ resnetClass k ε δ n_in n_out := by
  rintro Φ ⟨n_hid, L, net, hnhid, -, hε, hδ, hreg, rfl⟩
  exact ⟨n_hid, L, net, hnhid, hε, hδ, hreg, rfl⟩

/-- Every augmented `C^k` ResNet map belongs to `resnetClass`. -/
theorem augmentedResnetClass_subset_resnetClass (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    augmentedResnetClass k ε δ n_in n_out ⊆ resnetClass k ε δ n_in n_out := by
  rintro Φ ⟨n_hid, L, net, hnhid, -, hε, hδ, hreg, rfl⟩
  exact ⟨n_hid, L, net, hnhid, hε, hδ, hreg, rfl⟩

/-- Every non-augmented `C^k` canonical ResNet map belongs to `canonicalResnetClass` and
`nonAugmentedResnetClass`. -/
theorem nonAugmentedCanonicalResnetClass_subset (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    nonAugmentedCanonicalResnetClass k ε δ n_in n_out ⊆
      canonicalResnetClass k ε δ n_in n_out ∩ nonAugmentedResnetClass k ε δ n_in n_out := by
  rintro Φ ⟨n_hid, L, cnet, hnhid, hna, hε, hδ, hreg, rfl⟩
  exact ⟨⟨n_hid, L, cnet, hnhid, hε, hδ, hreg, rfl⟩,
    ⟨n_hid, L, cnet.toResNetArch, hnhid, hna, hε, hδ, hreg.toResNetArch, rfl⟩⟩

/-- Every augmented `C^k` canonical ResNet map belongs to `canonicalResnetClass` and
`augmentedResnetClass`. -/
theorem augmentedCanonicalResnetClass_subset (k : ℕ) (ε δ : ℝ) (n_in n_out : ℕ) :
    augmentedCanonicalResnetClass k ε δ n_in n_out ⊆
      canonicalResnetClass k ε δ n_in n_out ∩ augmentedResnetClass k ε δ n_in n_out := by
  rintro Φ ⟨n_hid, L, cnet, hnhid, ha, hε, hδ, hreg, rfl⟩
  exact ⟨⟨n_hid, L, cnet, hnhid, hε, hδ, hreg, rfl⟩,
    ⟨n_hid, L, cnet.toResNetArch, hnhid, ha, hε, hδ, hreg.toResNetArch, rfl⟩⟩

/-! ### Section 2.3: Structural Assumptions and Benchmark Activations -/

/-- Uniform global Lipschitz continuity `(A1)` of an activation family `σ` with `K_σ > 0`. -/
def IsActLipschitz {ι : Type*} (σ : ι → ℝ → ℝ) (K_σ : ℝ) : Prop :=
  0 < K_σ ∧ ∀ l : ι, LipschitzWith K_σ.toNNReal (σ l)
lemma isActLipschitz_def {ι : Type*} (σ : ι → ℝ → ℝ) (K_σ : ℝ) :
    IsActLipschitz σ K_σ ↔ 0 < K_σ ∧ ∀ l : ι, LipschitzWith K_σ.toNNReal (σ l) := Iff.rfl

/-- For `C^1` activation functions `σ l` and `0 < K_σ`, global `K_σ`-Lipschitz continuity `(A1)`
is equivalent to the uniform derivative bound `‖(σ l)'‖_{∞, ℝ} ≤ K_σ` for all `l`. -/
theorem isActLipschitz_iff_supNormOn_deriv_le {ι : Type*} {σ : ι → ℝ → ℝ}
    (hσ : ∀ l : ι, ContDiff ℝ 1 (σ l)) {K_σ : ℝ} (hK : 0 < K_σ) :
    IsActLipschitz σ K_σ ↔ ∀ l : ι, supNormOn Set.univ (deriv (σ l)) ≤ (K_σ : EReal) := by
  rw [isActLipschitz_def, and_iff_right hK]
  refine forall_congr' fun l ↦ ?_; rw [supNormOn_le_coe_iff, and_iff_right hK.le]
  refine ⟨fun hlip x _ ↦ by
    simpa [Real.coe_toNNReal K_σ hK.le] using norm_deriv_le_of_lipschitz (𝕜 := ℝ) hlip,
    fun hbound ↦ lipschitzWith_of_nnNorm_deriv_le ((hσ l).differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K_σ hK.le]; exact hbound x (Set.mem_univ x)

/-- Uniform global boundedness `(A2)` of an activation family `σ : ι → ℝ → ℝ` by `S > 0`. -/
def IsActBounded {ι : Type*} (σ : ι → ℝ → ℝ) (S : ℝ) : Prop :=
  0 < S ∧ ∀ l : ι, supNormOn Set.univ (σ l) ≤ (S : EReal)
lemma isActBounded_def {ι : Type*} (σ : ι → ℝ → ℝ) (S : ℝ) :
    IsActBounded σ S ↔ 0 < S ∧ ∀ l : ι, supNormOn Set.univ (σ l) ≤ (S : EReal) := Iff.rfl
@[simp, grind =] lemma isActBounded_iff {ι : Type*} {σ : ι → ℝ → ℝ} {S : ℝ} :
    IsActBounded σ S ↔ 0 < S ∧ ∀ l : ι, ∀ y : ℝ, ‖σ l y‖ ≤ S := by
  rw [isActBounded_def]; refine and_congr_right fun hS ↦ forall_congr' fun l ↦ ?_
  rw [supNormOn_le_coe_iff, and_iff_right hS.le]; simp

/-- Strict monotonicity `(A3)` of each activation function `σ l`. -/
def IsActMonotone {ι : Type*} (σ : ι → ℝ → ℝ) : Prop :=
  ∀ l : ι, StrictMono (σ l) ∨ StrictAnti (σ l)
lemma isActMonotone_def {ι : Type*} (σ : ι → ℝ → ℝ) :
    IsActMonotone σ ↔ ∀ l : ι, StrictMono (σ l) ∨ StrictAnti (σ l) := Iff.rfl
/-- Nowhere-vanishing derivative condition `|(σ l)'(y)| > 0` for all `l` and `y ∈ ℝ`. -/
def HasNonvanishingActDeriv {ι : Type*} (σ : ι → ℝ → ℝ) : Prop :=
  ∀ l : ι, ∀ y : ℝ, deriv (σ l) y ≠ 0
lemma hasNonvanishingActDeriv_def {ι : Type*} (σ : ι → ℝ → ℝ) :
    HasNonvanishingActDeriv σ ↔ ∀ l : ι, ∀ y : ℝ, deriv (σ l) y ≠ 0 := Iff.rfl

/-- If every `σ l` is `C^1` and has nowhere-vanishing derivative, then `σ` satisfies `(A3)`. -/
theorem isActMonotone_of_hasNonvanishingActDeriv {ι : Type*} {σ : ι → ℝ → ℝ}
    (hσ : ∀ l : ι, ContDiff ℝ 1 (σ l)) (hderiv : HasNonvanishingActDeriv σ) :
    IsActMonotone σ := by
  intro l
  have hord : Set.OrdConnected (deriv (σ l) '' Set.univ) :=
    Set.ordConnected_univ.image_deriv fun x _ ↦ ((hσ l).differentiable one_ne_zero) x
  rcases lt_or_gt_of_ne (hderiv l 0) with hneg | hpos
  · refine Or.inr (strictAnti_of_deriv_neg fun x ↦ (lt_or_gt_of_ne (hderiv l x)).resolve_right
      fun hx ↦ ?_)
    obtain ⟨c, _, hc⟩ := hord.out ⟨0, Set.mem_univ 0, rfl⟩ ⟨x, Set.mem_univ x, rfl⟩ ⟨hneg.le, hx.le⟩
    exact hderiv l c hc
  · refine Or.inl (strictMono_of_deriv_pos fun x ↦ (lt_or_gt_of_ne (hderiv l x)).resolve_left
      fun hx ↦ ?_)
    obtain ⟨c, _, hc⟩ := hord.out ⟨x, Set.mem_univ x, rfl⟩ ⟨0, Set.mem_univ 0, rfl⟩ ⟨hx.le, hpos.le⟩
    exact hderiv l c hc

lemma deriv_sigmoid_pos (y : ℝ) : 0 < deriv Real.sigmoid y := by
  rw [congr_fun Real.deriv_sigmoid y]
  exact mul_pos (Real.sigmoid_pos y) (sub_pos.mpr (Real.sigmoid_lt_one y))
lemma deriv_sigmoid_le_one (y : ℝ) : ‖deriv Real.sigmoid y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (deriv_sigmoid_pos y), congr_fun Real.deriv_sigmoid y]
  nlinarith [Real.sigmoid_pos y, Real.sigmoid_lt_one y]

/-- `fun _ ↦ Real.sigmoid` satisfies `(A1)`, `(A2)`, `StrictMono`, and `deriv > 0`. -/
theorem sigmoid_assumptions {ι : Type*} :
    IsActLipschitz (fun _ : ι ↦ Real.sigmoid) 1 ∧ IsActBounded (fun _ : ι ↦ Real.sigmoid) 1 ∧
      StrictMono Real.sigmoid ∧ ∀ y : ℝ, 0 < deriv Real.sigmoid y := by
  refine ⟨?_, ?_, Real.sigmoid_strictMono, deriv_sigmoid_pos⟩
  · rw [isActLipschitz_iff_supNormOn_deriv_le (fun _ ↦ contDiff_sigmoid.of_le le_top) one_pos]
    intro _; rw [supNormOn_le_coe_iff]; exact ⟨zero_le_one, fun y _ ↦ deriv_sigmoid_le_one y⟩
  · rw [isActBounded_iff]; refine ⟨one_pos, fun _ y ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos y)]; exact (Real.sigmoid_lt_one y).le

/-- Smoothness `Real.tanh ∈ C^∞(ℝ, ℝ)`. -/
theorem contDiff_tanh {k : WithTop ℕ∞} : ContDiff ℝ k Real.tanh := by
  rw [show Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Derivative formula `hasDerivAt` for `Real.tanh`. -/
theorem hasDerivAt_tanh (y : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
  rw [show Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  convert h using 1; congr 1; linarith [Real.cosh_sq_sub_sinh_sq y]
lemma deriv_tanh (y : ℝ) : deriv Real.tanh y = 1 / Real.cosh y ^ 2 := (hasDerivAt_tanh y).deriv
lemma deriv_tanh_pos (y : ℝ) : 0 < deriv Real.tanh y := by
  rw [deriv_tanh]; exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos y))
lemma deriv_tanh_le_one (y : ℝ) : ‖deriv Real.tanh y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (deriv_tanh_pos y), deriv_tanh,
    div_le_one (sq_pos_of_pos (Real.cosh_pos y))]; nlinarith [Real.one_le_cosh y]

/-- Strict monotonicity of `Real.tanh`. -/
theorem strictMono_tanh : StrictMono Real.tanh := strictMono_of_deriv_pos deriv_tanh_pos

/-- `fun _ ↦ Real.tanh` satisfies `(A1)`, `(A2)`, `StrictMono`, and `deriv > 0`. -/
theorem tanh_assumptions {ι : Type*} :
    IsActLipschitz (fun _ : ι ↦ Real.tanh) 1 ∧ IsActBounded (fun _ : ι ↦ Real.tanh) 1 ∧
      StrictMono Real.tanh ∧ ∀ y : ℝ, 0 < deriv Real.tanh y := by
  refine ⟨?_, ?_, strictMono_tanh, deriv_tanh_pos⟩
  · rw [isActLipschitz_iff_supNormOn_deriv_le (fun _ ↦ contDiff_tanh) one_pos]
    intro _; rw [supNormOn_le_coe_iff]; exact ⟨zero_le_one, fun y _ ↦ deriv_tanh_le_one y⟩
  · rw [isActBounded_iff]
    exact ⟨one_pos, fun _ y ↦ by rw [Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one y).le⟩

namespace CanonicalLayer

/-- Max-norm parameter bound `(B1)` on `(W, W̃, b, b̃)`. -/
def BoundedInf {a m c : ℕ} (θ : CanonicalLayer a m c) (ω ωtilde β βtilde : ℝ) : Prop :=
  0 ≤ ω ∧ 0 ≤ ωtilde ∧ 0 ≤ β ∧ 0 ≤ βtilde ∧
    matInfNorm θ.W ≤ ω ∧ matInfNorm θ.Wtilde ≤ ωtilde ∧ ‖θ.b‖ ≤ β ∧ ‖θ.btilde‖ ≤ βtilde
lemma boundedInf_def {a m c : ℕ} (θ : CanonicalLayer a m c) (ω ωtilde β βtilde : ℝ) :
    θ.BoundedInf ω ωtilde β βtilde ↔
      0 ≤ ω ∧ 0 ≤ ωtilde ∧ 0 ≤ β ∧ 0 ≤ βtilde ∧
        matInfNorm θ.W ≤ ω ∧ matInfNorm θ.Wtilde ≤ ωtilde ∧ ‖θ.b‖ ≤ β ∧ ‖θ.btilde‖ ≤ βtilde :=
  Iff.rfl

/-- Euclidean `ℓ²`-norm parameter bound `(B1)` on `(W, W̃, b, b̃)`. -/
def BoundedL2 {a m c : ℕ} (θ : CanonicalLayer a m c) (ω ωtilde β βtilde : ℝ) : Prop :=
  0 ≤ ω ∧ 0 ≤ ωtilde ∧ 0 ≤ β ∧ 0 ≤ βtilde ∧
    matL2Norm θ.W ≤ ω ∧ matL2Norm θ.Wtilde ≤ ωtilde ∧
      euclidNorm θ.b ≤ β ∧ euclidNorm θ.btilde ≤ βtilde
lemma boundedL2_def {a m c : ℕ} (θ : CanonicalLayer a m c) (ω ωtilde β βtilde : ℝ) :
    θ.BoundedL2 ω ωtilde β βtilde ↔
      0 ≤ ω ∧ 0 ≤ ωtilde ∧ 0 ≤ β ∧ 0 ≤ βtilde ∧
        matL2Norm θ.W ≤ ω ∧ matL2Norm θ.Wtilde ≤ ωtilde ∧
          euclidNorm θ.b ≤ β ∧ euclidNorm θ.btilde ≤ βtilde := Iff.rfl

/-- Full-rank weight condition `(B2)` requiring both `W` and `W̃` to have full rank. -/
def HasFullRankWeights {a m c : ℕ} (θ : CanonicalLayer a m c) : Prop :=
  IsFullRank θ.W ∧ IsFullRank θ.Wtilde
lemma hasFullRankWeights_def {a m c : ℕ} (θ : CanonicalLayer a m c) :
    θ.HasFullRankWeights ↔ IsFullRank θ.W ∧ IsFullRank θ.Wtilde := Iff.rfl
@[simp, grind =] lemma hasFullRankWeights_iff {a m c : ℕ} {θ : CanonicalLayer a m c} :
    θ.HasFullRankWeights ↔ IsFullRank θ.W ∧ IsFullRank θ.Wtilde := Iff.rfl

end CanonicalLayer

/-- Non-singular input/output assumption `(C1)` for non-augmented architectures (`n_hid ≤ n_in`). -/
def HasNonSingularIO {n_in n_hid n_out : ℕ}
    (lam : (Fin n_in → ℝ) → (Fin n_hid → ℝ))
    (lamTilde : (Fin n_hid → ℝ) → (Fin n_out → ℝ)) : Prop :=
  n_hid ≤ n_in ∧ ContDiff ℝ 1 lam ∧ ContDiff ℝ 1 lamTilde ∧
    (∀ x : Fin n_in → ℝ, (jacobianMatrix lam x).rank = n_hid) ∧
    (∀ y : Fin n_hid → ℝ, (jacobianMatrix lamTilde y).rank = min n_hid n_out)
lemma hasNonSingularIO_def {n_in n_hid n_out : ℕ}
    (lam : (Fin n_in → ℝ) → (Fin n_hid → ℝ))
    (lamTilde : (Fin n_hid → ℝ) → (Fin n_out → ℝ)) :
    HasNonSingularIO lam lamTilde ↔
      n_hid ≤ n_in ∧ ContDiff ℝ 1 lam ∧ ContDiff ℝ 1 lamTilde ∧
        (∀ x : Fin n_in → ℝ, (jacobianMatrix lam x).rank = n_hid) ∧
        (∀ y : Fin n_hid → ℝ, (jacobianMatrix lamTilde y).rank = min n_hid n_out) := Iff.rfl

/-- The matrix product `A * B` of full-rank matrices with decreasing dimensions `c ≤ b ≤ a` has
full rank `c`. -/
theorem isFullRank_mul_of_ge {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    {A : Matrix (Fin c) (Fin b) ℝ} {B : Matrix (Fin b) (Fin a) ℝ}
    (hA : IsFullRank A) (hB : IsFullRank B) : IsFullRank (A * B) := by
  rw [isFullRank_iff_surjective_of_le (hbc.trans hab), Matrix.mulVecLin_mul]
  exact ((isFullRank_iff_surjective_of_le hbc A).mp hA).comp
    ((isFullRank_iff_surjective_of_le hab B).mp hB)

/-- The matrix product `A * B` of full-rank matrices with increasing dimensions `a ≤ b ≤ c` has
full rank `a`. -/
theorem isFullRank_mul_of_le {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {A : Matrix (Fin c) (Fin b) ℝ} {B : Matrix (Fin b) (Fin a) ℝ}
    (hA : IsFullRank A) (hB : IsFullRank B) : IsFullRank (A * B) := by
  rw [isFullRank_iff_injective_of_ge (hab.trans hbc), Matrix.mulVecLin_mul]
  exact ((isFullRank_iff_injective_of_ge hbc A).mp hA).comp
    ((isFullRank_iff_injective_of_ge hab B).mp hB)

/-- A diagonal matrix with nowhere-vanishing diagonal entries is invertible. -/
theorem isUnit_diagonal_of_ne_zero {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- The Jacobian matrix of a canonical two-affine block `θ.eval σ` with `C^1` activation `σ`
satisfying `σ' ≠ 0`, full-rank weight matrices, and monotone intermediate width `m` has full
rank everywhere. -/
theorem isFullRank_canonical_jacobian {a m c : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ' : ∀ z : ℝ, deriv σ z ≠ 0) {θ : CanonicalLayer a m c}
    (hW : θ.HasFullRankWeights) (hm : (c ≤ m ∧ m ≤ a) ∨ (a ≤ m ∧ m ≤ c)) (x : Fin a → ℝ) :
    IsFullRank (jacobianMatrix (θ.eval σ) x) := by
  rw [θ.jacobianMatrix_eval hσ x]
  have hdiag : IsUnit (Matrix.diagonal (fun i ↦ deriv σ (θ.preAct x i))) :=
    isUnit_diagonal_of_ne_zero fun i ↦ hσ' (θ.preAct x i)
  have hWD : IsFullRank (θ.Wtilde * Matrix.diagonal (fun i ↦ deriv σ (θ.preAct x i))) := by
    rw [isFullRank_iff, Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hdiag)]
    exact hW.2
  rcases hm with ⟨hcm, hma⟩ | ⟨ham, hmc⟩
  · exact isFullRank_mul_of_ge hma hcm hWD hW.1
  · exact isFullRank_mul_of_le ham hmc hWD hW.1

/-- Canonical two-affine input/output maps with `C^1` activations of nowhere-vanishing
derivative, full-rank weights, and monotone intermediate widths satisfy `(C1)`. -/
theorem hasNonSingularIO_of_canonical {n_in n_hid n_out m₀ mL : ℕ}
    {σ₀ σL : ℝ → ℝ} (hσ₀ : ContDiff ℝ 1 σ₀) (hσL : ContDiff ℝ 1 σL)
    (hσ₀' : ∀ z : ℝ, deriv σ₀ z ≠ 0) (hσL' : ∀ z : ℝ, deriv σL z ≠ 0)
    {θ₀ : CanonicalLayer n_in m₀ n_hid} {θL : CanonicalLayer n_hid mL n_out}
    (hW₀ : θ₀.HasFullRankWeights) (hWL : θL.HasFullRankWeights)
    (hm₀ : n_hid ≤ m₀ ∧ m₀ ≤ n_in)
    (hmL : (n_out ≤ mL ∧ mL ≤ n_hid) ∨ (n_hid ≤ mL ∧ mL ≤ n_out)) :
    HasNonSingularIO (θ₀.eval σ₀) (θL.eval σL) := by
  refine ⟨hm₀.1.trans hm₀.2, θ₀.contDiff_eval hσ₀, θL.contDiff_eval hσL, ?_, ?_⟩
  · intro x; have hfr := isFullRank_canonical_jacobian hσ₀ hσ₀' hW₀ (Or.inl hm₀) x
    rwa [isFullRank_iff, min_eq_left (hm₀.1.trans hm₀.2)] at hfr
  · intro y; have hfr := isFullRank_canonical_jacobian hσL hσL' hWL hmL y
    rwa [isFullRank_iff, min_comm] at hfr

/-! ### Section 2.4: ResNet Input Gradient and Eigenvalue Criterion -/

namespace ResNetArch

/-- Layer-wise step Jacobian `D_l(h) = ε I_{n_hid} + δ ∂_h f_l(h, θ_l)` at `l : Fin L` and `h`. -/
noncomputable def layerStepJacobian {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin L) (h : Fin n_hid → ℝ) :
    Matrix (Fin n_hid) (Fin n_hid) ℝ :=
  net.skipParam • (1 : Matrix (Fin n_hid) (Fin n_hid) ℝ) +
    net.resParam • jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h
lemma layerStepJacobian_def {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin L) (h : Fin n_hid → ℝ) :
    net.layerStepJacobian l h = net.skipParam • (1 : Matrix (Fin n_hid) (Fin n_hid) ℝ) +
      net.resParam • jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h := rfl

/-- Ordered product `D_{L-1}(h_{L-1}) ⋯ D_0(h_0)` of the first `m` layer-wise step Jacobians along
`net.hiddenAt · x`. -/
noncomputable def hiddenChainJacobianUpTo {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    Fin (L + 1) → Matrix (Fin n_hid) (Fin n_hid) ℝ :=
  Fin.induction 1 (fun l prev ↦ net.layerStepJacobian l (net.hiddenAt l.castSucc x) * prev)
@[simp, grind =] lemma hiddenChainJacobianUpTo_zero {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    net.hiddenChainJacobianUpTo x 0 = 1 := rfl
@[simp, grind =] lemma hiddenChainJacobianUpTo_succ {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) (l : Fin L) :
    net.hiddenChainJacobianUpTo x l.succ =
      net.layerStepJacobian l (net.hiddenAt l.castSucc x) *
        net.hiddenChainJacobianUpTo x l.castSucc := by simp [hiddenChainJacobianUpTo]

/-- Total hidden-layer chain Jacobian `D_{L-1}(h_{L-1}(λ(x))) ⋯ D_0(h_0(λ(x)))`. -/
noncomputable def hiddenChainJacobian {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    Matrix (Fin n_hid) (Fin n_hid) ℝ := net.hiddenChainJacobianUpTo x (Fin.last L)
lemma hiddenChainJacobian_def {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (x : Fin n_in → ℝ) :
    net.hiddenChainJacobian x = net.hiddenChainJacobianUpTo x (Fin.last L) := rfl

/-- Jacobian of the `m`-th hidden layer `net.hiddenAt m` at `x`. -/
theorem jacobianMatrix_hiddenAt {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hreg : net.IsRegular 1)
    (m : Fin (L + 1)) (x : Fin n_in → ℝ) :
    jacobianMatrix (net.hiddenAt m) x =
      net.hiddenChainJacobianUpTo x m * jacobianMatrix net.inputMap x := by
  induction m using Fin.induction with
  | zero => rw [show net.hiddenAt 0 = net.inputMap from rfl, hiddenChainJacobianUpTo_zero,
      Matrix.one_mul]
  | succ l ih =>
    let step : (Fin n_hid → ℝ) → (Fin n_hid → ℝ) :=
      fun h ↦ net.skipParam • h + net.resParam • net.resFunc l h (net.params l)
    have hf : DifferentiableAt ℝ (fun z ↦ net.resFunc l z (net.params l))
        (net.hiddenAt l.castSucc x) :=
      ((hreg.2.2 l).differentiable one_ne_zero) (net.hiddenAt l.castSucc x)
    have hstep_diff : DifferentiableAt ℝ step (net.hiddenAt l.castSucc x) :=
      (differentiableAt_id.const_smul net.skipParam).add (hf.const_smul net.resParam)
    have hprev_diff : DifferentiableAt ℝ (net.hiddenAt l.castSucc) x :=
      ((net.contDiff_hiddenAt hreg l.castSucc).differentiable one_ne_zero) x
    have hstep_jac : jacobianMatrix step (net.hiddenAt l.castSucc x) =
        net.layerStepJacobian l (net.hiddenAt l.castSucc x) := by
      let f₁ : (Fin n_hid → ℝ) → (Fin n_hid → ℝ) := fun y ↦ net.skipParam • y
      let f₂ : (Fin n_hid → ℝ) → (Fin n_hid → ℝ) :=
        fun y ↦ net.resParam • net.resFunc l y (net.params l)
      have hf₁ : DifferentiableAt ℝ f₁ (net.hiddenAt l.castSucc x) :=
        differentiableAt_id.const_smul net.skipParam
      have hf₂ : DifferentiableAt ℝ f₂ (net.hiddenAt l.castSucc x) :=
        hf.const_smul net.resParam
      rw [show step = fun y ↦ f₁ y + f₂ y from rfl, jacobianMatrix_add hf₁ hf₂]
      change jacobianMatrix (fun y ↦ net.skipParam • (fun z ↦ z) y) _ +
          jacobianMatrix (fun y ↦ net.resParam • net.resFunc l y (net.params l)) _ = _
      rw [jacobianMatrix_smul, jacobianMatrix_id, jacobianMatrix_smul]; rfl
    rw [show net.hiddenAt l.succ = step ∘ net.hiddenAt l.castSucc from by ext y i; simp [step],
      jacobianMatrix_comp hstep_diff hprev_diff, hstep_jac, ih, hiddenChainJacobianUpTo_succ,
      Matrix.mul_assoc]

/-- Full Jacobian matrix `∂_x Φ(x) = ∂_{h_L} λ̃(h_L) · D_{L-1} ⋯ D_0 · ∂_x λ(x)` of `C^1` net. -/
theorem jacobianMatrix_eval {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hreg : net.IsRegular 1) (x : Fin n_in → ℝ) :
    jacobianMatrix net.eval x =
      jacobianMatrix net.outputMap (net.hiddenAt (Fin.last L) x) *
        net.hiddenChainJacobian x * jacobianMatrix net.inputMap x := by
  have hout : DifferentiableAt ℝ net.outputMap (net.hiddenAt (Fin.last L) x) :=
    (hreg.2.1.differentiable one_ne_zero) (net.hiddenAt (Fin.last L) x)
  have hhid : DifferentiableAt ℝ (net.hiddenAt (Fin.last L)) x :=
    ((net.contDiff_hiddenAt hreg (Fin.last L)).differentiable one_ne_zero) x
  rw [show net.eval = net.outputMap ∘ net.hiddenAt (Fin.last L) from rfl,
    jacobianMatrix_comp hout hhid, net.jacobianMatrix_hiddenAt hreg (Fin.last L) x,
    hiddenChainJacobian_def, Matrix.mul_assoc]

end ResNetArch

/-- Input gradient formula for a scalar `C^1` ResNet (`n_out = 1`):
`∇_x Φ(x) = [∂_{h_L} λ̃(h_L) · D_{L-1} ⋯ D_0 · ∂_x λ(x)]ᵀ · 1`. -/
theorem inputGrad_resnet_eval {n_in n_hid L : ℕ}
    {net : ResNetArch n_in n_hid 1 L} (hreg : net.IsRegular 1) (x : Fin n_in → ℝ) :
    inputGrad (fun y ↦ net.eval y 0) x =
      (jacobianMatrix net.outputMap (net.hiddenAt (Fin.last L) x) *
        net.hiddenChainJacobian x * jacobianMatrix net.inputMap x)ᵀ *ᵥ (fun _ ↦ 1) := by
  let pi0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hdiff0 : DifferentiableAt ℝ (fun y ↦ net.eval y 0) x :=
    pi0.differentiableAt.comp x (((net.contDiff_eval hreg).differentiable one_ne_zero) x)
  have heta : (fun (y : Fin n_in → ℝ) (_ : Fin 1) ↦ net.eval y 0) = net.eval := by
    ext y i; fin_cases i; rfl
  rw [inputGrad_eq_transpose_jacobian (fun y ↦ net.eval y 0) x hdiff0, heta,
    net.jacobianMatrix_eval hreg x]

/-- Explicit residual-block Jacobian `∂_h f_l(h, θ_l) = W̃_l diag(σ'_l(W_l h + b_l)) W_l` for a
`C^1` canonical ResNet. -/
theorem jacobianMatrix_canonicalResNet_resFunc {n_in n_hid n_out L : ℕ}
    {cnet : CanonicalResNetArch n_in n_hid n_out L} (hreg : cnet.IsRegular 1)
    (l : Fin L) (h : Fin n_hid → ℝ) :
    jacobianMatrix (fun z ↦ cnet.toResNetArch.resFunc l z (cnet.toResNetArch.params l)) h =
      (cnet.layerParams l).Wtilde *
        Matrix.diagonal (fun i ↦ deriv (cnet.act l) ((cnet.layerParams l).preAct h i)) *
        (cnet.layerParams l).W := by
  rw [show (fun z ↦ cnet.toResNetArch.resFunc l z (cnet.toResNetArch.params l)) =
      (cnet.layerParams l).eval (cnet.act l) from by ext z i; simp]
  exact (cnet.layerParams l).jacobianMatrix_eval (hreg.2.2 l) h

/-- Layer-wise Jacobian rank criterion: for `ε > 0` and `δ > 0`, `D_l(h)` has full rank `n_hid`
iff `-1 / α = -ε / δ` is not an eigenvalue of `∂_h f_l(h, θ_l)`. -/
theorem isFullRank_layerStepJacobian_iff {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hε : 0 < net.skipParam) (hδ : 0 < net.resParam)
    (l : Fin L) (h : Fin n_hid → ℝ) :
    IsFullRank (net.layerStepJacobian l h) ↔
      ¬ Module.End.HasEigenvalue
        (Matrix.toLin' (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h))
        (-(1 / net.channelRatio)) := by
  set J := jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h
  rw [show -(1 / net.channelRatio) = -(net.skipParam / net.resParam) by
      rw [ResNetArch.channelRatio_def, one_div_div], isFullRank_iff_injective_of_ge le_rfl]
  constructor
  · intro hinj heig; obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_eq : J *ᵥ v = (-(net.skipParam / net.resParam)) • v := by simpa using hv.apply_eq_smul
    have hDv : net.layerStepJacobian l h *ᵥ v = 0 := by
      rw [ResNetArch.layerStepJacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, hv_eq, smul_smul,
        show net.resParam * -(net.skipParam / net.resParam) = -net.skipParam by
          field_simp [hδ.ne'], neg_smul, add_neg_cancel]
    exact hv.2 (hinj (by simpa using hDv))
  · intro hnoeig; rw [injective_iff_map_eq_zero]; intro v hv
    have hv' : net.layerStepJacobian l h *ᵥ v = 0 := by simpa [Matrix.mulVecLin_apply] using hv
    by_contra hv_ne; apply hnoeig
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    rw [ResNetArch.layerStepJacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec] at hv'
    have hJv : J *ᵥ v = (-(net.skipParam / net.resParam)) • v := by
      ext i; have hi := congr_fun hv' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      change net.skipParam * v i + net.resParam * (J *ᵥ v) i = 0 at hi
      field_simp [hδ.ne']; linarith
    simpa using hJv

private lemma isUnit_hiddenChainJacobianUpTo {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} (hε : 0 < net.skipParam) (hδ : 0 < net.resParam)
    {x : Fin n_in → ℝ}
    (heig : ∀ l : Fin L, ¬ Module.End.HasEigenvalue
      (Matrix.toLin' (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l))
        (net.hiddenAt l.castSucc x))) (-(1 / net.channelRatio)))
    (m : Fin (L + 1)) : IsUnit (net.hiddenChainJacobianUpTo x m) := by
  induction m using Fin.induction with
  | zero => rw [ResNetArch.hiddenChainJacobianUpTo_zero]; exact isUnit_one
  | succ l ih =>
    rw [ResNetArch.hiddenChainJacobianUpTo_succ]
    exact ((isFullRank_iff_isUnit _).mp
      ((isFullRank_layerStepJacobian_iff hε hδ l (net.hiddenAt l.castSucc x)).mpr (heig l))).mul ih

/-- Trajectory-wise non-vanishing gradient theorem for scalar non-augmented ResNets: if `net` is
`C^1` well-formed, `(C1)` holds for `(inputMap, outputMap)`, and along every trajectory starting at
`x ∈ X` the value `-1 / α` is never an eigenvalue of the layer residual Jacobians, then
`∇_x Φ(x) ≠ 0` for all `x ∈ X`. -/
theorem inputGrad_resnet_ne_zero_of_trajectory {n_in n_hid L : ℕ}
    {net : ResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : net.IsWellFormed 1) (hIO : HasNonSingularIO net.inputMap net.outputMap)
    (heig : ∀ x ∈ X, ∀ l : Fin L, ¬ Module.End.HasEigenvalue
      (Matrix.toLin' (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l))
        (net.hiddenAt l.castSucc x))) (-(1 / net.channelRatio))) :
    ∀ x ∈ X, inputGrad (fun y ↦ net.eval y 0) x ≠ 0 := by
  intro x hx; rcases hwf with ⟨hε, hδ, hnhid, hreg⟩
  rcases hIO with ⟨hn_le, -, -, hrank_in, hrank_out⟩
  rw [inputGrad_resnet_eval hreg x]
  set A := jacobianMatrix net.outputMap (net.hiddenAt (Fin.last L) x)
  set C := net.hiddenChainJacobian x; set B := jacobianMatrix net.inputMap x
  have hAC_fr : IsFullRank (A * C) := by
    have hCu := isUnit_hiddenChainJacobianUpTo hε hδ (heig x hx) (Fin.last L)
    rw [isFullRank_iff, Matrix.rank_mul_eq_left_of_isUnit_det C A
      ((Matrix.isUnit_iff_isUnit_det _).mp hCu), hrank_out (net.hiddenAt (Fin.last L) x), min_comm]
  have hACB_fr : IsFullRank (A * C * B) :=
    isFullRank_mul_of_ge hn_le (Nat.succ_le_of_lt hnhid) hAC_fr
      (by rw [isFullRank_iff, min_eq_left hn_le]; exact hrank_in x)
  have hT_inj : Function.Injective (A * C * B)ᵀ.mulVecLin :=
    (isFullRank_iff_injective_of_ge (Nat.succ_le_of_lt (lt_of_lt_of_le hnhid hn_le))
      (A * C * B)ᵀ).mp ((isFullRank_transpose (A * C * B)).mpr hACB_fr)
  intro hzero
  have h1_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h10 ↦ by
    have := congr_fun h10 0; norm_num at this
  have hzero' : (A * C * B)ᵀ.mulVecLin (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.mulVecLin_apply]; exact hzero
  exact h1_ne ((injective_iff_map_eq_zero _).mp hT_inj _ hzero')

/-- Non-augmented scalar ResNets without critical points: if `net` is `C^1` well-formed, `(C1)`
holds for `(inputMap, outputMap)`, and `-1 / α = -ε / δ` is not an eigenvalue of `∂_h f_l(h, θ_l)`
for any `l : Fin L` and `h ∈ ℝ^{n_hid}`, then `∇_x Φ(x) ≠ 0` for all `x ∈ X`. -/
theorem inputGrad_resnet_ne_zero {n_in n_hid L : ℕ}
    {net : ResNetArch n_in n_hid 1 L} {X : Set (Fin n_in → ℝ)}
    (hwf : net.IsWellFormed 1) (hIO : HasNonSingularIO net.inputMap net.outputMap)
    (heig : ∀ l : Fin L, ∀ h : Fin n_hid → ℝ, ¬ Module.End.HasEigenvalue
      (Matrix.toLin' (jacobianMatrix (fun z ↦ net.resFunc l z (net.params l)) h))
      (-(1 / net.channelRatio))) :
    ∀ x ∈ X, inputGrad (fun y ↦ net.eval y 0) x ≠ 0 :=
  inputGrad_resnet_ne_zero_of_trajectory hwf hIO fun x _ l ↦ heig l (net.hiddenAt l.castSucc x)

end Papers.arxiv_2603_28591
