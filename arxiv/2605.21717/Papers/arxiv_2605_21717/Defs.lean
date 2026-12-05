module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Oliver R. A. Dunbar,
   "Likelihood-informed dimension reduction across tempered Bayesian posteriors",
   arXiv:2605.21717 (v1), https://arxiv.org/abs/2605.21717. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Probability.LogSobolev.Subspace
public import PaperLib.Statistics.Bayesian.AnisotropicGaussian
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Tempered Likelihood-Informed Dimension Reduction

Formalizes the canonical definitions of Arne Bouillon and Oliver R. A. Dunbar,
*Likelihood-informed dimension reduction across tempered Bayesian posteriors*
(`arXiv:2605.21717v1`), built directly over `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Vector outer products, Stiefel/orthogonal splittings, symmetrization, and matrix integrals**:
   `vecOuter`, `IsHalfOrthogonal`, `IsOrthogonalSplit`, `symmPart`, `matrixIntegral`, and
   `matrixIntervalIntegral`.
2. **Bayesian inverse problem, tempered posteriors, and approximate reductions**:
   `bayesianPosterior`, `temperedPotential`, `temperedPosterior`, `bayesianJointMeasure`,
   `evidenceMeasure`, `reducedMarginalLikelihood`, `reducedPosterior`, and `pAlphaMeasure`.
3. **Ensemble Kalman inversion (EKI) & statistical linearization (SL)**: `sampleMean`,
   `empiricalCrossCov`, `empiricalCov`, `ekiNextEnsemble`, and `statLinJacobian`.
4. **Whitening, diagnostic matrices, $\alpha$-LIS, output objective `J`, and accumulation**:
   `jacobianMatrix`, `dflisInputDiagnostic`, `dblisInputDiagnostic`, `dflisOutputDiagnostic`,
   `temperedKernelMatrix`, `gammaOrthProj`, `alphaInputDiagnostic`, `alphaOutputIntegrandW`,
   `outputObjectiveJ`, `accumulatedInputDiagnostic`, and `accumulatedOutputObjectiveJ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_21717

/-! ### Outer products, orthogonal splittings, symmetrization, and matrix integrals -/

section MatrixAlgebra

/-- Outer product `u vᵀ` as a matrix `Matrix α β ℝ`. -/
def vecOuter {α β : Type*} (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    Matrix α β ℝ :=
  Matrix.of fun i j ↦ u i * v j

theorem vecOuter_def {α β : Type*} (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    vecOuter u v = Matrix.of fun i j ↦ u i * v j := by rfl

@[simp]
theorem vecOuter_apply {α β : Type*} (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β)
    (i : α) (j : β) :
    vecOuter u v i j = u i * v j := by rfl

@[simp]
theorem vecOuter_transpose {α β : Type*} (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    (vecOuter u v)ᵀ = vecOuter v u := by
  ext i j
  simp [mul_comm]

theorem vecOuter_conjTranspose {α β : Type*} (u : EuclideanSpace ℝ α)
    (v : EuclideanSpace ℝ β) :
    (vecOuter u v)ᴴ = vecOuter v u := by
  ext i j
  simp [mul_comm]

theorem isSymm_vecOuter {α : Type*} (u : EuclideanSpace ℝ α) :
    (vecOuter u u).IsSymm :=
  vecOuter_transpose u u

theorem posSemidef_vecOuter {α : Type*} [Finite α] (u : EuclideanSpace ℝ α) :
    (vecOuter u u).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_vecOuter u) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (vecOuter u u *ᵥ x) = (u.ofLp ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, vecOuter_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact sq_nonneg _

theorem mul_vecOuter {α β γ : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix γ α ℝ) (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    A * vecOuter u v = vecOuter (A.toEuclideanLin u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecOuter_apply]
  have hrow : (A.toEuclideanLin u) i = ∑ x : α, A i x * u x := by
    change (A *ᵥ u.ofLp) i = ∑ x : α, A i x * u.ofLp x
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem vecOuter_mul {α β γ : Type*} [Fintype β] [DecidableEq β]
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) (B : Matrix β γ ℝ) :
    vecOuter u v * B = vecOuter u (Bᵀ.toEuclideanLin v) := by
  ext i k
  simp only [Matrix.mul_apply, vecOuter_apply]
  have hcol : (Bᵀ.toEuclideanLin v) k = ∑ x : β, B x k * v x := by
    change (Bᵀ *ᵥ v.ofLp) k = ∑ x : β, B x k * v.ofLp x
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem trace_vecOuter {α : Type*} [Fintype α] (u v : EuclideanSpace ℝ α) :
    (vecOuter u v).trace = ⟪u, v⟫_ℝ := by
  rw [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag]

/-- Matrix symmetrization $\mathrm{Sym}(W) = \frac{1}{2}(W + W^\top)$. -/
def symmPart {α : Type*} (W : Matrix α α ℝ) : Matrix α α ℝ := (2⁻¹ : ℝ) • (W + Wᵀ)

theorem symmPart_def {α : Type*} (W : Matrix α α ℝ) :
    symmPart W = (2⁻¹ : ℝ) • (W + Wᵀ) := by rfl

@[simp]
theorem symmPart_apply {α : Type*} (W : Matrix α α ℝ) (i j : α) :
    symmPart W i j = 2⁻¹ * (W i j + W j i) := by
  simp [symmPart_def]

@[simp]
theorem symmPart_transpose {α : Type*} (W : Matrix α α ℝ) : (symmPart W)ᵀ = symmPart W := by
  ext i j
  simp [add_comm]

theorem isSymm_symmPart {α : Type*} (W : Matrix α α ℝ) : (symmPart W).IsSymm :=
  symmPart_transpose W

theorem symmPart_eq_of_isSymm {α : Type*} {W : Matrix α α ℝ} (hW : W.IsSymm) :
    symmPart W = W := by
  ext i j
  have hij : W j i = W i j := by simpa using congr_fun (congr_fun hW.eq i) j
  simp [hij]
  ring

theorem trace_symmPart_mul {α : Type*} [Fintype α] (W C : Matrix α α ℝ) (hC : C.IsSymm) :
    (C * symmPart W).trace = (C * W).trace := by
  rw [symmPart_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add]
  have htr : (C * Wᵀ).trace = (C * W).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hC.eq, Matrix.trace_mul_comm]
  rw [htr, smul_eq_mul]
  ring

/-- Entrywise Bochner integral of a matrix-valued map `F : Ω → Matrix m n ℝ`. -/
def matrixIntegral {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ

theorem matrixIntegral_def {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix m n ℝ) :
    matrixIntegral μ F = Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ := by rfl

@[simp]
theorem matrixIntegral_apply {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix m n ℝ) (i : m) (j : n) :
    matrixIntegral μ F i j = ∫ ω, F ω i j ∂μ := by rfl

theorem isSymm_matrixIntegral {Ω m : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Ω → Matrix m m ℝ} (hF : ∀ ω, (F ω).IsSymm) :
    (matrixIntegral μ F).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixIntegral_apply]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact congr_fun (congr_fun (hF ω).eq i) j

theorem trace_matrixIntegral {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    (μ : Measure Ω) {F : Ω → Matrix m m ℝ} (hInt : ∀ i : m, Integrable (fun ω ↦ F ω i i) μ) :
    (matrixIntegral μ F).trace = ∫ ω, (F ω).trace ∂μ := by
  classical
  simp only [Matrix.trace, Matrix.diag, matrixIntegral_apply]
  suffices h : ∀ s : Finset m, (∀ i ∈ s, Integrable (fun ω ↦ F ω i i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ s, F ω i i) μ ∧
        ∑ i ∈ s, ∫ ω, F ω i i ∂μ = ∫ ω, ∑ i ∈ s, F ω i i ∂μ from
    (h Finset.univ fun i _ ↦ hInt i).2
  intro s hs
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih =>
    have ha_int : Integrable (fun ω ↦ F ω a a) μ := hs a (Finset.mem_cons_self _ _)
    have hs_ih := ih fun i hi ↦ hs i (Finset.mem_cons_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_cons]
      exact ha_int.add hs_ih.1
    · simp only [Finset.sum_cons]
      rw [hs_ih.2, integral_add ha_int hs_ih.1]

/-- Entrywise interval integral of a matrix-valued map `F : ℝ → Matrix m n ℝ`. -/
def matrixIntervalIntegral {m n : Type*} (a b : ℝ) (F : ℝ → Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ t in a..b, F t i j

theorem matrixIntervalIntegral_def {m n : Type*} (a b : ℝ) (F : ℝ → Matrix m n ℝ) :
    matrixIntervalIntegral a b F = Matrix.of fun i j ↦ ∫ t in a..b, F t i j := by rfl

@[simp]
theorem matrixIntervalIntegral_apply {m n : Type*} (a b : ℝ) (F : ℝ → Matrix m n ℝ)
    (i : m) (j : n) :
    matrixIntervalIntegral a b F i j = ∫ t in a..b, F t i j := by rfl

/-- Orthonormal-column (Stiefel) matrix property `Vᵀ * V = 1`. -/
def IsHalfOrthogonal {α β : Type*} [Fintype α] [DecidableEq β] (V : Matrix α β ℝ) : Prop :=
  Vᵀ * V = 1

theorem isHalfOrthogonal_iff {α β : Type*} [Fintype α] [DecidableEq β] (V : Matrix α β ℝ) :
    IsHalfOrthogonal V ↔ Vᵀ * V = 1 := by rfl

theorem IsHalfOrthogonal.mulVec_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {V : Matrix α β ℝ} (hV : IsHalfOrthogonal V) : Function.Injective V.mulVec := by
  intro x y hxy
  have h1 := congrArg (Vᵀ *ᵥ ·) hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (isHalfOrthogonal_iff V).mp hV,
    Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

theorem IsHalfOrthogonal.posDef_conj {α β : Type*} [Fintype α] [Finite β] [DecidableEq β]
    {Γ : Matrix α α ℝ} {V : Matrix α β ℝ} (hΓ : Γ.PosDef) (hV : IsHalfOrthogonal V) :
    (Vᵀ * Γ * V).PosDef := by
  let _ : Fintype β := Fintype.ofFinite β
  have hlinj := hV.mulVec_injective
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hΓt : Γᵀ = Γ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isHermitian.eq
    rw [hΓt, Matrix.mul_assoc]
  · have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx (hlinj (by simpa using h0))
    have hq : star x ⬝ᵥ ((Vᵀ * Γ * V) *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (Γ *ᵥ (V *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_trivial,
        star_trivial, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hq]
    exact hΓ.dotProduct_mulVec_pos hVx

/-- Complementary orthogonal matrix splitting `[W₁, W₂]` on `EuclideanSpace ℝ α`:
`W₁ᵀ W₁ = 1`, `W₂ᵀ W₂ = 1`, `W₁ᵀ W₂ = 0`, and `W₁ W₁ᵀ + W₂ W₂ᵀ = 1`. -/
def IsOrthogonalSplit {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (W₁ : Matrix α β ℝ) (W₂ : Matrix α γ ℝ) : Prop :=
  W₁ᵀ * W₁ = 1 ∧ W₂ᵀ * W₂ = 1 ∧ W₁ᵀ * W₂ = 0 ∧ W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1

theorem isOrthogonalSplit_iff {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (W₁ : Matrix α β ℝ) (W₂ : Matrix α γ ℝ) :
    IsOrthogonalSplit W₁ W₂ ↔
      W₁ᵀ * W₁ = 1 ∧ W₂ᵀ * W₂ = 1 ∧ W₁ᵀ * W₂ = 0 ∧ W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1 := by rfl

theorem IsOrthogonalSplit.halfOrthogonal_left {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂) :
    IsHalfOrthogonal W₁ :=
  (isOrthogonalSplit_iff W₁ W₂).mp h |>.1

theorem IsOrthogonalSplit.halfOrthogonal_right {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂) :
    IsHalfOrthogonal W₂ :=
  (isOrthogonalSplit_iff W₁ W₂).mp h |>.2.1

theorem IsOrthogonalSplit.transpose_mul_symm {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂) :
    W₂ᵀ * W₁ = 0 := by
  have h12 : W₁ᵀ * W₂ = 0 := (isOrthogonalSplit_iff W₁ W₂).mp h |>.2.2.1
  have ht := congrArg Matrix.transpose h12
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht

theorem IsOrthogonalSplit.mul_transpose_add {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂) :
    W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1 :=
  (isOrthogonalSplit_iff W₁ W₂).mp h |>.2.2.2

/-- Isometry equivalence induced by an orthogonal matrix splitting `[W₁, W₂]`. -/
def splitEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ β × EuclideanSpace ℝ γ) :=
  let h' := (isOrthogonalSplit_iff W₁ W₂).mp h
  let Φ := EuclideanSpace.matrixOrthogonalSplitEquiv W₁ W₂ h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  { toFun := fun z ↦ WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)
    invFun := fun p ↦ W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd
    map_add' := fun x y ↦ by
      apply WithLp.ofLp_injective 2
      ext <;> simp
    map_smul' := fun r x ↦ by
      apply WithLp.ofLp_injective 2
      ext <;> simp
    left_inv := fun z ↦ by
      have hsum : (W₁ * W₁ᵀ + W₂ * W₂ᵀ).toEuclideanLin z = z := by
        rw [h'.2.2.2]
        simp
      have hmul : (W₁ * W₁ᵀ + W₂ * W₂ᵀ).toEuclideanLin z =
          W₁.toEuclideanLin (W₁ᵀ.toEuclideanLin z) +
            W₂.toEuclideanLin (W₂ᵀ.toEuclideanLin z) := by
        rw [map_add, LinearMap.add_apply, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
        rfl
      exact hmul.symm.trans hsum
    right_inv := fun p ↦ by
      have h21 : W₂ᵀ * W₁ = 0 := h.transpose_mul_symm
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change W₁ᵀ.toEuclideanLin (W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd) = p.fst
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same (p := 2), ← Matrix.toLpLin_mul_same (p := 2),
          h'.1, h'.2.2.1]
        simp
      · change W₂ᵀ.toEuclideanLin (W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd) = p.snd
        rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same (p := 2), ← Matrix.toLpLin_mul_same (p := 2),
          h21, h'.2.1]
        simp
    norm_map' := fun z ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)‖ ^ 2 = ‖z‖ ^ 2
      rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have ha : (WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)).fst =
          W₁ᵀ.toEuclideanLin z := rfl
      have hb : (WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z)).snd =
          W₂ᵀ.toEuclideanLin z := rfl
      rw [ha, hb]
      have hi1 : ‖W₁ᵀ.toEuclideanLin z‖ ^ 2 = ⟪z, (W₁ * W₁ᵀ).toEuclideanLin z⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin (W₁ᵀ) (1 : Matrix β β ℝ) z
      have hi2 : ‖W₂ᵀ.toEuclideanLin z‖ ^ 2 = ⟪z, (W₂ * W₂ᵀ).toEuclideanLin z⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin (W₂ᵀ) (1 : Matrix γ γ ℝ) z
      rw [hi1, hi2, ← inner_add_right, ← LinearMap.add_apply,
        ← map_add Matrix.toEuclideanLin, h'.2.2.2]
      simp }

@[simp]
theorem splitEquiv_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂)
    (z : EuclideanSpace ℝ α) :
    splitEquiv h z = WithLp.toLp 2 (W₁ᵀ.toEuclideanLin z, W₂ᵀ.toEuclideanLin z) := by rfl

@[simp]
theorem splitEquiv_symm_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {W₁ : Matrix α β ℝ} {W₂ : Matrix α γ ℝ} (h : IsOrthogonalSplit W₁ W₂)
    (p : WithLp 2 (EuclideanSpace ℝ β × EuclideanSpace ℝ γ)) :
    (splitEquiv h).symm p = W₁.toEuclideanLin p.fst + W₂.toEuclideanLin p.snd := by rfl

end MatrixAlgebra

/-! ### Bayesian inverse problem, tempered posteriors, and reduced spaces -/

section BayesianSetup

/-- Full Bayesian posterior $\pi_{X\mid Y}(\cdot\mid y)$ for additive Gaussian noise
$Y = G(X) + \eta$, $\eta \sim \mathcal{N}(0, \Gamma)$. -/
def bayesianPosterior {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    Measure (EuclideanSpace ℝ ι) :=
  gibbsPosterior π₀ (anisotropicGaussianPotential Γ G y)

theorem bayesianPosterior_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    bayesianPosterior π₀ Γ G y =
      gibbsPosterior π₀ (anisotropicGaussianPotential Γ G y) := by rfl

/-- Tempered negative log-likelihood potential $\alpha \Phi_{\Gamma, G, y}(x)$. -/
def temperedPotential {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (α : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  α * anisotropicGaussianPotential Γ G y x

theorem temperedPotential_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (α : ℝ) :
    temperedPotential Γ G y α = fun x ↦ α * anisotropicGaussianPotential Γ G y x := by rfl

@[simp]
theorem temperedPotential_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    temperedPotential Γ G y α x = α * anisotropicGaussianPotential Γ G y x := by rfl

@[simp]
theorem temperedPotential_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) : temperedPotential Γ G y 0 = 0 := by
  ext x
  simp

@[simp]
theorem temperedPotential_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) :
    temperedPotential Γ G y 1 = anisotropicGaussianPotential Γ G y := by
  ext x
  simp

theorem temperedPotential_nonneg {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ ι) :
    0 ≤ temperedPotential Γ G y α x :=
  mul_nonneg hα (anisotropicGaussianPotential_nonneg hΓ G y x)

/-- $\alpha$-tempered posterior measure $\pi^{(\alpha)}_{X\mid Y}(\cdot\mid y)$. -/
def temperedPosterior {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (α : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  gibbsPosterior π₀ (temperedPotential Γ G y α)

theorem temperedPosterior_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (α : ℝ) :
    temperedPosterior π₀ Γ G y α = gibbsPosterior π₀ (temperedPotential Γ G y α) := by rfl

theorem temperedPosterior_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    temperedPosterior π₀ Γ G y 0 = π₀ := by
  rw [temperedPosterior_def, temperedPotential_zero]
  ext s hs
  rw [gibbsPosterior_apply π₀ 0 hs]
  have hZ : gibbsPartition π₀ 0 = 1 := by
    rw [gibbsPartition_eq_integral]
    simp
  have hcongr : (∫⁻ x in s, ENNReal.ofReal (gibbsDensity π₀ 0 x) ∂π₀) =
      ∫⁻ _ in s, (1 : ℝ≥0∞) ∂π₀ := by
    refine MeasureTheory.setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [gibbsDensity_apply, hZ]
    simp
  rw [hcongr, MeasureTheory.setLIntegral_one]

theorem temperedPosterior_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    temperedPosterior π₀ Γ G y 1 = bayesianPosterior π₀ Γ G y := by
  rw [temperedPosterior_def, temperedPotential_one, bayesianPosterior_def]

theorem integrable_temperedLikelihood {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {π₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun x ↦ Real.exp (-temperedPotential Γ G y α x)) π₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact ((measurable_const.mul (measurable_anisotropicGaussianPotential Γ hG y)).neg.exp
      ).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact temperedPotential_nonneg hΓ G y hα x

theorem isProbabilityMeasure_temperedPosterior {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] {π₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure π₀]
    {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hG : Measurable G) (y : EuclideanSpace ℝ κ) {α : ℝ} (hα : 0 ≤ α) :
    IsProbabilityMeasure (temperedPosterior π₀ Γ G y α) :=
  isProbabilityMeasure_gibbsPosterior (integrable_temperedLikelihood hΓ hG y hα)

/-- Joint measure $\pi_{X, Y}$ on `WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`
generated by $X \sim \pi_0$ and independent $Y = G(X) + \eta$ with
$\eta \sim \mathcal{N}(0, \Gamma)$. -/
def bayesianJointMeasure {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :
    Measure (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  (π₀.prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)).map
    fun p ↦ WithLp.toLp 2 (p.1, G p.1 + p.2)

theorem bayesianJointMeasure_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :
    bayesianJointMeasure π₀ Γ G =
      (π₀.prod (multivariateGaussian (0 : EuclideanSpace ℝ κ) Γ)).map
        fun p ↦ WithLp.toLp 2 (p.1, G p.1 + p.2) := by rfl

theorem isProbabilityMeasure_bayesianJointMeasure {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (Γ : Matrix κ κ ℝ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G) :
    IsProbabilityMeasure (bayesianJointMeasure π₀ Γ G) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hm : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      WithLp.toLp 2 (p.1, G p.1 + p.2)) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Marginal evidence measure $\pi_Y$ on `EuclideanSpace ℝ κ`. -/
def evidenceMeasure {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ κ) :=
  (bayesianJointMeasure π₀ Γ G).map (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ))

theorem evidenceMeasure_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :
    evidenceMeasure π₀ Γ G =
      (bayesianJointMeasure π₀ Γ G).map
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) := by rfl

theorem isProbabilityMeasure_evidenceMeasure {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (Γ : Matrix κ κ ℝ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hG : Measurable G) :
    IsProbabilityMeasure (evidenceMeasure π₀ Γ G) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure (bayesianJointMeasure π₀ Γ G) :=
    isProbabilityMeasure_bayesianJointMeasure π₀ Γ hG
  have hm : Measurable (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).continuous.measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Assumption `ass:prior`: the prior $\pi_X$ satisfies `SubspaceLogSobolevInequality C`. -/
def PriorSubspaceLSI {ι : Type*} [Fintype ι] (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π₀] (C : ℝ) : Prop :=
  π₀.SubspaceLogSobolevInequality C

theorem priorSubspaceLSI_iff {ι : Type*} [Fintype ι] (π₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π₀] (C : ℝ) :
    PriorSubspaceLSI π₀ C ↔ π₀.SubspaceLogSobolevInequality C := by rfl

/-- Assumption `ass:joint`: the joint law $\pi_{X, Y}$ satisfies `SubspaceLogSobolevInequality C`.
-/
def JointSubspaceLSI {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)] (C : ℝ) : Prop :=
  (bayesianJointMeasure π₀ Γ G).SubspaceLogSobolevInequality C

theorem jointSubspaceLSI_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    [IsFiniteMeasure (bayesianJointMeasure π₀ Γ G)] (C : ℝ) :
    JointSubspaceLSI π₀ Γ G C ↔
      (bayesianJointMeasure π₀ Γ G).SubspaceLogSobolevInequality C := by rfl

/-- Reduced marginal likelihood $\pi_{Y_s\mid X_r}(y_s\mid x_r)$ integrated against the
prior conditional law `condDistrib U_⊥ᵀ U_rᵀ π₀ x_r`. -/
def reducedMarginalLikelihood {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) : ℝ :=
  ∫ x_perp, TauCeti.Probability.multivariateGaussianPDFReal
      (V_sᵀ.toEuclideanLin (G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin x_perp)))
      (V_sᵀ * Γ * V_s) y_s
    ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r)

theorem reducedMarginalLikelihood_def {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (y_s : EuclideanSpace ℝ κ₁) (x_r : EuclideanSpace ℝ ι₁) :
    reducedMarginalLikelihood G Γ U_r U_perp V_s π₀ y_s x_r =
      ∫ x_perp, TauCeti.Probability.multivariateGaussianPDFReal
          (V_sᵀ.toEuclideanLin (G (U_r.toEuclideanLin x_r + U_perp.toEuclideanLin x_perp)))
          (V_sᵀ * Γ * V_s) y_s
        ∂(condDistrib U_perpᵀ.toEuclideanLin U_rᵀ.toEuclideanLin π₀ x_r) := by rfl

/-- Approximate reduced posterior $\pi^*_{X\mid Y}(\cdot\mid y)$ with likelihood
$\pi_{Y_s\mid X_r}(V_s^\top y \mid U_r^\top x)$ against prior $\pi_0$. -/
def reducedPosterior {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ ι) :=
  weightedGibbsPosterior π₀
    (fun x ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
      (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x))
    (fun _ ↦ 0)

theorem reducedPosterior_def {ι ι₁ ι₂ κ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀] (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (U_r : Matrix ι ι₁ ℝ) (U_perp : Matrix ι ι₂ ℝ) (V_s : Matrix κ κ₁ ℝ)
    (y : EuclideanSpace ℝ κ) :
    reducedPosterior π₀ Γ G U_r U_perp V_s y =
      weightedGibbsPosterior π₀
        (fun x ↦ reducedMarginalLikelihood G Γ U_r U_perp V_s π₀
          (V_sᵀ.toEuclideanLin y) (U_rᵀ.toEuclideanLin x))
        (fun _ ↦ 0) := by rfl

/-- Interpolating observation measure $p_\alpha$ on `EuclideanSpace ℝ κ`, equal to $\pi_Y$ at
$\alpha = 0$, $\delta_{y^\dagger}$ at $\alpha = 1$, and normalized
$\pi_Y(y) f_{\mathrm{gauss}}(y; y^\dagger, \frac{1-\alpha}{\alpha}\Gamma)$ for
$\alpha \in (0, 1)$. -/
def pAlphaMeasure {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ) (α : ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  if α = 0 then evidenceMeasure π₀ Γ G
  else if α = 1 then Measure.dirac y_dag
  else weightedGibbsPosterior (evidenceMeasure π₀ Γ G)
    (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y)
    (fun _ ↦ 0)

theorem pAlphaMeasure_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ) :
    pAlphaMeasure π₀ Γ G y_dag 0 = evidenceMeasure π₀ Γ G := by
  simp [pAlphaMeasure]

theorem pAlphaMeasure_one {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ) :
    pAlphaMeasure π₀ Γ G y_dag 1 = Measure.dirac y_dag := by
  simp [pAlphaMeasure]

theorem pAlphaMeasure_of_mem_Ioo {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    pAlphaMeasure π₀ Γ G y_dag α =
      weightedGibbsPosterior (evidenceMeasure π₀ Γ G)
        (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y_dag (((1 - α) / α) • Γ) y)
        (fun _ ↦ 0) := by
  have h0 : α ≠ 0 := hα.1.ne'
  have h1 : α ≠ 1 := hα.2.ne
  simp [pAlphaMeasure, h0, h1]

end BayesianSetup

/-! ### Ensemble Kalman inversion (EKI) and statistical linearization (SL) -/

section EnsembleMethods

/-- Empirical sample mean $\bar{z} = \frac{1}{J} \sum_{j=1}^J z_j$. -/
def sampleMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {J : ℕ} (z : Fin J → E) : E :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, z j

theorem sampleMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {J : ℕ} (z : Fin J → E) :
    sampleMean z = (J : ℝ)⁻¹ • ∑ j : Fin J, z j := by rfl

/-- Empirical cross-covariance
$C^{ab} = \frac{1}{J} \sum_{j=1}^J (a_j - \bar{a})(b_j - \bar{b})^\top$. -/
def empiricalCrossCov {ι κ : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι)
    (b : Fin J → EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, vecOuter (a j - sampleMean a) (b j - sampleMean b)

theorem empiricalCrossCov_def {ι κ : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι)
    (b : Fin J → EuclideanSpace ℝ κ) :
    empiricalCrossCov a b =
      (J : ℝ)⁻¹ • ∑ j : Fin J, vecOuter (a j - sampleMean a) (b j - sampleMean b) := by rfl

@[simp]
theorem empiricalCrossCov_apply {ι κ : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι)
    (b : Fin J → EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    empiricalCrossCov a b i k =
      (J : ℝ)⁻¹ * ∑ j : Fin J, (a j i - sampleMean a i) * (b j k - sampleMean b k) := by
  simp [empiricalCrossCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Empirical covariance $C^{aa}$. -/
def empiricalCov {ι : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  empiricalCrossCov a a

theorem empiricalCov_def {ι : Type*} {J : ℕ} (a : Fin J → EuclideanSpace ℝ ι) :
    empiricalCov a = empiricalCrossCov a a := by rfl

/-- Single EKI ensemble update (`ex:eki`, `eq:eki`) for step size $\Delta t > 0$:
$x^{(j)}_{n+1} = x^{(j)}_n + C^{xG}_n (C^{GG}_n + \Delta t^{-1}\Gamma)^{-1}(y^{(j)} -
G(x^{(j)}_n))$. -/
def ekiNextEnsemble {ι κ : Type*} [Fintype κ] [DecidableEq κ] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (Γ : Matrix κ κ ℝ) (Δt : ℝ) (yNoise : Fin J → EuclideanSpace ℝ κ) (j : Fin J) :
    EuclideanSpace ℝ ι :=
  let g := fun k ↦ G (x k)
  let K := empiricalCrossCov x g * (empiricalCov g + Δt⁻¹ • Γ)⁻¹
  x j + K.toEuclideanLin (yNoise j - g j)

theorem ekiNextEnsemble_def {ι κ : Type*} [Fintype κ] [DecidableEq κ] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (Γ : Matrix κ κ ℝ) (Δt : ℝ) (yNoise : Fin J → EuclideanSpace ℝ κ) :
    ekiNextEnsemble x G Γ Δt yNoise = fun j ↦
      let g := fun k ↦ G (x k)
      x j + (empiricalCrossCov x g * (empiricalCov g + Δt⁻¹ • Γ)⁻¹).toEuclideanLin
        (yNoise j - g j) := by rfl

/-- Regularized statistical-linearization Jacobian approximation
$[(C^{xx} + \gamma I)^+ C^{xG}]^\top$, specializing to `((C^{xx})^+ C^{xG})ᵀ` when
`nugget = 0`. -/
def statLinJacobian {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ) (nugget : ℝ) :
    Matrix κ ι ℝ :=
  ((empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).pinv * empiricalCrossCov x g)ᵀ

theorem statLinJacobian_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
    (x : Fin J → EuclideanSpace ℝ ι) (g : Fin J → EuclideanSpace ℝ κ) (nugget : ℝ) :
    statLinJacobian x g nugget =
      ((empiricalCov x + nugget • (1 : Matrix ι ι ℝ)).pinv * empiricalCrossCov x g)ᵀ := by rfl

end EnsembleMethods

/-! ### Diagnostic matrices, $\alpha$-LIS, $P_s$, $J(V_s)$, and accumulated operators -/

section AlphaLIS

/-- Fréchet Jacobian matrix $\nabla G(x) \in \mathbb{R}^{d_y \times d_x}$ extracted from
`fderiv ℝ G x`. -/
def jacobianMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    Matrix κ ι ℝ :=
  Matrix.toEuclideanLin.symm ((fderiv ℝ G x).toLinearMap)

theorem jacobianMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    jacobianMatrix G x = Matrix.toEuclideanLin.symm ((fderiv ℝ G x).toLinearMap) := by rfl

theorem jacobianMatrix_eq_of_hasFDerivAt {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {J : Matrix κ ι ℝ}
    (hG : HasFDerivAt G L x) (hL : L.toLinearMap = J.toEuclideanLin) :
    jacobianMatrix G x = J := by
  let _ := Fintype.ofFinite κ
  rw [jacobianMatrix_def, hG.fderiv, hL]
  exact Matrix.toEuclideanLin.symm_apply_apply J

theorem jacobianMatrix_linear {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    jacobianMatrix (fun z ↦ A.toEuclideanLin z) x = A := by
  let _ := Fintype.ofFinite κ
  exact jacobianMatrix_eq_of_hasFDerivAt A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt rfl

/-- Kernel matrix $M_\alpha(x) = (1 - \alpha)\Gamma + \alpha^2 (y^\dagger - G(x))(y^\dagger -
G(x))^\top$. -/
def temperedKernelMatrix {κ : Type*} (Γ : Matrix κ κ ℝ) (y_dag z : EuclideanSpace ℝ κ)
    (α : ℝ) : Matrix κ κ ℝ :=
  (1 - α) • Γ + α ^ 2 • vecOuter (y_dag - z) (y_dag - z)

theorem temperedKernelMatrix_def {κ : Type*} (Γ : Matrix κ κ ℝ) (y_dag z : EuclideanSpace ℝ κ)
    (α : ℝ) :
    temperedKernelMatrix Γ y_dag z α =
      (1 - α) • Γ + α ^ 2 • vecOuter (y_dag - z) (y_dag - z) := by rfl

@[simp]
theorem temperedKernelMatrix_zero {κ : Type*} (Γ : Matrix κ κ ℝ)
    (y_dag z : EuclideanSpace ℝ κ) :
    temperedKernelMatrix Γ y_dag z 0 = Γ := by
  simp [temperedKernelMatrix_def]

@[simp]
theorem temperedKernelMatrix_one {κ : Type*} (Γ : Matrix κ κ ℝ)
    (y_dag z : EuclideanSpace ℝ κ) :
    temperedKernelMatrix Γ y_dag z 1 = vecOuter (y_dag - z) (y_dag - z) := by
  simp [temperedKernelMatrix_def]

theorem isSymm_temperedKernelMatrix {κ : Type*} {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm)
    (y_dag z : EuclideanSpace ℝ κ) (α : ℝ) :
    (temperedKernelMatrix Γ y_dag z α).IsSymm := by
  rw [temperedKernelMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, hΓ.eq, vecOuter_transpose]

theorem posSemidef_temperedKernelMatrix {κ : Type*} [Finite κ] {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosSemidef) (y_dag z : EuclideanSpace ℝ κ) {α : ℝ} (hα : α ≤ 1) :
    (temperedKernelMatrix Γ y_dag z α).PosSemidef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  exact (hΓ.smul (sub_nonneg.mpr hα)).add ((posSemidef_vecOuter _).smul (sq_nonneg α))

/-- $\Gamma$-orthogonal projection matrix
$P_s(V_s) = \Gamma^{-1} - V_s(V_s^\top\Gamma V_s)^{-1}V_s^\top$. -/
def gammaOrthProj {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (Γ : Matrix κ κ ℝ) (V_s : Matrix κ κ₁ ℝ) : Matrix κ κ ℝ :=
  Γ⁻¹ - V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ

theorem gammaOrthProj_def {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] (Γ : Matrix κ κ ℝ) (V_s : Matrix κ κ₁ ℝ) :
    gammaOrthProj Γ V_s = Γ⁻¹ - V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ := by rfl

theorem gammaOrthProj_one {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    gammaOrthProj (1 : Matrix κ κ ℝ) V_s = 1 - V_s * V_sᵀ := by
  rw [gammaOrthProj_def, inv_one, Matrix.mul_one, (isHalfOrthogonal_iff V_s).mp hV,
    inv_one, Matrix.mul_one]

theorem isSymm_gammaOrthProj {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] {Γ : Matrix κ κ ℝ} (hΓ : Γ.IsSymm) (V_s : Matrix κ κ₁ ℝ) :
    (gammaOrthProj Γ V_s).IsSymm := by
  have hΓinv : Γ⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΓ.eq]
  have hA : (V_sᵀ * Γ * V_s).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΓ.eq, Matrix.mul_assoc]
  have hAinv : (V_sᵀ * Γ * V_s)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]
  rw [gammaOrthProj_def, Matrix.IsSymm, Matrix.transpose_sub, hΓinv.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hAinv.eq, Matrix.mul_assoc]
  simp [Matrix.mul_assoc]

theorem gammaOrthProj_mul_mul_right {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {V_s : Matrix κ κ₁ ℝ}
    (hV : IsHalfOrthogonal V_s) :
    gammaOrthProj Γ V_s * Γ * V_s = 0 := by
  have hApos : (V_sᵀ * Γ * V_s).PosDef := hV.posDef_conj hΓ
  have hAinv : (V_sᵀ * Γ * V_s)⁻¹ * (V_sᵀ * Γ * V_s) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hApos.det_pos.ne')
  have hΓinv : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  rw [gammaOrthProj_def, Matrix.sub_mul, Matrix.sub_mul, hΓinv, Matrix.one_mul]
  calc V_s - V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ * Γ * V_s
      = V_s - V_s * ((V_sᵀ * Γ * V_s)⁻¹ * (V_sᵀ * Γ * V_s)) := by simp [Matrix.mul_assoc]
    _ = V_s - V_s * (1 : Matrix κ₁ κ₁ ℝ) := by rw [hAinv]
    _ = 0 := by simp [Matrix.mul_one]

theorem gammaOrthProj_mul_gamma_mul_gammaOrthProj {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    {V_s : Matrix κ κ₁ ℝ} (hV : IsHalfOrthogonal V_s) :
    gammaOrthProj Γ V_s * Γ * gammaOrthProj Γ V_s = gammaOrthProj Γ V_s := by
  have h0 : gammaOrthProj Γ V_s * Γ * V_s = 0 := gammaOrthProj_mul_mul_right hΓ hV
  have hΓinv : Γ * Γ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  have hP1 : gammaOrthProj Γ V_s * Γ * Γ⁻¹ = gammaOrthProj Γ V_s := by
    rw [Matrix.mul_assoc, hΓinv, Matrix.mul_one]
  nth_rw 2 [gammaOrthProj_def]
  rw [Matrix.mul_sub, hP1]
  have hkill : gammaOrthProj Γ V_s * Γ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) = 0 := by
    calc gammaOrthProj Γ V_s * Γ * (V_s * (V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ)
        = (gammaOrthProj Γ V_s * Γ * V_s) * ((V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (0 : Matrix κ κ₁ ℝ) * ((V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ) := by rw [h0]
      _ = 0 := Matrix.zero_mul ((V_sᵀ * Γ * V_s)⁻¹ * V_sᵀ)
  rw [hkill, sub_zero]

theorem posSemidef_gammaOrthProj {κ κ₁ : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ₁]
    [DecidableEq κ₁] {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef) {V_s : Matrix κ κ₁ ℝ}
    (hV : IsHalfOrthogonal V_s) :
    (gammaOrthProj Γ V_s).PosSemidef := by
  have hs := isSymm_gammaOrthProj (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.isHermitian) V_s
  rw [← gammaOrthProj_mul_gamma_mul_gammaOrthProj hΓ hV]
  have hPconj : (gammaOrthProj Γ V_s)ᴴ = gammaOrthProj Γ V_s := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hs.eq
  rw [show gammaOrthProj Γ V_s * Γ * gammaOrthProj Γ V_s =
      gammaOrthProj Γ V_s * Γ * (gammaOrthProj Γ V_s)ᴴ by nth_rw 2 [← hPconj]]
  exact hΓ.posSemidef.mul_mul_conjTranspose_same (gammaOrthProj Γ V_s)

/-- $\alpha$-LIS input diagnostic matrix (`eq:tempered:HX`):
$H^\alpha_{X\mid y^\dagger} = \int J(x)^\top \Gamma^{-1} M_\alpha(x) \Gamma^{-1} J(x)\,
\mathrm{d}\pi^{(\alpha)}(x\mid y^\dagger)$. -/
def alphaInputDiagnostic {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
    (J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * J x

theorem alphaInputDiagnostic_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) :
    alphaInputDiagnostic π₀ Γ G y_dag J α =
      matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
        (J x)ᵀ * Γ⁻¹ * temperedKernelMatrix Γ y_dag (G x) α * Γ⁻¹ * J x := by rfl

/-- Whitened $\alpha$-LIS input diagnostic matrix $H^\alpha_{\bar{X}\mid y^\dagger}$. -/
def whitenedAlphaInputDiagnostic {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ₀ : Matrix ι ι ℝ}
    (_ : Γ₀.PosDef) (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y_dag : EuclideanSpace ℝ κ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) :
    Matrix ι ι ℝ :=
  CFC.sqrt Γ₀ * alphaInputDiagnostic π₀ Γ G y_dag J α * CFC.sqrt Γ₀

theorem whitenedAlphaInputDiagnostic_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) {Γ₀ : Matrix ι ι ℝ}
    (hΓ₀ : Γ₀.PosDef) (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y_dag : EuclideanSpace ℝ κ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) :
    whitenedAlphaInputDiagnostic π₀ hΓ₀ Γ G y_dag J α =
      CFC.sqrt Γ₀ * alphaInputDiagnostic π₀ Γ G y_dag J α * CFC.sqrt Γ₀ := by rfl

/-- Data-free LIS input diagnostic matrix (`eq:intro:HX`) $H_{\bar{X}}$. -/
def dflisInputDiagnostic {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  matrixIntegral π₀ fun x ↦ CFC.sqrt Γ₀ * (J x)ᵀ * Γ⁻¹ * J x * CFC.sqrt Γ₀

theorem dflisInputDiagnostic_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) :
    dflisInputDiagnostic π₀ Γ₀ Γ J =
      matrixIntegral π₀ fun x ↦ CFC.sqrt Γ₀ * (J x)ᵀ * Γ⁻¹ * J x * CFC.sqrt Γ₀ := by rfl

/-- Data-based LIS input diagnostic matrix (`eq:intro:HXdag3`) $H_{\bar{X}\mid y^\dagger}$. -/
def dblisInputDiagnostic {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  matrixIntegral (bayesianPosterior π₀ Γ G y_dag) fun x ↦
    CFC.sqrt Γ₀ * (J x)ᵀ * Γ⁻¹ * vecOuter (y_dag - G x) (y_dag - G x) *
      Γ⁻¹ * J x * CFC.sqrt Γ₀

theorem dblisInputDiagnostic_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ)
    (Γ : Matrix κ κ ℝ) (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (y_dag : EuclideanSpace ℝ κ) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) :
    dblisInputDiagnostic π₀ Γ₀ Γ G y_dag J =
      matrixIntegral (bayesianPosterior π₀ Γ G y_dag) fun x ↦
        CFC.sqrt Γ₀ * (J x)ᵀ * Γ⁻¹ * vecOuter (y_dag - G x) (y_dag - G x) *
          Γ⁻¹ * J x * CFC.sqrt Γ₀ := by rfl

/-- Data-free LIS output diagnostic matrix (`eq:intro:HY`) $H_{\bar{Y}}$. -/
def dflisOutputDiagnostic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  matrixIntegral π₀ fun x ↦ hΓ.invSqrt * J x * Γ₀ * (J x)ᵀ * hΓ.invSqrt

theorem dflisOutputDiagnostic_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ₀ : Matrix ι ι ℝ) {Γ : Matrix κ κ ℝ}
    (hΓ : Γ.PosDef) (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) :
    dflisOutputDiagnostic π₀ Γ₀ hΓ J =
      matrixIntegral π₀ fun x ↦ hΓ.invSqrt * J x * Γ₀ * (J x)ᵀ * hΓ.invSqrt := by rfl

/-- $\alpha$-LIS output objective $J_\alpha(V_s)$ (`eq:tempered:J`):
$\mathrm{Tr}[\int J(x)^\top P_s M_\alpha(x) P_s J(x)\,\mathrm{d}\pi^{(\alpha)}(x\mid y^\dagger)]$.
-/
def outputObjectiveJ {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) (V_s : Matrix κ κ₁ ℝ) : ℝ :=
  (matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
    (J x)ᵀ * gammaOrthProj Γ V_s * temperedKernelMatrix Γ y_dag (G x) α *
      gammaOrthProj Γ V_s * J x).trace

theorem outputObjectiveJ_def {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) (V_s : Matrix κ κ₁ ℝ) :
    outputObjectiveJ π₀ Γ G y_dag J α V_s =
      (matrixIntegral (temperedPosterior π₀ Γ G y_dag α) fun x ↦
        (J x)ᵀ * gammaOrthProj Γ V_s * temperedKernelMatrix Γ y_dag (G x) α *
          gammaOrthProj Γ V_s * J x).trace := by rfl

/-- Integrand matrix $W_s(x) = J(x) J(x)^\top P_s M_\alpha(x)$ (`sec:opt:manifold`). -/
def alphaOutputIntegrandW {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) (V_s : Matrix κ κ₁ ℝ)
    (x : EuclideanSpace ℝ ι) : Matrix κ κ ℝ :=
  J x * (J x)ᵀ * gammaOrthProj Γ V_s * temperedKernelMatrix Γ y_dag (G x) α

theorem alphaOutputIntegrandW_def {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α : ℝ) (V_s : Matrix κ κ₁ ℝ)
    (x : EuclideanSpace ℝ ι) :
    alphaOutputIntegrandW Γ G y_dag J α V_s x =
      J x * (J x)ᵀ * gammaOrthProj Γ V_s * temperedKernelMatrix Γ y_dag (G x) α := by rfl

/-- Accumulated input diagnostic matrix $H^{[\alpha_0, \alpha_k]}_{X\mid y^\dagger} =
\int_{\alpha_0}^{\alpha_k} H^\alpha_{X\mid y^\dagger}\,\mathrm{d}\alpha$. -/
def accumulatedInputDiagnostic {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) : Matrix ι ι ℝ :=
  matrixIntervalIntegral α₀ α₁ fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag J α

theorem accumulatedInputDiagnostic_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) :
    accumulatedInputDiagnostic π₀ Γ G y_dag J α₀ α₁ =
      matrixIntervalIntegral α₀ α₁ fun α ↦ alphaInputDiagnostic π₀ Γ G y_dag J α := by rfl

/-- Accumulated output objective $J^{[\alpha_0, \alpha_k]}(V_s) =
\int_{\alpha_0}^{\alpha_k} J_\alpha(V_s)\,\mathrm{d}\alpha$. -/
def accumulatedOutputObjectiveJ {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ₁] [DecidableEq κ₁] (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) (V_s : Matrix κ κ₁ ℝ) : ℝ :=
  ∫ α in α₀..α₁, outputObjectiveJ π₀ Γ G y_dag J α V_s

theorem accumulatedOutputObjectiveJ_def {ι κ κ₁ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    (π₀ : Measure (EuclideanSpace ℝ ι)) (Γ : Matrix κ κ ℝ)
    (G : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (y_dag : EuclideanSpace ℝ κ)
    (J : EuclideanSpace ℝ ι → Matrix κ ι ℝ) (α₀ α₁ : ℝ) (V_s : Matrix κ κ₁ ℝ) :
    accumulatedOutputObjectiveJ π₀ Γ G y_dag J α₀ α₁ V_s =
      ∫ α in α₀..α₁, outputObjectiveJ π₀ Γ G y_dag J α V_s := by rfl

end AlphaLIS

end Papers.arxiv_2605_21717
