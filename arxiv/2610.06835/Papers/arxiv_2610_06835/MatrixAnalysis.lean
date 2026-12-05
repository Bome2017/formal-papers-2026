module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix analysis foundations for distributional quantum query complexity

This module establishes the finite-dimensional complex matrix analysis tools used throughout
arXiv:2610.06835 ("Distributional Quantum Query Complexity"):

* Hilbert–Schmidt inner product, Hadamard products, probability-distribution projectors
  `|μ⟩⟨μ|`, and Gram matrices.
* Operator norm (`opNorm`) and trace norm (`Matrix.traceNorm`) duality, Jordan decomposition,
  and trace-norm vector factorization.
* Schur complement criterion, operator antitonicity and convexity of matrix inversion on positive
  definite matrices, principal-submatrix inverse domination, and Hadamard inverse domination.
* Hadamard quantum channels (`hadamardChannel_exists_kraus`, corresponding to
  `thm:hadamard-channel`) and channel norm contraction (`channel_norm_contraction`, corresponding to
  `lem:channel-norm-contraction`).
* Support restriction lemma (`adversary_support_replacement`, corresponding to
  `lem:adversary-support-replacement`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Basic matrix operations and distribution projectors -/

section BasicDefs

variable {ι : Type*}

/-- Hilbert–Schmidt inner product `⟨A, B⟩ = Tr(Aᴴ B)` on square complex matrices. -/
@[expose] noncomputable def hsInner [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Real part of the Hilbert–Schmidt inner product. -/
@[expose] noncomputable def hsInnerRe [Fintype ι] (A B : Matrix ι ι ℂ) : ℝ :=
  (hsInner A B).re

/-- Spectral (ℓ² operator) norm of a finite square complex matrix. -/
@[expose] noncomputable def opNorm [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- All-ones matrix `J` on `ι × ι`. -/
@[expose] def allOnes (ι : Type*) : Matrix ι ι ℂ :=
  Matrix.of fun _ _ => 1

/-- Indicator matrix `J_S` equal to `1` on `S × S` and `0` elsewhere. -/
@[expose] noncomputable def subIndicator (S : Set ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => @ite ℂ (x ∈ S ∧ y ∈ S) (Classical.propDecidable _) 1 0

/-- Diagonal indicator projection `I_S` onto `S`. -/
@[expose] noncomputable def diagIndicator [DecidableEq ι] (S : Set ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => @ite ℂ (x ∈ S) (Classical.propDecidable _) 1 0

/-- Predicate for a finite probability distribution `μ : ι → ℝ`. -/
@[expose] def IsProbDist [Fintype ι] (μ : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Unit amplitude vector `|μ⟩ = ∑_x √(μ x) |x⟩` of a distribution `μ`. -/
@[expose] noncomputable def distVec (μ : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x => (Real.sqrt (μ x) : ℂ)

/-- Rank-one projector `|μ⟩⟨μ|` with `(x, y)`-entry `√(μ x) √(μ y)`. -/
@[expose] noncomputable def distProj (μ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => (Real.sqrt (μ x) * Real.sqrt (μ y) : ℂ)

/-- Support of a distribution `μ : ι → ℝ`. -/
@[expose] def distSupp (μ : ι → ℝ) : Set ι :=
  {x | 0 < μ x}

/-- A Gram matrix is a positive semidefinite matrix with all diagonal entries equal to `1`. -/
@[expose] def IsGramMatrix (Ψ : Matrix ι ι ℂ) : Prop :=
  Ψ.PosSemidef ∧ ∀ x, Ψ x x = 1

end BasicDefs

/-! ### Basic identities for `hsInner`, `allOnes`, `distProj`, and Hadamard products -/

section BasicLemmas

variable {ι κ : Type*}

theorem hsInner_def [Fintype ι] (A B : Matrix ι ι ℂ) : hsInner A B = (Aᴴ * B).trace := rfl
theorem hsInnerRe_def [Fintype ι] (A B : Matrix ι ι ℂ) : hsInnerRe A B = (hsInner A B).re := rfl
theorem opNorm_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    opNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := rfl
theorem mem_distSupp {μ : ι → ℝ} {x : ι} : x ∈ distSupp μ ↔ 0 < μ x := Iff.rfl
theorem subIndicator_apply (S : Set ι) [DecidablePred (· ∈ S)] (x y : ι) :
    subIndicator S x y = if x ∈ S ∧ y ∈ S then 1 else 0 := by
  unfold subIndicator; simp only [Matrix.of_apply]; split_ifs <;> rfl
theorem diagIndicator_apply [DecidableEq ι] (S : Set ι) [DecidablePred (· ∈ S)] (x y : ι) :
    diagIndicator S x y = if x = y then (if x ∈ S then 1 else 0) else 0 := by
  unfold diagIndicator; simp only [Matrix.diagonal_apply]; split_ifs <;> rfl

@[simp] theorem allOnes_apply (x y : ι) : allOnes ι x y = 1 := rfl

@[simp] theorem allOnes_conjTranspose : (allOnes ι)ᴴ = allOnes ι := by
  ext x y; simp [allOnes]

theorem allOnes_isHermitian : (allOnes ι).IsHermitian := allOnes_conjTranspose

theorem allOnes_posSemidef : (allOnes ι).PosSemidef := by
  have h : allOnes ι = (Matrix.of fun (_ : Unit) (_ : ι) => (1 : ℂ))ᴴ *
      (Matrix.of fun (_ : Unit) (_ : ι) => (1 : ℂ)) := by
    ext x y; simp [allOnes, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem allOnes_isGramMatrix : IsGramMatrix (allOnes ι) :=
  ⟨allOnes_posSemidef, fun _ => rfl⟩

theorem hadamard_allOnes (A : Matrix ι ι ℂ) : A ⊙ allOnes ι = A := by
  ext x y; simp [allOnes]

theorem allOnes_hadamard (A : Matrix ι ι ℂ) : allOnes ι ⊙ A = A := by
  ext x y; simp [allOnes]

theorem distProj_apply (μ : ι → ℝ) (x y : ι) :
    distProj μ x y = (Real.sqrt (μ x) * Real.sqrt (μ y) : ℂ) := rfl

theorem distProj_eq_pureState (μ : ι → ℝ) :
    distProj μ = Cslib.Quantum.pureState (distVec μ) := by
  ext x y
  simp [distProj, Cslib.Quantum.pureState_apply, distVec, Complex.conj_ofReal]

theorem distProj_posSemidef (μ : ι → ℝ) : (distProj μ).PosSemidef := by
  rw [distProj_eq_pureState]
  exact Cslib.Quantum.posSemidef_pureState (distVec μ)

theorem distProj_isHermitian (μ : ι → ℝ) : (distProj μ).IsHermitian :=
  (distProj_posSemidef μ).isHermitian

theorem distProj_trace [Fintype ι] {μ : ι → ℝ} (hμ : IsProbDist μ) :
    (distProj μ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, distProj_apply]
  have h : ∀ x : ι, (Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ) = (μ x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
  simp_rw [h, ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]

theorem distProj_isDensityMatrix [Fintype ι] {μ : ι → ℝ} (hμ : IsProbDist μ) :
    Cslib.Quantum.IsDensityMatrix (distProj μ) :=
  ⟨distProj_posSemidef μ, distProj_trace hμ⟩

theorem isGramMatrix_hadamard_distProj_isDensityMatrix [Fintype ι] {Ψ : Matrix ι ι ℂ}
    {μ : ι → ℝ} (hΨ : IsGramMatrix Ψ) (hμ : IsProbDist μ) :
    Cslib.Quantum.IsDensityMatrix (Ψ ⊙ distProj μ) := by
  refine ⟨hΨ.1.hadamard (distProj_posSemidef μ), ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.hadamard_apply, hΨ.2, one_mul]
  exact distProj_trace hμ

theorem subIndicator_posSemidef (S : Set ι) : (subIndicator S).PosSemidef := by
  classical
  let v : Matrix Unit ι ℂ := Matrix.of fun _ x => if x ∈ S then 1 else 0
  have h : subIndicator S = vᴴ * v := by
    ext x y
    simp only [subIndicator_apply, Matrix.mul_apply, conjTranspose_apply, v,
      Matrix.of_apply, Fintype.sum_unique]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self v

theorem subIndicator_isHermitian (S : Set ι) : (subIndicator S).IsHermitian :=
  (subIndicator_posSemidef S).isHermitian

theorem diagIndicator_posSemidef [DecidableEq ι] (S : Set ι) :
    (diagIndicator S).PosSemidef := by
  classical
  rw [diagIndicator, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

theorem hsInner_eq_sum [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = ∑ x, ∑ y, star (A x y) * B x y := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem hsInner_conj_symm [Fintype ι] (A B : Matrix ι ι ℂ) :
    star (hsInner A B) = hsInner B A := by
  simp only [hsInner, ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

theorem hsInnerRe_symm [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInnerRe A B = hsInnerRe B A := by
  have h := congrArg Complex.re (hsInner_conj_symm A B)
  simpa [hsInnerRe] using h

theorem hsInner_of_isHermitian_real [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hsInner A B).im = 0 := by
  have h : star (hsInner A B) = hsInner A B := by
    rw [hsInner_conj_symm, hsInner, hsInner, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem hsInner_eq_ofReal_hsInnerRe [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hsInner A B = (hsInnerRe A B : ℂ) :=
  Complex.ext rfl (hsInner_of_isHermitian_real hA hB)

theorem hsInner_hadamard_left [Fintype ι] (A B C : Matrix ι ι ℂ) :
    hsInner (A ⊙ B) C = hsInner A (B.map star ⊙ C) := by
  simp only [hsInner_eq_sum, Matrix.hadamard_apply, Matrix.map_apply, star_mul']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem hsInner_hadamard_right [Fintype ι] (A B C : Matrix ι ι ℂ) :
    hsInner A (B ⊙ C) = hsInner (A ⊙ B.map star) C := by
  rw [hsInner_hadamard_left]
  congr 1
  ext x y
  simp

theorem hsInner_hadamard_real [Fintype ι] {A B C : Matrix ι ι ℂ}
    (hB : ∀ x y, star (B x y) = B x y) :
    hsInner (A ⊙ B) C = hsInner A (B ⊙ C) := by
  rw [hsInner_hadamard_left]
  congr 1
  ext x y
  rw [Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.map_apply, hB x y]

theorem hsInner_add_left [Fintype ι] (A₁ A₂ B : Matrix ι ι ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp [hsInner, Matrix.add_mul]

theorem hsInner_add_right [Fintype ι] (A B₁ B₂ : Matrix ι ι ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp [hsInner, Matrix.mul_add]

theorem hsInner_sub_left [Fintype ι] (A₁ A₂ B : Matrix ι ι ℂ) :
    hsInner (A₁ - A₂) B = hsInner A₁ B - hsInner A₂ B := by
  simp [hsInner, Matrix.sub_mul]

theorem hsInner_sub_right [Fintype ι] (A B₁ B₂ : Matrix ι ι ℂ) :
    hsInner A (B₁ - B₂) = hsInner A B₁ - hsInner A B₂ := by
  simp [hsInner, Matrix.mul_sub]

theorem hsInner_smul_left [Fintype ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp [hsInner, conjTranspose_smul, Matrix.smul_mul]

theorem hsInner_smul_right [Fintype ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner, Matrix.mul_smul]

theorem hsInnerRe_nonneg_of_posSemidef [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ hsInnerRe A B := by
  classical
  rw [hsInnerRe, hsInner, hA.isHermitian.eq]
  exact (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

theorem hsInnerRe_mono_right [Fintype ι] {A B₁ B₂ : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B₁ ≤ B₂) : hsInnerRe A B₁ ≤ hsInnerRe A B₂ := by
  have hsub : (B₂ - B₁).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hB)
  have hnn := hsInnerRe_nonneg_of_posSemidef hA hsub
  rw [hsInnerRe, hsInner_sub_right, Complex.sub_re] at hnn
  simp only [hsInnerRe]
  linarith

theorem hsInnerRe_mono_left [Fintype ι] {A₁ A₂ B : Matrix ι ι ℂ}
    (hA : A₁ ≤ A₂) (hB : B.PosSemidef) : hsInnerRe A₁ B ≤ hsInnerRe A₂ B := by
  rw [hsInnerRe_symm A₁ B, hsInnerRe_symm A₂ B]
  exact hsInnerRe_mono_right hB hA

theorem hsInner_kronecker [Fintype ι] [Fintype κ]
    (A₁ B₁ : Matrix ι ι ℂ) (A₂ B₂ : Matrix κ κ ℂ) :
    hsInner (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) = hsInner A₁ B₁ * hsInner A₂ B₂ := by
  simp only [hsInner, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, trace_kronecker]

theorem hsInnerRe_kronecker_of_isHermitian [Fintype ι] [Fintype κ]
    {A₁ B₁ : Matrix ι ι ℂ} {A₂ B₂ : Matrix κ κ ℂ}
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (hB₂ : B₂.IsHermitian) :
    hsInnerRe (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) = hsInnerRe A₁ B₁ * hsInnerRe A₂ B₂ := by
  rw [hsInnerRe, hsInner_kronecker,
    hsInner_eq_ofReal_hsInnerRe hA₁ hB₁, hsInner_eq_ofReal_hsInnerRe hA₂ hB₂,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem posSemidef_kronecker [Finite ι] [Finite κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let R₁ := CFC.sqrt A
  let R₂ := CFC.sqrt B
  have hR₁ : R₁ᴴ = R₁ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hR₂ : R₂ᴴ = R₂ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hfac : (R₁ ⊗ₖ R₂)ᴴ * (R₁ ⊗ₖ R₂) = A ⊗ₖ B := by
    rw [conjTranspose_kronecker, hR₁, hR₂, ← mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ hA.nonneg, CFC.sqrt_mul_sqrt_self _ hB.nonneg]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem posDef_kronecker [Finite ι] [Finite κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (A ⊗ₖ B).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [Matrix.PosSemidef.posDef_iff_isUnit (posSemidef_kronecker hA.posSemidef hB.posSemidef)]
  obtain ⟨uA, huA⟩ := hA.posSemidef.posDef_iff_isUnit.mp hA
  obtain ⟨uB, huB⟩ := hB.posSemidef.posDef_iff_isUnit.mp hB
  refine ⟨⟨A ⊗ₖ B, ((uA⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) ⊗ₖ
      ((uB⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ), ?_, ?_⟩, rfl⟩
  · rw [← mul_kronecker_mul, ← huA, ← huB, Units.mul_inv, Units.mul_inv, one_kronecker_one]
  · rw [← mul_kronecker_mul, ← huA, ← huB, Units.inv_mul, Units.inv_mul, one_kronecker_one]

theorem inv_kronecker [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : IsUnit A) (hB : IsUnit B) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  have hmul : (A ⊗ₖ B) * (A⁻¹ ⊗ₖ B⁻¹) = 1 := by
    rw [← mul_kronecker_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), one_kronecker_one]
  exact Matrix.inv_eq_right_inv hmul

end BasicLemmas

/-! ### Operator norm properties and trace–operator duality -/

section OpNormDuality

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem opNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ opNorm A :=
  norm_nonneg _

@[simp] theorem opNorm_zero : opNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [opNorm]

@[simp] theorem opNorm_neg (A : Matrix ι ι ℂ) : opNorm (-A) = opNorm A := by
  simp [opNorm]

theorem opNorm_add_le (A B : Matrix ι ι ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  simpa only [opNorm, map_add] using norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℂ) A)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) B)

theorem opNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  simpa only [opNorm, map_smul] using norm_smul c (Matrix.toEuclideanCLM (𝕜 := ℂ) A)

theorem opNorm_mul_le (A B : Matrix ι ι ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A).comp (Matrix.toEuclideanCLM (𝕜 := ℂ) B) := by
    ext v i
    change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
    rw [Matrix.mulVec_mulVec]
  rw [opNorm, h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem opNorm_conjTranspose (A : Matrix ι ι ℂ) : opNorm Aᴴ = opNorm A := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ u (Matrix.toEuclideanLin Aᴴ v) = inner ℂ (Matrix.toEuclideanLin A u) v
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [opNorm, h, ContinuousLinearMap.adjoint.norm_map, opNorm]

theorem opNorm_entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ opNorm A := by
  let ej : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  let ei : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hinner : inner ℂ ei (Matrix.toEuclideanCLM (𝕜 := ℂ) A ej) = A i j := by
    simp only [ei, ej, EuclideanSpace.inner_single_left, map_one, one_mul]
    change (A *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = A i j
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  calc ‖A i j‖ = ‖inner ℂ ei (Matrix.toEuclideanCLM (𝕜 := ℂ) A ej)‖ := by rw [hinner]
    _ ≤ ‖ei‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (opNorm A * ‖ej‖) := by
      rw [hei]
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ = opNorm A := by rw [hej, mul_one, one_mul]

theorem opNorm_eq_zero_iff (A : Matrix ι ι ℂ) : opNorm A = 0 ↔ A = 0 := by
  simp only [opNorm, norm_eq_zero]
  exact ⟨fun h => (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (by simpa using h),
    fun h => by simp [h]⟩

theorem opNorm_unitary_mul_left {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : opNorm (U * A) = opNorm A := by
  have hU_norm : ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg A) fun v => ?_
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) := by
      ext i; change ((U * A) *ᵥ v.ofLp) i = (U *ᵥ (A *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]
    rw [hcomp, hU_norm]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg (U * A)) fun v => ?_
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) := by
      ext i; change ((U * A) *ᵥ v.ofLp) i = (U *ᵥ (A *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]
    rw [← hU_norm (Matrix.toEuclideanCLM (𝕜 := ℂ) A v), ← hcomp]
    exact ContinuousLinearMap.le_opNorm _ _

theorem opNorm_unitary_mul_right {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : opNorm (A * U) = opNorm A := by
  rw [← opNorm_conjTranspose (A * U), conjTranspose_mul,
    opNorm_unitary_mul_left (by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hU),
    opNorm_conjTranspose]

theorem opNorm_diagonal_le (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    opNorm (Matrix.diagonal d) ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(Matrix.diagonal d *ᵥ v.ofLp) i‖ ^ 2 ≤ C ^ 2 * ‖v.ofLp i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (d i)]) (hd i))
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

theorem opNorm_diagonal (d : ι → ℂ) :
    opNorm (Matrix.diagonal d) = ((Finset.univ.sup fun i => ‖d i‖₊ : NNReal) : ℝ) := by
  apply le_antisymm
  · refine opNorm_diagonal_le d (NNReal.coe_nonneg _) fun i => ?_
    exact_mod_cast Finset.le_sup (f := fun j => ‖d j‖₊) (Finset.mem_univ i)
  · rw [← NNReal.coe_mk (opNorm (Matrix.diagonal d)) (opNorm_nonneg _), NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    change ‖d i‖ ≤ opNorm (Matrix.diagonal d)
    simpa [Matrix.diagonal_apply_eq] using opNorm_entry_le (Matrix.diagonal d) i i

theorem opNorm_one [Nonempty ι] : opNorm (1 : Matrix ι ι ℂ) = 1 := by
  rw [← Matrix.diagonal_one, opNorm_diagonal]
  have hsup : (Finset.univ.sup fun _ : ι => ‖(1 : ℂ)‖₊) = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => by simp
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact le_trans (by simp) (Finset.le_sup (f := fun _ : ι => ‖(1 : ℂ)‖₊) (Finset.mem_univ i))
  rw [hsup]
  simp

theorem opNorm_conj_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    opNorm H = ((Finset.univ.sup fun i => ‖(hH.eigenvalues i : ℂ)‖₊ : NNReal) : ℝ) := by
  let U := (star hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := (star hH.eigenvectorUnitary).2
  have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  have hD : U * H * Uᴴ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [← opNorm_unitary_mul_left hU H, ← opNorm_unitary_mul_right hU' (U * H), hD, opNorm_diagonal]

theorem opNorm_le_iff_loewner {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    opNorm H ≤ c ↔ -((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ H ∧ H ≤ (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  let U := (star hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := (star hH.eigenvectorUnitary).2
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hD : U * H * Uᴴ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hconj (M : Matrix ι ι ℂ) : M.PosSemidef ↔ (U * M * Uᴴ).PosSemidef := by
    constructor
    · intro hM
      have := hM.conjTranspose_mul_mul_same Uᴴ
      simpa [conjTranspose_conjTranspose, Matrix.mul_assoc] using this
    · intro hM
      have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      have := hM.conjTranspose_mul_mul_same U
      have heq : Uᴴ * (U * M * Uᴴ) * U = M := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul,
          Matrix.mul_assoc, hUinv, Matrix.mul_one]
      simpa [heq] using this
  have hsc : (c : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal fun _ : ι => (c : ℂ) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  have hdiag_sub : Matrix.diagonal (fun _ : ι => (c : ℂ)) -
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  have hdiag_add : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) +
      Matrix.diagonal (fun _ : ι => (c : ℂ)) =
      Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  have hle1 : H ≤ (c : ℂ) • (1 : Matrix ι ι ℂ) ↔ ∀ i, hH.eigenvalues i ≤ c := by
    rw [Matrix.le_iff, hconj, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, hD, hsc,
      hdiag_sub, Matrix.posSemidef_diagonal_iff]
    refine forall_congr' fun i => ?_
    simp [sub_nonneg]
  have hle2 : -((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ H ↔ ∀ i, -c ≤ hH.eigenvalues i := by
    rw [Matrix.le_iff, sub_neg_eq_add, hconj, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, hD, hsc,
      hdiag_add, Matrix.posSemidef_diagonal_iff]
    refine forall_congr' fun i => ?_
    rw [Complex.zero_le_real]
    constructor <;> intro h <;> linarith
  rw [hle1, hle2, opNorm_conj_eigenvalues hH]
  constructor
  · intro h
    have hall : ∀ i, |hH.eigenvalues i| ≤ c := fun i => by
      have hi : (‖(hH.eigenvalues i : ℂ)‖₊ : ℝ) ≤
          ((Finset.univ.sup fun j => ‖(hH.eigenvalues j : ℂ)‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun j => ‖(hH.eigenvalues j : ℂ)‖₊) (Finset.mem_univ i)
      simpa [Complex.norm_real] using hi.trans h
    exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
  · rintro ⟨h1, h2⟩
    rw [← NNReal.coe_mk c hc, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    change ‖(hH.eigenvalues i : ℂ)‖ ≤ c
    rw [Complex.norm_real]
    exact abs_le.mpr ⟨h1 i, h2 i⟩

theorem opNorm_le_iff_le_smul_one_of_posSemidef {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : opNorm H ≤ c ↔ H ≤ (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [opNorm_le_iff_loewner hH.isHermitian hc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hneg : -((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)
  exact hneg.trans (Matrix.nonneg_iff_posSemidef.mpr hH)

theorem opNorm_le_of_posSemidef_le {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : opNorm A ≤ opNorm B := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.nonneg_iff_posSemidef.mpr hA).trans hAB)
  rw [opNorm_le_iff_le_smul_one_of_posSemidef hA (opNorm_nonneg B)]
  exact hAB.trans ((opNorm_le_iff_le_smul_one_of_posSemidef hB (opNorm_nonneg B)).mp le_rfl)

theorem opNorm_sq_eq_opNorm_conjTranspose_mul (A : Matrix ι ι ℂ) :
    opNorm A ^ 2 = opNorm (Aᴴ * A) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (Aᴴ * A) = star T * T := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change inner ℂ u (Matrix.toLpLin 2 2 (Aᴴ * A) v) =
      inner ℂ u (ContinuousLinearMap.adjoint T (T v))
    rw [ContinuousLinearMap.adjoint_inner_right, Matrix.toLpLin_mul_same]
    change inner ℂ u (Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A v)) =
      inner ℂ (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A v)
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [opNorm, opNorm, h, CStarRing.norm_star_mul_self, sq]

theorem opNorm_kronecker [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    opNorm (A ⊗ₖ B) = opNorm A * opNorm B := by
  have hsq : opNorm (A ⊗ₖ B) ^ 2 = (opNorm A * opNorm B) ^ 2 := by
    rw [opNorm_sq_eq_opNorm_conjTranspose_mul, conjTranspose_kronecker, ← mul_kronecker_mul,
      mul_pow, opNorm_sq_eq_opNorm_conjTranspose_mul, opNorm_sq_eq_opNorm_conjTranspose_mul]
    set M := Aᴴ * A
    set N := Bᴴ * B
    have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    have hN : N.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
    let UM := (star hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let UN := (star hN.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
    have hUM : UM ∈ unitaryGroup ι ℂ := (star hM.isHermitian.eigenvectorUnitary).2
    have hUN : UN ∈ unitaryGroup κ ℂ := (star hN.isHermitian.eigenvectorUnitary).2
    have hUM1 : UM * UMᴴ = 1 := (mem_unitaryGroup_iff).mp hUM
    have hUN1 : UN * UNᴴ = 1 := (mem_unitaryGroup_iff).mp hUN
    have hU : UM ⊗ₖ UN ∈ unitaryGroup (ι × κ) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
        ← mul_kronecker_mul, hUM1, hUN1, one_kronecker_one]
    have hU' : (UM ⊗ₖ UN)ᴴ ∈ unitaryGroup (ι × κ) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hU
    have hDM : UM * M * UMᴴ = Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) :=
      hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hDN : UN * N * UNᴴ = Matrix.diagonal (fun j => (hN.isHermitian.eigenvalues j : ℂ)) :=
      hN.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hdiag : (UM ⊗ₖ UN) * (M ⊗ₖ N) * (UM ⊗ₖ UN)ᴴ =
        Matrix.diagonal fun p : ι × κ =>
          ((hM.isHermitian.eigenvalues p.1 : ℂ) * (hN.isHermitian.eigenvalues p.2 : ℂ)) := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hDM, hDN]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    rw [← opNorm_unitary_mul_left hU (M ⊗ₖ N), ← opNorm_unitary_mul_right hU' _, hdiag,
      opNorm_diagonal, opNorm_conj_eigenvalues hM.isHermitian,
      opNorm_conj_eigenvalues hN.isHermitian]
    apply le_antisymm
    · rw [← NNReal.coe_mul, NNReal.coe_le_coe]
      refine Finset.sup_le fun p _ => ?_
      rw [nnNorm_mul]
      exact mul_le_mul' (Finset.le_sup (f := fun i => ‖(hM.isHermitian.eigenvalues i : ℂ)‖₊)
        (Finset.mem_univ p.1))
        (Finset.le_sup (f := fun j => ‖(hN.isHermitian.eigenvalues j : ℂ)‖₊)
          (Finset.mem_univ p.2))
    · by_cases hi : Nonempty ι
      · by_cases hj : Nonempty κ
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
            (fun i => ‖(hM.isHermitian.eigenvalues i : ℂ)‖₊) Finset.univ_nonempty
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
            (fun j => ‖(hN.isHermitian.eigenvalues j : ℂ)‖₊) Finset.univ_nonempty
          rw [← NNReal.coe_mul, NNReal.coe_le_coe]
          calc (Finset.univ.sup fun i => ‖(hM.isHermitian.eigenvalues i : ℂ)‖₊) *
                (Finset.univ.sup fun j => ‖(hN.isHermitian.eigenvalues j : ℂ)‖₊)
              ≤ ‖(hM.isHermitian.eigenvalues i₀ : ℂ)‖₊ * ‖(hN.isHermitian.eigenvalues j₀ : ℂ)‖₊ :=
                mul_le_mul' (Finset.sup_le fun i _ => hi₀ i (Finset.mem_univ i))
                  (Finset.sup_le fun j _ => hj₀ j (Finset.mem_univ j))
            _ = ‖(hM.isHermitian.eigenvalues i₀ : ℂ) * (hN.isHermitian.eigenvalues j₀ : ℂ)‖₊ :=
                (nnNorm_mul _ _).symm
            _ ≤ Finset.univ.sup fun p : ι × κ =>
                  ‖(hM.isHermitian.eigenvalues p.1 : ℂ) * (hN.isHermitian.eigenvalues p.2 : ℂ)‖₊ :=
                Finset.le_sup (f := fun p : ι × κ =>
                  ‖(hM.isHermitian.eigenvalues p.1 : ℂ) * (hN.isHermitian.eigenvalues p.2 : ℂ)‖₊)
                  (Finset.mem_univ (i₀, j₀))
        · have : IsEmpty κ := not_nonempty_iff.mp hj
          simp [Finset.univ_eq_empty]
      · have : IsEmpty ι := not_nonempty_iff.mp hi
        simp [Finset.univ_eq_empty]
  exact (sq_eq_sq₀ (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))).mp hsq

/-- Hölder inequality for Hilbert–Schmidt pairing: `‖⟨A, B⟩‖ ≤ ‖A‖ · ‖B‖_tr`. -/
theorem norm_hsInner_le_opNorm_mul_traceNorm (A B : Matrix ι ι ℂ) :
    ‖hsInner A B‖ ≤ opNorm A * B.traceNorm := by
  obtain ⟨U, hU, hB⟩ := B.exists_unitary_polar
  let M := CFC.sqrt (Bᴴ * B)
  have hM : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let V := (star hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ unitaryGroup ι ℂ := (star hM.isHermitian.eigenvectorUnitary).2
  have hVV : Vᴴ * V = 1 := (mem_unitaryGroup_iff').mp hV
  have hVD : V * M * Vᴴ = Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) :=
    hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hM_eq : M = Vᴴ * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * V := by
    rw [← hVD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul,
      Matrix.mul_assoc, hVV, Matrix.mul_one]
  set C := V * Aᴴ * U * Vᴴ
  have htr : hsInner A B =
      (C * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))).trace := by
    rw [hsInner, ← hB]
    change (Aᴴ * (U * M)).trace = _
    calc (Aᴴ * (U * M)).trace
        = (Aᴴ * (U * (Vᴴ *
            Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * V))).trace := by
          conv_lhs => rw [hM_eq]
      _ = ((Aᴴ * U * Vᴴ *
            Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))) * V).trace := by
          simp only [Matrix.mul_assoc]
      _ = (V * (Aᴴ * U * Vᴴ *
            Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)))).trace :=
          Matrix.trace_mul_comm _ V
      _ = (C * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))).trace := by
          simp only [C, Matrix.mul_assoc]
  have hCnorm : opNorm C = opNorm A := by
    have hV' : Vᴴ ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hV
    dsimp only [C]
    rw [opNorm_unitary_mul_right hV', opNorm_unitary_mul_right hU,
      opNorm_unitary_mul_left hV, opNorm_conjTranspose]
  have htr_norm : B.traceNorm = ∑ i, hM.isHermitian.eigenvalues i := by
    have h1 : B.traceNorm = M.traceNorm := by
      unfold Matrix.traceNorm
      have : Mᴴ * M = Bᴴ * B := by
        rw [hM.isHermitian.eq]
        exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
      rw [this]
    rw [h1, hM.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
    refine Finset.sum_congr rfl fun i _ => abs_of_nonneg (hM.eigenvalues_nonneg i)
  rw [htr, htr_norm, ← hCnorm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  calc ‖∑ i, C i i * (hM.isHermitian.eigenvalues i : ℂ)‖
      ≤ ∑ i, ‖C i i * (hM.isHermitian.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i, ‖C i i‖ * hM.isHermitian.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM.eigenvalues_nonneg i)]
    _ ≤ ∑ i, opNorm C * hM.isHermitian.eigenvalues i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (opNorm_entry_le C i i) (hM.eigenvalues_nonneg i)
    _ = opNorm C * ∑ i, hM.isHermitian.eigenvalues i := (Finset.mul_sum _ _ _).symm

/-- For Hermitian `H`, `opNorm H` is attained as `hsInnerRe H X` for a Hermitian `X` with
`X.traceNorm ≤ 1` (a rank-one `± |u⟩⟨u|`). -/
theorem exists_isHermitian_traceNorm_le_one_hsInnerRe_eq_opNorm {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    ∃ X : Matrix ι ι ℂ, X.IsHermitian ∧ X.traceNorm ≤ 1 ∧ hsInnerRe H X = opNorm H := by
  by_cases hne : Nonempty ι
  · let e := hH.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i => |e i|) Finset.univ_nonempty
    let u : EuclideanSpace ℂ ι := hH.eigenvectorBasis i₀
    let s : ℝ := if 0 ≤ e i₀ then 1 else -1
    let X : Matrix ι ι ℂ := (s : ℂ) • Cslib.Quantum.pureState u
    have hu : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hX_herm : X.IsHermitian := by
      have hp := (Cslib.Quantum.posSemidef_pureState u).isHermitian
      rw [Matrix.IsHermitian, conjTranspose_smul, hp.eq, Complex.star_def, Complex.conj_ofReal]
    have hX_tn : X.traceNorm ≤ 1 := by
      have hp := Cslib.Quantum.posSemidef_pureState u
      have hp_tr : (Cslib.Quantum.pureState u).trace = 1 :=
        (Cslib.Quantum.isDensityMatrix_pureState hu).trace_eq_one
      have htn_p : (Cslib.Quantum.pureState u).traceNorm = 1 := by
        unfold Matrix.traceNorm
        have hsqrt : CFC.sqrt ((Cslib.Quantum.pureState u)ᴴ * Cslib.Quantum.pureState u) =
            Cslib.Quantum.pureState u := by
          apply CFC.sqrt_unique _ hp.nonneg
          rw [hp.isHermitian.eq]
        rw [hsqrt, hp_tr, Complex.one_re]
      rw [Matrix.traceNorm_smul, htn_p, mul_one, Complex.norm_real]
      dsimp only [s]; split_ifs <;> norm_num
    have hHu : H *ᵥ u.ofLp = (e i₀ : ℂ) • u.ofLp := by
      simpa [u, e] using hH.mulVec_eigenvectorBasis i₀
    have hinner : hsInnerRe H X = |e i₀| := by
      have h1 : hsInner H X = (s : ℂ) * (H * Cslib.Quantum.pureState u).trace := by
        rw [hsInner, hH.eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have h2 : (H * Cslib.Quantum.pureState u).trace = (e i₀ : ℂ) := by
        have htr_pure : (H * Cslib.Quantum.pureState u).trace =
            ∑ x, star (u.ofLp x) * (H *ᵥ u.ofLp) x := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Cslib.Quantum.pureState_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        rw [htr_pure, hHu]
        have hnorm_sum : ∑ x, star (u.ofLp x) * u.ofLp x = 1 := by
          have hsq := EuclideanSpace.norm_sq_eq u
          rw [hu, one_pow] at hsq
          rw [← Complex.ofReal_one, hsq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ x, star (u.ofLp x) * ((e i₀ : ℂ) * u.ofLp x)
            = (e i₀ : ℂ) * ∑ x, star (u.ofLp x) * u.ofLp x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = (e i₀ : ℂ) := by rw [hnorm_sum, mul_one]
      rw [hsInnerRe, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [s]
      split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
    have hop : opNorm H = |e i₀| := by
      rw [opNorm_conj_eigenvalues hH]
      apply le_antisymm
      · rw [← NNReal.coe_mk |e i₀| (abs_nonneg _), NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ => ?_
        change ‖(e i : ℂ)‖ ≤ |e i₀|
        rw [Complex.norm_real]
        exact hi₀ i (Finset.mem_univ i)
      · have hle : (‖(e i₀ : ℂ)‖₊ : ℝ) ≤
            ((Finset.univ.sup fun i => ‖(e i : ℂ)‖₊ : NNReal) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun i => ‖(e i : ℂ)‖₊) (Finset.mem_univ i₀)
        simpa [Complex.norm_real] using hle
    exact ⟨X, hX_herm, hX_tn, hinner.trans hop.symm⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, Matrix.isHermitian_zero, by simp, ?_⟩
    have hH0 : H = 0 := Subsingleton.elim _ _
    simp [hH0, hsInnerRe, hsInner]

/-- For PSD `H` on a nonempty space, `opNorm H` is attained as `hsInnerRe H X` for a PSD `X`
with `X.trace = 1`. -/
theorem exists_posSemidef_trace_one_hsInnerRe_eq_opNorm [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) :
    ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ X.trace = 1 ∧ hsInnerRe H X = opNorm H := by
  let e := hH.isHermitian.eigenvalues
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let u : EuclideanSpace ℂ ι := hH.isHermitian.eigenvectorBasis i₀
  have hu : ‖u‖ = 1 := hH.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  let X := Cslib.Quantum.pureState u
  have hX_psd : X.PosSemidef := Cslib.Quantum.posSemidef_pureState u
  have hX_tr : X.trace = 1 := (Cslib.Quantum.isDensityMatrix_pureState hu).trace_eq_one
  have hHu : H *ᵥ u.ofLp = (e i₀ : ℂ) • u.ofLp := by
    simpa [u, e] using hH.isHermitian.mulVec_eigenvectorBasis i₀
  have hinner : hsInnerRe H X = e i₀ := by
    have h2 : (H * X).trace = (e i₀ : ℂ) := by
      have htr_pure : (H * X).trace = ∑ x, star (u.ofLp x) * (H *ᵥ u.ofLp) x := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X,
          Cslib.Quantum.pureState_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [htr_pure, hHu]
      have hnorm_sum : ∑ x, star (u.ofLp x) * u.ofLp x = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow] at hsq
        rw [← Complex.ofReal_one, hsq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ x, star (u.ofLp x) * ((e i₀ : ℂ) * u.ofLp x)
          = (e i₀ : ℂ) * ∑ x, star (u.ofLp x) * u.ofLp x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (e i₀ : ℂ) := by rw [hnorm_sum, mul_one]
    rw [hsInnerRe, hsInner, hH.isHermitian.eq, h2, Complex.ofReal_re]
  have hop : opNorm H = e i₀ := by
    rw [opNorm_conj_eigenvalues hH.isHermitian]
    apply le_antisymm
    · rw [← NNReal.coe_mk (e i₀) (hH.eigenvalues_nonneg i₀), NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ => ?_
      change ‖(e i : ℂ)‖ ≤ e i₀
      rw [Complex.norm_real, Real.norm_of_nonneg (hH.eigenvalues_nonneg i)]
      exact hi₀ i (Finset.mem_univ i)
    · have hle : (‖(e i₀ : ℂ)‖₊ : ℝ) ≤
          ((Finset.univ.sup fun i => ‖(e i : ℂ)‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun i => ‖(e i : ℂ)‖₊) (Finset.mem_univ i₀)
      have hnorm : (‖(e i₀ : ℂ)‖₊ : ℝ) = e i₀ := by
        change ‖(e i₀ : ℂ)‖ = e i₀
        rw [Complex.norm_real, Real.norm_of_nonneg (hH.eigenvalues_nonneg i₀)]
      exact hnorm ▸ hle
  exact ⟨X, hX_psd, hX_tr, hinner.trans hop.symm⟩

/-- Jordan decomposition of a Hermitian matrix `H = H⁺ - H⁻` with `H⁺, H⁻ ≥ 0` and
`(H⁺ + H⁻).trace.re = H.traceNorm`. -/
theorem exists_jordan_decomposition {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ P Q : Matrix ι ι ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ H = P - Q ∧
      (P + Q).trace.re = H.traceNorm := by
  let U := (star hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := (star hH.eigenvectorUnitary).2
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  let e := hH.eigenvalues
  let dp : ι → ℂ := fun i => ((max (e i) 0 : ℝ) : ℂ)
  let dn : ι → ℂ := fun i => ((max (-e i) 0 : ℝ) : ℂ)
  let P : Matrix ι ι ℂ := Uᴴ * Matrix.diagonal dp * U
  let Q : Matrix ι ι ℂ := Uᴴ * Matrix.diagonal dn * U
  have hP_psd : P.PosSemidef := by
    have hd : (Matrix.diagonal dp).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp [dp]
    exact hd.conjTranspose_mul_mul_same U
  have hQ_psd : Q.PosSemidef := by
    have hd : (Matrix.diagonal dn).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simp [dn]
    exact hd.conjTranspose_mul_mul_same U
  have hH_eq : H = P - Q := by
    have hD : U * H * Uᴴ = Matrix.diagonal (fun i => (e i : ℂ)) :=
      hH.conjStarAlgAut_star_eigenvectorUnitary
    have hsub : Matrix.diagonal dp - Matrix.diagonal dn =
        Matrix.diagonal (fun i => (e i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, dp, dn, ← Complex.ofReal_sub]
        congr 1
        rcases le_total 0 (e i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
      · simp [hij]
    calc H = Uᴴ * (U * H * Uᴴ) * U := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
            Matrix.mul_assoc, hUU, Matrix.mul_one]
      _ = Uᴴ * (Matrix.diagonal dp - Matrix.diagonal dn) * U := by rw [hD, hsub]
      _ = P - Q := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have htr : (P + Q).trace.re = H.traceNorm := by
    have hUU' : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    have hsum : P + Q = Uᴴ * (Matrix.diagonal dp + Matrix.diagonal dn) * U := by
      simp only [P, Q, Matrix.mul_add, Matrix.add_mul]
    rw [hsum, Matrix.trace_mul_comm (Uᴴ * _) U, ← Matrix.mul_assoc, hUU',
      Matrix.one_mul, Matrix.trace_add, Matrix.trace_diagonal, Matrix.trace_diagonal,
      ← Finset.sum_add_distrib, hH.traceNorm_eq_sum_abs_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dp, dn, ← Complex.ofReal_add, Complex.ofReal_re]
    rcases le_total 0 (e i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  exact ⟨P, Q, hP_psd, hQ_psd, hH_eq, htr⟩

/-- Trace norm of a PSD matrix equals the real part of its trace. -/
theorem PosSemidef.traceNorm_eq_trace_re {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    P.traceNorm = P.trace.re := by
  unfold Matrix.traceNorm
  have hsqrt : CFC.sqrt (Pᴴ * P) = P := by
    apply CFC.sqrt_unique _ hP.nonneg
    rw [hP.isHermitian.eq]
  rw [hsqrt]

/-- Minimality of trace norm over PSD differences `H = P - Q`. -/
theorem traceNorm_le_trace_add_of_sub {H P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hH : H = P - Q) :
    H.traceNorm ≤ (P + Q).trace.re := by
  calc H.traceNorm = (P + (-Q)).traceNorm := by rw [hH, sub_eq_add_neg]
    _ ≤ P.traceNorm + (-Q).traceNorm := Matrix.traceNorm_add_le P (-Q)
    _ = P.trace.re + Q.trace.re := by
        rw [Matrix.traceNorm_neg, PosSemidef.traceNorm_eq_trace_re hP,
          PosSemidef.traceNorm_eq_trace_re hQ]
    _ = (P + Q).trace.re := by rw [Matrix.trace_add, Complex.add_re]

/-- Trace-norm vector factorization lower bound: if `A x y = ⟨u x, v y⟩`, then
`A.traceNorm ≤ (1/2) ∑ x (‖u x‖² + ‖v x‖²)`. -/
theorem traceNorm_le_half_sum_norm_sq {d : Type*} [Fintype d]
    (A : Matrix ι ι ℂ) (u v : ι → EuclideanSpace ℂ d)
    (hA : ∀ x y, A x y = inner ℂ (u x) (v y)) :
    A.traceNorm ≤ (1 / 2 : ℝ) * ∑ x, (‖u x‖ ^ 2 + ‖v x‖ ^ 2) := by
  obtain ⟨U, hU, htr, _⟩ := A.traceNorm_eq_max_re_trace
  rw [← htr]
  let M : Matrix d ι ℂ := Matrix.of fun k x => (u x).ofLp k
  let N : Matrix d ι ℂ := Matrix.of fun k y => (v y).ofLp k
  have hMN : Mᴴ * N = A := by
    ext x y
    rw [hA x y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [M, N, mul_comm]
  have hMU : (Uᴴ * A).trace = ((M * U)ᴴ * N).trace := by
    rw [← hMN, conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
  have hMU_re : (Uᴴ * A).trace.re ≤
      (1 / 2 : ℝ) * (((M * U)ᴴ * (M * U)).trace.re + (Nᴴ * N).trace.re) := by
    rw [hMU]
    have hnn : 0 ≤ (((M * U - N)ᴴ * (M * U - N)).trace).re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    have hexp : (M * U - N)ᴴ * (M * U - N) =
        (M * U)ᴴ * (M * U) - (M * U)ᴴ * N - Nᴴ * (M * U) + Nᴴ * N := by
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    have hsym : (Nᴴ * (M * U)).trace.re = ((M * U)ᴴ * N).trace.re := by
      have h := congrArg Complex.re (Matrix.trace_conjTranspose ((M * U)ᴴ * N))
      simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re,
      Complex.sub_re, Complex.sub_re, hsym] at hnn
    linarith
  have hMU_tr : ((M * U)ᴴ * (M * U)).trace = (Mᴴ * M).trace := by
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    calc ((M * U)ᴴ * (M * U)).trace
        = (Uᴴ * (Mᴴ * M) * U).trace := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (U * (Uᴴ * (Mᴴ * M))).trace := Matrix.trace_mul_comm _ U
      _ = ((U * Uᴴ) * (Mᴴ * M)).trace := by rw [Matrix.mul_assoc]
      _ = (Mᴴ * M).trace := by rw [hUU, Matrix.one_mul]
  have hM_tr : (Mᴴ * M).trace.re = ∑ x, ‖u x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, M,
      Matrix.of_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hN_tr : (Nᴴ * N).trace.re = ∑ x, ‖v x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, N,
      Matrix.of_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hMU_tr, hM_tr, hN_tr, ← Finset.sum_add_distrib] at hMU_re
  exact hMU_re

/-- Existence of an optimal vector factorization attaining `A.traceNorm`. -/
theorem exists_vec_factor_eq_traceNorm (A : Matrix ι ι ℂ) :
    ∃ u v : ι → EuclideanSpace ℂ ι,
      (∀ x y, A x y = inner ℂ (u x) (v y)) ∧
      (1 / 2 : ℝ) * ∑ x, (‖u x‖ ^ 2 + ‖v x‖ ^ 2) = A.traceNorm := by
  obtain ⟨U, hU, hA⟩ := A.exists_unitary_polar
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let R := CFC.sqrt H
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR2 : R * R = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  let M : Matrix ι ι ℂ := R * Uᴴ
  let N : Matrix ι ι ℂ := R
  let u : ι → EuclideanSpace ℂ ι := fun x => WithLp.toLp 2 fun k => M k x
  let v : ι → EuclideanSpace ℂ ι := fun y => WithLp.toLp 2 fun k => N k y
  refine ⟨u, v, ?_, ?_⟩
  · intro x y
    have hfac : Mᴴ * N = A := by
      dsimp only [M, N]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hR.isHermitian.eq,
        Matrix.mul_assoc, hR2, hA]
    rw [← hfac, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [u, v, mul_comm]
  · have hUU' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    have hM_tr : ∑ x, ‖u x‖ ^ 2 = H.trace.re := by
      have h1 : (Mᴴ * M).trace = H.trace := by
        dsimp only [M]
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hR.isHermitian.eq,
          Matrix.mul_assoc, ← Matrix.mul_assoc R R Uᴴ, hR2, Matrix.trace_mul_comm U,
          Matrix.mul_assoc, hUU', Matrix.mul_one]
      rw [← h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.re_sum, EuclideanSpace.norm_sq_eq, u]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hN_tr : ∑ x, ‖v x‖ ^ 2 = H.trace.re := by
      have h1 : (Nᴴ * N).trace = H.trace := by
        dsimp only [N]; rw [hR.isHermitian.eq, hR2]
      rw [← h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Complex.re_sum, EuclideanSpace.norm_sq_eq, v]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Finset.sum_add_distrib, hM_tr, hN_tr]
    change (1 / 2 : ℝ) * (A.traceNorm + A.traceNorm) = A.traceNorm
    ring

end OpNormDuality

/-! ### Schur complement and operator properties of matrix inversion -/

section SchurAndInverse

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- For `A.PosDef`, `A⁻¹` is also positive definite. -/
theorem posDef_inv {A : Matrix ι ι ℂ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hAu : IsUnit A := hA.posSemidef.posDef_iff_isUnit.mp hA
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hinv_u : IsUnit A⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
    have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
    exact ⟨⟨A⁻¹.det, A.det, by rw [← Matrix.det_mul, h1, Matrix.det_one],
      by rw [← Matrix.det_mul, h2, Matrix.det_one]⟩, rfl⟩
  have hinv_herm : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  have hinv_psd : A⁻¹.PosSemidef := by
    have h1 : A⁻¹ = (A⁻¹)ᴴ * A * A⁻¹ := by
      rw [hinv_herm.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
    rw [h1]
    exact hA.posSemidef.conjTranspose_mul_mul_same A⁻¹
  exact hinv_psd.posDef_iff_isUnit.mpr hinv_u

/-- Schur complement criterion for positive semidefiniteness of Hermitian block matrices. -/
theorem posSemidef_fromBlocks_iff_schur [Finite κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    {C : Matrix ι κ ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A C Cᴴ B).PosSemidef ↔ (B - Cᴴ * A⁻¹ * C).PosSemidef := by
  classical
  let _ := Fintype.ofFinite κ
  have hAu : IsUnit A := hA.posSemidef.posDef_iff_isUnit.mp hA
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hAinv_herm : A⁻¹.IsHermitian := (posDef_inv hA).isHermitian
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 1 (-A⁻¹ * C) 0 1
  let Linv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 1 (A⁻¹ * C) 0 1
  have hLL : L * Linv = 1 := by
    simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hLL' : Linv * L = 1 := by
    simp [L, Linv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hL_unit : IsUnit L := ⟨⟨L, Linv, hLL, hLL'⟩, rfl⟩
  have hcong : Lᴴ * Matrix.fromBlocks A C Cᴴ B * L =
      Matrix.fromBlocks A 0 0 (B - Cᴴ * A⁻¹ * C) := by
    have h1 : A * (-A⁻¹ * C) + C = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mul, neg_add_cancel]
    have h2 : (-A⁻¹ * C)ᴴ * A + Cᴴ = 0 := by
      rw [Matrix.neg_mul, conjTranspose_neg, conjTranspose_mul, hAinv_herm.eq, Matrix.neg_mul,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one, neg_add_cancel]
    simp only [L, Matrix.fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
    rw [h1, h2, Matrix.zero_mul, zero_add, Matrix.neg_mul, conjTranspose_neg, conjTranspose_mul,
      hAinv_herm.eq, Matrix.neg_mul, neg_add_eq_sub]
  rw [← hL_unit.posSemidef_star_left_conjugate_iff]
  change (Lᴴ * Matrix.fromBlocks A C Cᴴ B * L).PosSemidef ↔ _
  rw [hcong]
  constructor
  · intro hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨by
      rw [Matrix.IsHermitian, conjTranspose_sub, hB.eq, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hAinv_herm.eq, Matrix.mul_assoc], fun y => ?_⟩
    have h0 := hM.2 (Sum.elim 0 y)
    simpa [Matrix.fromBlocks_mulVec, dotProduct] using h0
  · intro hS
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
        hS.isHermitian.eq], fun z => ?_⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 (z ∘ Sum.inl)
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (z ∘ Sum.inr)
    have hsum : star z ⬝ᵥ (Matrix.fromBlocks A 0 0 (B - Cᴴ * A⁻¹ * C) *ᵥ z) =
        star (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) +
          star (z ∘ Sum.inr) ⬝ᵥ ((B - Cᴴ * A⁻¹ * C) *ᵥ (z ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hsum]
    exact add_nonneg h1 h2

/-- Operator antitonicity of matrix inversion: `0 ≺ A ⪯ B → B⁻¹ ⪯ A⁻¹`. -/
theorem posDef_inv_anti {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hAblock : (Matrix.fromBlocks A 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_schur hA (posDef_inv hA).isHermitian]
    simp [Matrix.PosSemidef.zero]
  have hdiff : (Matrix.fromBlocks (B - A) 0 0 (0 : Matrix ι ι ℂ)).PosSemidef := by
    have hBA : (B - A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hAB)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hBA.isHermitian.eq],
      fun z => ?_⟩
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hBA).2 (z ∘ Sum.inl)
    simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using this
  have hBblock : (Matrix.fromBlocks B 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹).PosSemidef := by
    have heq : Matrix.fromBlocks B 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹ =
        Matrix.fromBlocks A 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹ + Matrix.fromBlocks (B - A) 0 0 0 := by
      rw [Matrix.fromBlocks_add]; simp
    rw [heq]
    exact hAblock.add hdiff
  have hschur := (posSemidef_fromBlocks_iff_schur hB (posDef_inv hA).isHermitian).mp hBblock
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hschur
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hschur)

/-- Operator convexity of matrix inversion on positive definite matrices:
`(t A + (1 - t) B)⁻¹ ⪯ t A⁻¹ + (1 - t) B⁻¹` for `t ∈ [0, 1]`. -/
theorem posDef_inv_convex {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B)⁻¹ ≤ (t : ℂ) • A⁻¹ + ((1 - t : ℝ) : ℂ) • B⁻¹ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht0_c : (0 : ℂ) ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨ht0, rfl⟩
  have h1t_c : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨h1t, rfl⟩
  have hM : ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B).PosDef := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hB
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · simpa using hA
      · have ht_pos_c : (0 : ℂ) < (t : ℂ) := Complex.lt_def.mpr ⟨ht_pos, rfl⟩
        have h1t_pos_c : (0 : ℂ) < ((1 - t : ℝ) : ℂ) :=
          Complex.lt_def.mpr ⟨sub_pos.mpr ht_lt, rfl⟩
        exact (hA.smul ht_pos_c).add (hB.smul h1t_pos_c)
  have hAblock : (Matrix.fromBlocks A 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_schur hA (posDef_inv hA).isHermitian]
    simp [Matrix.PosSemidef.zero]
  have hBblock : (Matrix.fromBlocks B 1 (1 : Matrix ι ι ℂ)ᴴ B⁻¹).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_schur hB (posDef_inv hB).isHermitian]
    simp [Matrix.PosSemidef.zero]
  have hcomb : (Matrix.fromBlocks ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) 1 (1 : Matrix ι ι ℂ)ᴴ
      ((t : ℂ) • A⁻¹ + ((1 - t : ℝ) : ℂ) • B⁻¹)).PosSemidef := by
    have heq : Matrix.fromBlocks ((t : ℂ) • A + ((1 - t : ℝ) : ℂ) • B) 1 (1 : Matrix ι ι ℂ)ᴴ
        ((t : ℂ) • A⁻¹ + ((1 - t : ℝ) : ℂ) • B⁻¹) =
        (t : ℂ) • Matrix.fromBlocks A 1 (1 : Matrix ι ι ℂ)ᴴ A⁻¹ +
          ((1 - t : ℝ) : ℂ) • Matrix.fromBlocks B 1 (1 : Matrix ι ι ℂ)ᴴ B⁻¹ := by
      rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
      congr 1 <;> rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one,
        one_smul]
    rw [heq]
    exact (hAblock.smul ht0_c).add (hBblock.smul h1t_c)
  have hR_herm : ((t : ℂ) • A⁻¹ + ((1 - t : ℝ) : ℂ) • B⁻¹).IsHermitian := by
    have h1 := ((posDef_inv hA).posSemidef.smul ht0_c).isHermitian
    have h2 := ((posDef_inv hB).posSemidef.smul h1t_c).isHermitian
    exact h1.add h2
  have hschur := (posSemidef_fromBlocks_iff_schur hM hR_herm).mp hcomb
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hschur
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hschur)

/-- Hadamard inverse inequality: for `M.PosDef` and Gram matrix `P`, `(M ⊙ P)⁻¹ ⪯ M⁻¹ ⊙ P`. -/
theorem inv_hadamard_le_hadamard_inv {M P : Matrix ι ι ℂ} (hM : M.PosDef) (hP : IsGramMatrix P) :
    (M ⊙ P)⁻¹ ≤ M⁻¹ ⊙ P := by
  have hMP : (M ⊙ P).PosDef := by
    obtain ⟨lam, hlam_pos, hlam_le⟩ : ∃ lam : ℝ, 0 < lam ∧ (lam : ℂ) • (1 : Matrix ι ι ℂ) ≤ M := by
      by_cases hne : Nonempty ι
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hM.isHermitian.eigenvalues
          Finset.univ_nonempty
        refine ⟨hM.isHermitian.eigenvalues i₀, hM.eigenvalues_pos i₀, ?_⟩
        let U := (star hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
        have hU : U ∈ unitaryGroup ι ℂ := (star hM.isHermitian.eigenvectorUnitary).2
        have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
        have hUinv : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
        have hD : U * M * Uᴴ = Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) :=
          hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
        have hsc : (hM.isHermitian.eigenvalues i₀ : ℂ) • (1 : Matrix ι ι ℂ) =
            Matrix.diagonal fun _ : ι => (hM.isHermitian.eigenvalues i₀ : ℂ) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        have hdiag_sub : Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) -
            Matrix.diagonal (fun _ : ι => (hM.isHermitian.eigenvalues i₀ : ℂ)) =
            Matrix.diagonal (fun i =>
              ((hM.isHermitian.eigenvalues i - hM.isHermitian.eigenvalues i₀ : ℝ) : ℂ)) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [Matrix.le_iff]
        have hdiag : (U * (M - (hM.isHermitian.eigenvalues i₀ : ℂ) • 1) * Uᴴ).PosSemidef := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUU, hD, hsc, hdiag_sub, Matrix.posSemidef_diagonal_iff]
          intro i
          rw [Complex.zero_le_real]
          linarith [hi₀ i (Finset.mem_univ i)]
        have heq : Uᴴ * (U * (M - (hM.isHermitian.eigenvalues i₀ : ℂ) • 1) * Uᴴ) * U =
            M - (hM.isHermitian.eigenvalues i₀ : ℂ) • 1 := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul,
            Matrix.mul_assoc, hUinv, Matrix.mul_one]
        rw [← heq]
        exact hdiag.conjTranspose_mul_mul_same U
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        exact ⟨1, zero_lt_one, by simp [Subsingleton.elim M (1 : Matrix ι ι ℂ)]⟩
    have hM' : (M - (lam : ℂ) • 1).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hlam_le)
    have hsplit : M ⊙ P = (lam : ℂ) • (1 : Matrix ι ι ℂ) + (M - (lam : ℂ) • 1) ⊙ P := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [hP.2 x]
      · simp [hxy]
    have hlam_pos_c : (0 : ℂ) < (lam : ℂ) := Complex.lt_def.mpr ⟨hlam_pos, rfl⟩
    rw [hsplit]
    exact (Matrix.PosDef.one.smul hlam_pos_c).add_posSemidef (hM'.hadamard hP.1)
  have hMblock : (Matrix.fromBlocks M 1 1 M⁻¹).PosSemidef := by
    have h1 : (Matrix.fromBlocks M (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)ᴴ M⁻¹).PosSemidef := by
      rw [posSemidef_fromBlocks_iff_schur hM (posDef_inv hM).isHermitian]
      simp [Matrix.PosSemidef.zero]
    simpa only [conjTranspose_one] using h1
  have hPblock : (Matrix.fromBlocks P P P P).PosSemidef := by
    have heq : Matrix.fromBlocks P P P P =
        (allOnes (Fin 2) ⊗ₖ P).submatrix
          (fun p : ι ⊕ ι => p.elim (fun i => (0, i)) (fun i => (1, i)))
          (fun p : ι ⊕ ι => p.elim (fun i => (0, i)) (fun i => (1, i))) := by
      ext (i | i) (j | j) <;> simp
    rw [heq]
    exact (posSemidef_kronecker allOnes_posSemidef hP.1).submatrix _
  have hhad : (Matrix.fromBlocks (M ⊙ P) 1 (1 : Matrix ι ι ℂ)ᴴ (M⁻¹ ⊙ P)).PosSemidef := by
    have heq : Matrix.fromBlocks (M ⊙ P) 1 (1 : Matrix ι ι ℂ)ᴴ (M⁻¹ ⊙ P) =
        Matrix.fromBlocks M 1 1 M⁻¹ ⊙ Matrix.fromBlocks P P P P := by
      ext (i | i) (j | j)
      · simp
      · by_cases hij : i = j <;> simp [hij, hP.2]
      · by_cases hij : i = j <;> simp [hij, hP.2]
      · simp
    rw [heq]
    exact hMblock.hadamard hPblock
  have hschur := (posSemidef_fromBlocks_iff_schur hMP
    ((posDef_inv hM).isHermitian.hadamard hP.1.isHermitian)).mp hhad
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hschur
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hschur)

/-- Principal submatrix inverse inequality: for `Γ.PosDef` and `S : Set ι`,
`(Γ|_S)⁻¹ ⪯ (Γ⁻¹)|_S`. -/
theorem principalSubmatrix_inv_le_inv_principalSubmatrix {Γ : Matrix ι ι ℂ} (hΓ : Γ.PosDef)
    (S : Set ι) [DecidablePred (· ∈ S)] :
    (Γ.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ ≤
      Γ⁻¹.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) := by
  let e : ι ≃ S ⊕ {x : ι // x ∉ S} := (Equiv.sumCompl (· ∈ S)).symm
  let Γ' : Matrix (S ⊕ {x : ι // x ∉ S}) (S ⊕ {x : ι // x ∉ S}) ℂ := Γ.submatrix e.symm e.symm
  have hΓ'_pd : Γ'.PosDef := hΓ.submatrix e.symm.injective
  have hΓ'_inv : Γ'⁻¹ = Γ⁻¹.submatrix e.symm e.symm := by
    have hmul : Γ' * Γ⁻¹.submatrix e.symm e.symm = 1 := by
      have h1 : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (hΓ.posSemidef.posDef_iff_isUnit.mp hΓ))
      ext a b
      simp only [Γ', Matrix.mul_apply, Matrix.submatrix_apply]
      calc ∑ k, Γ (e.symm a) (e.symm k) * Γ⁻¹ (e.symm k) (e.symm b)
          = ∑ k : ι, Γ (e.symm a) k * Γ⁻¹ k (e.symm b) :=
            Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = (Γ * Γ⁻¹) (e.symm a) (e.symm b) := rfl
        _ = (1 : Matrix (S ⊕ {x : ι // x ∉ S}) (S ⊕ {x : ι // x ∉ S}) ℂ) a b := by
            rw [h1]
            by_cases hab : a = b
            · subst hab; simp
            · rw [Matrix.one_apply_ne (fun h => hab (e.symm.injective h)), Matrix.one_apply_ne hab]
    exact Matrix.inv_eq_right_inv hmul
  have hblock : (Matrix.fromBlocks Γ' 1 1 Γ'⁻¹).PosSemidef := by
    have h1 : (Matrix.fromBlocks Γ' (1 : Matrix _ _ ℂ) (1 : Matrix _ _ ℂ)ᴴ Γ'⁻¹).PosSemidef := by
      rw [posSemidef_fromBlocks_iff_schur hΓ'_pd (posDef_inv hΓ'_pd).isHermitian]
      simp [Matrix.PosSemidef.zero]
    simpa only [conjTranspose_one] using h1
  let inc : S ⊕ S → (S ⊕ {x : ι // x ∉ S}) ⊕ (S ⊕ {x : ι // x ∉ S}) :=
    Sum.map Sum.inl Sum.inl
  have hsub : (Matrix.fromBlocks Γ' 1 1 Γ'⁻¹).submatrix inc inc =
      Matrix.fromBlocks (Γ.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) 1
        (1 : Matrix S S ℂ)ᴴ
        (Γ⁻¹.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) := by
    ext (i | i) (j | j)
    · simp [inc, Γ', e]
    · by_cases hij : i = j <;> simp [inc, hij]
    · by_cases hij : i = j <;> simp [inc, hij]
    · simp [inc, hΓ'_inv, e]
  have hsub_psd : (Matrix.fromBlocks (Γ.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) 1
      (1 : Matrix S S ℂ)ᴴ
      (Γ⁻¹.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))).PosSemidef := by
    rw [← hsub]
    exact hblock.submatrix inc
  have hΓS_pd : (Γ.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).PosDef :=
    hΓ.submatrix Subtype.val_injective
  have hΓinvS_herm :
      (Γ⁻¹.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).IsHermitian :=
    (posDef_inv hΓ).isHermitian.submatrix Subtype.val
  have hschur := (posSemidef_fromBlocks_iff_schur hΓS_pd hΓinvS_herm).mp hsub_psd
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hschur
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hschur)

end SchurAndInverse

/-! ### Quantum channels, Hadamard channels, and norm contraction -/

section Channels

variable {ι κ : Type*}

/-- A finite-dimensional CPTP quantum channel specified by Kraus operators. -/
structure KrausChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Number of Kraus operators. -/
  numOps : ℕ
  /-- The Kraus operators `K_r : ℂ^ι → ℂ^κ`. -/
  op : Fin numOps → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑_r K_rᴴ K_r = I`. -/
  isCPTP : ∑ r, (op r)ᴴ * op r = 1

/-- Action of a Kraus channel `E(X) = ∑_r K_r X K_rᴴ`. -/
@[expose] noncomputable def KrausChannel.apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (E : KrausChannel ι κ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ r, E.op r * X * (E.op r)ᴴ

/-- Adjoint (Heisenberg-picture) action `E†(Y) = ∑_r K_rᴴ Y K_r`. -/
@[expose] noncomputable def KrausChannel.adjoint [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (E : KrausChannel ι κ) (Y : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ∑ r, (E.op r)ᴴ * Y * E.op r

theorem KrausChannel.hsInner_adjoint [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : KrausChannel ι κ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    hsInner (E.adjoint Y) X = hsInner Y (E.apply X) := by
  simp only [hsInner, KrausChannel.adjoint, KrausChannel.apply, conjTranspose_sum,
    Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.trace_mul_comm (E.op r)ᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc]

theorem KrausChannel.apply_posSemidef [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : KrausChannel ι κ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (E.apply X).PosSemidef := by
  rw [KrausChannel.apply]
  refine Finset.sum_induction _ (fun M : Matrix κ κ ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun r _ => ?_
  simpa only [conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hX.conjTranspose_mul_mul_same (E.op r)ᴴ

theorem KrausChannel.adjoint_isHermitian [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : KrausChannel ι κ) {Y : Matrix κ κ ℂ} (hY : Y.IsHermitian) :
    (E.adjoint Y).IsHermitian := by
  rw [KrausChannel.adjoint, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hY.eq, Matrix.mul_assoc]

theorem KrausChannel.apply_trace [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : KrausChannel ι κ) (X : Matrix ι ι ℂ) :
    (E.apply X).trace = X.trace := by
  simp only [KrausChannel.apply, Matrix.trace_sum]
  calc ∑ r, (E.op r * X * (E.op r)ᴴ).trace
      = ∑ r, ((E.op r)ᴴ * E.op r * X).trace := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.trace_mul_comm (E.op r * X), ← Matrix.mul_assoc]
    _ = ((∑ r, (E.op r)ᴴ * E.op r) * X).trace := by
        rw [Finset.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [E.isCPTP, Matrix.one_mul]

/-- Lemma 2.3 (`lem:channel-norm-contraction`): for any CPTP channel `E`,
`‖E(X)‖_tr ≤ ‖X‖_tr` for Hermitian `X` and `‖E†(Y)‖ ≤ ‖Y‖` for Hermitian `Y`. -/
theorem channel_norm_contraction [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : KrausChannel ι κ) :
    (∀ X : Matrix ι ι ℂ, X.IsHermitian → (E.apply X).traceNorm ≤ X.traceNorm) ∧
    (∀ Y : Matrix κ κ ℂ, Y.IsHermitian → opNorm (E.adjoint Y) ≤ opNorm Y) := by
  have htr : ∀ X : Matrix ι ι ℂ, (E.apply X).traceNorm ≤ X.traceNorm := fun X =>
    Cslib.Quantum.traceNorm_kraus_le Finset.univ E.op E.isCPTP X
  refine ⟨fun X _ => htr X, fun Y hY => ?_⟩
  have hadj_herm : (E.adjoint Y).IsHermitian := E.adjoint_isHermitian hY
  obtain ⟨X, _, hX_tn, hX_eq⟩ := exists_isHermitian_traceNorm_le_one_hsInnerRe_eq_opNorm hadj_herm
  rw [← hX_eq, hsInnerRe, E.hsInner_adjoint]
  calc (hsInner Y (E.apply X)).re ≤ ‖hsInner Y (E.apply X)‖ := Complex.re_le_norm _
    _ ≤ opNorm Y * (E.apply X).traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Y (E.apply X)
    _ ≤ opNorm Y * X.traceNorm := mul_le_mul_of_nonneg_left (htr X) (opNorm_nonneg Y)
    _ ≤ opNorm Y * 1 := mul_le_mul_of_nonneg_left hX_tn (opNorm_nonneg Y)
    _ = opNorm Y := mul_one _

/-- Theorem 2.5 (`thm:hadamard-channel`): for any Gram matrix `G`, the Hadamard map
`X ↦ X ⊙ Gᵀ` is a quantum channel (has a Kraus representation). -/
theorem hadamardChannel_exists_kraus [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG : IsGramMatrix G) :
    ∃ E : KrausChannel ι ι, ∀ X : Matrix ι ι ℂ, E.apply X = X ⊙ Gᵀ := by
  let R : Matrix ι ι ℂ := CFC.sqrt G
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR2 : Rᴴ * R = G := by
    rw [hR.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self G hG.1.nonneg
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let D : Fin (Fintype.card ι) → Matrix ι ι ℂ := fun k =>
    Matrix.diagonal fun x => R (e k) x
  have hCPTP : ∑ k, (D k)ᴴ * D k = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq]
      have hterm : ∀ k : Fin (Fintype.card ι),
          (∑ z : ι, star (if z = x then R (e k) z else 0) *
            (if z = x then R (e k) z else 0)) = star (R (e k) x) * R (e k) x := fun k => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; simp [hzx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      calc ∑ k : Fin (Fintype.card ι),
            ∑ z : ι, star (if z = x then R (e k) z else 0) * (if z = x then R (e k) z else 0)
          = ∑ k : Fin (Fintype.card ι), star (R (e k) x) * R (e k) x :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = ∑ k : ι, star (R k x) * R k x := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = 1 := by
            have h2 := congrFun (congrFun hR2 x) x
            simpa [Matrix.mul_apply, conjTranspose_apply, hG.2 x] using h2
    · simp only [Matrix.one_apply_ne hxy]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · simp [hzx]
  refine ⟨⟨Fintype.card ι, D, hCPTP⟩, fun X => ?_⟩
  ext x y
  simp only [KrausChannel.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, D,
    Matrix.diagonal_apply, Matrix.hadamard_apply, Matrix.transpose_apply]
  have hterm : ∀ k : Fin (Fintype.card ι),
      (∑ z : ι, (∑ w : ι, (if x = w then R (e k) x else 0) * X w z) *
        star (if y = z then R (e k) y else 0)) =
      X x y * (star (R (e k) y) * R (e k) x) := fun k => by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [ite_true]; ring
      · intro w _ hwx; simp [Ne.symm hwx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  calc ∑ k : Fin (Fintype.card ι),
        ∑ z : ι, (∑ w : ι, (if x = w then R (e k) x else 0) * X w z) *
          star (if y = z then R (e k) y else 0)
      = ∑ k : Fin (Fintype.card ι), X x y * (star (R (e k) y) * R (e k) x) :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = X x y * ∑ k : Fin (Fintype.card ι), star (R (e k) y) * R (e k) x :=
        (Finset.mul_sum _ _ _).symm
    _ = X x y * ∑ k : ι, star (R k y) * R k x := by
        congr 1; exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = X x y * G y x := by
        congr 1
        have h2 := congrFun (congrFun hR2 y) x
        simpa [Matrix.mul_apply, conjTranspose_apply] using h2

end Channels

/-! ### Support restriction lemma -/

section SupportReplacement

variable {ι : Type*}

/-- Lemma 2.13 (`lem:adversary-support-replacement`): if `Δ` is a `0`–`1` matrix
preserving membership in `L` and not decreasing `F`, then restricting `L` to `{Γ ∈ L | Γ ⊙ Δ = Γ}`
preserves the supremum and attainment. -/
theorem adversary_support_replacement {Δ : Matrix ι ι ℂ}
    (hΔ_idem : Δ ⊙ Δ = Δ) {L : Set (Matrix ι ι ℂ)} {F : Matrix ι ι ℂ → ℝ}
    (hL_closed : ∀ Γ ∈ L, Γ ⊙ Δ ∈ L) (hF_mono : ∀ Γ ∈ L, F Γ ≤ F (Γ ⊙ Δ)) :
    sSup (F '' L) = sSup (F '' {Γ ∈ L | Γ ⊙ Δ = Γ}) ∧
    (∀ Γ ∈ L, (∀ Γ' ∈ L, F Γ' ≤ F Γ) →
      ∃ Γ₀ ∈ {Γ ∈ L | Γ ⊙ Δ = Γ}, ∀ Γ' ∈ {Γ ∈ L | Γ ⊙ Δ = Γ}, F Γ' ≤ F Γ₀) ∧
    (∀ Γ₀ ∈ {Γ ∈ L | Γ ⊙ Δ = Γ}, (∀ Γ' ∈ {Γ ∈ L | Γ ⊙ Δ = Γ}, F Γ' ≤ F Γ₀) →
      ∀ Γ' ∈ L, F Γ' ≤ F Γ₀) := by
  let L' : Set (Matrix ι ι ℂ) := {Γ ∈ L | Γ ⊙ Δ = Γ}
  have hsub : L' ⊆ L := fun _ h => h.1
  have hmap : ∀ Γ ∈ L, Γ ⊙ Δ ∈ L' := fun Γ hΓ =>
    ⟨hL_closed Γ hΓ, by rw [Matrix.hadamard_assoc, hΔ_idem]⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hne : L.Nonempty
    · have hne' : L'.Nonempty := by
        obtain ⟨Γ, hΓ⟩ := hne
        exact ⟨Γ ⊙ Δ, hmap Γ hΓ⟩
      by_cases hbdd : BddAbove (F '' L)
      · have hbdd' : BddAbove (F '' L') := hbdd.mono (Set.image_mono hsub)
        apply le_antisymm
        · refine csSup_le (hne.image F) ?_
          rintro _ ⟨Γ, hΓ, rfl⟩
          exact (hF_mono Γ hΓ).trans (le_csSup hbdd' ⟨Γ ⊙ Δ, hmap Γ hΓ, rfl⟩)
        · exact csSup_le_csSup hbdd (hne'.image F) (Set.image_mono hsub)
      · have hbdd' : ¬ BddAbove (F '' L') := fun h => hbdd <| by
          obtain ⟨M, hM⟩ := h
          refine ⟨M, ?_⟩
          rintro _ ⟨Γ, hΓ, rfl⟩
          exact (hF_mono Γ hΓ).trans (hM ⟨Γ ⊙ Δ, hmap Γ hΓ, rfl⟩)
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']
    · have hL0 : L = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hL0]
  · intro Γ hΓ hmax
    refine ⟨Γ ⊙ Δ, hmap Γ hΓ, fun Γ' hΓ' => ?_⟩
    exact (hmax Γ' hΓ'.1).trans (hF_mono Γ hΓ)
  · intro Γ₀ _ hmax' Γ' hΓ'
    exact (hF_mono Γ' hΓ').trans (hmax' (Γ' ⊙ Δ) (hmap Γ' hΓ'))

end SupportReplacement

end Papers.arxiv_2610_06835
