module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wang, Peter Benner, Jan Heiland,
   "Partial Observation of Linear Systems with the Mori-Zwanzig Formalism", arXiv:2606.23341,
   https://arxiv.org/abs/2606.23341, DOI: https://doi.org/10.1002/pamm.70222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.HarmonicOscillator
public import Papers.arxiv_2606_23341.LinearMoriZwanzig

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mori–Zwanzig Formulation of the Classical Harmonic Oscillator

This module formalizes Section 4 of Wang, Benner, and Heiland, *Partial Observation of Linear
Systems with the Mori-Zwanzig Formalism* (`arXiv:2606.23341`, `sections/harmonic_oscillator.tex`,
lines 1–99), specializing the Section 2 operator formalism and Section 3 partitioned linear
Mori–Zwanzig equations to the undamped classical harmonic oscillator:

1. **First-order state-space system, index equivalence, and global well-posedness**: the `2 × 2`
   block matrix `Papers.arxiv_2606_23341.harmonicMatrix` over `Fin 1 ⊕ Fin 1`, its block
   extractions and vector action, the index equivalence
   `Papers.arxiv_2606_23341.sumFinOneEquivFinTwo` identifying `harmonicMatrix 1` with the Section
   2 witness `Papers.arxiv_2606_23341.mzGenFinTwo`, and global ODE existence and uniqueness
   `Papers.arxiv_2606_23341.existsUnique_harmonicODE`.
2. **Direct Mori–Zwanzig reduction for the observed position**: vanishing of the Markovian term both
   at the operator-evaluation level
   (`Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzMarkovianOp`) and at the block-matrix level
   (`Papers.arxiv_2606_23341.harmonic_markovian_block`), evaluation of the orthogonal noise term
   to `v₀` (`Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzNoiseOp` and
   `Papers.arxiv_2606_23341.harmonic_noise_block`), closed-form memory kernel `K(s) = -ω²`
   (`Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix`), memory integral evaluation
   (`Papers.arxiv_2606_23341.harmonic_memory_integral`), and the reduced Mori–Zwanzig
   integro-differential equation `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced` (and
   scalar-system variant `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced_of_system`)
   derived directly from `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split`.
3. **Second-order differentiation, explicit trigonometric solution, and `ω = 0` guard**:
   differentiating the reduced Mori–Zwanzig equation via the Fundamental Theorem of Calculus yields
   `ODE.IsForcedHarmonicSol ω 0 x₀ v₀ x`
   (`Papers.arxiv_2606_23341.isForcedHarmonicSol_of_mz_integroDiff`), pinning any solution for
   `ω ≠ 0` to `Papers.arxiv_2606_23341.harmonicExplicitSol`
   (`Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_mz_integroDiff`), while the explicit
   solution satisfies both the first-order harmonic system and the reduced Mori–Zwanzig equation
   (`Papers.arxiv_2606_23341.harmonicExplicitSol_satisfies_mz_integroDiff`). At `ω = 0`, the true
   solution is `Papers.arxiv_2606_23341.harmonicZeroFreqSol`, whereas totalized division by zero
   makes `Papers.arxiv_2606_23341.harmonicExplicitSol 0 x₀ v₀` fail the IVP whenever `v₀ ≠ 0`.

## Main declarations

* `Papers.arxiv_2606_23341.harmonicMatrix`, `Papers.arxiv_2606_23341.harmonicMatrix_def`,
  `Papers.arxiv_2606_23341.harmonicMatrix_toBlocks₁₁`,
  `Papers.arxiv_2606_23341.harmonicMatrix_toBlocks₁₂`,
  `Papers.arxiv_2606_23341.harmonicMatrix_toBlocks₂₁`,
  `Papers.arxiv_2606_23341.harmonicMatrix_toBlocks₂₂`,
  `Papers.arxiv_2606_23341.harmonicMatrix_mulVec`: block-partitioned `2 × 2` harmonic oscillator
  matrix and block API.
* `Papers.arxiv_2606_23341.sumFinOneEquivFinTwo`,
  `Papers.arxiv_2606_23341.harmonicMatrix_one_submatrix_finTwo`,
  `Papers.arxiv_2606_23341.existsUnique_harmonicODE`: equivalence with
  `Papers.arxiv_2606_23341.mzGenFinTwo` at `ω = 1` and global ODE existence and uniqueness.
* `Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzMarkovianOp`,
  `Papers.arxiv_2606_23341.harmonic_markovian_block`,
  `Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzNoiseOp`,
  `Papers.arxiv_2606_23341.harmonic_noise_block`,
  `Papers.arxiv_2606_23341.harmonic_linearMemoryKernel`,
  `Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix`,
  `Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix_mulVec`,
  `Papers.arxiv_2606_23341.harmonic_memory_integral`,
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced_terms`,
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced`,
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced_of_system`: direct Mori–Zwanzig
  derivation of the reduced position equation.
* `Papers.arxiv_2606_23341.isForcedHarmonicSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.harmonicExplicitSol`, `Papers.arxiv_2606_23341.harmonicZeroFreqSol`,
  `Papers.arxiv_2606_23341.isForcedHarmonicSol_harmonicExplicitSol`,
  `Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_isForcedHarmonicSol`,
  `Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.harmonicExplicitSol_satisfies_mz_integroDiff`,
  `Papers.arxiv_2606_23341.isForcedHarmonicSol_harmonicZeroFreqSol`,
  `Papers.arxiv_2606_23341.eq_harmonicZeroFreqSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.not_isForcedHarmonicSol_harmonicExplicitSol_zero`,
  `Papers.arxiv_2606_23341.harmonic_mz_witness_two`: second-order ODE bridge, explicit solution
  equivalence, `ω = 0` totalized-division guard, and nontrivial witness.

## Source correspondence

- Specification file: `sections/harmonic_oscillator.tex` (compiled
  lines 1–99).
- Harmonic oscillator linear system and block identification
  (`sections/harmonic_oscillator.tex:9-34`): `Papers.arxiv_2606_23341.harmonicMatrix`,
  `Papers.arxiv_2606_23341.harmonicMatrix_mulVec`,
  `Papers.arxiv_2606_23341.harmonicMatrix_one_submatrix_finTwo`,
  `Papers.arxiv_2606_23341.existsUnique_harmonicODE`.
- Vanishing Markovian term `\label{eq:markovian}` (`sections/harmonic_oscillator.tex:37-44`):
  `Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzMarkovianOp`,
  `Papers.arxiv_2606_23341.harmonic_markovian_block`.
- Orthogonal noise term `\label{eq:noise}` (`sections/harmonic_oscillator.tex:46-53`):
  `Papers.arxiv_2606_23341.harmonic_affineEvalCLM_mzNoiseOp`,
  `Papers.arxiv_2606_23341.harmonic_noise_block`.
- Memory kernel `K(s) = -ω²` and memory term `\label{eq:memory}`
  (`sections/harmonic_oscillator.tex:55-70`):
  `Papers.arxiv_2606_23341.harmonic_linearMemoryKernel`,
  `Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix`,
  `Papers.arxiv_2606_23341.harmonic_memoryKernelMatrix_mulVec`,
  `Papers.arxiv_2606_23341.harmonic_memory_integral`.
- Reduced harmonic Mori–Zwanzig equation `\label{eq:harmonic_mz_reduced}`
  (`sections/harmonic_oscillator.tex:73-80`):
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced_terms`,
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced`,
  `Papers.arxiv_2606_23341.hasDerivAt_harmonic_mz_reduced_of_system`.
- Second-order differentiation and explicit solution remark
  (`sections/harmonic_oscillator.tex:85-99`):
  `Papers.arxiv_2606_23341.isForcedHarmonicSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.harmonicExplicitSol`,
  `Papers.arxiv_2606_23341.isForcedHarmonicSol_harmonicExplicitSol`,
  `Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_isForcedHarmonicSol`,
  `Papers.arxiv_2606_23341.eq_harmonicExplicitSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.harmonicExplicitSol_satisfies_mz_integroDiff`,
  `Papers.arxiv_2606_23341.harmonicZeroFreqSol`,
  `Papers.arxiv_2606_23341.isForcedHarmonicSol_harmonicZeroFreqSol`,
  `Papers.arxiv_2606_23341.eq_harmonicZeroFreqSol_of_mz_integroDiff`,
  `Papers.arxiv_2606_23341.not_isForcedHarmonicSol_harmonicExplicitSol_zero`,
  `Papers.arxiv_2606_23341.harmonic_mz_witness_two`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23341

open PaperLib Set intervalIntegral
open scoped Matrix

/-! ### 1. First-Order Harmonic Oscillator Matrix and Section 2/3 Bridge -/

section SystemMatrix

/-- Block-partitioned `2 × 2` first-order state-space matrix `[[0, 1], [-ω², 0]]` on
`Fin 1 ⊕ Fin 1` for the classical harmonic oscillator of natural frequency `ω`. -/
def harmonicMatrix (ω : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 1 (-(ω ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0

/-- Definitional unfolding of `Papers.arxiv_2606_23341.harmonicMatrix`. -/
theorem harmonicMatrix_def (ω : ℝ) :
    harmonicMatrix ω =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (-(ω ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 :=
  rfl

/-- Top-left block extraction `(harmonicMatrix ω).toBlocks₁₁ = 0`. -/
@[simp, grind =]
theorem harmonicMatrix_toBlocks₁₁ (ω : ℝ) :
    (harmonicMatrix ω).toBlocks₁₁ = 0 :=
  rfl

/-- Top-right block extraction `(harmonicMatrix ω).toBlocks₁₂ = 1`. -/
@[simp, grind =]
theorem harmonicMatrix_toBlocks₁₂ (ω : ℝ) :
    (harmonicMatrix ω).toBlocks₁₂ = 1 :=
  rfl

/-- Bottom-left block extraction `(harmonicMatrix ω).toBlocks₂₁ = -(ω ^ 2 • 1)`. -/
@[simp, grind =]
theorem harmonicMatrix_toBlocks₂₁ (ω : ℝ) :
    (harmonicMatrix ω).toBlocks₂₁ = -(ω ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  rfl

/-- Bottom-right block extraction `(harmonicMatrix ω).toBlocks₂₂ = 0`. -/
@[simp, grind =]
theorem harmonicMatrix_toBlocks₂₂ (ω : ℝ) :
    (harmonicMatrix ω).toBlocks₂₂ = 0 :=
  rfl

/-- Matrix-vector action of `Papers.arxiv_2606_23341.harmonicMatrix` on state `(x, v)` encoded via
`Sum.elim`. -/
theorem harmonicMatrix_mulVec (ω x v : ℝ) :
    harmonicMatrix ω *ᵥ Sum.elim (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ v) =
      Sum.elim (fun _ : Fin 1 ↦ v) (fun _ : Fin 1 ↦ -(ω ^ 2 * x)) := by
  rw [harmonicMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | j) <;> simp [Matrix.neg_mulVec, Matrix.smul_mulVec]

/-- Canonical equivalence between the partitioned index type `Fin 1 ⊕ Fin 1` and `Fin 2`. -/
def sumFinOneEquivFinTwo : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Definitional unfolding of `Papers.arxiv_2606_23341.sumFinOneEquivFinTwo`. -/
theorem sumFinOneEquivFinTwo_def :
    sumFinOneEquivFinTwo =
      { toFun := Sum.elim (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ 1)
        invFun := fun i : Fin 2 ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
        left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl } :=
  rfl

/-- Forward application formula for `Papers.arxiv_2606_23341.sumFinOneEquivFinTwo`. -/
@[simp, grind =]
theorem sumFinOneEquivFinTwo_apply (i : Fin 1 ⊕ Fin 1) :
    sumFinOneEquivFinTwo i = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) i :=
  rfl

/-- Inverse application formula for `Papers.arxiv_2606_23341.sumFinOneEquivFinTwo`. -/
@[simp, grind =]
theorem sumFinOneEquivFinTwo_symm_apply (i : Fin 2) :
    sumFinOneEquivFinTwo.symm i = if i = 0 then Sum.inl 0 else Sum.inr 0 :=
  rfl

/-- At unit frequency `ω = 1`, reindexing `Papers.arxiv_2606_23341.harmonicMatrix 1` by
`Papers.arxiv_2606_23341.sumFinOneEquivFinTwo.symm` reproduces
`Papers.arxiv_2606_23341.mzGenFinTwo`. -/
theorem harmonicMatrix_one_submatrix_finTwo :
    (harmonicMatrix 1).submatrix sumFinOneEquivFinTwo.symm sumFinOneEquivFinTwo.symm =
      mzGenFinTwo := by
  ext i j
  rw [Matrix.submatrix_apply, mzGenFinTwo_apply, harmonicMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Global existence and uniqueness for the first-order harmonic oscillator ODE
`u'(t) = harmonicMatrix ω *ᵥ u t` with initial state `(x₀, v₀)`. -/
theorem existsUnique_harmonicODE (ω x₀ v₀ : ℝ) :
    ∃! u : ℝ → (Fin 1 ⊕ Fin 1 → ℝ),
      u 0 = Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀) ∧
        ∀ t, HasDerivAt u (harmonicMatrix ω *ᵥ u t) t := by
  simpa only [add_zero] using
    existsUnique_affineLinearODE_matrix (harmonicMatrix ω) 0
      (Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀))

end SystemMatrix

/-! ### 2. Direct Mori–Zwanzig Derivation -/

section MZDerivation

/-- Vanishing of the Markovian term at the continuous affine operator level. -/
theorem harmonic_affineEvalCLM_mzMarkovianOp (ω x₀ v₀ t : ℝ) :
    affineEvalCLM (x₀, v₀)
      (mzMarkovianOp
        (affineLiouvilleCLM (F := ℝ) (blockLinearCLM 0 1 (-(ω ^ 2 • 1)) 0) (0, 0))
        (affineProjCLM (F := ℝ) (resolvedProjCLM ℝ ℝ)) t (resolvedCoordObs ℝ ℝ)) = 0 := by
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ :=
    existsUnique_affineLinearODE_prod (0 : ℝ →L[ℝ] ℝ) 1 (-(ω ^ 2 • (1 : ℝ →L[ℝ] ℝ))) 0
      (0, 0) (x₀, v₀)
  have h := affineEvalCLM_mzMarkovianOp_resolved (0 : ℝ →L[ℝ] ℝ) 1
    (-(ω ^ 2 • (1 : ℝ →L[ℝ] ℝ))) 0 0 0 hu0 hu t
  simpa only [zero_apply, add_zero] using h

/-- Vanishing of the Markovian term at the block-matrix level: `A₁₁ *ᵥ x(t) = 0`. -/
theorem harmonic_markovian_block (ω : ℝ) (u : ℝ → Fin 1 ⊕ Fin 1 → ℝ) (t : ℝ) :
    (harmonicMatrix ω).toBlocks₁₁ *ᵥ (u t ∘ Sum.inl) = 0 := by
  simp

/-- Closed-form evaluation of the orthogonal noise term at the continuous affine operator level:
`affineEvalCLM (x₀, v₀) (mzNoiseOp L P t ψ₀) = v₀`. -/
theorem harmonic_affineEvalCLM_mzNoiseOp (ω x₀ v₀ t : ℝ) :
    affineEvalCLM (x₀, v₀)
      (mzNoiseOp
        (affineLiouvilleCLM (F := ℝ) (blockLinearCLM 0 1 (-(ω ^ 2 • 1)) 0) (0, 0))
        (affineProjCLM (F := ℝ) (resolvedProjCLM ℝ ℝ)) t (resolvedCoordObs ℝ ℝ)) = v₀ := by
  rw [affineEvalCLM_mzNoiseOp_resolved]
  simp

/-- Closed-form evaluation of the orthogonal noise term at the block-matrix level:
`(A₁₂ *ᵥ exp (t • A₂₂) *ᵥ v₀) 0 = v₀`. -/
theorem harmonic_noise_block (ω x₀ v₀ t : ℝ) :
    ((harmonicMatrix ω).toBlocks₁₂ *ᵥ
      (NormedSpace.exp (t • (harmonicMatrix ω).toBlocks₂₂) *ᵥ
        (Sum.elim (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ v₀) ∘ Sum.inr))) 0 = v₀ := by
  simp

/-- Operator-level memory kernel `linearMemoryKernel` for the harmonic oscillator equals
`-(ω² • id)`. -/
theorem harmonic_linearMemoryKernel (ω s : ℝ) :
    linearMemoryKernel (1 : ℝ →L[ℝ] ℝ) (-(ω ^ 2 • (1 : ℝ →L[ℝ] ℝ))) 0 s =
      -(ω ^ 2 • (1 : ℝ →L[ℝ] ℝ)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [linearMemoryKernel_apply]

/-- Matrix-block memory kernel `K(s) = A₁₂ * exp (s • A₂₂) * A₂₁` for the harmonic oscillator
reduces to the constant scalar matrix `-(ω ^ 2) • 1`. -/
theorem harmonic_memoryKernelMatrix (ω s : ℝ) :
    linearMemoryKernelMatrix (harmonicMatrix ω) s =
      -(ω ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [linearMemoryKernelMatrix_def]
  dsimp only
  rw [harmonicMatrix_toBlocks₁₂, harmonicMatrix_toBlocks₂₂, smul_zero, NormedSpace.exp_zero,
    Matrix.one_mul, Matrix.one_mul, harmonicMatrix_toBlocks₂₁, neg_smul]

/-- Vector action of the harmonic oscillator memory kernel `K(s) *ᵥ v = -(ω ^ 2) • v`. -/
theorem harmonic_memoryKernelMatrix_mulVec (ω s : ℝ) (v : Fin 1 → ℝ) :
    linearMemoryKernelMatrix (harmonicMatrix ω) s *ᵥ v = -(ω ^ 2) • v := by
  rw [harmonic_memoryKernelMatrix, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Coordinate evaluation of the harmonic oscillator memory kernel action:
`(K(s) *ᵥ v) 0 = -(ω ^ 2 * v 0)`. -/
theorem harmonic_memoryKernelMatrix_mulVec_apply (ω s : ℝ) (v : Fin 1 → ℝ) :
    (linearMemoryKernelMatrix (harmonicMatrix ω) s *ᵥ v) 0 = -(ω ^ 2 * v 0) := by
  rw [harmonic_memoryKernelMatrix_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul]

/-- Memory integral evaluation for any continuous position trajectory `x : ℝ → ℝ`:
`(∫ s in 0..t, K(s) *ᵥ (fun _ ↦ x (t - s))) 0 = -(ω ^ 2 * ∫ s in 0..t, x (t - s))`. -/
theorem harmonic_memory_integral (ω : ℝ) {x : ℝ → ℝ} (hx : Continuous x) (t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      linearMemoryKernelMatrix (harmonicMatrix ω) s *ᵥ (fun _ : Fin 1 ↦ x (t - s))) 0 =
      -(ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) := by
  have hintegrand :
      (fun s : ℝ ↦ linearMemoryKernelMatrix (harmonicMatrix ω) s *ᵥ (fun _ : Fin 1 ↦ x (t - s))) =
        fun s : ℝ ↦ -(ω ^ 2) • (fun _ : Fin 1 ↦ x (t - s)) := by
    funext s
    exact harmonic_memoryKernelMatrix_mulVec ω s _
  have hcont : Continuous fun s : ℝ ↦ -(ω ^ 2) • (fun _ : Fin 1 ↦ x (t - s)) :=
    (continuous_pi fun _ ↦ hx.comp (continuous_const.sub continuous_id)).const_smul (-(ω ^ 2))
  rw [hintegrand]
  have hcomm :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)).symm
  dsimp only [ContinuousLinearMap.proj_apply] at hcomm
  rw [hcomm]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]

/-- Explicit Markovian + Noise + Memory split form of the reduced Mori–Zwanzig equation for
the observed position `x τ := u τ (Sum.inl 0)`, derived directly from
`Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split`. -/
theorem hasDerivAt_harmonic_mz_reduced_terms {ω x₀ v₀ : ℝ}
    {u : ℝ → (Fin 1 ⊕ Fin 1 → ℝ)} (hu0 : u 0 = Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀))
    (hu : ∀ τ, HasDerivAt u (harmonicMatrix ω *ᵥ u τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ u τ (Sum.inl 0))
      (0 + v₀ + -(ω ^ 2 * ∫ s in (0 : ℝ)..t, u (t - s) (Sum.inl 0))) t := by
  have hu_add : ∀ τ, HasDerivAt u (harmonicMatrix ω *ᵥ u τ + 0) τ := fun τ ↦ by
    simpa only [add_zero] using hu τ
  have hmz :=
    hasDerivAt_resolved_matrixMZ_split (harmonicMatrix ω) 0
      (Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀)) hu0 hu_add t
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
      t hmz
  have hu_cont : Continuous fun τ ↦ u τ (Sum.inl 0) :=
    (continuous_apply (Sum.inl (0 : Fin 1))).comp
      (continuous_iff_continuousAt.mpr fun τ ↦ (hu τ).continuousAt)
  have hvec : ∀ s : ℝ, u (t - s) ∘ Sum.inl = fun _ : Fin 1 ↦ u (t - s) (Sum.inl 0) := by
    intro s
    ext i
    fin_cases i
    rfl
  have hmem_eq :
      (∫ s in (0 : ℝ)..t,
        linearMemoryKernelMatrix (harmonicMatrix ω) s *ᵥ (u (t - s) ∘ Sum.inl)) 0 =
        -(ω ^ 2 * ∫ s in (0 : ℝ)..t, u (t - s) (Sum.inl 0)) := by
    simp_rw [hvec]
    exact harmonic_memory_integral ω hu_cont t
  refine hproj.congr_deriv ?_
  dsimp only [ContinuousLinearMap.proj_apply]
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  have hmark : ((harmonicMatrix ω).toBlocks₁₁ *ᵥ (u t ∘ Sum.inl)) 0 = 0 := by
    rw [harmonic_markovian_block]
    rfl
  have hb1 : ((0 : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inl) 0 = 0 := rfl
  have hnoise :
      ((harmonicMatrix ω).toBlocks₁₂ *ᵥ
        (NormedSpace.exp (t • (harmonicMatrix ω).toBlocks₂₂) *ᵥ
          (Sum.elim (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ v₀) ∘ Sum.inr))) 0 = v₀ :=
    harmonic_noise_block ω x₀ v₀ t
  have hb2 :
      (∫ s in (0 : ℝ)..t,
        (harmonicMatrix ω).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (s • (harmonicMatrix ω).toBlocks₂₂) *ᵥ
            ((0 : Fin 1 ⊕ Fin 1 → ℝ) ∘ Sum.inr))) 0 = 0 := by
    simp
  rw [hmark, hb1, add_zero, hnoise, hmem_eq, hb2, add_zero]

/-- **Reduced Mori–Zwanzig equation for the harmonic oscillator position**:
`x'(t) = v₀ - ω² ∫₀ᵗ x(t - s) ds` for `x τ := u τ (Sum.inl 0)`. -/
theorem hasDerivAt_harmonic_mz_reduced {ω x₀ v₀ : ℝ}
    {u : ℝ → (Fin 1 ⊕ Fin 1 → ℝ)} (hu0 : u 0 = Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀))
    (hu : ∀ τ, HasDerivAt u (harmonicMatrix ω *ᵥ u τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ u τ (Sum.inl 0))
      (v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, u (t - s) (Sum.inl 0)) t :=
  (hasDerivAt_harmonic_mz_reduced_terms hu0 hu t).congr_deriv (by ring)

/-- Reduced Mori–Zwanzig equation for a scalar first-order harmonic oscillator pair `(x, v)`
solving `x' = v`, `v' = -ω² x` with `x 0 = x₀`, `v 0 = v₀`. -/
theorem hasDerivAt_harmonic_mz_reduced_of_system {ω x₀ v₀ : ℝ} {x v : ℝ → ℝ}
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hx : ∀ τ, HasDerivAt x (v τ) τ) (hv : ∀ τ, HasDerivAt v (-(ω ^ 2 * x τ)) τ)
    (t : ℝ) :
    HasDerivAt x (v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) t := by
  let u : ℝ → (Fin 1 ⊕ Fin 1 → ℝ) := fun τ ↦ Sum.elim (fun _ ↦ x τ) (fun _ ↦ v τ)
  have hu0 : u 0 = Sum.elim (fun _ ↦ x₀) (fun _ ↦ v₀) := by
    ext (i | j) <;> simp [u, hx0, hv0]
  have hu : ∀ τ, HasDerivAt u (harmonicMatrix ω *ᵥ u τ) τ := fun τ ↦ by
    change HasDerivAt u (harmonicMatrix ω *ᵥ Sum.elim (fun _ ↦ x τ) (fun _ ↦ v τ)) τ
    rw [harmonicMatrix_mulVec, hasDerivAt_pi]
    rintro (i | j)
    · exact hx τ
    · exact hv τ
  simpa [u] using hasDerivAt_harmonic_mz_reduced hu0 hu t

end MZDerivation

/-! ### 3. Second-Order Reduction, Explicit Solution, and Zero-Frequency Guard -/

section SecondOrderAndExplicit

/-- Differentiating the reduced Mori–Zwanzig integro-differential equation
`x'(t) = v₀ - ω² ∫₀ᵗ x(t - s) ds` via the Fundamental Theorem of Calculus yields the global
second-order harmonic oscillator IVP `ODE.IsForcedHarmonicSol ω 0 x₀ v₀ x`. -/
theorem isForcedHarmonicSol_of_mz_integroDiff {ω x₀ v₀ : ℝ} {x : ℝ → ℝ}
    (hx0 : x 0 = x₀)
    (hx : ∀ t, HasDerivAt x (v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) t) :
    ODE.IsForcedHarmonicSol ω 0 x₀ v₀ x := by
  let x' : ℝ → ℝ := fun t ↦ v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hmem : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, x (t - s)) = ∫ r in (0 : ℝ)..t, x r := fun t ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left x t (a := (0 : ℝ)) (b := t)
    simpa only [sub_self, sub_zero] using hcomp
  have hx' : ∀ t : ℝ, HasDerivAt x' (-ω ^ 2 * x t - (0 : ℝ → ℝ) t) t := fun t ↦ by
    have hint : HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, x r) (x t) t :=
      (hx_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hfn : x' = fun τ ↦ v₀ - ω ^ 2 * ∫ r in (0 : ℝ)..τ, x r := by
      funext τ
      simp only [x', hmem τ]
    rw [hfn]
    have hd := (hasDerivAt_const t v₀).sub (hint.const_mul (ω ^ 2))
    refine hd.congr_deriv ?_
    simp only [Pi.zero_apply]
    ring
  have hx'0 : x' 0 = v₀ := by simp [x']
  exact (ODE.isForcedHarmonicSol_iff ω 0 x₀ v₀ x).mpr ⟨x', hx, hx', hx0, hx'0⟩

/-- Explicit trigonometric harmonic oscillator solution
`x(t) = x₀ cos(ω t) + (v₀ / ω) sin(ω t)` (for `ω ≠ 0`). -/
def harmonicExplicitSol (ω x₀ v₀ t : ℝ) : ℝ :=
  x₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t)

/-- Function-level definitional unfolding of `Papers.arxiv_2606_23341.harmonicExplicitSol`. -/
theorem harmonicExplicitSol_def (ω x₀ v₀ : ℝ) :
    harmonicExplicitSol ω x₀ v₀ =
      fun t ↦ x₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.harmonicExplicitSol`. -/
@[simp, grind =]
theorem harmonicExplicitSol_apply (ω x₀ v₀ t : ℝ) :
    harmonicExplicitSol ω x₀ v₀ t =
      x₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t) :=
  rfl

/-- Initial value `harmonicExplicitSol ω x₀ v₀ 0 = x₀`. -/
@[grind =]
theorem harmonicExplicitSol_zero (ω x₀ v₀ : ℝ) :
    harmonicExplicitSol ω x₀ v₀ 0 = x₀ := by
  simp

/-- Explicit linear solution `x(t) = x₀ + v₀ t` at the degenerate zero frequency `ω = 0`. -/
def harmonicZeroFreqSol (x₀ v₀ t : ℝ) : ℝ :=
  x₀ + v₀ * t

/-- Function-level definitional unfolding of `Papers.arxiv_2606_23341.harmonicZeroFreqSol`. -/
theorem harmonicZeroFreqSol_def (x₀ v₀ : ℝ) :
    harmonicZeroFreqSol x₀ v₀ = fun t ↦ x₀ + v₀ * t :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.harmonicZeroFreqSol`. -/
@[simp, grind =]
theorem harmonicZeroFreqSol_apply (x₀ v₀ t : ℝ) :
    harmonicZeroFreqSol x₀ v₀ t = x₀ + v₀ * t :=
  rfl

/-- Initial value `harmonicZeroFreqSol x₀ v₀ 0 = x₀`. -/
@[grind =]
theorem harmonicZeroFreqSol_zero (x₀ v₀ : ℝ) :
    harmonicZeroFreqSol x₀ v₀ 0 = x₀ := by
  simp

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-ω * Real.sin (ω * t)) t := by
  have h : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * (ω * 1)) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  convert h using 1
  ring

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (ω * Real.cos (ω * t)) t := by
  have h : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * (ω * 1)) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
  convert h using 1
  ring

/-- First derivative of `Papers.arxiv_2606_23341.harmonicExplicitSol` when `ω ≠ 0`. -/
theorem hasDerivAt_harmonicExplicitSol {ω : ℝ} (hω : ω ≠ 0) (x₀ v₀ t : ℝ) :
    HasDerivAt (harmonicExplicitSol ω x₀ v₀)
      (-(ω * x₀) * Real.sin (ω * t) + v₀ * Real.cos (ω * t)) t := by
  rw [harmonicExplicitSol_def]
  have hd :=
    ((hasDerivAt_cos_mul ω t).const_mul x₀).add ((hasDerivAt_sin_mul ω t).const_mul (v₀ / ω))
  refine hd.congr_deriv ?_
  have hdiv : (v₀ / ω) * ω = v₀ := div_mul_cancel₀ v₀ hω
  calc
    x₀ * (-ω * Real.sin (ω * t)) + (v₀ / ω) * (ω * Real.cos (ω * t))
        = -(ω * x₀) * Real.sin (ω * t) + ((v₀ / ω) * ω) * Real.cos (ω * t) := by ring
    _ = -(ω * x₀) * Real.sin (ω * t) + v₀ * Real.cos (ω * t) := by rw [hdiv]

/-- For `ω ≠ 0`, `Papers.arxiv_2606_23341.harmonicExplicitSol ω x₀ v₀` solves the global harmonic
oscillator IVP `ODE.IsForcedHarmonicSol ω 0 x₀ v₀`. -/
theorem isForcedHarmonicSol_harmonicExplicitSol {ω : ℝ} (hω : ω ≠ 0) (x₀ v₀ : ℝ) :
    ODE.IsForcedHarmonicSol ω 0 x₀ v₀ (harmonicExplicitSol ω x₀ v₀) := by
  let v : ℝ → ℝ := fun t ↦ -(ω * x₀) * Real.sin (ω * t) + v₀ * Real.cos (ω * t)
  refine (ODE.isForcedHarmonicSol_iff ω 0 x₀ v₀ (harmonicExplicitSol ω x₀ v₀)).mpr
    ⟨v, fun t ↦ hasDerivAt_harmonicExplicitSol hω x₀ v₀ t, ?_,
      harmonicExplicitSol_zero ω x₀ v₀, by simp [v]⟩
  intro t
  have hd :=
    ((hasDerivAt_sin_mul ω t).const_mul (-(ω * x₀))).add ((hasDerivAt_cos_mul ω t).const_mul v₀)
  refine hd.congr_deriv ?_
  simp only [harmonicExplicitSol_apply, Pi.zero_apply]
  have hdiv : ω ^ 2 * (v₀ / ω) = ω * v₀ := by
    field_simp
  calc
    -(ω * x₀) * (ω * Real.cos (ω * t)) + v₀ * (-ω * Real.sin (ω * t))
        = -ω ^ 2 * (x₀ * Real.cos (ω * t)) - (ω * v₀) * Real.sin (ω * t) := by ring
    _ = -ω ^ 2 * (x₀ * Real.cos (ω * t)) - (ω ^ 2 * (v₀ / ω)) * Real.sin (ω * t) := by
          rw [hdiv]
    _ = -ω ^ 2 * (x₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t)) - 0 := by ring

/-- Uniqueness for the global second-order harmonic oscillator IVP at `ω ≠ 0`: any solution equals
`Papers.arxiv_2606_23341.harmonicExplicitSol ω x₀ v₀`. -/
theorem eq_harmonicExplicitSol_of_isForcedHarmonicSol {ω x₀ v₀ : ℝ} (hω : ω ≠ 0)
    {x : ℝ → ℝ} (hx : ODE.IsForcedHarmonicSol ω 0 x₀ v₀ x) :
    x = harmonicExplicitSol ω x₀ v₀ :=
  hx.eq_of_isForcedHarmonicSol (isForcedHarmonicSol_harmonicExplicitSol hω x₀ v₀)

/-- Uniqueness for the reduced Mori–Zwanzig integro-differential equation at `ω ≠ 0`: any
trajectory with `x 0 = x₀` solving `x'(t) = v₀ - ω² ∫₀ᵗ x(t - s) ds` equals
`Papers.arxiv_2606_23341.harmonicExplicitSol ω x₀ v₀`. -/
theorem eq_harmonicExplicitSol_of_mz_integroDiff {ω x₀ v₀ : ℝ} (hω : ω ≠ 0)
    {x : ℝ → ℝ} (hx0 : x 0 = x₀)
    (hx : ∀ t, HasDerivAt x (v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) t) :
    x = harmonicExplicitSol ω x₀ v₀ :=
  eq_harmonicExplicitSol_of_isForcedHarmonicSol hω
    (isForcedHarmonicSol_of_mz_integroDiff hx0 hx)

/-- For `ω ≠ 0`, `Papers.arxiv_2606_23341.harmonicExplicitSol ω x₀ v₀` together with its velocity
satisfies both the first-order harmonic oscillator ODE system and the reduced Mori–Zwanzig
integro-differential equation. -/
theorem harmonicExplicitSol_satisfies_mz_integroDiff {ω : ℝ} (hω : ω ≠ 0) (x₀ v₀ : ℝ) :
    let x := harmonicExplicitSol ω x₀ v₀
    let v : ℝ → ℝ := fun τ ↦ -(ω * x₀) * Real.sin (ω * τ) + v₀ * Real.cos (ω * τ)
    x 0 = x₀ ∧ v 0 = v₀ ∧
      (∀ t, HasDerivAt x (v t) t) ∧
      (∀ t, HasDerivAt v (-(ω ^ 2 * x t)) t) ∧
      (∀ t, HasDerivAt x (v₀ - ω ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) t) := by
  intro x v
  have hx0 : x 0 = x₀ := harmonicExplicitSol_zero ω x₀ v₀
  have hv0 : v 0 = v₀ := by simp [v]
  have hx : ∀ t, HasDerivAt x (v t) t := fun t ↦ hasDerivAt_harmonicExplicitSol hω x₀ v₀ t
  have hv : ∀ t, HasDerivAt v (-(ω ^ 2 * x t)) t := fun t ↦ by
    have hd :=
      ((hasDerivAt_sin_mul ω t).const_mul (-(ω * x₀))).add ((hasDerivAt_cos_mul ω t).const_mul v₀)
    refine hd.congr_deriv ?_
    simp only [x, harmonicExplicitSol_apply]
    have hdiv : ω ^ 2 * (v₀ / ω) = ω * v₀ := by
      field_simp
    calc
      -(ω * x₀) * (ω * Real.cos (ω * t)) + v₀ * (-ω * Real.sin (ω * t))
          = -ω ^ 2 * (x₀ * Real.cos (ω * t)) - (ω * v₀) * Real.sin (ω * t) := by ring
      _ = -ω ^ 2 * (x₀ * Real.cos (ω * t)) - (ω ^ 2 * (v₀ / ω)) * Real.sin (ω * t) := by
            rw [hdiv]
      _ = -(ω ^ 2 * (x₀ * Real.cos (ω * t) + (v₀ / ω) * Real.sin (ω * t))) := by ring
  exact ⟨hx0, hv0, hx, hv, fun t ↦ hasDerivAt_harmonic_mz_reduced_of_system hx0 hv0 hx hv t⟩

/-- At the degenerate frequency `ω = 0`, `Papers.arxiv_2606_23341.harmonicZeroFreqSol x₀ v₀`
solves the second-order harmonic oscillator IVP `ODE.IsForcedHarmonicSol 0 0 x₀ v₀`. -/
theorem isForcedHarmonicSol_harmonicZeroFreqSol (x₀ v₀ : ℝ) :
    ODE.IsForcedHarmonicSol 0 0 x₀ v₀ (harmonicZeroFreqSol x₀ v₀) := by
  refine (ODE.isForcedHarmonicSol_iff 0 0 x₀ v₀ (harmonicZeroFreqSol x₀ v₀)).mpr
    ⟨fun _ ↦ v₀, ?_, ?_, harmonicZeroFreqSol_zero x₀ v₀, rfl⟩
  · intro t
    rw [harmonicZeroFreqSol_def]
    convert ((hasDerivAt_id' t).const_mul v₀).const_add x₀ using 1
    ring
  · intro t
    simpa only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, Pi.zero_apply, sub_zero] using
      hasDerivAt_const t v₀

/-- Uniqueness for the reduced Mori–Zwanzig equation at `ω = 0`: any trajectory with `x 0 = x₀`
solving `x'(t) = v₀ - 0² ∫₀ᵗ x(t - s) ds` equals
`Papers.arxiv_2606_23341.harmonicZeroFreqSol x₀ v₀`. -/
theorem eq_harmonicZeroFreqSol_of_mz_integroDiff {x₀ v₀ : ℝ} {x : ℝ → ℝ}
    (hx0 : x 0 = x₀)
    (hx : ∀ t, HasDerivAt x (v₀ - 0 ^ 2 * ∫ s in (0 : ℝ)..t, x (t - s)) t) :
    x = harmonicZeroFreqSol x₀ v₀ :=
  (isForcedHarmonicSol_of_mz_integroDiff hx0 hx).eq_of_isForcedHarmonicSol
    (isForcedHarmonicSol_harmonicZeroFreqSol x₀ v₀)

/-- Totalized `/ 0` guard: at `ω = 0`, Lean's totalized division `v₀ / 0 = 0` forces
`harmonicExplicitSol 0 x₀ v₀` to be the constant `x₀`, so it fails
`ODE.IsForcedHarmonicSol 0 0 x₀ v₀` whenever `v₀ ≠ 0`. -/
theorem not_isForcedHarmonicSol_harmonicExplicitSol_zero {x₀ v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    ¬ ODE.IsForcedHarmonicSol 0 0 x₀ v₀ (harmonicExplicitSol 0 x₀ v₀) := by
  intro h
  rcases (ODE.isForcedHarmonicSol_iff 0 0 x₀ v₀ (harmonicExplicitSol 0 x₀ v₀)).mp h with
    ⟨y', hy, -, -, hy'0⟩
  have hconst : harmonicExplicitSol 0 x₀ v₀ = fun _ ↦ x₀ := by
    ext t
    simp
  have hd0 : HasDerivAt (harmonicExplicitSol 0 x₀ v₀) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 x₀
  have h0 : y' 0 = 0 := (hy 0).unique hd0
  exact hv₀ (hy'0.symm.trans h0)

/-- Nontrivial witness at `ω = 2`, `x₀ = 1`, `v₀ = 6`:
`x(t) = cos (2 * t) + 3 * sin (2 * t)` solves the second-order harmonic oscillator IVP,
the reduced Mori–Zwanzig integro-differential equation, and is the position component of the
unique global `Fin 1 ⊕ Fin 1` harmonic matrix ODE trajectory. -/
theorem harmonic_mz_witness_two :
    (∀ t, harmonicExplicitSol 2 1 6 t = Real.cos (2 * t) + 3 * Real.sin (2 * t)) ∧
      ODE.IsForcedHarmonicSol 2 0 1 6 (harmonicExplicitSol 2 1 6) ∧
      (∀ t, HasDerivAt (harmonicExplicitSol 2 1 6)
        (6 - 2 ^ 2 * ∫ s in (0 : ℝ)..t, harmonicExplicitSol 2 1 6 (t - s)) t) ∧
      (∃! u : ℝ → (Fin 1 ⊕ Fin 1 → ℝ),
        u 0 = Sum.elim (fun _ ↦ 1) (fun _ ↦ 6) ∧
          (∀ t, HasDerivAt u (harmonicMatrix 2 *ᵥ u t) t) ∧
          (∀ t, u t (Sum.inl 0) = harmonicExplicitSol 2 1 6 t)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hsat := harmonicExplicitSol_satisfies_mz_integroDiff h2 1 6
  refine ⟨fun t ↦ ?_, isForcedHarmonicSol_harmonicExplicitSol h2 1 6, hsat.2.2.2.2, ?_⟩
  · simp only [harmonicExplicitSol_apply, one_mul]
    norm_num
  · obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ := existsUnique_harmonicODE 2 1 6
    have hmzeq : (fun τ ↦ u τ (Sum.inl 0)) = harmonicExplicitSol 2 1 6 :=
      eq_harmonicExplicitSol_of_mz_integroDiff h2 (by simp [hu0])
        (fun t ↦ hasDerivAt_harmonic_mz_reduced hu0 hu t)
    refine ⟨u, ⟨hu0, hu, fun t ↦ congrFun hmzeq t⟩, fun y ⟨hy0, hy, _⟩ ↦ huniq y ⟨hy0, hy⟩⟩

end SecondOrderAndExplicit

end Papers.arxiv_2606_23341

end
