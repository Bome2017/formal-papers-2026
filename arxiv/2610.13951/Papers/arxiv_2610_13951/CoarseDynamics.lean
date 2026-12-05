module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact Coarse Dynamics, Memory Representation, and Holonomy Tomography

Formalization in Lean under standard Lean axioms of Sections 3, 4, and Appendix B of
Maxim V. Churilov, *Predictive Holonomy and Minimal Completion of Coarse Dynamics*
(`arXiv:2610.13951v1`), using the column convention `p'(t) = L *ᵥ p(t)` for finite-state
continuous-time Markov chains.

## Main declarations

* Types and operators: `IsSimplexVec`, `IsColStochastic`, `IsColMarkovGenerator`,
  `CoarseMarkovChain`, `projP`, `projQ`, `effGenK`, `returnOpA`, `hiddenGenH`, `exitOpB`,
  `coarseProp`, `hiddenBridge`, `memKernel`, `augmentedGen`.
* Projected generator and semigroup defect: `effGenK_isColMarkovGenerator`,
  `coarseProp_isColStochastic`, `hasDerivAt_coarseProp_zero`,
  `eq_effGenK_of_hasDerivAt_mulVec_zero`, `coarseProp_defect`.
* Memory representation: `hasDerivAt_coarseProp_coupled`, `hasDerivAt_hiddenBridge_coupled`,
  `coarseProp_eq_fromBlocks_exp`, `hiddenBridge_eq_intervalIntegral`,
  `hasDerivAt_coarseProp_volterra`, `integrableOn_laplace_coarseProp`, `laplace_coarseProp_eq`,
  `exists_laplace_coarseProp_eq`.
* Holonomy tomography, defect-memory equivalence, Volterra uniqueness, and depth-0 witness:
  `responseMoment`, `memoryMoment`, `iteratedDeriv_coarseProp_zero`, `iteratedDeriv_memKernel_zero`,
  `responseMoment_succ_eq`, `memoryMoment_eq_tomography`, `memoryMoment_unique_of_recurrence`,
  `hasDerivAt_defect_left_zero`, `mixed_deriv_defect_zero`, `volterra_solution_unique`,
  `depthZeroChain`, `memoryMoment_zero_depthZeroChain_ne_zero`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 3.1: `IsSimplexVec`,
  `IsColStochastic`, `IsColMarkovGenerator`, `CoarseMarkovChain`, `effGenK_isColMarkovGenerator`,
  `coarseProp_isColStochastic`, `hasDerivAt_coarseProp_zero`,
  `eq_effGenK_of_hasDerivAt_mulVec_zero`.
* Sec. 3.2: `coarseProp_defect`.
* Sec. 3.3: `hasDerivAt_coarseProp_coupled`, `hasDerivAt_hiddenBridge_coupled`,
  `coarseProp_eq_fromBlocks_exp`, `hiddenBridge_eq_intervalIntegral`,
  `hasDerivAt_coarseProp_volterra`, `integrableOn_laplace_coarseProp`, `laplace_coarseProp_eq`,
  `exists_laplace_coarseProp_eq`.
* Sec. 4: `responseMoment`, `memoryMoment`, `iteratedDeriv_coarseProp_zero`,
  `iteratedDeriv_memKernel_zero`, `responseMoment_succ_eq`, `memoryMoment_eq_tomography`,
  `memoryMoment_unique_of_recurrence`, `memoryMoment_zero_eq`, `memoryMoment_one_eq`,
  `memoryMoment_two_eq`.
* App. B: `hasDerivAt_defect_left_zero`, `mixed_deriv_defect_zero`, `volterra_solution_unique`.
* Sec. 7.1: `depthZeroChain`, `effGenK_depthZeroChain`, `memoryMoment_zero_depthZeroChain`,
  `memoryMoment_zero_depthZeroChain_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2610_13951

noncomputable section

/-! ### 1. Column-stochastic matrices, column-Markov generators, and coarse chains -/

section ColumnConventions

/-- A probability vector `p : n → ℝ` on `Δ_n` has nonnegative entries summing to `1`. -/
def IsSimplexVec {n : Type*} [Fintype n] (p : n → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
/-- Definitional expansion of `IsSimplexVec`. -/
theorem isSimplexVec_def {n : Type*} [Fintype n] (p : n → ℝ) :
    IsSimplexVec p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl
/-- Unfolding characterization of `IsSimplexVec`. -/
@[simp, grind =] theorem isSimplexVec_iff {n : Type*} [Fintype n] (p : n → ℝ) :
    IsSimplexVec p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl
/-- Entries of a simplex vector are nonnegative. -/
theorem IsSimplexVec.nonneg {n : Type*} [Fintype n] {p : n → ℝ} (hp : IsSimplexVec p) (i : n) :
    0 ≤ p i := hp.1 i
/-- Entries of a simplex vector sum to `1`. -/
theorem IsSimplexVec.sum_eq_one {n : Type*} [Fintype n] {p : n → ℝ} (hp : IsSimplexVec p) :
    ∑ i, p i = 1 := hp.2

/-- Every standard basis vector `Pi.single j 1` belongs to the probability simplex. -/
theorem isSimplexVec_single {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    IsSimplexVec (Pi.single j (1 : ℝ)) := by
  refine ⟨fun i ↦ ?_, by simp⟩; by_cases hij : i = j <;> simp [hij]

/-- A real matrix `M : Matrix α β ℝ` is **column-stochastic** if all entries are nonnegative
and every column sums to `1`. -/
def IsColStochastic {α β : Type*} [Fintype α] (M : Matrix α β ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1
/-- Definitional expansion of `IsColStochastic`. -/
theorem isColStochastic_def {α β : Type*} [Fintype α] (M : Matrix α β ℝ) :
    IsColStochastic M ↔ (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1 := Iff.rfl
/-- Unfolding characterization of `IsColStochastic`. -/
@[simp, grind =] theorem isColStochastic_iff {α β : Type*} [Fintype α] (M : Matrix α β ℝ) :
    IsColStochastic M ↔ (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1 := Iff.rfl
/-- Every entry of a column-stochastic matrix is nonnegative. -/
theorem IsColStochastic.nonneg {α β : Type*} [Fintype α] {M : Matrix α β ℝ}
    (hM : IsColStochastic M) (i : α) (j : β) : 0 ≤ M i j := hM.1 i j
/-- Every column of a column-stochastic matrix sums to `1`. -/
theorem IsColStochastic.col_sum {α β : Type*} [Fintype α] {M : Matrix α β ℝ}
    (hM : IsColStochastic M) (j : β) : ∑ i, M i j = 1 := hM.2 j
/-- Every entry of a column-stochastic matrix is at most `1`. -/
theorem IsColStochastic.le_one {α β : Type*} [Fintype α] {M : Matrix α β ℝ}
    (hM : IsColStochastic M) (i : α) (j : β) : M i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hM.nonneg k j) (Finset.mem_univ i)).trans_eq (hM.col_sum j)

/-- A matrix is column-stochastic if and only if its transpose is row-stochastic. -/
theorem isColStochastic_iff_isStochasticMatrix_transpose {α β : Type*} [Fintype α]
    (M : Matrix α β ℝ) : IsColStochastic M ↔ ProbabilityTheory.IsStochasticMatrix Mᵀ := by
  rw [isColStochastic_iff, ProbabilityTheory.isStochasticMatrix_iff]
  exact and_congr ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩ Iff.rfl

/-- The identity matrix is column-stochastic. -/
theorem isColStochastic_one {α : Type*} [Fintype α] [DecidableEq α] :
    IsColStochastic (1 : Matrix α α ℝ) :=
  (isColStochastic_iff_isStochasticMatrix_transpose 1).mpr <| by
    simpa [Matrix.transpose_one] using ProbabilityTheory.isStochasticMatrix_one

/-- Products of composable column-stochastic matrices are column-stochastic. -/
theorem IsColStochastic.mul {α β γ : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ}
    {N : Matrix β γ ℝ} (hM : IsColStochastic M) (hN : IsColStochastic N) :
    IsColStochastic (M * N) := by
  rw [isColStochastic_iff_isStochasticMatrix_transpose, Matrix.transpose_mul]
  exact ((isColStochastic_iff_isStochasticMatrix_transpose N).mp hN).mul
    ((isColStochastic_iff_isStochasticMatrix_transpose M).mp hM)

/-- Column-stochastic matrices map simplex vectors to simplex vectors under `Matrix.mulVec`. -/
theorem IsColStochastic.mulVec_isSimplexVec {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α β ℝ} (hM : IsColStochastic M) {p : β → ℝ} (hp : IsSimplexVec p) :
    IsSimplexVec (M *ᵥ p) := by
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM.nonneg i j) (hp.nonneg j), ?_⟩
  calc ∑ i, (M *ᵥ p) i = ∑ j, (∑ i, M i j) * p j := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = 1 := by simp [hM.col_sum, hp.sum_eq_one]

/-- A square real matrix `L : Matrix ι ι ℝ` is a **column-Markov generator** if its off-diagonal
entries are nonnegative and every column sums to `0`. -/
def IsColMarkovGenerator {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ L i j) ∧ ∀ j, ∑ i, L i j = 0
/-- Definitional expansion of `IsColMarkovGenerator`. -/
theorem isColMarkovGenerator_def {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    IsColMarkovGenerator L ↔ (∀ i j, i ≠ j → 0 ≤ L i j) ∧ ∀ j, ∑ i, L i j = 0 := Iff.rfl
/-- Unfolding characterization of `IsColMarkovGenerator`. -/
@[simp, grind =] theorem isColMarkovGenerator_iff {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    IsColMarkovGenerator L ↔ (∀ i j, i ≠ j → 0 ≤ L i j) ∧ ∀ j, ∑ i, L i j = 0 := Iff.rfl
/-- Off-diagonal entries of a column-Markov generator are nonnegative. -/
theorem IsColMarkovGenerator.offDiag {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : IsColMarkovGenerator L) {i j : ι} (hij : i ≠ j) : 0 ≤ L i j := hL.1 i j hij
/-- Every column of a column-Markov generator sums to `0`. -/
theorem IsColMarkovGenerator.col_sum {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : IsColMarkovGenerator L) (j : ι) : ∑ i, L i j = 0 := hL.2 j

/-- A square real matrix is a column-Markov generator iff its transpose is a row-Markov
generator (`Matrix.IsMarkovGenerator`). -/
theorem isColMarkovGenerator_iff_isMarkovGenerator_transpose {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) : IsColMarkovGenerator L ↔ Lᵀ.IsMarkovGenerator := by
  rw [isColMarkovGenerator_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact and_congr ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩ Iff.rfl

/-- Diagonal entries of a column-Markov generator are nonpositive. -/
theorem IsColMarkovGenerator.diag_nonpos {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : IsColMarkovGenerator L) (j : ι) : L j j ≤ 0 :=
  ((isColMarkovGenerator_iff_isMarkovGenerator_transpose L).mp hL).diag_nonpos j

/-- For a column-Markov generator `L` and `0 ≤ t`, `NormedSpace.exp (t • L)` is
column-stochastic. -/
theorem IsColMarkovGenerator.isColStochastic_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : IsColMarkovGenerator L) {t : ℝ} (ht : 0 ≤ t) :
    IsColStochastic (NormedSpace.exp (t • L)) := by
  rw [isColStochastic_iff_isStochasticMatrix_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul]
  exact Matrix.isStochasticMatrix_exp_smul
    ((isColMarkovGenerator_iff_isMarkovGenerator_transpose L).mp hL) ht

end ColumnConventions

/-- A finite-state continuous-time Markov chain `L` equipped with a column-stochastic coarse
encoder `C` and a column-stochastic preparation section `R` satisfying `C * R = 1`. -/
@[ext] structure CoarseMarkovChain (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] where
  /-- Microscopic continuous-time Markov generator (column convention). -/
  L : Matrix ι ι ℝ
  /-- Coarse-graining channel `Δ_n → Δ_m`. -/
  C : Matrix α ι ℝ
  /-- Preparation section `Δ_m → Δ_n`. -/
  R : Matrix ι α ℝ
  /-- `L` is a column-Markov generator. -/
  isGenL : IsColMarkovGenerator L
  /-- `C` is column-stochastic. -/
  isStochC : IsColStochastic C
  /-- `R` is column-stochastic. -/
  isStochR : IsColStochastic R
  /-- Section identity `C * R = 1`. -/
  mulCR : C * R = 1

namespace CoarseMarkovChain

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The oblique projection `P = R * C` onto the represented macro-prepared subspace. -/
def projP (M : CoarseMarkovChain ι α) : Matrix ι ι ℝ := M.R * M.C
/-- Definitional expansion of `CoarseMarkovChain.projP`. -/
theorem projP_def (M : CoarseMarkovChain ι α) : M.projP = M.R * M.C := rfl
/-- Entrywise formula for `CoarseMarkovChain.projP`. -/
@[simp, grind =] theorem projP_apply (M : CoarseMarkovChain ι α) (i j : ι) :
    M.projP i j = (M.R * M.C) i j := rfl
/-- The projected effective generator `K = C * L * R` on the coarse simplex `Δ_m`. -/
def effGenK (M : CoarseMarkovChain ι α) : Matrix α α ℝ := M.C * M.L * M.R
/-- Definitional expansion of `CoarseMarkovChain.effGenK`. -/
theorem effGenK_def (M : CoarseMarkovChain ι α) : M.effGenK = M.C * M.L * M.R := rfl
/-- Entrywise formula for `CoarseMarkovChain.effGenK`. -/
@[simp, grind =] theorem effGenK_apply (M : CoarseMarkovChain ι α) (a b : α) :
    M.effGenK a b = (M.C * M.L * M.R) a b := rfl

section WithDecidableIota
variable [DecidableEq ι]

/-- The complementary projection `Q = 1 - P` onto the unresolved hidden subspace. -/
def projQ (M : CoarseMarkovChain ι α) : Matrix ι ι ℝ := 1 - M.projP
/-- Definitional expansion of `CoarseMarkovChain.projQ`. -/
theorem projQ_def (M : CoarseMarkovChain ι α) : M.projQ = 1 - M.projP := rfl
/-- Entrywise formula for `CoarseMarkovChain.projQ`. -/
@[simp, grind =] theorem projQ_apply (M : CoarseMarkovChain ι α) (i j : ι) :
    M.projQ i j = (1 - M.projP) i j := rfl
/-- The return coupling `A = C * L * Q` from hidden coordinates to the coarse derivative. -/
def returnOpA (M : CoarseMarkovChain ι α) : Matrix α ι ℝ := M.C * M.L * M.projQ
/-- Definitional expansion of `CoarseMarkovChain.returnOpA`. -/
theorem returnOpA_def (M : CoarseMarkovChain ι α) : M.returnOpA = M.C * M.L * M.projQ := rfl
/-- The hidden-subspace generator `H = Q * L * Q`. -/
def hiddenGenH (M : CoarseMarkovChain ι α) : Matrix ι ι ℝ := M.projQ * M.L * M.projQ
/-- Definitional expansion of `CoarseMarkovChain.hiddenGenH`. -/
theorem hiddenGenH_def (M : CoarseMarkovChain ι α) : M.hiddenGenH = M.projQ * M.L * M.projQ := rfl
/-- The exit coupling `B = Q * L * R` from coarse preparations into the hidden subspace. -/
def exitOpB (M : CoarseMarkovChain ι α) : Matrix ι α ℝ := M.projQ * M.L * M.R
/-- Definitional expansion of `CoarseMarkovChain.exitOpB`. -/
theorem exitOpB_def (M : CoarseMarkovChain ι α) : M.exitOpB = M.projQ * M.L * M.R := rfl
/-- The exact reset-conditioned coarse propagator `T_t = C * exp (t • L) * R`. -/
def coarseProp (M : CoarseMarkovChain ι α) (t : ℝ) : Matrix α α ℝ :=
  M.C * NormedSpace.exp (t • M.L) * M.R
/-- Definitional expansion of `CoarseMarkovChain.coarseProp`. -/
theorem coarseProp_def (M : CoarseMarkovChain ι α) (t : ℝ) :
    M.coarseProp t = M.C * NormedSpace.exp (t • M.L) * M.R := rfl
/-- The unresolved component `E(t) = Q * exp (t • L) * R` of the fine propagator initialized via
`R`. -/
def hiddenBridge (M : CoarseMarkovChain ι α) (t : ℝ) : Matrix ι α ℝ :=
  M.projQ * NormedSpace.exp (t • M.L) * M.R
/-- Definitional expansion of `CoarseMarkovChain.hiddenBridge`. -/
theorem hiddenBridge_def (M : CoarseMarkovChain ι α) (t : ℝ) :
    M.hiddenBridge t = M.projQ * NormedSpace.exp (t • M.L) * M.R := rfl
/-- The Mori–Zwanzig memory kernel `M(t) = A * exp (t • H) * B`. -/
def memKernel (M : CoarseMarkovChain ι α) (t : ℝ) : Matrix α α ℝ :=
  M.returnOpA * NormedSpace.exp (t • M.hiddenGenH) * M.exitOpB
/-- Definitional expansion of `CoarseMarkovChain.memKernel`. -/
theorem memKernel_def (M : CoarseMarkovChain ι α) (t : ℝ) :
    M.memKernel t = M.returnOpA * NormedSpace.exp (t • M.hiddenGenH) * M.exitOpB := rfl
/-- The augmented block generator `[[K, A], [B, H]]` on `α ⊕ ι`. -/
def augmentedGen (M : CoarseMarkovChain ι α) : Matrix (α ⊕ ι) (α ⊕ ι) ℝ :=
  Matrix.fromBlocks M.effGenK M.returnOpA M.exitOpB M.hiddenGenH
/-- Definitional expansion of `CoarseMarkovChain.augmentedGen`. -/
theorem augmentedGen_def (M : CoarseMarkovChain ι α) :
    M.augmentedGen = Matrix.fromBlocks M.effGenK M.returnOpA M.exitOpB M.hiddenGenH := rfl

end WithDecidableIota

/-! ### 2. Idempotent identities, projected generator, and first-order response -/

section BasicIdentities

variable (M : CoarseMarkovChain ι α)

/-- `P * P = P`. -/
@[simp] theorem projP_mul_projP : M.projP * M.projP = M.projP := by
  calc M.projP * M.projP = M.R * (M.C * M.R) * M.C := by simp only [projP_def, Matrix.mul_assoc]
    _ = M.projP := by rw [M.mulCR, Matrix.mul_one, projP_def]

/-- `C * P = C`. -/
@[simp] theorem mul_projP_right : M.C * M.projP = M.C := by
  rw [projP_def, ← Matrix.mul_assoc, M.mulCR, Matrix.one_mul]

/-- `P * R = R`. -/
@[simp] theorem projP_mul_right : M.projP * M.R = M.R := by
  rw [projP_def, Matrix.mul_assoc, M.mulCR, Matrix.mul_one]

section WithDecidableIota

variable [DecidableEq ι]

/-- `P + Q = 1`. -/
@[simp] theorem projP_add_projQ : M.projP + M.projQ = 1 := by rw [projQ_def, add_sub_cancel]
/-- `Q + P = 1`. -/
@[simp] theorem projQ_add_projP : M.projQ + M.projP = 1 := by rw [projQ_def, sub_add_cancel]
/-- `Q * Q = Q`. -/
@[simp] theorem projQ_mul_projQ : M.projQ * M.projQ = M.projQ := by
  rw [projQ_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projP_mul_projP]
  abel
/-- `C * Q = 0`. -/
@[simp] theorem mul_projQ_right : M.C * M.projQ = 0 := by
  rw [projQ_def, Matrix.mul_sub, Matrix.mul_one, mul_projP_right, sub_self]
/-- `Q * R = 0`. -/
@[simp] theorem projQ_mul_right : M.projQ * M.R = 0 := by
  rw [projQ_def, Matrix.sub_mul, Matrix.one_mul, projP_mul_right, sub_self]
/-- `P * Q = 0`. -/
@[simp] theorem projP_mul_projQ : M.projP * M.projQ = 0 := by
  rw [projP_def, Matrix.mul_assoc, mul_projQ_right, Matrix.mul_zero]
/-- `Q * P = 0`. -/
@[simp] theorem projQ_mul_projP : M.projQ * M.projP = 0 := by
  rw [projP_def, ← Matrix.mul_assoc, projQ_mul_right, Matrix.zero_mul]

end WithDecidableIota

/-- The projected effective generator `K = C * L * R` is a column-Markov generator on `Δ_m`. -/
theorem effGenK_isColMarkovGenerator : IsColMarkovGenerator M.effGenK := by
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have hCR_zero : ∑ i : ι, M.C a i * M.R i b = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply_ne hab] using
        congrArg (fun X : Matrix α α ℝ ↦ X a b) M.mulCR
    have hCR_term : ∀ i : ι, M.C a i * M.R i b = 0 := fun i ↦
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (M.isStochC.nonneg a k) (M.isStochR.nonneg k b)).mp hCR_zero) i
        (Finset.mem_univ i)
    simp only [effGenK_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [show M.C a i * M.L i i * M.R i b = (M.C a i * M.R i b) * M.L i i by ring,
        hCR_term i, zero_mul]
    · exact mul_nonneg (mul_nonneg (M.isStochC.nonneg a i) (M.isGenL.offDiag hij))
        (M.isStochR.nonneg j b)
  · simp only [effGenK_apply, Matrix.mul_apply, Finset.sum_mul]
    calc ∑ a : α, ∑ j : ι, ∑ i : ι, M.C a i * M.L i j * M.R j b
        = ∑ j : ι, ∑ i : ι, (∑ a : α, M.C a i) * M.L i j * M.R j b := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.sum_mul]
      _ = ∑ j : ι, (∑ i : ι, M.L i j) * M.R j b := Finset.sum_congr rfl fun j _ ↦ by
          simp_rw [M.isStochC.col_sum, one_mul, Finset.sum_mul]
      _ = 0 := by simp [M.isGenL.col_sum]

section PropagatorDeriv

variable [DecidableEq ι]

private lemma hasDerivAt_matrix_iff {p q : Type*} {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ}
    {t : ℝ} : HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun u : ℝ ↦ f u i j) (f' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

private lemma hasDerivAt_const_matrixMul {p q r : Type*} [Fintype q] (A : Matrix p q ℝ)
    {f : ℝ → Matrix q r ℝ} {f' : Matrix q r ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u : ℝ ↦ A * f u) (A * f') t := by
  rw [hasDerivAt_matrix_iff] at hf ⊢; intro i j; simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hf k j).const_mul (A i k)

private lemma hasDerivAt_matrixMul_const {p q r : Type*} [Fintype q] {f : ℝ → Matrix p q ℝ}
    {f' : Matrix p q ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (B : Matrix q r ℝ) :
    HasDerivAt (fun u : ℝ ↦ f u * B) (f' * B) t := by
  rw [hasDerivAt_matrix_iff] at hf ⊢; intro i j; simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hf i k).mul_const (B k j)

private lemma hasDerivAt_matrixMul {p q r : Type*} [Fintype q] {f : ℝ → Matrix p q ℝ}
    {f' : Matrix p q ℝ} {g : ℝ → Matrix q r ℝ} {g' : Matrix q r ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u : ℝ ↦ f u * g u) (f' * g t + f t * g') t := by
  rw [hasDerivAt_matrix_iff] at hf hg ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hf i k).mul (hg k j)

private lemma hasDerivAt_mul_exp_smul_mul {p q r : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (X : Matrix q q ℝ) (B : Matrix q r ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * NormedSpace.exp (u • X) * B)
      (A * (NormedSpace.exp (t • X) * X) * B) t :=
  hasDerivAt_matrixMul_const (hasDerivAt_const_matrixMul A (Matrix.hasDerivAt_exp_smul X t)) B

/-- For every `t ≥ 0`, the exact coarse propagator `T_t` is column-stochastic. -/
theorem coarseProp_isColStochastic {t : ℝ} (ht : 0 ≤ t) : IsColStochastic (M.coarseProp t) :=
  (M.isStochC.mul (M.isGenL.isColStochastic_exp_smul ht)).mul M.isStochR
/-- At `t = 0`, the exact coarse propagator equals the identity matrix. -/
@[simp] theorem coarseProp_zero : M.coarseProp 0 = 1 := by simp [coarseProp_def, M.mulCR]
/-- At `t = 0`, the unresolved bridge `E(0) = Q * R` vanishes. -/
@[simp] theorem hiddenBridge_zero : M.hiddenBridge 0 = 0 := by simp [hiddenBridge_def]
/-- Derivative of the coarse propagator `T_t` at any `t : ℝ`. -/
theorem hasDerivAt_coarseProp (t : ℝ) :
    HasDerivAt M.coarseProp (M.C * (NormedSpace.exp (t • M.L) * M.L) * M.R) t :=
  hasDerivAt_mul_exp_smul_mul M.C M.L M.R t
/-- Left-generator form of the derivative of `T_t` at any `t : ℝ`. -/
theorem hasDerivAt_coarseProp_left (t : ℝ) :
    HasDerivAt M.coarseProp (M.C * (M.L * NormedSpace.exp (t • M.L)) * M.R) t := by
  rw [← Matrix.exp_smul_mul_self]; exact M.hasDerivAt_coarseProp t
/-- Derivative of `T_t` at `t = 0` equals the effective generator `K`. -/
theorem hasDerivAt_coarseProp_zero : HasDerivAt M.coarseProp M.effGenK 0 := by
  simpa [effGenK_def] using M.hasDerivAt_coarseProp 0
/-- `deriv M.coarseProp 0 = M.effGenK`. -/
@[simp] theorem deriv_coarseProp_zero : deriv M.coarseProp 0 = M.effGenK :=
  M.hasDerivAt_coarseProp_zero.deriv
/-- `K` is the unique matrix matching the derivative of `T_t` at `t = 0`. -/
theorem eq_effGenK_of_hasDerivAt_coarseProp_zero {K' : Matrix α α ℝ}
    (hK' : HasDerivAt M.coarseProp K' 0) : K' = M.effGenK :=
  hK'.unique M.hasDerivAt_coarseProp_zero

/-- `K` is the unique linear generator matching the exact coarse response to first order for all
macro preparations `q ∈ Δ_m`. -/
theorem eq_effGenK_of_hasDerivAt_mulVec_zero {K' : Matrix α α ℝ}
    (hK' : ∀ q : α → ℝ, IsSimplexVec q →
      HasDerivAt (fun t : ℝ ↦ M.coarseProp t *ᵥ q) (K' *ᵥ q) 0) :
    K' = M.effGenK := by
  ext a b
  have h1 : HasDerivAt (fun t : ℝ ↦ M.coarseProp t *ᵥ Pi.single b (1 : ℝ))
      (M.effGenK *ᵥ Pi.single b (1 : ℝ)) 0 := by
    have hm := hasDerivAt_matrix_iff.mp M.hasDerivAt_coarseProp_zero
    refine hasDerivAt_pi.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ (hm i j).mul_const _
  have hvec : K' *ᵥ Pi.single b (1 : ℝ) = M.effGenK *ᵥ Pi.single b (1 : ℝ) :=
    (hK' (Pi.single b (1 : ℝ)) (isSimplexVec_single b)).unique h1
  simpa [Matrix.mulVec_single] using congrFun hvec a

end PropagatorDeriv

end BasicIdentities

/-! ### 3. Exact semigroup defect and memory equation -/

section SemigroupDefectAndMemory

variable (M : CoarseMarkovChain ι α) [DecidableEq ι]

/-- **Hidden-excursion factorization of the semigroup defect**: for all `s, t : ℝ`,
`T_{s+t} - T_s T_t = C exp (s • L) Q exp (t • L) R`. -/
theorem coarseProp_defect (s t : ℝ) :
    M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t =
      M.C * NormedSpace.exp (s • M.L) * M.projQ * NormedSpace.exp (t • M.L) * M.R := by
  rw [coarseProp_def, Matrix.exp_add_smul]
  have hsplit : NormedSpace.exp (s • M.L) * NormedSpace.exp (t • M.L) =
      NormedSpace.exp (s • M.L) * (M.projP + M.projQ) * NormedSpace.exp (t • M.L) := by
    rw [M.projP_add_projQ, Matrix.mul_one]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  have hP : M.C * (NormedSpace.exp (s • M.L) * M.projP * NormedSpace.exp (t • M.L)) * M.R =
      M.coarseProp s * M.coarseProp t := by
    rw [projP_def, coarseProp_def, coarseProp_def]; simp only [Matrix.mul_assoc]
  rw [hP, add_sub_cancel_left]; simp only [Matrix.mul_assoc]

private lemma mul_L_exp_eq_decomp {p : Type*} (X : Matrix p ι ℝ) (t : ℝ) :
    X * (M.L * NormedSpace.exp (t • M.L)) * M.R =
      (X * M.L * M.R) * M.coarseProp t + (X * M.L * M.projQ) * M.hiddenBridge t := by
  calc X * (M.L * NormedSpace.exp (t • M.L)) * M.R
      = X * M.L * (M.projP + M.projQ) * NormedSpace.exp (t • M.L) * M.R := by
        rw [M.projP_add_projQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = X * M.L * M.projP * NormedSpace.exp (t • M.L) * M.R +
          X * M.L * M.projQ * NormedSpace.exp (t • M.L) * M.R := by
        simp only [Matrix.mul_add, Matrix.add_mul]
    _ = (X * M.L * M.R) * M.coarseProp t + (X * M.L * M.projQ) * M.hiddenBridge t := by
        congr 1
        · rw [projP_def, coarseProp_def]; simp only [Matrix.mul_assoc]
        · rw [hiddenBridge_def]
          calc X * M.L * M.projQ * NormedSpace.exp (t • M.L) * M.R
              = X * M.L * (M.projQ * M.projQ) * NormedSpace.exp (t • M.L) * M.R := by
                rw [M.projQ_mul_projQ]
            _ = X * M.L * M.projQ * (M.projQ * NormedSpace.exp (t • M.L) * M.R) := by
                simp only [Matrix.mul_assoc]

/-- Coupled coarse ODE: `d/dt T_t = K * T_t + A * E_t`. -/
theorem hasDerivAt_coarseProp_coupled (t : ℝ) :
    HasDerivAt M.coarseProp (M.effGenK * M.coarseProp t + M.returnOpA * M.hiddenBridge t) t := by
  rw [effGenK_def, returnOpA_def, ← M.mul_L_exp_eq_decomp M.C t]
  exact M.hasDerivAt_coarseProp_left t

/-- Coupled hidden ODE: `d/dt E_t = B * T_t + H * E_t`. -/
theorem hasDerivAt_hiddenBridge_coupled (t : ℝ) :
    HasDerivAt M.hiddenBridge
      (M.exitOpB * M.coarseProp t + M.hiddenGenH * M.hiddenBridge t) t := by
  rw [exitOpB_def, hiddenGenH_def, ← M.mul_L_exp_eq_decomp M.projQ t, ← Matrix.exp_smul_mul_self]
  change HasDerivAt (fun u : ℝ ↦ M.projQ * NormedSpace.exp (u • M.L) * M.R) _ t
  exact hasDerivAt_mul_exp_smul_mul M.projQ M.L M.R t

private def leftEmbed (M : CoarseMarkovChain ι α) : Matrix (α ⊕ ι) ι ℝ :=
  Matrix.of fun i j ↦ match i with | Sum.inl a => M.C a j | Sum.inr k => M.projQ k j

private def rightEmbed (M : CoarseMarkovChain ι α) : Matrix ι (α ⊕ ι) ℝ :=
  Matrix.of fun i j ↦ match j with | Sum.inl b => M.R i b | Sum.inr k => M.projQ i k

private lemma rightEmbed_mul_leftEmbed : M.rightEmbed * M.leftEmbed = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change M.projP i j + (M.projQ * M.projQ) i j = (1 : Matrix ι ι ℝ) i j
  rw [M.projQ_mul_projQ, ← Matrix.add_apply, M.projP_add_projQ]

private lemma leftEmbed_mul_L_mul_rightEmbed :
    M.leftEmbed * M.L * M.rightEmbed = M.augmentedGen := by
  ext i j
  rcases i with a | k <;> rcases j with b | l <;>
    simp [Matrix.mul_apply, Finset.sum_mul, leftEmbed, rightEmbed, augmentedGen, effGenK,
      returnOpA, exitOpB, hiddenGenH]

private lemma augmentedGen_pow_eq (k : ℕ) (hk : 1 ≤ k) :
    M.augmentedGen ^ k = M.leftEmbed * M.L ^ k * M.rightEmbed := by
  induction k, hk using Nat.le_induction with
  | base => simp [M.leftEmbed_mul_L_mul_rightEmbed]
  | succ k hk ih =>
    calc M.augmentedGen ^ (k + 1) = M.augmentedGen ^ k * M.augmentedGen := pow_succ _ k
      _ = M.leftEmbed * M.L ^ k * (M.rightEmbed * M.leftEmbed) * M.L * M.rightEmbed := by
          rw [ih, ← M.leftEmbed_mul_L_mul_rightEmbed]; simp only [Matrix.mul_assoc]
      _ = M.leftEmbed * M.L ^ (k + 1) * M.rightEmbed := by
          rw [M.rightEmbed_mul_leftEmbed, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

/-- For every `k : ℕ`, the top-left block of `M.augmentedGen ^ k` equals `C * L ^ k * R`. -/
theorem toBlocks₁₁_augmentedGen_pow (k : ℕ) :
    (M.augmentedGen ^ k).toBlocks₁₁ = M.C * M.L ^ k * M.R := by
  cases k with
  | zero => ext a b; simp [Matrix.toBlocks₁₁, M.mulCR, Matrix.one_apply]
  | succ k =>
    rw [M.augmentedGen_pow_eq (k + 1) (Nat.succ_pos k)]
    ext a b; simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Finset.sum_mul, leftEmbed, rightEmbed]

/-- For every `k : ℕ`, the bottom-left block of `M.augmentedGen ^ k` equals `Q * L ^ k * R`. -/
theorem toBlocks₂₁_augmentedGen_pow (k : ℕ) :
    (M.augmentedGen ^ k).toBlocks₂₁ = M.projQ * M.L ^ k * M.R := by
  cases k with
  | zero => ext i b; simp [Matrix.toBlocks₂₁]
  | succ k =>
    rw [M.augmentedGen_pow_eq (k + 1) (Nat.succ_pos k)]
    ext i b; simp [Matrix.toBlocks₂₁, Matrix.mul_apply, Finset.sum_mul, leftEmbed, rightEmbed]

private lemma exp_series_hasSum_mul_left_right {p q r : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (X : Matrix q q ℝ) (B : Matrix q r ℝ) (a : p) (b : r) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * X ^ k * B) a b)
      ((A * NormedSpace.exp X * B) a b) := by
  have hsum : ∀ i j : q, HasSum
      (fun k : ℕ ↦ A a i * ((k.factorial⁻¹ : ℚ) • (X ^ k) i j) * B j b)
      (A a i * NormedSpace.exp X i j * B j b) := fun i j ↦
    ((Matrix.exp_series_hasSum_exp_apply X i j).mul_left (A a i)).mul_right (B j b)
  have hsum2 := hasSum_sum (s := Finset.univ) fun j _ ↦
    hasSum_sum (s := Finset.univ) fun i _ ↦ hsum i j
  have hsum3 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * X ^ k * B) a b)
      (∑ j : q, ∑ i : q, A a i * NormedSpace.exp X i j * B j b) := by
    refine hsum2.congr_fun fun k ↦ ?_
    simp only [Rat.smul_def, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simpa [Matrix.mul_apply, Finset.sum_mul] using hsum3

private lemma exp_smul_augmentedGen_entry_eq {p r : Type*} (A : Matrix p ι ℝ) (B : Matrix ι r ℝ)
    (t : ℝ) (i : p) (j : r) (row col : α ⊕ ι)
    (hpow : ∀ k : ℕ, (M.augmentedGen ^ k) row col = (A * M.L ^ k * B) i j) :
    (A * NormedSpace.exp (t • M.L) * B) i j = NormedSpace.exp (t • M.augmentedGen) row col := by
  have h1 := exp_series_hasSum_mul_left_right A (t • M.L) B i j
  have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * (t • M.L) ^ k * B) i j) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • M.augmentedGen) ^ k) row col := by
    funext k; congr 1
    rw [smul_pow, smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      hpow k]
  rw [heq] at h1
  exact h1.unique (Matrix.exp_series_hasSum_exp_apply (t • M.augmentedGen) row col)

/-- **Block exponential embedding**: for all `t : ℝ`, `T_t` is the top-left `α × α` block of
`exp (t • augmentedGen M)`. -/
theorem coarseProp_eq_fromBlocks_exp (t : ℝ) :
    M.coarseProp t = (NormedSpace.exp (t • M.augmentedGen)).toBlocks₁₁ := by
  ext a b
  exact M.exp_smul_augmentedGen_entry_eq M.C M.R t a b (Sum.inl a) (Sum.inl b) fun k ↦ by
    simpa [Matrix.toBlocks₁₁] using
      congrArg (fun X : Matrix α α ℝ ↦ X a b) (M.toBlocks₁₁_augmentedGen_pow k)

/-- **Block exponential embedding (hidden component)**: `E(t)` is the bottom-left `ι × α` block
of `exp (t • augmentedGen M)`. -/
theorem hiddenBridge_eq_fromBlocks_exp (t : ℝ) :
    M.hiddenBridge t = (NormedSpace.exp (t • M.augmentedGen)).toBlocks₂₁ := by
  ext i b
  exact M.exp_smul_augmentedGen_entry_eq M.projQ M.R t i b (Sum.inr i) (Sum.inl b) fun k ↦ by
    simpa [Matrix.toBlocks₂₁] using
      congrArg (fun X : Matrix ι α ℝ ↦ X i b) (M.toBlocks₂₁_augmentedGen_pow k)

private lemma hasDerivAt_exp_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (t u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • H))
      (-(NormedSpace.exp ((t - u) • H) * H)) u := by
  rw [hasDerivAt_matrix_iff]; intro i j
  simpa [Function.comp_def] using
    ((hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul H (t - u))) i j).comp u
      ((hasDerivAt_id u).const_sub t)

/-- Continuity of the coarse propagator `T_t`. -/
theorem continuous_coarseProp : Continuous M.coarseProp :=
  (continuous_const.matrix_mul (Matrix.continuous_exp_smul M.L)).matrix_mul continuous_const

/-- Continuity of the memory kernel `M(t)`. -/
theorem continuous_memKernel : Continuous M.memKernel :=
  (continuous_const.matrix_mul
    (Matrix.continuous_exp_smul M.hiddenGenH)).matrix_mul continuous_const

/-- **Variation of constants** for the hidden excursion:
`E(t) = ∫_0^t exp ((t - τ) • H) * B * T_τ dτ`. -/
theorem hiddenBridge_eq_intervalIntegral (t : ℝ) :
    M.hiddenBridge t = Matrix.matrixIntervalIntegral
      (fun τ ↦ NormedSpace.exp ((t - τ) • M.hiddenGenH) * M.exitOpB * M.coarseProp τ) 0 t := by
  let F : ℝ → Matrix ι α ℝ := fun τ ↦ NormedSpace.exp ((t - τ) • M.hiddenGenH) * M.hiddenBridge τ
  let F' : ℝ → Matrix ι α ℝ :=
    fun τ ↦ NormedSpace.exp ((t - τ) • M.hiddenGenH) * M.exitOpB * M.coarseProp τ
  have hderiv : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt F (F' τ) τ := fun τ _ ↦ by
    have hprod := hasDerivAt_matrixMul (hasDerivAt_exp_sub_smul M.hiddenGenH t τ)
      (M.hasDerivAt_hiddenBridge_coupled τ)
    have hsimp : -(NormedSpace.exp ((t - τ) • M.hiddenGenH) * M.hiddenGenH) * M.hiddenBridge τ +
        NormedSpace.exp ((t - τ) • M.hiddenGenH) *
          (M.exitOpB * M.coarseProp τ + M.hiddenGenH * M.hiddenBridge τ) = F' τ := by
      simp only [F', Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rwa [hsimp] at hprod
  have hcont : ContinuousOn F' (Set.uIcc 0 t) :=
    (((Matrix.continuous_exp_smul M.hiddenGenH).comp
      (continuous_const.sub continuous_id)).matrix_mul continuous_const).matrix_mul
      M.continuous_coarseProp |>.continuousOn
  simpa [F, F'] using (Matrix.matrixIntervalIntegral_deriv_eq_sub_of_continuousOn hderiv hcont).symm

/-- **Exact Volterra memory equation**:
`d/dt T_t = K * T_t + ∫_0^t M(τ) * T_{t - τ} dτ`. -/
theorem hasDerivAt_coarseProp_volterra (t : ℝ) :
    HasDerivAt M.coarseProp
      (M.effGenK * M.coarseProp t + Matrix.matrixIntervalIntegral
        (fun τ ↦ M.memKernel τ * M.coarseProp (t - τ)) 0 t) t := by
  have hint : ∀ k b, IntervalIntegrable
      (fun τ ↦ (NormedSpace.exp ((t - τ) • M.hiddenGenH) * M.exitOpB * M.coarseProp τ) k b)
      volume 0 t := fun k b ↦
    Matrix.intervalIntegrable_apply_of_continuousOn
      ((((Matrix.continuous_exp_smul M.hiddenGenH).comp
        (continuous_const.sub continuous_id)).matrix_mul continuous_const).matrix_mul
        M.continuous_coarseProp).continuousOn k b
  have hconv : M.returnOpA * M.hiddenBridge t =
      Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * M.coarseProp (t - τ)) 0 t := by
    rw [M.hiddenBridge_eq_intervalIntegral t,
      ← Matrix.matrixIntervalIntegral_const_mul M.returnOpA hint]
    ext a b; simp only [Matrix.matrixIntervalIntegral_apply]
    have hshift :
        (fun τ : ℝ ↦ (M.returnOpA * (NormedSpace.exp ((t - τ) • M.hiddenGenH) *
          M.exitOpB * M.coarseProp τ)) a b) =
        fun τ ↦ (M.memKernel (t - τ) * M.coarseProp (t - (t - τ))) a b := by
      funext τ; simp [memKernel_def, Matrix.mul_assoc]
    rw [hshift]
    simpa [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun u ↦ (M.memKernel u * M.coarseProp (t - u)) a b) t
  rw [← hconv]; exact M.hasDerivAt_coarseProp_coupled t

end SemigroupDefectAndMemory

/-! ### 4. Laplace resolvent representation -/

section LaplaceResolvent

private instance instNormedAlgebraRealMatrixComplex (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma l2_opNorm_map_ofReal_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A.map Complex.ofReal‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j).re)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j).im)
  have hxu : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [u, v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hmul_sq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) (A.map Complex.ofReal) x‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 := by
    simp only [LinearEquiv.trans_apply, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map Complex.ofReal))
        x).ofLp i).re = (A *ᵥ u.ofLp) i := by simp [Matrix.mulVec, dotProduct, u]
    have him : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map Complex.ofReal))
        x).ofLp i).im = (A *ᵥ v.ofLp) i := by simp [Matrix.mulVec, dotProduct, v]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, ← sq, ← sq]
  have hbound_sq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) (A.map Complex.ofReal) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [hmul_sq]
    calc ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2
        ≤ (‖A‖ * ‖u‖) ^ 2 + (‖A‖ * ‖v‖) ^ 2 := by
          gcongr <;> [exact A.l2_opNorm_mulVec u; exact A.l2_opNorm_mulVec v]
      _ = ‖A‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (‖A‖ * ‖x‖) ^ 2 := by rw [hxu]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hbound_sq

private lemma l2_opNorm_toBlocks₂₂_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix (m ⊕ n) (m ⊕ n) ℝ) : ‖G.toBlocks₂₂‖ ≤ ‖G‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun y ↦ ?_
  let z : EuclideanSpace ℝ (m ⊕ n) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
  have hznorm : ‖z‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg y)).mp <| by
    simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hle : ‖WithLp.toLp 2 (G.toBlocks₂₂ *ᵥ y.ofLp)‖ ≤ ‖WithLp.toLp 2 (G *ᵥ z.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have hmul : (G.toBlocks₂₂ *ᵥ y.ofLp) j = (G *ᵥ z.ofLp) (Sum.inr j) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₂, z]
    change ‖(G.toBlocks₂₂ *ᵥ y.ofLp) j‖ ^ 2 ≤ ‖(G *ᵥ z.ofLp) (Sum.inr j)‖ ^ 2; rw [hmul]
  exact hle.trans ((G.l2_opNorm_mulVec z).trans (by rw [hznorm]))

private lemma isUnit_smul_one_sub_of_norm_lt_re {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} {z : ℂ} (hz : ‖X‖ < z.re) : IsUnit (z • (1 : Matrix n n ℂ) - X) := by
  have hz_pos : 0 < z.re := (norm_nonneg X).trans_lt hz
  have hz_norm_pos : 0 < ‖z‖ := hz_pos.trans_le (Complex.re_le_norm z)
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_norm_pos
  have hlt : ‖z⁻¹ • X‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_one₀ hz_norm_pos]; exact hz.trans_le (Complex.re_le_norm z)
  have hfactor : z • (1 : Matrix n n ℂ) - X = algebraMap ℂ (Matrix n n ℂ) z * (1 - z⁻¹ • X) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul,
      mul_inv_cancel₀ hz_ne, one_smul]
  rw [hfactor]
  exact (RingHom.isUnit_map (algebraMap ℂ (Matrix n n ℂ)) (isUnit_iff_ne_zero.mpr hz_ne)).mul
    (isUnit_one_sub_of_norm_lt_one hlt)

private lemma exp_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  ext i j
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have h1 := (Matrix.exp_series_hasSum_exp_apply A i j).map Complex.ofRealHom.toAddMonoidHom
    Complex.continuous_ofReal
  refine (h1.congr_fun fun k ↦ ?_).unique
    (Matrix.exp_series_hasSum_exp_apply (A.map Complex.ofReal) i j)
  have hpow : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := (map_pow φ A k).symm
  simp [hpow, Rat.smul_def, Complex.ofRealHom_eq_coe]

private lemma exp_smul_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (z : ℂ) (t : ℝ) :
    NormedSpace.exp (t • (G - z • (1 : Matrix n n ℂ))) =
      Complex.exp (-z * (t : ℂ)) • NormedSpace.exp ((t : ℂ) • G) := by
  have hsplit : t • (G - z • (1 : Matrix n n ℂ)) =
      (-(z * (t : ℂ))) • (1 : Matrix n n ℂ) + (t : ℂ) • G := by
    ext i j; simp [Complex.real_smul, sub_eq_add_neg]; ring
  have hcomm : Commute ((-(z * (t : ℂ))) • (1 : Matrix n n ℂ)) ((t : ℂ) • G) :=
    ((Commute.one_left G).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, neg_mul]

private lemma l2_opNorm_entryBound_le {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix p p ℂ) (hX : ∀ i j, ‖X i j‖ ≤ 1) : ‖X‖ ≤ Fintype.card p := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := p) (n := p)).trans
      LinearMap.toContinuousLinearMap) X x‖ ^ 2 ≤ ((Fintype.card p : ℝ) * ‖x‖) ^ 2 := by
    simp only [LinearEquiv.trans_apply, EuclideanSpace.norm_sq_eq]
    calc ∑ i : p, ‖(X *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ i : p, (∑ j : p, ‖X i j‖ ^ 2) * (∑ j : p, ‖x.ofLp j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (by
            calc ‖∑ j : p, X i j * x.ofLp j‖ ^ 2
                ≤ (∑ j : p, ‖X i j‖ * ‖x.ofLp j‖) ^ 2 := by
                  gcongr
                  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
              _ ≤ (∑ j : p, ‖X i j‖ ^ 2) * (∑ j : p, ‖x.ofLp j‖ ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      _ ≤ ∑ _i : p, (Fintype.card p : ℝ) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← EuclideanSpace.norm_sq_eq x]; gcongr
          calc ∑ j : p, ‖X i j‖ ^ 2 ≤ ∑ _j : p, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                simpa using sq_le_sq' (by linarith [norm_nonneg (X i j)]) (hX i j)
            _ = Fintype.card p := by simp
      _ = ((Fintype.card p : ℝ) * ‖x‖) ^ 2 := by simp [Finset.sum_const]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg x))).mp hsq

variable [DecidableEq ι] (M : CoarseMarkovChain ι α)

/-- For every `z : ℂ` with `0 < z.re`, the Laplace integrand
`t ↦ Complex.exp (-z * t) • (M.coarseProp t).map Complex.ofReal` is Bochner-integrable on
`Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_laplace_coarseProp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal)
      (Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (continuous_matrix fun i j ↦
        Complex.continuous_ofReal.comp ((M.continuous_coarseProp).matrix_elem i j))
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Fintype.card α : ℝ)).mono'
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hst := M.coarseProp_isColStochastic (Set.mem_Ioi.mp ht).le
  have hnorm_mat : ‖(M.coarseProp t).map Complex.ofReal‖ ≤ Fintype.card α :=
    l2_opNorm_entryBound_le _ fun i j ↦ by
      rw [Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hst.nonneg i j)]
      exact hst.le_one i j
  rw [norm_smul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  exact (mul_le_mul_of_nonneg_left hnorm_mat (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- For `‖M.hiddenGenH‖ < z.re`, `z • 1 - H.map Complex.ofReal` is invertible. -/
theorem isUnit_smul_one_sub_hiddenGenH {z : ℂ} (hz : ‖M.hiddenGenH‖ < z.re) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal) :=
  isUnit_smul_one_sub_of_norm_lt_re ((l2_opNorm_map_ofReal_le M.hiddenGenH).trans_lt hz)

/-- For `‖M.augmentedGen‖ < z.re`, `z • 1 - M.augmentedGen.map Complex.ofReal` is invertible. -/
theorem isUnit_smul_one_sub_augmentedGen {z : ℂ} (hz : ‖M.augmentedGen‖ < z.re) :
    IsUnit (z • (1 : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) - M.augmentedGen.map Complex.ofReal) :=
  isUnit_smul_one_sub_of_norm_lt_re ((l2_opNorm_map_ofReal_le M.augmentedGen).trans_lt hz)

private lemma smul_one_sub_augmentedGen_eq_fromBlocks (z : ℂ) :
    z • (1 : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) - M.augmentedGen.map Complex.ofReal =
      Matrix.fromBlocks (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal)
        (-M.returnOpA.map Complex.ofReal) (-M.exitOpB.map Complex.ofReal)
        (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal) := by
  rw [augmentedGen_def, Matrix.fromBlocks_map, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [smul_zero, ← sub_eq_add_neg, zero_sub]

/-- For `‖M.augmentedGen‖ < z.re`, the hidden resolvent and the Schur-complement transfer
matrix `z • 1 - K - A (z • 1 - H)⁻¹ B` are both invertible. -/
theorem isUnit_resolventSchur {z : ℂ} (hz : ‖M.augmentedGen‖ < z.re) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal) ∧
      IsUnit (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal -
        M.returnOpA.map Complex.ofReal *
          (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)⁻¹ *
          M.exitOpB.map Complex.ofReal) := by
  have hH_le : ‖M.hiddenGenH‖ ≤ ‖M.augmentedGen‖ := by
    simpa [augmentedGen_def] using l2_opNorm_toBlocks₂₂_le M.augmentedGen
  have huH := M.isUnit_smul_one_sub_hiddenGenH (hH_le.trans_lt hz)
  have huG := M.isUnit_smul_one_sub_augmentedGen hz
  cases huH.nonempty_invertible with
  | intro invH =>
    rw [M.smul_one_sub_augmentedGen_eq_fromBlocks z, Matrix.isUnit_fromBlocks_iff_of_invertible₂₂]
      at huG
    exact ⟨huH, by simpa [Matrix.invOf_eq_nonsing_inv] using huG⟩

/-- **Exact Laplace resolvent representation**: for `‖M.augmentedGen‖ < z.re`,
`∫ t in Set.Ioi 0, Complex.exp (-z * t) • (M.coarseProp t).map Complex.ofReal` equals
`(z • 1 - K - A * (z • 1 - H)⁻¹ * B)⁻¹`. -/
theorem laplace_coarseProp_eq {z : ℂ} (hz : ‖M.augmentedGen‖ < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal =
      (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal -
        M.returnOpA.map Complex.ofReal *
          (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)⁻¹ *
          M.exitOpB.map Complex.ofReal)⁻¹ := by
  let Gℂ : Matrix (α ⊕ ι) (α ⊕ ι) ℂ := M.augmentedGen.map Complex.ofReal
  let Z : Matrix (α ⊕ ι) (α ⊕ ι) ℂ := z • (1 : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) - Gℂ
  let F : ℝ → Matrix (α ⊕ ι) (α ⊕ ι) ℂ := fun t ↦ NormedSpace.exp (t • (-Z))
  have hFeq (t : ℝ) : F t = Complex.exp (-z * (t : ℂ)) • NormedSpace.exp ((t : ℂ) • Gℂ) := by
    have hnegZ : -Z = Gℂ - z • (1 : Matrix (α ⊕ ι) (α ⊕ ι) ℂ) := by simp [Z]
    simpa [F, hnegZ] using exp_smul_sub_smul_one Gℂ z t
  have hF_bound : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ Real.exp ((‖M.augmentedGen‖ - z.re) * t) := fun t ht ↦ by
    rw [hFeq t, norm_smul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
    have hexp_le : ‖NormedSpace.exp ((t : ℂ) • Gℂ)‖ ≤ Real.exp (‖M.augmentedGen‖ * t) := by
      refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le Gℂ (t : ℂ)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ht]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (l2_opNorm_map_ofReal_le M.augmentedGen) ht)
    exact (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hrate : ‖M.augmentedGen‖ - z.re < 0 := sub_neg.mpr hz
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi hrate 0).mono'
      ((((NormedSpace.contDiff_exp ℝ (k := ⊤)).continuous.comp
        (continuous_id.smul continuous_const)).continuousOn.locallyIntegrableOn
        measurableSet_Ioi).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hF_bound t (Set.mem_Ioi.mp ht).le)
  have hF_lim : Tendsto (fun t : ℝ ↦ -F t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simpa [norm_neg] using hF_bound t ht
  let mulZ : Matrix (α ⊕ ι) (α ⊕ ι) ℂ →L[ℝ] Matrix (α ⊕ ι) (α ⊕ ι) ℂ :=
    { toLinearMap :=
        { toFun := fun X ↦ Z * X, map_add' := fun X Y ↦ Matrix.mul_add Z X Y
          map_smul' := fun c X ↦ by simp }
      cont := continuous_const.matrix_mul continuous_id }
  have hZF_eq1 : ∫ t in Set.Ioi (0 : ℝ), Z * F t = 1 := by
    have hftc : ∫ t in Set.Ioi (0 : ℝ), Z * F t = 0 - (-F 0) := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun u : ℝ ↦ -F u) ?_
        (mulZ.integrable_comp hF_int) hF_lim
      intro t _; have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Z) t).neg
      have hneg : -((-Z) * NormedSpace.exp (t • (-Z))) = Z * F t := by simp [F]
      rw [hneg] at h1; simpa only [Pi.neg_def] using h1
    simpa [F, zero_smul, NormedSpace.exp_zero] using hftc
  have hF_integral : ∫ t in Set.Ioi (0 : ℝ), F t = Z⁻¹ := by
    have hZ_mul : Z * ∫ t in Set.Ioi (0 : ℝ), F t = 1 :=
      (mulZ.integral_comp_comm hF_int).symm.trans hZF_eq1
    calc ∫ t in Set.Ioi (0 : ℝ), F t = Z⁻¹ * (Z * ∫ t in Set.Ioi (0 : ℝ), F t) :=
          (Matrix.nonsing_inv_mul_cancel_left (A := Z) (∫ t in Set.Ioi (0 : ℝ), F t)
            ((Matrix.isUnit_iff_isUnit_det Z).mp (M.isUnit_smul_one_sub_augmentedGen hz))).symm
      _ = Z⁻¹ := by rw [hZ_mul, Matrix.mul_one]
  let proj₁₁ : Matrix (α ⊕ ι) (α ⊕ ι) ℂ →L[ℝ] Matrix α α ℂ :=
    { toLinearMap :=
        { toFun := Matrix.toBlocks₁₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      cont := continuous_matrix fun a b ↦ continuous_apply_apply (Sum.inl a) (Sum.inl b) }
  have hF_toBlocks : ∀ t : ℝ, (F t).toBlocks₁₁ =
      Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal := fun t ↦ by
    rw [hFeq t]; ext a b
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; congr 1
    have hmap : (M.coarseProp t).map Complex.ofReal a b =
        ((NormedSpace.exp (t • M.augmentedGen)).map Complex.ofReal).toBlocks₁₁ a b := by
      rw [M.coarseProp_eq_fromBlocks_exp t]; rfl
    have hsm : (t • M.augmentedGen).map Complex.ofReal = (t : ℂ) • Gℂ := by ext x y; simp [Gℂ]
    rw [hmap, exp_map_ofReal, hsm]; rfl
  have hLHS : ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal = Z⁻¹.toBlocks₁₁ := by
    rw [← hF_integral]; change _ = proj₁₁ (∫ t in Set.Ioi (0 : ℝ), F t)
    rw [← proj₁₁.integral_comp_comm hF_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (hF_toBlocks t).symm
  rw [hLHS]
  obtain ⟨huH, huS⟩ := M.isUnit_resolventSchur hz
  cases huH.nonempty_invertible with
  | intro invH =>
    have huS' : IsUnit ((z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal) -
        (-M.returnOpA.map Complex.ofReal) *
          ⅟(z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal) *
          (-M.exitOpB.map Complex.ofReal)) := by
      simpa [Matrix.invOf_eq_nonsing_inv] using huS
    cases huS'.nonempty_invertible with
    | intro invS =>
      have hblk := M.smul_one_sub_augmentedGen_eq_fromBlocks z
      let _ := Matrix.fromBlocks₂₂Invertible
        (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal)
        (-M.returnOpA.map Complex.ofReal) (-M.exitOpB.map Complex.ofReal)
        (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)
      have hinv_blk := Matrix.invOf_fromBlocks₂₂_eq
        (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal)
        (-M.returnOpA.map Complex.ofReal) (-M.exitOpB.map Complex.ofReal)
        (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)
      have hZ_inv : Z⁻¹ = ⅟(Matrix.fromBlocks
          (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal)
          (-M.returnOpA.map Complex.ofReal) (-M.exitOpB.map Complex.ofReal)
          (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)) := by
        rw [Matrix.invOf_eq_nonsing_inv, ← hblk]
      rw [hZ_inv, hinv_blk, Matrix.toBlocks_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
        Matrix.invOf_eq_nonsing_inv]
      simp

/-- Wrapper form of `laplace_coarseProp_eq` for sufficiently large `z.re`. -/
theorem exists_laplace_coarseProp_eq :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal)
        (Set.Ioi (0 : ℝ)) ∧
      IsUnit (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal) ∧
      IsUnit (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal -
        M.returnOpA.map Complex.ofReal *
          (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)⁻¹ *
          M.exitOpB.map Complex.ofReal) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-z * (t : ℂ)) • (M.coarseProp t).map Complex.ofReal =
        (z • (1 : Matrix α α ℂ) - M.effGenK.map Complex.ofReal -
          M.returnOpA.map Complex.ofReal *
            (z • (1 : Matrix ι ι ℂ) - M.hiddenGenH.map Complex.ofReal)⁻¹ *
            M.exitOpB.map Complex.ofReal)⁻¹ := by
  refine ⟨‖M.augmentedGen‖, norm_nonneg _, fun z hz ↦ ?_⟩
  obtain ⟨huH, huS⟩ := M.isUnit_resolventSchur hz
  exact ⟨M.integrableOn_laplace_coarseProp ((norm_nonneg _).trans_lt hz), huH, huS,
    M.laplace_coarseProp_eq hz⟩

end LaplaceResolvent

/-! ### 5. Holonomy tomography -/

section HolonomyTomography

variable [DecidableEq ι] (M : CoarseMarkovChain ι α)

/-- Response moments `S_n = C * L^n * R` of the coarse propagator. -/
def responseMoment (n : ℕ) : Matrix α α ℝ := M.C * M.L ^ n * M.R
/-- Definitional expansion of `CoarseMarkovChain.responseMoment`. -/
theorem responseMoment_def (n : ℕ) : M.responseMoment n = M.C * M.L ^ n * M.R := rfl
/-- Zeroth response moment `S_0 = 1`. -/
@[simp] theorem responseMoment_zero : M.responseMoment 0 = 1 := by
  simp [responseMoment_def, M.mulCR]
/-- First response moment `S_1 = K`. -/
@[simp] theorem responseMoment_one : M.responseMoment 1 = M.effGenK := by
  simp [responseMoment_def, effGenK_def]

/-- Memory moments `M_n = A * H^n * B` of the Mori–Zwanzig memory kernel. -/
def memoryMoment (n : ℕ) : Matrix α α ℝ := M.returnOpA * M.hiddenGenH ^ n * M.exitOpB
/-- Definitional expansion of `CoarseMarkovChain.memoryMoment`. -/
theorem memoryMoment_def (n : ℕ) :
    M.memoryMoment n = M.returnOpA * M.hiddenGenH ^ n * M.exitOpB := rfl
/-- Zeroth memory moment `M_0 = A * B`. -/
@[simp] theorem memoryMoment_zero : M.memoryMoment 0 = M.returnOpA * M.exitOpB := by
  simp [memoryMoment_def]

private lemma iteratedDeriv_exp_smul_eq {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • X)) =
      fun t : ℝ ↦ NormedSpace.exp (t • X) * X ^ n := by
  induction n with
  | zero => ext t i j; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext t i j
    have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • X) * X ^ n)
        (NormedSpace.exp (t • X) * X ^ (n + 1)) t := by
      simpa [Matrix.mul_assoc, pow_succ'] using
        hasDerivAt_matrixMul_const (Matrix.hasDerivAt_exp_smul X t) (X ^ n)
    simpa using congrFun (congrFun hd.deriv i) j

private lemma iteratedDeriv_comp_mulLeftRight {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ)
    {f : ℝ → Matrix q q ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ A * f t * B) = fun t : ℝ ↦ A * iteratedDeriv n f t * B := by
  induction n with
  | zero => ext t i j; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext t i j
    have hdiff := (hf.differentiable_iteratedDeriv n (by simp)) t
    have hcomp := hasDerivAt_matrixMul_const (hasDerivAt_const_matrixMul A hdiff.hasDerivAt) B
    rw [hcomp.deriv, ← iteratedDeriv_succ]

private lemma contDiff_exp_smul {q : Type*} [Fintype q] [DecidableEq q] (X : Matrix q q ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • X)) :=
  (NormedSpace.contDiff_exp ℝ).comp
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) X).contDiff)

/-- `n`-th derivative of the coarse propagator at `t : ℝ`. -/
theorem iteratedDeriv_coarseProp (n : ℕ) (t : ℝ) :
    iteratedDeriv n M.coarseProp t = M.C * (NormedSpace.exp (t • M.L) * M.L ^ n) * M.R := by
  change iteratedDeriv n (fun u : ℝ ↦ M.C * NormedSpace.exp (u • M.L) * M.R) t = _
  rw [iteratedDeriv_comp_mulLeftRight M.C M.R (contDiff_exp_smul M.L) n,
    iteratedDeriv_exp_smul_eq M.L n]

/-- `n`-th derivative of the coarse propagator at `0` equals `S_n`. -/
@[simp] theorem iteratedDeriv_coarseProp_zero (n : ℕ) :
    iteratedDeriv n M.coarseProp 0 = M.responseMoment n := by
  rw [M.iteratedDeriv_coarseProp n 0, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    responseMoment_def]

/-- `n`-th derivative of the memory kernel at `t : ℝ`. -/
theorem iteratedDeriv_memKernel (n : ℕ) (t : ℝ) :
    iteratedDeriv n M.memKernel t =
      M.returnOpA * (NormedSpace.exp (t • M.hiddenGenH) * M.hiddenGenH ^ n) * M.exitOpB := by
  change iteratedDeriv n (fun u : ℝ ↦ M.returnOpA * NormedSpace.exp (u • M.hiddenGenH) * M.exitOpB)
    t = _
  rw [iteratedDeriv_comp_mulLeftRight M.returnOpA M.exitOpB (contDiff_exp_smul M.hiddenGenH) n,
    iteratedDeriv_exp_smul_eq M.hiddenGenH n]

/-- `n`-th derivative of the memory kernel at `0` equals `M_n`. -/
@[simp] theorem iteratedDeriv_memKernel_zero (n : ℕ) :
    iteratedDeriv n M.memKernel 0 = M.memoryMoment n := by
  rw [M.iteratedDeriv_memKernel n 0, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    memoryMoment_def]

private lemma mul_L_pow_succ_mul_R {p : Type*} (X : Matrix p ι ℝ) (n : ℕ) :
    X * M.L ^ (n + 1) * M.R =
      (X * M.L * M.R) * M.responseMoment n + (X * M.L * M.projQ) * (M.projQ * M.L ^ n * M.R) := by
  calc X * M.L ^ (n + 1) * M.R
      = X * M.L * (M.projP + M.projQ) * M.L ^ n * M.R := by
        rw [M.projP_add_projQ, Matrix.mul_one, pow_succ']; simp only [Matrix.mul_assoc]
    _ = X * M.L * M.projP * M.L ^ n * M.R + X * M.L * M.projQ * M.L ^ n * M.R := by
        simp only [Matrix.mul_add, Matrix.add_mul]
    _ = (X * M.L * M.R) * M.responseMoment n +
          (X * M.L * M.projQ) * (M.projQ * M.L ^ n * M.R) := by
        congr 1
        · rw [projP_def, responseMoment_def]; simp only [Matrix.mul_assoc]
        · calc X * M.L * M.projQ * M.L ^ n * M.R
              = X * M.L * (M.projQ * M.projQ) * M.L ^ n * M.R := by rw [M.projQ_mul_projQ]
            _ = (X * M.L * M.projQ) * (M.projQ * M.L ^ n * M.R) := by simp only [Matrix.mul_assoc]

private lemma projQ_mul_pow_mul_R (n : ℕ) :
    M.projQ * M.L ^ n * M.R =
      ∑ j ∈ Finset.range n, M.hiddenGenH ^ j * M.exitOpB * M.responseMoment (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := M.mul_L_pow_succ_mul_R M.projQ n
    rw [← exitOpB_def, ← hiddenGenH_def] at hstep
    rw [hstep, ih, Matrix.mul_sum, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, pow_zero, Matrix.one_mul, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [show n - 1 - j = n - (j + 1) by omega, pow_succ']; simp only [Matrix.mul_assoc]

/-- **Moment recurrence** for response moments and memory moments (all `n : ℕ`). -/
theorem responseMoment_succ_eq_all (n : ℕ) :
    M.responseMoment (n + 1) = M.effGenK * M.responseMoment n +
      ∑ j ∈ Finset.range n, M.memoryMoment j * M.responseMoment (n - 1 - j) := by
  have hstep := M.mul_L_pow_succ_mul_R M.C n
  rw [← responseMoment_def, ← effGenK_def, ← returnOpA_def, M.projQ_mul_pow_mul_R n,
    Matrix.mul_sum] at hstep
  refine hstep.trans (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [memoryMoment_def]; simp only [Matrix.mul_assoc]

/-- **Moment recurrence** (`1 ≤ n`): `S_{n+1} = K * S_n + ∑ j < n, M_j * S_{n - 1 - j}`. -/
theorem responseMoment_succ_eq {n : ℕ} (_hn : 1 ≤ n) :
    M.responseMoment (n + 1) = M.effGenK * M.responseMoment n +
      ∑ j ∈ Finset.range n, M.memoryMoment j * M.responseMoment (n - 1 - j) :=
  M.responseMoment_succ_eq_all n

/-- **Holonomy tomography formula**: for every `1 ≤ n`, `M_{n - 1}` is recovered recursively from
`S_{n + 1}`, `K`, `S_n`, and `M_0, ..., M_{n - 2}`. -/
theorem memoryMoment_eq_tomography {n : ℕ} (hn : 1 ≤ n) :
    M.memoryMoment (n - 1) =
      M.responseMoment (n + 1) - M.effGenK * M.responseMoment n -
        ∑ j ∈ Finset.range (n - 1), M.memoryMoment j * M.responseMoment (n - 1 - j) := by
  have hrec := M.responseMoment_succ_eq hn
  have hsplit : ∑ j ∈ Finset.range n, M.memoryMoment j * M.responseMoment (n - 1 - j) =
      (∑ j ∈ Finset.range (n - 1), M.memoryMoment j * M.responseMoment (n - 1 - j)) +
        M.memoryMoment (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, Finset.sum_range_succ]
    simp
  rw [hsplit] at hrec; rw [hrec]; abel

/-- Explicit tomography formula `M_0 = S_2 - K ^ 2`. -/
theorem memoryMoment_zero_eq : M.memoryMoment 0 = M.responseMoment 2 - M.effGenK ^ 2 := by
  simpa [pow_two] using M.memoryMoment_eq_tomography (n := 1) le_rfl

/-- Explicit tomography formula `M_1 = S_3 - K * S_2 - M_0 * K`. -/
theorem memoryMoment_one_eq :
    M.memoryMoment 1 =
      M.responseMoment 3 - M.effGenK * M.responseMoment 2 - M.memoryMoment 0 * M.effGenK := by
  simpa [Finset.sum_range_one] using M.memoryMoment_eq_tomography (n := 2) (by decide)
/-- Explicit tomography formula `M_2 = S_4 - K * S_3 - (M_0 * S_2 + M_1 * K)`. -/
theorem memoryMoment_two_eq :
    M.memoryMoment 2 =
      M.responseMoment 4 - M.effGenK * M.responseMoment 3 -
        (M.memoryMoment 0 * M.responseMoment 2 + M.memoryMoment 1 * M.effGenK) := by
  simpa [Finset.sum_range_succ, Finset.sum_range_one] using
    M.memoryMoment_eq_tomography (n := 3) (by decide)
/-- **Uniqueness of memory moments**: any sequence `N : ℕ → Matrix α α ℝ` satisfying the same
moment recurrence with `M.responseMoment` agrees termwise with `M.memoryMoment`. -/
theorem memoryMoment_unique_of_recurrence (N : ℕ → Matrix α α ℝ)
    (hN : ∀ n : ℕ, 1 ≤ n → M.responseMoment (n + 1) = M.effGenK * M.responseMoment n +
      ∑ j ∈ Finset.range n, N j * M.responseMoment (n - 1 - j)) :
    ∀ k : ℕ, N k = M.memoryMoment k := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk := hN (k + 1) (Nat.succ_pos k)
    have hsplit : ∑ j ∈ Finset.range (k + 1), N j * M.responseMoment (k + 1 - 1 - j) =
        (∑ j ∈ Finset.range k, N j * M.responseMoment (k - j)) + N k := by
      rw [Finset.sum_range_succ]; simp
    have hsum_eq : ∑ j ∈ Finset.range k, N j * M.responseMoment (k - j) =
        ∑ j ∈ Finset.range k, M.memoryMoment j * M.responseMoment (k - j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
    rw [hsplit, hsum_eq] at hk
    have hNk : N k = M.responseMoment (k + 2) - M.effGenK * M.responseMoment (k + 1) -
        ∑ j ∈ Finset.range k, M.memoryMoment j * M.responseMoment (k - j) := by rw [hk]; abel
    simpa using hNk.trans (M.memoryMoment_eq_tomography (n := k + 1) (Nat.succ_pos k)).symm
/-- Two coarse Markov chains with identical response moments `{S_n}` have identical effective
generators `K` and identical memory moments `{M_n}`. -/
theorem memoryMoment_eq_of_responseMoment_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (M' : CoarseMarkovChain ι' α) (hS : ∀ n : ℕ, M'.responseMoment n = M.responseMoment n) :
    M'.effGenK = M.effGenK ∧ ∀ k : ℕ, M'.memoryMoment k = M.memoryMoment k := by
  have hK : M'.effGenK = M.effGenK := by
    rw [← M'.responseMoment_one, ← M.responseMoment_one, hS 1]
  refine ⟨hK, M.memoryMoment_unique_of_recurrence M'.memoryMoment fun n hn ↦ ?_⟩
  rw [← hS (n + 1), ← hS n, ← hK]
  exact (M'.responseMoment_succ_eq hn).trans <| congrArg _ <|
    Finset.sum_congr rfl fun j _ ↦ by rw [hS (n - 1 - j)]

end HolonomyTomography

/-! ### 6. Defect-memory equivalence and Volterra uniqueness -/

section DefectAndVolterraUniqueness

variable [DecidableEq ι] (M : CoarseMarkovChain ι α)

/-- Left partial derivative of the semigroup defect `s ↦ T_{s+t} - T_s * T_t` at `s = 0` equals
`A * exp (t • L) * R`. -/
theorem hasDerivAt_defect_left_zero (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t)
      (M.returnOpA * NormedSpace.exp (t • M.L) * M.R) 0 := by
  have hdef : (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) =
      fun s : ℝ ↦
        M.C * NormedSpace.exp (s • M.L) * (M.projQ * NormedSpace.exp (t • M.L) * M.R) := by
    funext s; rw [M.coarseProp_defect s t]; simp only [Matrix.mul_assoc]
  rw [hdef]; simpa [returnOpA_def, Matrix.mul_assoc] using
    hasDerivAt_mul_exp_smul_mul M.C M.L (M.projQ * NormedSpace.exp (t • M.L) * M.R) 0
/-- The first defect derivative `∂_s (T_{s+t} - T_s * T_t)|_{s=0}` equals `A * E(t)`. -/
theorem deriv_defect_left_zero_eq_memory (t : ℝ) :
    deriv (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0 =
      M.returnOpA * M.hiddenBridge t := by
  rw [(M.hasDerivAt_defect_left_zero t).deriv, returnOpA_def, hiddenBridge_def]
  calc M.C * M.L * M.projQ * NormedSpace.exp (t • M.L) * M.R
      = M.C * M.L * (M.projQ * M.projQ) * NormedSpace.exp (t • M.L) * M.R := by
        rw [M.projQ_mul_projQ]
    _ = M.C * M.L * M.projQ * (M.projQ * NormedSpace.exp (t • M.L) * M.R) := by
        simp only [Matrix.mul_assoc]
private lemma c_L_Q_L_R_eq_memoryMoment_zero :
    M.C * M.L * M.projQ * M.L * M.R = M.memoryMoment 0 := by
  rw [memoryMoment_zero, returnOpA_def, exitOpB_def]
  calc M.C * M.L * M.projQ * M.L * M.R
      = M.C * M.L * (M.projQ * M.projQ) * M.L * M.R := by rw [M.projQ_mul_projQ]
    _ = M.C * M.L * M.projQ * (M.projQ * M.L * M.R) := by simp only [Matrix.mul_assoc]

/-- Local mixed derivative of the semigroup defect at `s = t = 0` (`∂_t ∂_s` order) equals `M_0`. -/
theorem hasDerivAt_deriv_defect_left_zero :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0)
      (M.memoryMoment 0) 0 := by
  have heq : (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0) =
      fun t : ℝ ↦ M.returnOpA * NormedSpace.exp (t • M.L) * M.R :=
    funext fun t ↦ (M.hasDerivAt_defect_left_zero t).deriv
  rw [heq]
  simpa [returnOpA_def, M.c_L_Q_L_R_eq_memoryMoment_zero] using
    hasDerivAt_mul_exp_smul_mul M.returnOpA M.L M.R 0

/-- `∂_t ∂_s (T_{s+t} - T_s * T_t)|_{s=t=0} = M_0`. -/
theorem mixed_deriv_defect_zero :
    deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0) 0 =
      M.memoryMoment 0 := M.hasDerivAt_deriv_defect_left_zero.deriv

/-- `∂_s ∂_t (T_{s+t} - T_s * T_t)|_{s=t=0} = M_0`. -/
theorem mixed_deriv_defect_zero_swap :
    deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0) 0 =
      M.memoryMoment 0 := by
  have ht0 (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t)
        (M.C * NormedSpace.exp (s • M.L) * M.exitOpB) 0 := by
    have hdef : (fun t : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) =
        fun t : ℝ ↦
          (M.C * NormedSpace.exp (s • M.L) * M.projQ) * NormedSpace.exp (t • M.L) * M.R := by
      funext t; rw [M.coarseProp_defect s t]
    rw [hdef]
    simpa [exitOpB_def, Matrix.mul_assoc] using
      hasDerivAt_mul_exp_smul_mul (M.C * NormedSpace.exp (s • M.L) * M.projQ) M.L M.R 0
  have heq : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ M.coarseProp (s + t) - M.coarseProp s * M.coarseProp t) 0) =
      fun s : ℝ ↦ M.C * NormedSpace.exp (s • M.L) * M.exitOpB := funext fun s ↦ (ht0 s).deriv
  rw [heq]
  have hd := hasDerivAt_mul_exp_smul_mul M.C M.L M.exitOpB 0
  have hM0 : M.C * (NormedSpace.exp ((0 : ℝ) • M.L) * M.L) * M.exitOpB = M.memoryMoment 0 := by
    simpa [exitOpB_def, Matrix.mul_assoc] using M.c_L_Q_L_R_eq_memoryMoment_zero
  rw [hM0] at hd; exact hd.deriv

private lemma continuousOn_matrix_mul {p q r : Type*} [Fintype q] {s : Set ℝ}
    {f : ℝ → Matrix p q ℝ} {g : ℝ → Matrix q r ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).matrix_mul
      (continuousOn_iff_continuous_domRestrict.mp hg))

private lemma l2_opNorm_matrixIntervalIntegral_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {f : ℝ → Matrix p q ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ‖Matrix.matrixIntervalIntegral f a b‖ ≤ ∫ x in a..b, ‖f x‖ := by
  have hint : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have hcomm : Matrix.matrixIntervalIntegral f a b = ∫ x in a..b, f x := by
    ext i j
    let evalIJ : Matrix p q ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := continuous_apply_apply i j }
    rw [Matrix.matrixIntervalIntegral_apply]; exact evalIJ.intervalIntegral_comp_comm hint
  rw [hcomm]; exact intervalIntegral.norm_integral_le_integral_norm hab

/-- **Volterra uniqueness**: any solution `U : ℝ → Matrix α α ℝ` on `[0, ∞)` satisfying `U 0 = 1`
and the exact Volterra equation `U'(t) = K * U(t) + ∫_0^t M(τ) * U(t - τ) dτ` agrees with
`M.coarseProp` on `[0, ∞)`. -/
theorem volterra_solution_unique {U : ℝ → Matrix α α ℝ} (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U
      (M.effGenK * U t + Matrix.matrixIntervalIntegral
        (fun τ ↦ M.memKernel τ * U (t - τ)) 0 t) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), U t = M.coarseProp t := by
  have hU_cont : ContinuousOn U (Set.Ici (0 : ℝ)) := fun t ht ↦ (hU t ht).continuousWithinAt
  let W : ℝ → Matrix α α ℝ := fun t ↦ U t - M.coarseProp t
  have hW_cont : ContinuousOn W (Set.Ici (0 : ℝ)) :=
    hU_cont.sub M.continuous_coarseProp.continuousOn
  have hW_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt W
      (M.effGenK * W t + Matrix.matrixIntervalIntegral
        (fun τ ↦ M.memKernel τ * W (t - τ)) 0 t) (Set.Ici 0) t := by
    intro t ht
    have hsub := (hU t ht).sub (M.hasDerivAt_coarseProp_volterra t).hasDerivWithinAt
    have hU_int : ∀ a b, IntervalIntegrable
        (fun τ ↦ (M.memKernel τ * U (t - τ)) a b) volume 0 t := fun a b ↦
      Matrix.intervalIntegrable_apply_of_continuousOn
        (continuousOn_matrix_mul M.continuous_memKernel.continuousOn
          (hU_cont.comp (continuous_const.sub continuous_id).continuousOn fun τ hτ ↦ by
            rw [Set.uIcc_of_le ht] at hτ; exact sub_nonneg.mpr hτ.2)) a b
    have hT_int : ∀ a b, IntervalIntegrable
        (fun τ ↦ (M.memKernel τ * M.coarseProp (t - τ)) a b) volume 0 t := fun a b ↦
      Matrix.intervalIntegrable_apply_of_continuousOn
        (M.continuous_memKernel.matrix_mul
          (M.continuous_coarseProp.comp (continuous_const.sub continuous_id))).continuousOn a b
    have halg : (M.effGenK * U t + Matrix.matrixIntervalIntegral
          (fun τ ↦ M.memKernel τ * U (t - τ)) 0 t) -
        (M.effGenK * M.coarseProp t + Matrix.matrixIntervalIntegral
          (fun τ ↦ M.memKernel τ * M.coarseProp (t - τ)) 0 t) =
        M.effGenK * W t + Matrix.matrixIntervalIntegral
          (fun τ ↦ M.memKernel τ * W (t - τ)) 0 t := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.matrixIntervalIntegral_apply, W,
        Matrix.mul_sub]
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub (hU_int a b) (hT_int a b)]
    rwa [halg] at hsub
  intro t₀ ht₀
  let T : ℝ := t₀ + 1
  have hT_nonneg : 0 ≤ T := by dsimp [T]; linarith [show 0 ≤ t₀ from ht₀]
  let K₀ : ℝ := ‖M.effGenK‖
  let M₀ : ℝ := ‖M.returnOpA‖ * Real.exp (T * ‖M.hiddenGenH‖) * ‖M.exitOpB‖
  have hK₀ : 0 ≤ K₀ := norm_nonneg _; have hM₀ : 0 ≤ M₀ := by positivity
  let lam : ℝ := K₀ + M₀ + 1
  have hlam_ge_one : 1 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  let theta : ℝ := K₀ / lam + M₀ / lam ^ 2
  have htheta_nonneg : 0 ≤ theta := by positivity
  have htheta_lt_one : theta < 1 := by
    have h1 : M₀ / lam ^ 2 ≤ M₀ / lam := div_le_div_of_nonneg_left hM₀ hlam_pos
      (by simpa [sq] using mul_le_mul_of_nonneg_left hlam_ge_one hlam_pos.le)
    have h3 : (K₀ + M₀) / lam < 1 := (div_lt_one hlam_pos).mpr (by linarith)
    linarith [add_div K₀ M₀ lam]
  obtain ⟨t_star, ht_star_mem, ht_star_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr hT_nonneg⟩
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuous_norm.comp_continuousOn (hW_cont.mono Set.Icc_subset_Ici_self)))
  let C : ℝ := Real.exp (-lam * t_star) * ‖W t_star‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hW_le_exp : ∀ s ∈ Set.Icc 0 T, ‖W s‖ ≤ C * Real.exp (lam * s) := fun s hs ↦
    calc ‖W s‖ = Real.exp (lam * s) * (Real.exp (-lam * s) * ‖W s‖) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (lam * s) * C := mul_le_mul_of_nonneg_left (ht_star_max hs) (Real.exp_pos _).le
      _ = C * Real.exp (lam * s) := mul_comm _ _
  have hmem_bound : ∀ τ ∈ Set.Icc 0 T, ‖M.memKernel τ‖ ≤ M₀ := fun τ hτ ↦ by
    have hexp : ‖NormedSpace.exp (τ • M.hiddenGenH)‖ ≤ Real.exp (T * ‖M.hiddenGenH‖) := by
      refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le M.hiddenGenH τ).trans ?_
      rw [Real.norm_of_nonneg hτ.1, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _))
    exact (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (norm_nonneg _)
  let W' : ℝ → Matrix α α ℝ := fun s ↦ M.effGenK * W s +
    Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * W (s - τ)) 0 s
  have hderiv_bound : ∀ s ∈ Set.Ico 0 T, ‖W' s‖ ≤ theta * C * lam * Real.exp (lam * s) := by
    intro s hs
    have hc_kerW : ContinuousOn (fun τ : ℝ ↦ M.memKernel τ * W (s - τ)) (Set.uIcc 0 s) :=
      continuousOn_matrix_mul M.continuous_memKernel.continuousOn
        (hW_cont.comp (continuous_const.sub continuous_id).continuousOn fun τ hτ ↦ by
          rw [Set.uIcc_of_le hs.1] at hτ; exact sub_nonneg.mpr hτ.2)
    have hint_le : ∫ τ in (0 : ℝ)..s, ‖M.memKernel τ * W (s - τ)‖ ≤
        ∫ τ in (0 : ℝ)..s, M₀ * C * Real.exp (lam * (s - τ)) :=
      intervalIntegral.integral_mono_on hs.1 hc_kerW.norm.intervalIntegrable
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 s)
        fun τ hτ ↦ (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul
          (hmem_bound τ ⟨hτ.1, hτ.2.trans hs.2.le⟩)
          (hW_le_exp (s - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hs.2]⟩)
          (norm_nonneg _) hM₀).trans_eq (by ring)
    have hcalc_exp : ∫ τ in (0 : ℝ)..s, M₀ * C * Real.exp (lam * (s - τ)) =
        M₀ * C * ((Real.exp (lam * s) - 1) / lam) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      have hsub : ∫ τ in (0 : ℝ)..s, Real.exp (lam * (s - τ)) =
          ∫ u in (0 : ℝ)..s, Real.exp (lam * u) := by
        simpa [sub_self, sub_zero] using
          intervalIntegral.integral_comp_sub_left (a := 0) (b := s) (fun u ↦ Real.exp (lam * u)) s
      have hderiv_e : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u) / lam)
          (Real.exp (lam * x)) x := fun x ↦ by
        simpa [mul_comm, mul_div_cancel_left₀ _ hlam_pos.ne'] using
          ((hasDerivAt_id x).const_mul lam).exp.div_const lam
      rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_e x)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s)]
      simp [sub_div]
    have hexp_bound : M₀ * C * ((Real.exp (lam * s) - 1) / lam) ≤
        (M₀ / lam) * C * Real.exp (lam * s) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
        hlam_pos.le) (mul_nonneg hM₀ hC_nonneg)).trans_eq (by ring)
    have hKW : ‖M.effGenK * W s‖ ≤ K₀ * C * Real.exp (lam * s) :=
      (Matrix.l2_opNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left (hW_le_exp s ⟨hs.1, hs.2.le⟩) hK₀).trans_eq (by ring)
    calc ‖W' s‖ ≤ ‖M.effGenK * W s‖ +
          ‖Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * W (s - τ)) 0 s‖ := norm_add_le _ _
      _ ≤ K₀ * C * Real.exp (lam * s) + (M₀ / lam) * C * Real.exp (lam * s) :=
          add_le_add hKW ((l2_opNorm_matrixIntervalIntegral_le hs.1 hc_kerW).trans
            (hint_le.trans (hcalc_exp ▸ hexp_bound)))
      _ = theta * C * lam * Real.exp (lam * s) := by simp only [theta]; field_simp [hlam_pos.ne']
  let B : ℝ → ℝ := fun s ↦ theta * C * (Real.exp (lam * s) - 1)
  have hB_deriv : ∀ x : ℝ, HasDerivAt B (theta * C * lam * Real.exp (lam * x)) x := fun x ↦
    ((((hasDerivAt_id x).const_mul lam).exp).sub_const 1).const_mul (theta * C) |>.congr_deriv
      (by simp; ring)
  have hW_tstar := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (hW_cont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hW_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    (by simp [B, W, hU0]) hB_deriv hderiv_bound ht_star_mem
  have hC_le : C ≤ theta * C := by
    have hpos : 0 ≤ theta * C := mul_nonneg htheta_nonneg hC_nonneg
    have hB_le : B t_star ≤ theta * C * Real.exp (lam * t_star) := by
      simp only [B]; nlinarith [Real.exp_pos (lam * t_star)]
    calc C = Real.exp (-lam * t_star) * ‖W t_star‖ := rfl
      _ ≤ Real.exp (-lam * t_star) * (theta * C * Real.exp (lam * t_star)) :=
          mul_le_mul_of_nonneg_left (hW_tstar.trans hB_le) (Real.exp_pos _).le
      _ = theta * C := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hC_zero : C = 0 := by nlinarith
  exact sub_eq_zero.mp <|
    norm_le_zero_iff.mp (by simpa [hC_zero] using hW_le_exp t₀ ⟨ht₀, by linarith⟩)

/-- **Volterra uniqueness** (`HasDerivAt` version for `[0, ∞)`). -/
theorem volterra_solution_unique_of_hasDerivAt {U : ℝ → Matrix α α ℝ} (hU0 : U 0 = 1)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U
      (M.effGenK * U t + Matrix.matrixIntervalIntegral
        (fun τ ↦ M.memKernel τ * U (t - τ)) 0 t) t) :
    ∀ t : ℝ, 0 ≤ t → U t = M.coarseProp t :=
  fun t ht ↦ M.volterra_solution_unique hU0 (fun s hs ↦ (hU s hs).hasDerivWithinAt) t ht

/-- **Volterra uniqueness** (`ContDiffOn ℝ 1` version on `[0, ∞)`). -/
theorem volterra_solution_unique_of_contDiffOn {U : ℝ → Matrix α α ℝ} (hU0 : U 0 = 1)
    (hU_c1 : ContDiffOn ℝ 1 U (Set.Ici (0 : ℝ)))
    (hU : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin U (Set.Ici 0) t =
      M.effGenK * U t + Matrix.matrixIntervalIntegral
        (fun τ ↦ M.memKernel τ * U (t - τ)) 0 t) :
    ∀ t ∈ Set.Ici (0 : ℝ), U t = M.coarseProp t := fun t ht ↦ by
  refine M.volterra_solution_unique hU0 (fun s hs ↦ ?_) t ht
  rw [← hU s hs]; exact ((hU_c1 s hs).differentiableWithinAt one_ne_zero).hasDerivWithinAt

end DefectAndVolterraUniqueness

/-! ### 7. Non-vacuity witness: depth-0 chain -/

section DepthZeroWitness

/-- Three-state microscopic generator `L₀` of the depth-0 chain. -/
def depthZeroL : Matrix (Fin 3) (Fin 3) ℝ := !![(-2 : ℝ), 1, 1; 1, -3, 1; 1, 2, -2]
/-- Coarse encoder `C₀` lumping states `{0, 1}` into macro state `0` and isolating state `2`. -/
def depthZeroC : Matrix (Fin 2) (Fin 3) ℝ := !![(1 : ℝ), 1, 0; 0, 0, 1]
/-- Preparation section `R₀` assigning uniform weights `(1/2, 1/2)` to macro state `0`. -/
def depthZeroR : Matrix (Fin 3) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 1 / 2, 0; 0, 1]

/-- `depthZeroL` is a column-Markov generator on `Fin 3`. -/
theorem isColMarkovGenerator_depthZeroL : IsColMarkovGenerator depthZeroL :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [depthZeroL],
    fun j ↦ by fin_cases j <;> norm_num [depthZeroL, Fin.sum_univ_three]⟩
/-- `depthZeroC` is column-stochastic. -/
theorem isColStochastic_depthZeroC : IsColStochastic depthZeroC :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthZeroC],
    fun j ↦ by fin_cases j <;> norm_num [depthZeroC, Fin.sum_univ_two]⟩
/-- `depthZeroR` is column-stochastic. -/
theorem isColStochastic_depthZeroR : IsColStochastic depthZeroR :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [depthZeroR],
    fun j ↦ by fin_cases j <;> norm_num [depthZeroR, Fin.sum_univ_three]⟩
/-- `depthZeroC * depthZeroR = 1`. -/
theorem mul_depthZeroC_depthZeroR : depthZeroC * depthZeroR = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, depthZeroC, depthZeroR, Fin.sum_univ_three]
/-- Concrete 3-to-2 `CoarseMarkovChain` witness with memory depth `0`. -/
def depthZeroChain : CoarseMarkovChain (Fin 3) (Fin 2) where
  L := depthZeroL; C := depthZeroC; R := depthZeroR
  isGenL := isColMarkovGenerator_depthZeroL; isStochC := isColStochastic_depthZeroC
  isStochR := isColStochastic_depthZeroR; mulCR := mul_depthZeroC_depthZeroR
/-- Exact effective generator `K₀ = !![-3/2, 2; 3/2, -2]` of `depthZeroChain`. -/
theorem effGenK_depthZeroChain : depthZeroChain.effGenK = !![(-3 / 2 : ℝ), 2; 3 / 2, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [CoarseMarkovChain.effGenK, depthZeroChain, depthZeroC, depthZeroL, depthZeroR,
      Matrix.mul_apply, Fin.sum_univ_three]
/-- Exact zeroth memory moment `M₀^(0) = !![1/4, 0; -1/4, 0]` of `depthZeroChain`. -/
theorem memoryMoment_zero_depthZeroChain :
    depthZeroChain.memoryMoment 0 = !![(1 / 4 : ℝ), 0; -1 / 4, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [CoarseMarkovChain.memoryMoment, CoarseMarkovChain.returnOpA,
      CoarseMarkovChain.exitOpB, CoarseMarkovChain.projQ, CoarseMarkovChain.projP,
      depthZeroChain, depthZeroC, depthZeroL, depthZeroR, pow_zero, Matrix.mul_one,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue]; norm_num)
/-- Non-vacuity witness: `depthZeroChain.memoryMoment 0` is nonzero. -/
theorem memoryMoment_zero_depthZeroChain_ne_zero : depthZeroChain.memoryMoment 0 ≠ 0 := by
  intro h; have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
  rw [memoryMoment_zero_depthZeroChain] at h00; norm_num at h00

end DepthZeroWitness
end CoarseMarkovChain
end
end Papers.arxiv_2610_13951
