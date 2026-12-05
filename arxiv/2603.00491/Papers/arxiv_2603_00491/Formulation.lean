module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SupportVectorMachine.Basic
public import Papers.arxiv_2603_00491.Defs

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Problem Formulations and Bias-Absorption Embedding for HL-SMM (`arXiv:2603.00491v1`)

This module formalizes Subsection 3.1 (`\subsection{New Formulation}`, lines 393–457) of
Xianchao Xiu, Shenghao Sun, Xinrong Li, and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine*
(`arXiv:2603.00491v1`):

0. **Hard-margin and nuclear-norm relaxed SMM models (`\eqref{RSMM}`, `\eqref{SMM-relax}`, and
   classic Hinge-SMM)**: hard-margin feasible set `rsmmHardMarginFeasibleSet`, objective
   `rsmmHardMarginObj`, and global optimality `IsGlobalMinRSMM`; general regularized nuclear-norm
   relaxation objective `smmRelaxObj`; classic Hinge-SMM objective `hingeSmmObj` built from
   `Optimization.hingeLoss`, equality `hingeSmmObj_eq_smmRelaxObj` with `posPart`, and bridges
   `rawHlSmmObj_eq_rsmmHardMarginObj_of_mem_rsmmHardMarginFeasibleSet` and
   `smmRelaxObj_zero_heavisideStep_eq_rawHlSmmObj`.
1. **Raw HL-SMM formulation (`\eqref{RSMM-1}`)**: the unaugmented rank-constrained objective
   `rawHlSmmObj`, together with local and global optimality predicates `IsLocalMinRSMM1` and
   `IsGlobalMinRSMM1` on $\{ \mathbf{W} \mid \mathrm{rank}(\mathbf{W}) \le r \} \times \mathbb{R}$.
2. **Auxiliary-variable reformulation (`\eqref{RSMM-2}`)**: the label-weighted sample measurement
   operator `sampleMeasurementOp`, slack-variable objective `hlSmmObj2`, feasible set
   `rsmm2FeasibleSet`, optimality predicates `IsLocalMinRSMM2` and `IsGlobalMinRSMM2`, and exact
   global and local equivalence theorems `isGlobalMinRSMM1_iff_isGlobalMinRSMM2` and
   `isLocalMinRSMM1_iff_isLocalMinRSMM2`.
3. **Bias-absorption embedding**: the augmented weight and sample constructors `augmentWeight` and
   `augmentSample`, inner-product identity `frobeniusBilin_augmentWeight_augmentSample`, affine
   reformulation identity `allOnesVec_add_matrixMeasurementOp_augmentWeight`, Frobenius norm
   decomposition `matrixFrobNorm_augmentWeight_sq` (and `matrixFrobNorm_augmentWeight_zero_sq`),
   and rank bounds `rank_augmentWeight_le` and `rank_augmentWeight_zero`.
4. **Augmented HL-SMM problem (`\eqref{RSMM3}`)**: the augmented objective `hlSmmObj`, optimality
   predicates `IsLocalMinRSMM3` and `IsGlobalMinRSMM3` on `hlSmmFeasibleSet A r`, feasibility
   transfer `augment_mem_hlSmmFeasibleSet_of_rank_add_one`, and objective relation
   `hlSmmObj_augmentWeight_eq`.

## Main declarations

- `Papers.«arxiv-2603.00491».rsmmHardMarginFeasibleSet`,
  `Papers.«arxiv-2603.00491».rsmmHardMarginObj`, `Papers.«arxiv-2603.00491».IsGlobalMinRSMM`,
  `Papers.«arxiv-2603.00491».smmRelaxObj`, `Papers.«arxiv-2603.00491».hingeSmmObj`,
  `Papers.«arxiv-2603.00491».hingeSmmObj_eq_smmRelaxObj`,
  `Papers.«arxiv-2603.00491».smmRelaxObj_zero_heavisideStep_eq_rawHlSmmObj`,
  `Papers.«arxiv-2603.00491».rawHlSmmObj_eq_rsmmHardMarginObj_of_mem_rsmmHardMarginFeasibleSet`.
- `Papers.«arxiv-2603.00491».rawHlSmmObj`, `Papers.«arxiv-2603.00491».IsGlobalMinRSMM1`,
  `Papers.«arxiv-2603.00491».IsLocalMinRSMM1`.
- `Papers.«arxiv-2603.00491».sampleMeasurementOp`, `Papers.«arxiv-2603.00491».hlSmmObj2`,
  `Papers.«arxiv-2603.00491».rsmm2FeasibleSet`, `Papers.«arxiv-2603.00491».IsGlobalMinRSMM2`,
  `Papers.«arxiv-2603.00491».IsLocalMinRSMM2`, `Papers.«arxiv-2603.00491».hlSmmObj2_eq_rawHlSmmObj`,
  `Papers.«arxiv-2603.00491».isGlobalMinRSMM1_iff_isGlobalMinRSMM2`,
  `Papers.«arxiv-2603.00491».isLocalMinRSMM1_iff_isLocalMinRSMM2`.
- `Papers.«arxiv-2603.00491».augmentWeight`, `Papers.«arxiv-2603.00491».augmentSample`,
  `Papers.«arxiv-2603.00491».frobeniusBilin_augmentWeight_augmentSample`,
  `Papers.«arxiv-2603.00491».allOnesVec_add_matrixMeasurementOp_augmentWeight`,
  `Papers.«arxiv-2603.00491».matrixFrobNorm_augmentWeight_sq`,
  `Papers.«arxiv-2603.00491».matrixFrobNorm_augmentWeight_zero_sq`,
  `Papers.«arxiv-2603.00491».rank_augmentWeight_le`,
  `Papers.«arxiv-2603.00491».rank_augmentWeight_zero`.
- `Papers.«arxiv-2603.00491».hlSmmObj`, `Papers.«arxiv-2603.00491».IsGlobalMinRSMM3`,
  `Papers.«arxiv-2603.00491».IsLocalMinRSMM3`,
  `Papers.«arxiv-2603.00491».augment_mem_hlSmmFeasibleSet_of_rank_add_one`,
  `Papers.«arxiv-2603.00491».hlSmmObj_augmentWeight_eq`.

## Source correspondence

- `\label{sec3}`, `\subsection{New Formulation}` (`manuscript.tex`,
  lines 393–457): hard-margin SMM model `\eqref{RSMM}` (lines 402–409), nuclear-norm relaxed
  model `\eqref{SMM-relax}` (lines 411–416), classic Hinge-SMM model (lines 417–423), raw HL-SMM
  model `\eqref{RSMM-1}` (lines 425–431), auxiliary-variable model `\eqref{RSMM-2}`
  (lines 433–440), bias-absorption embedding `\hat{\mathbf{W}}` and `\mathbf{A}_i`
  (lines 441–448), and augmented model `\eqref{RSMM3}` (lines 449–456).
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 0. Hard-Margin and Nuclear-Norm Relaxed SMM Formulations -/

section HardMarginAndRelaxedModels

/-- Feasible set of the hard-margin rank-constrained SMM problem `\eqref{RSMM}`:
$\{(\mathbf{W}, b) \mid \forall i,\, y_i(\langle \mathbf{W}, \mathbf{X}_i \rangle + b) \ge 1
\text{ and } \mathrm{rank}(\mathbf{W}) \le r\}$. -/
def rsmmHardMarginFeasibleSet {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) : Set (Matrix (Fin p) (Fin q) ℝ × ℝ) :=
  {T | (∀ i : Fin m, 1 ≤ y i * (Matrix.frobeniusBilin (Fin p) (Fin q) T.1 (X i) + T.2)) ∧
    T.1 ∈ rankConstraintSet p q r}

/-- Definitional expansion of `rsmmHardMarginFeasibleSet`. -/
theorem rsmmHardMarginFeasibleSet_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    rsmmHardMarginFeasibleSet X y r =
      {T | (∀ i : Fin m, 1 ≤ y i * (Matrix.frobeniusBilin (Fin p) (Fin q) T.1 (X i) + T.2)) ∧
        T.1 ∈ rankConstraintSet p q r} := rfl

@[simp, grind =] theorem mem_rsmmHardMarginFeasibleSet_iff {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {T : Matrix (Fin p) (Fin q) ℝ × ℝ} :
    T ∈ rsmmHardMarginFeasibleSet X y r ↔
      (∀ i : Fin m, 1 ≤ y i * (Matrix.frobeniusBilin (Fin p) (Fin q) T.1 (X i) + T.2)) ∧
        T.1 ∈ rankConstraintSet p q r := Iff.rfl

/-- Objective function of the hard-margin SMM problem `\eqref{RSMM}`:
$\frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2$. -/
noncomputable def rsmmHardMarginObj {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2

/-- Definitional expansion of `rsmmHardMarginObj`. -/
theorem rsmmHardMarginObj_def {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) :
    rsmmHardMarginObj W = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 := rfl

/-- Predicate that `T = (W, b)` is a feasible global minimizer of the hard-margin SMM problem
`\eqref{RSMM}`. -/
def IsGlobalMinRSMM {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (T : Matrix (Fin p) (Fin q) ℝ × ℝ) : Prop :=
  T ∈ rsmmHardMarginFeasibleSet X y r ∧
    IsMinOn (fun T' ↦ rsmmHardMarginObj T'.1) (rsmmHardMarginFeasibleSet X y r) T

/-- Definitional expansion of `IsGlobalMinRSMM`. -/
theorem isGlobalMinRSMM_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (T : Matrix (Fin p) (Fin q) ℝ × ℝ) :
    IsGlobalMinRSMM X y r T ↔
      T ∈ rsmmHardMarginFeasibleSet X y r ∧
        IsMinOn (fun T' ↦ rsmmHardMarginObj T'.1) (rsmmHardMarginFeasibleSet X y r) T :=
  Iff.rfl

/-- Objective function of the nuclear-norm regularized SMM problem `\eqref{SMM-relax}`:
$\frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 + \alpha \|\mathbf{W}\|_* + \beta \sum_{i=1}^m
\phi(1 - y_i(\langle \mathbf{W}, \mathbf{X}_i \rangle + b))$. -/
noncomputable def smmRelaxObj {p q m : ℕ} (ϕ : ℝ → ℝ) (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + α * Matrix.nuclearNorm W +
    β * ∑ i : Fin m, ϕ (1 - y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b))

/-- Definitional expansion of `smmRelaxObj`. -/
theorem smmRelaxObj_def {p q m : ℕ} (ϕ : ℝ → ℝ) (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    smmRelaxObj ϕ X y α β W b = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + α * Matrix.nuclearNorm W +
      β * ∑ i : Fin m, ϕ (1 - y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b)) :=
  rfl

/-- Objective function of the classic Hinge-SMM model (Subsection 3.1, lines 417–423) using
`Optimization.hingeLoss`:
$\frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 + \alpha \|\mathbf{W}\|_* + \beta \sum_{i=1}^m
\ell_{\mathrm{hinge}}(y_i(\langle \mathbf{W}, \mathbf{X}_i \rangle + b))$. -/
noncomputable def hingeSmmObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + α * Matrix.nuclearNorm W +
    β * ∑ i : Fin m,
      Optimization.hingeLoss (y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b))

/-- Definitional expansion of `hingeSmmObj`. -/
theorem hingeSmmObj_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    hingeSmmObj X y α β W b = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + α * Matrix.nuclearNorm W +
      β * ∑ i : Fin m,
        Optimization.hingeLoss (y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b)) :=
  rfl

/-- The classic Hinge-SMM objective `hingeSmmObj` coincides with `smmRelaxObj posPart`. -/
theorem hingeSmmObj_eq_smmRelaxObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    hingeSmmObj X y α β W b = smmRelaxObj posPart X y α β W b := by
  simp only [hingeSmmObj_def, smmRelaxObj_def, Optimization.hingeLoss_def, posPart_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact max_comm 0 _

end HardMarginAndRelaxedModels

/-! ### 1. Raw HL-SMM Formulation (`\eqref{RSMM-1}`) -/

section RawFormulation

/-- Objective function of the raw Heaviside low-rank support matrix machine `\eqref{RSMM-1}`:
$\frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 + \beta \sum_{i=1}^m \ell_{0/1}(1 - y_i(\langle
\mathbf{W}, \mathbf{X}_i \rangle + b))$. -/
noncomputable def rawHlSmmObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 +
    β * ∑ i : Fin m,
      heavisideStep (1 - y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b))

/-- Definitional expansion of `rawHlSmmObj`. -/
theorem rawHlSmmObj_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    rawHlSmmObj X y β W b = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 +
      β * ∑ i : Fin m,
        heavisideStep (1 - y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b)) :=
  rfl

/-- Predicate that `T = (W, b)` is a feasible global minimizer of `\eqref{RSMM-1}` over
$\{\mathbf{W} \mid \mathrm{rank}(\mathbf{W}) \le r\} \times \mathbb{R}$. -/
def IsGlobalMinRSMM1 {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × ℝ) : Prop :=
  T ∈ ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) ∧
    IsMinOn (fun T' ↦ rawHlSmmObj X y β T'.1 T'.2)
      ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) T

/-- Definitional expansion of `IsGlobalMinRSMM1`. -/
theorem isGlobalMinRSMM1_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × ℝ) :
    IsGlobalMinRSMM1 X y r β T ↔
      T ∈ ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) ∧
        IsMinOn (fun T' ↦ rawHlSmmObj X y β T'.1 T'.2)
          ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) T :=
  Iff.rfl

/-- Predicate that `T = (W, b)` is a feasible local minimizer of `\eqref{RSMM-1}` over
$\{\mathbf{W} \mid \mathrm{rank}(\mathbf{W}) \le r\} \times \mathbb{R}$. -/
def IsLocalMinRSMM1 {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × ℝ) : Prop :=
  T ∈ ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) ∧
    IsLocalMinOn (fun T' ↦ rawHlSmmObj X y β T'.1 T'.2)
      ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) T

/-- Definitional expansion of `IsLocalMinRSMM1`. -/
theorem isLocalMinRSMM1_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × ℝ) :
    IsLocalMinRSMM1 X y r β T ↔
      T ∈ ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) ∧
        IsLocalMinOn (fun T' ↦ rawHlSmmObj X y β T'.1 T'.2)
          ({W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)) T :=
  Iff.rfl

/-- Specializing `smmRelaxObj` to $\alpha = 0$ and $\phi = \ell_{0/1}$ recovers `rawHlSmmObj`. -/
theorem smmRelaxObj_zero_heavisideStep_eq_rawHlSmmObj {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    smmRelaxObj heavisideStep X y 0 β W b = rawHlSmmObj X y β W b := by
  simp only [smmRelaxObj_def, zero_mul, add_zero]
  rfl

/-- On the hard-margin feasible set `\eqref{RSMM}`, every margin violation $1 - y_i(\langle
\mathbf{W}, \mathbf{X}_i \rangle + b)$ is nonpositive, so `rawHlSmmObj` reduces to
`rsmmHardMarginObj`. -/
theorem rawHlSmmObj_eq_rsmmHardMarginObj_of_mem_rsmmHardMarginFeasibleSet {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)} (β : ℝ)
    {T : Matrix (Fin p) (Fin q) ℝ × ℝ} (hT : T ∈ rsmmHardMarginFeasibleSet X y r) :
    rawHlSmmObj X y β T.1 T.2 = rsmmHardMarginObj T.1 := by
  rw [mem_rsmmHardMarginFeasibleSet_iff] at hT
  have hzero : ∑ i : Fin m,
      heavisideStep (1 - y i * (Matrix.frobeniusBilin (Fin p) (Fin q) T.1 (X i) + T.2)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ heavisideStep_of_nonpos (sub_nonpos.mpr (hT.1 i))
  simp only [rawHlSmmObj_def, rsmmHardMarginObj_def, hzero, mul_zero, add_zero]

/-- Any hard-margin feasible point whose objective is minimal among all rank-`r` pairs (in
particular, any hard-margin feasible global minimizer of `\eqref{RSMM-1}`) is a global minimizer
of `\eqref{RSMM}`. -/
theorem isGlobalMinRSMM_of_isGlobalMinRSMM1 {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)} (β : ℝ)
    {T : Matrix (Fin p) (Fin q) ℝ × ℝ}
    (hT : T ∈ rsmmHardMarginFeasibleSet X y r) (hmin : IsGlobalMinRSMM1 X y r β T) :
    IsGlobalMinRSMM X y r T := by
  refine ⟨hT, fun T' hT' ↦ ?_⟩
  have hle : rawHlSmmObj X y β T.1 T.2 ≤ rawHlSmmObj X y β T'.1 T'.2 :=
    hmin.2 ⟨(mem_rsmmHardMarginFeasibleSet_iff.mp hT').2, trivial⟩
  rw [rawHlSmmObj_eq_rsmmHardMarginObj_of_mem_rsmmHardMarginFeasibleSet β hT,
    rawHlSmmObj_eq_rsmmHardMarginObj_of_mem_rsmmHardMarginFeasibleSet β hT'] at hle
  exact hle

end RawFormulation

/-! ### 2. Auxiliary-Variable Reformulation (`\eqref{RSMM-2}`) -/

section AuxiliaryFormulation

/-- Label-weighted sample measurement operator
$\mathbf{W} \mapsto (y_1 \langle \mathbf{W}, \mathbf{X}_1 \rangle, \ldots, y_m \langle
\mathbf{W}, \mathbf{X}_m \rangle)^\top$ mapping $p \times q$ real matrices to
`EuclideanSpace ℝ (Fin m)`. -/
def sampleMeasurementOp {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun W := WithLp.toLp 2 (fun i ↦ y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i))
  map_add' W₁ W₂ := by ext i; simp [map_add, mul_add]
  map_smul' c W := by ext i; simp [map_smul, smul_eq_mul, mul_left_comm]

/-- Definitional expansion of `sampleMeasurementOp`. -/
theorem sampleMeasurementOp_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin p) (Fin q) ℝ) :
    sampleMeasurementOp X y W =
      WithLp.toLp 2 (fun i ↦ y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i)) := rfl

@[simp, grind =] theorem sampleMeasurementOp_apply {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    sampleMeasurementOp X y W i = y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) := rfl

/-- Objective function of the auxiliary-variable HL-SMM problem `\eqref{RSMM-2}`:
$\frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 + \beta \|\mathbf{z}_+\|_0$. -/
noncomputable def hlSmmObj2 {p q m : ℕ} (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + β * heavisideLoss z

/-- Definitional expansion of `hlSmmObj2`. -/
theorem hlSmmObj2_def {p q m : ℕ} (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    hlSmmObj2 β W z = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + β * heavisideLoss z := rfl

/-- Feasible set $\{(\mathbf{W}, \mathbf{z}, b) \mid \mathbf{z} = \mathbf{1} -
\mathscr{A}(\mathbf{W}) - b\mathbf{y} \land \mathbf{W} \in \mathcal{R}\}$ of
`\eqref{RSMM-2}`. -/
def rsmm2FeasibleSet {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    Set (Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ) :=
  {(W, z, b) | z = allOnesVec m - sampleMeasurementOp X y W - b • y ∧
    W ∈ rankConstraintSet p q r}

/-- Definitional expansion of `rsmm2FeasibleSet`. -/
theorem rsmm2FeasibleSet_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    rsmm2FeasibleSet X y r =
      {(W, z, b) | z = allOnesVec m - sampleMeasurementOp X y W - b • y ∧
        W ∈ rankConstraintSet p q r} := rfl

@[simp, grind =] theorem mem_rsmm2FeasibleSet_iff {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)} {b : ℝ} :
    (W, z, b) ∈ rsmm2FeasibleSet X y r ↔
      z = allOnesVec m - sampleMeasurementOp X y W - b • y ∧
        W ∈ rankConstraintSet p q r := Iff.rfl

/-- Predicate that `S = (W, z, b)` is a feasible global minimizer of `\eqref{RSMM-2}`. -/
def IsGlobalMinRSMM2 {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ) : Prop :=
  S ∈ rsmm2FeasibleSet X y r ∧
    IsMinOn (fun S' ↦ hlSmmObj2 β S'.1 S'.2.1) (rsmm2FeasibleSet X y r) S

/-- Definitional expansion of `IsGlobalMinRSMM2`. -/
theorem isGlobalMinRSMM2_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ) :
    IsGlobalMinRSMM2 X y r β S ↔
      S ∈ rsmm2FeasibleSet X y r ∧
        IsMinOn (fun S' ↦ hlSmmObj2 β S'.1 S'.2.1) (rsmm2FeasibleSet X y r) S :=
  Iff.rfl

/-- Predicate that `S = (W, z, b)` is a feasible local minimizer of `\eqref{RSMM-2}`. -/
def IsLocalMinRSMM2 {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ) : Prop :=
  S ∈ rsmm2FeasibleSet X y r ∧
    IsLocalMinOn (fun S' ↦ hlSmmObj2 β S'.1 S'.2.1) (rsmm2FeasibleSet X y r) S

/-- Definitional expansion of `IsLocalMinRSMM2`. -/
theorem isLocalMinRSMM2_def {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β : ℝ)
    (S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ) :
    IsLocalMinRSMM2 X y r β S ↔
      S ∈ rsmm2FeasibleSet X y r ∧
        IsLocalMinOn (fun S' ↦ hlSmmObj2 β S'.1 S'.2.1) (rsmm2FeasibleSet X y r) S :=
  Iff.rfl

/-- On the slack constraint $\mathbf{z} = \mathbf{1} - \mathscr{A}(\mathbf{W}) - b\mathbf{y}$,
`hlSmmObj2` coincides identically with `rawHlSmmObj`. -/
theorem hlSmmObj2_eq_rawHlSmmObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    hlSmmObj2 β W (allOnesVec m - sampleMeasurementOp X y W - b • y) =
      rawHlSmmObj X y β W b := by
  simp only [hlSmmObj2_def, rawHlSmmObj_def, heavisideLoss_def, PiLp.sub_apply, PiLp.smul_apply,
    allOnesVec_apply, sampleMeasurementOp_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

private lemma isMinOn_iff_forall {α : Type*} {f : α → ℝ} {s : Set α} {a : α} :
    IsMinOn f s a ↔ ∀ y ∈ s, f a ≤ f y := Iff.rfl

/-- Global minimizer equivalence between `\eqref{RSMM-1}` and `\eqref{RSMM-2}` under the slack
substitution $\mathbf{z} = \mathbf{1} - \mathscr{A}(\mathbf{W}) - b\mathbf{y}$. -/
theorem isGlobalMinRSMM1_iff_isGlobalMinRSMM2 {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    IsGlobalMinRSMM1 X y r β (W, b) ↔
      IsGlobalMinRSMM2 X y r β (W, allOnesVec m - sampleMeasurementOp X y W - b • y, b) := by
  simp only [IsGlobalMinRSMM1, IsGlobalMinRSMM2, isMinOn_iff_forall, mem_rsmm2FeasibleSet_iff,
    mem_prod, mem_ofPred_eq, mem_univ, and_true, Prod.forall]
  constructor
  · rintro ⟨hW, hmin⟩
    refine ⟨⟨trivial, hW⟩, fun W' z' b' ⟨hW'z, hW'⟩ ↦ ?_⟩
    subst hW'z
    have h := hmin W' b' hW'
    linarith [hlSmmObj2_eq_rawHlSmmObj X y β W b, hlSmmObj2_eq_rawHlSmmObj X y β W' b']
  · rintro ⟨⟨_, hW⟩, hmin⟩
    refine ⟨hW, fun W' b' hW' ↦ ?_⟩
    have h := hmin W' (allOnesVec m - sampleMeasurementOp X y W' - b' • y) b' ⟨rfl, hW'⟩
    linarith [hlSmmObj2_eq_rawHlSmmObj X y β W b, hlSmmObj2_eq_rawHlSmmObj X y β W' b']

/-- Local minimizer equivalence between `\eqref{RSMM-1}` and `\eqref{RSMM-2}` under the slack
substitution $\mathbf{z} = \mathbf{1} - \mathscr{A}(\mathbf{W}) - b\mathbf{y}$. -/
theorem isLocalMinRSMM1_iff_isLocalMinRSMM2 {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (r : ℕ) (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    IsLocalMinRSMM1 X y r β (W, b) ↔
      IsLocalMinRSMM2 X y r β (W, allOnesVec m - sampleMeasurementOp X y W - b • y, b) := by
  have hφ_cont : Continuous (fun T : Matrix (Fin p) (Fin q) ℝ × ℝ ↦
      (T.1, allOnesVec m - sampleMeasurementOp X y T.1 - T.2 • y, T.2)) := by
    refine Continuous.prodMk continuous_fst (Continuous.prodMk ?_ continuous_snd)
    have hop : Continuous (sampleMeasurementOp X y) :=
      LinearMap.continuous_of_finiteDimensional (sampleMeasurementOp X y)
    exact (continuous_const.sub (hop.comp continuous_fst)).sub
      (continuous_snd.smul continuous_const)
  have hπ_cont : Continuous
      (fun S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ ↦ (S.1, S.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨⟨rfl, hmem.1⟩, ?_⟩
    have htend : Tendsto
        (fun S : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ ↦ (S.1, S.2.2))
        (𝓝[rsmm2FeasibleSet X y r] (W, allOnesVec m - sampleMeasurementOp X y W - b • y, b))
        (𝓝[{W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)] (W, b)) :=
      hπ_cont.continuousWithinAt.tendsto_nhdsWithin fun _ hS ↦ ⟨hS.2, trivial⟩
    filter_upwards [htend hmin, self_mem_nhdsWithin] with ⟨W', z', b'⟩ hS' ⟨hW'z, _⟩
    subst hW'z
    change rawHlSmmObj X y β W b ≤ rawHlSmmObj X y β W' b' at hS'
    change hlSmmObj2 β W (allOnesVec m - sampleMeasurementOp X y W - b • y) ≤
      hlSmmObj2 β W' (allOnesVec m - sampleMeasurementOp X y W' - b' • y)
    linarith [hlSmmObj2_eq_rawHlSmmObj X y β W b, hlSmmObj2_eq_rawHlSmmObj X y β W' b']
  · rintro ⟨hmem, hmin⟩
    refine ⟨⟨hmem.2, trivial⟩, ?_⟩
    have htend : Tendsto
        (fun T : Matrix (Fin p) (Fin q) ℝ × ℝ ↦
          (T.1, allOnesVec m - sampleMeasurementOp X y T.1 - T.2 • y, T.2))
        (𝓝[{W : Matrix (Fin p) (Fin q) ℝ | W.rank ≤ r} ×ˢ (Set.univ : Set ℝ)] (W, b))
        (𝓝[rsmm2FeasibleSet X y r] (W, allOnesVec m - sampleMeasurementOp X y W - b • y, b)) :=
      hφ_cont.continuousWithinAt.tendsto_nhdsWithin fun _ hT ↦ ⟨rfl, hT.1⟩
    filter_upwards [htend hmin] with ⟨W', b'⟩ hT'
    change hlSmmObj2 β W (allOnesVec m - sampleMeasurementOp X y W - b • y) ≤
      hlSmmObj2 β W' (allOnesVec m - sampleMeasurementOp X y W' - b' • y) at hT'
    change rawHlSmmObj X y β W b ≤ rawHlSmmObj X y β W' b'
    linarith [hlSmmObj2_eq_rawHlSmmObj X y β W b, hlSmmObj2_eq_rawHlSmmObj X y β W' b']

end AuxiliaryFormulation

/-! ### 3. Bias-Absorption Embedding -/

section BiasAbsorption

/-- Augmented weight matrix $\hat{\mathbf{W}} = [\mathbf{W}^\top ~ b\mathbf{e}_j]^\top \in
\mathbb{R}^{(p+1) \times q}$ placing $\mathbf{W}$ in rows `Fin.castSucc i` and $b\mathbf{e}_j^\top$
in row `Fin.last p`. -/
def augmentWeight {p q : ℕ} (j : Fin q) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    Matrix (Fin (p + 1)) (Fin q) ℝ :=
  Fin.lastCases (b • Pi.single j 1) (fun i ↦ W i)

/-- Definitional expansion of `augmentWeight`. -/
theorem augmentWeight_def {p q : ℕ} (j : Fin q) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    augmentWeight j W b = Fin.lastCases (b • Pi.single j 1) (fun i ↦ W i) := rfl

@[simp, grind =] theorem augmentWeight_castSucc {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) (i : Fin p) (c : Fin q) :
    augmentWeight j W b (Fin.castSucc i) c = W i c := by simp [augmentWeight]

@[simp, grind =] theorem augmentWeight_last {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) (c : Fin q) :
    augmentWeight j W b (Fin.last p) c = (b • Pi.single (M := fun _ ↦ ℝ) j 1) c := by
  simp [augmentWeight]

/-- Augmented sample family $\mathbf{A}_i = -y_i [\mathbf{X}_i^\top ~ \mathbf{e}_j]^\top \in
\mathbb{R}^{(p+1) \times q}$ placing $-y_i \mathbf{X}_i$ in rows `Fin.castSucc r` and
$-y_i \mathbf{e}_j^\top$ in row `Fin.last p`. -/
def augmentSample {p q m : ℕ} (j : Fin q) (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : Fin m → Matrix (Fin (p + 1)) (Fin q) ℝ :=
  fun i ↦ Fin.lastCases (-y i • Pi.single j 1) (fun r ↦ (-y i • X i) r)

/-- Definitional expansion of `augmentSample`. -/
theorem augmentSample_def {p q m : ℕ} (j : Fin q) (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    augmentSample j X y i = Fin.lastCases (-y i • Pi.single j 1) (fun r ↦ (-y i • X i) r) := rfl

@[simp, grind =] theorem augmentSample_castSucc {p q m : ℕ} (j : Fin q)
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (r : Fin p) (c : Fin q) :
    augmentSample j X y i (Fin.castSucc r) c = (-y i • X i) r c := by simp [augmentSample]

@[simp, grind =] theorem augmentSample_last {p q m : ℕ} (j : Fin q)
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (c : Fin q) :
    augmentSample j X y i (Fin.last p) c =
      (-y i • Pi.single (M := fun _ ↦ ℝ) j 1) c := by simp [augmentSample]

/-- Fundamental inner-product identity for the bias-absorption embedding:
$\langle \hat{\mathbf{W}}, \mathbf{A}_i \rangle = -y_i(\langle \mathbf{W}, \mathbf{X}_i \rangle
+ b)$. -/
theorem frobeniusBilin_augmentWeight_augmentSample {p q m : ℕ} (j : Fin q)
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) (i : Fin m) :
    Matrix.frobeniusBilin (Fin (p + 1)) (Fin q) (augmentWeight j W b) (augmentSample j X y i) =
      -y i * (Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + b) := by
  simp only [Matrix.frobeniusBilin_apply, Fin.sum_univ_castSucc, augmentWeight_castSucc,
    augmentSample_castSucc, augmentWeight_last, augmentSample_last, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  have hlast : ∑ c : Fin q,
      (b * Pi.single (M := fun _ ↦ ℝ) j 1 c) *
        (-y i * Pi.single (M := fun _ ↦ ℝ) j 1 c) = -y i * b := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro c _ hc; simp [Pi.single_eq_of_ne hc]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hbody : ∑ r : Fin p, ∑ c : Fin q, W r c * (-y i * X i r c) =
      -y i * ∑ r : Fin p, ∑ c : Fin q, W r c * X i r c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hbody, hlast]
  ring

/-- Affine constraint equivalence under bias absorption:
$\mathbf{1} + \mathscr{A}(\hat{\mathbf{W}}) = \mathbf{1} - \mathscr{A}_{\mathrm{samp}}(\mathbf{W})
- b\mathbf{y}$. -/
theorem allOnesVec_add_matrixMeasurementOp_augmentWeight {p q m : ℕ} (j : Fin q)
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    allOnesVec m + matrixMeasurementOp (augmentSample j X y) (augmentWeight j W b) =
      allOnesVec m - sampleMeasurementOp X y W - b • y := by
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, allOnesVec_apply,
    matrixMeasurementOp_apply, sampleMeasurementOp_apply, smul_eq_mul]
  rw [Matrix.frobeniusBilin_symm, frobeniusBilin_augmentWeight_augmentSample]
  ring

/-- Pythagorean Frobenius norm decomposition for the augmented weight matrix:
$\|\hat{\mathbf{W}}\|_{\mathrm{F}}^2 = \|\mathbf{W}\|_{\mathrm{F}}^2 + b^2$. -/
theorem matrixFrobNorm_augmentWeight_sq {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    Matrix.matrixFrobNorm (augmentWeight j W b) ^ 2 = Matrix.matrixFrobNorm W ^ 2 + b ^ 2 := by
  simp only [Matrix.matrixFrobNorm_sq, Fin.sum_univ_castSucc, augmentWeight_castSucc,
    augmentWeight_last, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [sq_abs]
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Zero-bias Frobenius norm preservation: $\|\hat{\mathbf{W}}_0\|_{\mathrm{F}}^2 =
\|\mathbf{W}\|_{\mathrm{F}}^2$. -/
theorem matrixFrobNorm_augmentWeight_zero_sq {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.matrixFrobNorm (augmentWeight j W 0) ^ 2 = Matrix.matrixFrobNorm W ^ 2 := by
  rw [matrixFrobNorm_augmentWeight_sq]; ring

private def embedRowsMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin p) ℝ :=
  Fin.lastCases 0 (fun i ↦ Pi.single i 1)

private lemma embedRowsMatrix_mul_eq_augmentWeight_zero {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    embedRowsMatrix p * W = augmentWeight j W 0 := by
  ext r c
  cases r using Fin.lastCases with
  | last => simp [embedRowsMatrix, Matrix.mul_apply]
  | cast i => simp [embedRowsMatrix, Matrix.mul_apply, Pi.single_apply]

private lemma transpose_embedRowsMatrix_mul_augmentWeight_zero {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) :
    (embedRowsMatrix p)ᵀ * augmentWeight j W 0 = W := by
  ext i c
  simp [embedRowsMatrix, Matrix.mul_apply, Fin.sum_univ_castSucc, Pi.single_apply]

/-- Zero-bias rank preservation: appending a zero row preserves the matrix rank
$\mathrm{rank}(\hat{\mathbf{W}}_0) = \mathrm{rank}(\mathbf{W})$. -/
theorem rank_augmentWeight_zero {p q : ℕ} (j : Fin q) (W : Matrix (Fin p) (Fin q) ℝ) :
    (augmentWeight j W 0).rank = W.rank := by
  apply le_antisymm
  · rw [← embedRowsMatrix_mul_eq_augmentWeight_zero j W]
    exact Matrix.rank_mul_le_right (embedRowsMatrix p) W
  · nth_rw 1 [← transpose_embedRowsMatrix_mul_augmentWeight_zero j W]
    exact Matrix.rank_mul_le_right (embedRowsMatrix p)ᵀ (augmentWeight j W 0)

private lemma augmentWeight_eq_add_rankOne {p q : ℕ} (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    augmentWeight j W b = augmentWeight j W 0 +
      Matrix.of (fun r (_ : Unit) ↦ Pi.single (M := fun _ ↦ ℝ) (Fin.last p) b r) *
        Matrix.of (fun (_ : Unit) c ↦ Pi.single (M := fun _ ↦ ℝ) j 1 c) := by
  ext r c
  cases r using Fin.lastCases with
  | last => simp [Matrix.mul_apply]
  | cast i => simp [Matrix.mul_apply]

/-- Rank bound for bias augmentation: appending a single row increases matrix rank by at most $1$,
i.e., $\mathrm{rank}(\hat{\mathbf{W}}) \le \mathrm{rank}(\mathbf{W}) + 1$. -/
theorem rank_augmentWeight_le {p q : ℕ} (j : Fin q) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    (augmentWeight j W b).rank ≤ W.rank + 1 := by
  rw [augmentWeight_eq_add_rankOne j W b]
  refine (Matrix.rank_add_le _ _).trans ?_
  rw [rank_augmentWeight_zero j W]
  refine Nat.add_le_add_left ?_ W.rank
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height _).trans (by simp))

end BiasAbsorption

/-! ### 4. Augmented HL-SMM Problem (`\eqref{RSMM3}`) -/

section AugmentedFormulation

/-- Objective function of the augmented HL-SMM problem `\eqref{RSMM3}`:
$\frac{1}{2}\|\hat{\mathbf{W}}\|_{\mathrm{F}}^2 + \beta \|\mathbf{z}_+\|_0$. -/
noncomputable def hlSmmObj {p q m : ℕ} (β : ℝ) (W_hat : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W_hat ^ 2 + β * heavisideLoss z

/-- Definitional expansion of `hlSmmObj`. -/
theorem hlSmmObj_def {p q m : ℕ} (β : ℝ) (W_hat : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    hlSmmObj β W_hat z = (1 / 2) * Matrix.matrixFrobNorm W_hat ^ 2 + β * heavisideLoss z := rfl

/-- Predicate that `T = (W_hat, z)` is a feasible global minimizer of `\eqref{RSMM3}` on
`hlSmmFeasibleSet A r`. -/
def IsGlobalMinRSMM3 {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) : Prop :=
  T ∈ hlSmmFeasibleSet A r ∧
    IsMinOn (fun T' ↦ hlSmmObj β T'.1 T'.2) (hlSmmFeasibleSet A r) T

/-- Definitional expansion of `IsGlobalMinRSMM3`. -/
theorem isGlobalMinRSMM3_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) :
    IsGlobalMinRSMM3 A r β T ↔
      T ∈ hlSmmFeasibleSet A r ∧
        IsMinOn (fun T' ↦ hlSmmObj β T'.1 T'.2) (hlSmmFeasibleSet A r) T :=
  Iff.rfl

/-- Predicate that `T = (W_hat, z)` is a feasible local minimizer of `\eqref{RSMM3}` on
`hlSmmFeasibleSet A r`. -/
def IsLocalMinRSMM3 {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) : Prop :=
  T ∈ hlSmmFeasibleSet A r ∧
    IsLocalMinOn (fun T' ↦ hlSmmObj β T'.1 T'.2) (hlSmmFeasibleSet A r) T

/-- Definitional expansion of `IsLocalMinRSMM3`. -/
theorem isLocalMinRSMM3_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (T : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m)) :
    IsLocalMinRSMM3 A r β T ↔
      T ∈ hlSmmFeasibleSet A r ∧
        IsLocalMinOn (fun T' ↦ hlSmmObj β T'.1 T'.2) (hlSmmFeasibleSet A r) T :=
  Iff.rfl

/-- Feasibility transfer from `\eqref{RSMM-2}` to `\eqref{RSMM3}` with rank threshold `r + 1`:
if `(W, z, b)` is feasible for `\eqref{RSMM-2}` with `W.rank ≤ r`, then `(augmentWeight j W b, z)`
belongs to `hlSmmFeasibleSet (augmentSample j X y) (r + 1)`. -/
theorem augment_mem_hlSmmFeasibleSet_of_rank_add_one {p q m r : ℕ} (j : Fin q)
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)} {b : ℝ}
    (hmem : (W, z, b) ∈ rsmm2FeasibleSet X y r) :
    (augmentWeight j W b, z) ∈ hlSmmFeasibleSet (augmentSample j X y) (r + 1) := by
  rcases hmem with ⟨hz, hW⟩
  refine ⟨?_, ?_⟩
  · rw [mem_hlSmmAffineSet_iff, allOnesVec_add_matrixMeasurementOp_augmentWeight, ← hz]
  · rw [mem_rankConstraintSet_iff]
    exact (rank_augmentWeight_le j W b).trans (Nat.add_le_add_right hW 1)

/-- Objective relation under bias absorption:
`hlSmmObj β (augmentWeight j W b) z = hlSmmObj2 β W z + (1 / 2) * b ^ 2`. -/
theorem hlSmmObj_augmentWeight_eq {p q m : ℕ} (β : ℝ) (j : Fin q)
    (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    hlSmmObj β (augmentWeight j W b) z = hlSmmObj2 β W z + (1 / 2) * b ^ 2 := by
  simp only [hlSmmObj_def, hlSmmObj2_def, matrixFrobNorm_augmentWeight_sq]
  ring

end AugmentedFormulation

end Papers.arxiv_2603_00491
