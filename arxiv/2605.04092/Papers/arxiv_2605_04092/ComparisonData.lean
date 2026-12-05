module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Remarks on pairwise
   comparisons, transition amplitudes, and qubit states", arXiv:2605.04092 (v1),
   https://arxiv.org/abs/2605.04092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Pairwise Comparison Matrices and Qubit Transition Data

This module formalizes Section 2 of Jean-Pierre Magnot, *"Remarks on pairwise comparisons,
transition amplitudes, and qubit states"* (`arXiv:2605.04092v1`):

1. **Reciprocal pairwise comparison matrices** (`PairwiseComparisonMatrix N G`, modeling
   $\mathrm{PC}_N(G)$): matrices $U \in M_N(G)$ over a multiplicative group $G$ satisfying
   $u_{ii} = 1$ and $u_{ji} = u_{ij}^{-1}$, specialized to positive real numbers
   $\mathbb{R}_+^\times$ (`MultiplicativePCMatrix`) and the circle group $U(1)$
   (`PhasePCMatrix`), together with multiplicative transitivity (`IsMultiplicativelyTransitive`)
   and its equivalence with unit triangular defects $u_{ij} u_{jk} u_{ki} = 1$.
2. **Pure qubit states** (`QubitVec`, `PureQubitState`): unit vectors $\psi \in \mathbb{C}^2$
   (`QuantumInformation.IsNormalizedState ψ`) and rays $[\psi] \in \mathbb{CP}^1$
   (`rayOfNormalized`), together with the characterization `rayOfNormalized_eq_iff` showing
   that two normalized qubit vectors represent the same pure state if and only if they differ by a
   $U(1)$ phase factor $e^{i\theta}$.
3. **Three levels of pairwise quantum data**: the Gram matrix of transition amplitudes
   `qubitGramMatrix ψ` ($g_{ij} = \langle \psi_i, \psi_j \rangle$), the transition probability
   matrix `transitionProbMatrix ψ` ($p_{ij} = |g_{ij}|^2$), and, for non-orthogonal families
   (`NonOrthogonalFamily ψ`), the $U(1)$-valued reciprocal phase comparison matrix
   `phaseComparisonMatrix hnonorth` ($u_{ij} = g_{ij} / |g_{ij}|$).

## Main declarations

- `Papers.arxiv_2605_04092.PairwiseComparisonMatrix`,
  `Papers.arxiv_2605_04092.MultiplicativePCMatrix`,
  `Papers.arxiv_2605_04092.PhasePCMatrix`,
  `Papers.arxiv_2605_04092.IsMultiplicativelyTransitive`,
  `Papers.arxiv_2605_04092.isMultiplicativelyTransitive_iff_defect_eq_one`.
- `Papers.arxiv_2605_04092.QubitVec`, `Papers.arxiv_2605_04092.PureQubitState`,
  `Papers.arxiv_2605_04092.rayOfNormalized`,
  `Papers.arxiv_2605_04092.rayOfNormalized_eq_iff`,
  `Papers.arxiv_2605_04092.rayOfNormalized_eq_iff_exists_exp`,
  `Papers.arxiv_2605_04092.rayOfNormalized_surjective`.
- `Papers.arxiv_2605_04092.qubitGramMatrix`,
  `Papers.arxiv_2605_04092.qubitGramMatrix_diag`,
  `Papers.arxiv_2605_04092.qubitGramMatrix_isHermitian`,
  `Papers.arxiv_2605_04092.qubitGramMatrix_conj_symm`,
  `Papers.arxiv_2605_04092.qubitGramMatrix_posSemidef`,
  `Papers.arxiv_2605_04092.qubitGramMatrix_rank_le_two`.
- `Papers.arxiv_2605_04092.transitionProbMatrix`,
  `Papers.arxiv_2605_04092.transitionProbMatrix_diag`,
  `Papers.arxiv_2605_04092.transitionProbMatrix_symm`,
  `Papers.arxiv_2605_04092.transitionProbMatrix_nonneg`,
  `Papers.arxiv_2605_04092.transitionProbMatrix_le_one`.
- `Papers.arxiv_2605_04092.NonOrthogonalFamily`,
  `Papers.arxiv_2605_04092.unitPhase`,
  `Papers.arxiv_2605_04092.phaseComparisonMatrix`.

## Source correspondence

- `main21.tex` (`arXiv:2605.04092v1`, Section 2):
  - Section 2.1, multiplicative pairwise comparison matrix and transitivity:
    `PairwiseComparisonMatrix`, `MultiplicativePCMatrix`, `IsMultiplicativelyTransitive`,
    `isMultiplicativelyTransitive_iff_defect_eq_one`.
  - Section 2.1, group-valued reciprocal pairwise comparison matrix $\mathrm{PC}_N(G)$:
    `PairwiseComparisonMatrix`, `PhasePCMatrix`.
  - Section 2.2, pure qubit states $\mathbb{CP}^1$ and phase equivalence:
    `QubitVec`, `PureQubitState`, `rayOfNormalized`, `rayOfNormalized_eq_iff`,
    `rayOfNormalized_eq_iff_exists_exp`, `rayOfNormalized_surjective`.
  - Section 2.3, Gram matrix of transition amplitudes and its four properties:
    `qubitGramMatrix`, `qubitGramMatrix_diag`, `qubitGramMatrix_isHermitian`,
    `qubitGramMatrix_conj_symm`, `qubitGramMatrix_posSemidef`, `qubitGramMatrix_rank_le_two`.
  - Section 2.3, transition probability matrix and bounds:
    `transitionProbMatrix`, `transitionProbMatrix_diag`, `transitionProbMatrix_symm`,
    `transitionProbMatrix_nonneg`, `transitionProbMatrix_le_one`.
  - Section 2.3, phase comparison matrix in $\mathrm{PC}_N(U(1))$ under non-orthogonality:
    `NonOrthogonalFamily`, `unitPhase`, `phaseComparisonMatrix`.
-/

public section

open Complex Matrix QuantumInformation
open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_04092

/-! ### 1. Group-Valued Reciprocal Pairwise Comparison Matrices -/

section PairwiseComparison

/-- A **$G$-valued reciprocal pairwise comparison matrix** of order $N$, modeling an element of
$\mathrm{PC}_N(G)$: a matrix $U = (u_{ij})_{1 \le i,j \le N}$ with entries in a multiplicative
group $G$ satisfying $u_{ii} = 1$ and $u_{ji} = u_{ij}^{-1}$ for all $i, j$. -/
@[ext]
structure PairwiseComparisonMatrix (N : ℕ) (G : Type*) [Group G] where
  /-- The underlying $N \times N$ matrix of $G$-valued comparison ratios. -/
  entries : Matrix (Fin N) (Fin N) G
  /-- Unit diagonal condition $u_{ii} = 1$. -/
  diag_one : ∀ i : Fin N, entries i i = 1
  /-- Reciprocity condition $u_{ji} = u_{ij}^{-1}$. -/
  recip : ∀ i j : Fin N, entries j i = (entries i j)⁻¹

variable {N : ℕ} {G : Type*} [Group G]

/-- Coercion of a reciprocal pairwise comparison matrix to its entry function. -/
instance instCoeFunPairwiseComparisonMatrix :
    CoeFun (PairwiseComparisonMatrix N G) (fun _ ↦ Fin N → Fin N → G) where
  coe U := U.entries

/-- Diagonal entries of a reciprocal pairwise comparison matrix equal $1$. -/
@[simp, grind =]
lemma PairwiseComparisonMatrix.apply_self (U : PairwiseComparisonMatrix N G) (i : Fin N) :
    U i i = 1 :=
  U.diag_one i

/-- Reciprocity of off-diagonal entries: $u_{ji} = u_{ij}^{-1}$. -/
lemma PairwiseComparisonMatrix.apply_symm (U : PairwiseComparisonMatrix N G) (i j : Fin N) :
    U j i = (U i j)⁻¹ :=
  U.recip i j

/-- Product of reciprocal entries $u_{ij} u_{ji} = 1$. -/
@[simp]
lemma PairwiseComparisonMatrix.mul_symm (U : PairwiseComparisonMatrix N G) (i j : Fin N) :
    U i j * U j i = 1 := by
  rw [U.apply_symm i j, mul_inv_cancel]

/-- Product of reciprocal entries $u_{ji} u_{ij} = 1$. -/
lemma PairwiseComparisonMatrix.symm_mul (U : PairwiseComparisonMatrix N G) (i j : Fin N) :
    U j i * U i j = 1 := by
  rw [U.apply_symm i j, inv_mul_cancel]

/-- Classical multiplicative pairwise comparison matrices of order $N$ with entries in
$\mathbb{R}_+^\times$ (`NNRealˣ`). -/
abbrev MultiplicativePCMatrix (N : ℕ) : Type :=
  PairwiseComparisonMatrix N NNRealˣ

/-- Phase-valued reciprocal pairwise comparison matrices of order $N$ with entries in
$U(1)$ (`Circle`), modeling $\mathrm{PC}_N(U(1))$. -/
abbrev PhasePCMatrix (N : ℕ) : Type :=
  PairwiseComparisonMatrix N Circle

/-- A reciprocal pairwise comparison matrix $U \in \mathrm{PC}_N(G)$ is
**multiplicatively transitive** (coherent) if $u_{ij} u_{jk} = u_{ik}$ for all $i, j, k$. -/
@[expose] def IsMultiplicativelyTransitive (U : PairwiseComparisonMatrix N G) : Prop :=
  ∀ i j k : Fin N, U i j * U j k = U i k

/-- Equivalence characterization of `IsMultiplicativelyTransitive`. -/
@[simp, grind =]
lemma isMultiplicativelyTransitive_iff (U : PairwiseComparisonMatrix N G) :
    IsMultiplicativelyTransitive U ↔ ∀ i j k : Fin N, U i j * U j k = U i k := Iff.rfl

/-- Multiplicative transitivity holds if and only if every triangular defect $u_{ij} u_{jk} u_{ki}$
equals $1$. -/
theorem isMultiplicativelyTransitive_iff_defect_eq_one (U : PairwiseComparisonMatrix N G) :
    IsMultiplicativelyTransitive U ↔ ∀ i j k : Fin N, U i j * U j k * U k i = 1 := by
  refine ⟨fun h i j k ↦ ?_, fun h i j k ↦ ?_⟩
  · rw [h i j k, U.mul_symm]
  · have h1 := h i j k
    rw [U.apply_symm i k] at h1
    exact mul_inv_eq_one.mp h1

end PairwiseComparison

/-! ### 2. Pure Qubit States and Phase Equivalence -/

/-- The single-qubit Hilbert space $\mathbb{C}^2$ equipped with the standard Hermitian inner
product. -/
abbrev QubitVec : Type :=
  EuclideanSpace ℂ (Fin 2)

/-- The space of pure qubit states $\mathbb{CP}^1$, realized as the complex projectivization of
$\mathbb{C}^2$. -/
abbrev PureQubitState : Type :=
  ℙ ℂ QubitVec

/-- The pure qubit ray $[\psi] \in \mathbb{CP}^1$ determined by a normalized state vector
$\psi \in \mathbb{C}^2$ ($\|\psi\| = 1$). -/
noncomputable def rayOfNormalized (ψ : QubitVec) (hψ : IsNormalizedState ψ) : PureQubitState :=
  Projectivization.mk ℂ ψ hψ.ne_zero

/-- Definitional unfolding of `rayOfNormalized`. -/
theorem rayOfNormalized_def (ψ : QubitVec) (hψ : IsNormalizedState ψ) :
    rayOfNormalized ψ hψ = Projectivization.mk ℂ ψ hψ.ne_zero := by rfl

/-- Two normalized qubit vectors $\psi, \phi \in \mathbb{C}^2$ represent the same pure qubit state
in $\mathbb{CP}^1$ if and only if $\phi = u \cdot \psi$ for some phase factor $u \in U(1)$. -/
theorem rayOfNormalized_eq_iff {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    rayOfNormalized ψ hψ = rayOfNormalized φ hφ ↔ ∃ u : Circle, φ = (u : ℂ) • ψ := by
  rw [rayOfNormalized_def, rayOfNormalized_def, eq_comm,
    Projectivization.mk_eq_mk_iff ℂ φ ψ hφ.ne_zero hψ.ne_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hnorm : ‖(a : ℂ)‖ = 1 := by
      have h1 : ‖(a : ℂ) • ψ‖ = ‖φ‖ := congrArg norm ha
      rw [norm_smul, hψ.norm_eq_one, hφ.norm_eq_one, mul_one] at h1
      exact h1
    refine ⟨⟨(a : ℂ), mem_sphere_zero_iff_norm.mpr hnorm⟩, ha.symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨Units.mk0 (u : ℂ) u.coe_ne_zero, hu.symm⟩

/-- Two normalized qubit vectors $\psi, \phi \in \mathbb{C}^2$ represent the same pure qubit state
if and only if $\phi = e^{i\theta} \psi$ for some real phase angle $\theta \in \mathbb{R}$. -/
theorem rayOfNormalized_eq_iff_exists_exp {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    rayOfNormalized ψ hψ = rayOfNormalized φ hφ ↔
      ∃ θ : ℝ, φ = Complex.exp ((θ : ℂ) * Complex.I) • ψ := by
  rw [rayOfNormalized_eq_iff hψ hφ]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
    refine ⟨θ, ?_⟩
    rw [← hθ, Circle.coe_exp]
  · rintro ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, by rw [Circle.coe_exp]⟩

/-- Every pure qubit state in $\mathbb{CP}^1$ admits a normalized representative
$\psi \in \mathbb{C}^2$ with $\|\psi\| = 1$. -/
theorem rayOfNormalized_surjective (x : PureQubitState) :
    ∃ (ψ : QubitVec) (hψ : IsNormalizedState ψ), rayOfNormalized ψ hψ = x := by
  let v := x.rep
  have hv : v ≠ 0 := x.rep_ne_zero
  let ψ : QubitVec := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hnorm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hψ : IsNormalizedState ψ := (isNormalizedState_iff ψ).mpr hnorm
  refine ⟨ψ, hψ, ?_⟩
  rw [rayOfNormalized_def, ← x.mk_rep, Projectivization.mk_eq_mk_iff ℂ ψ v hψ.ne_zero hv]
  exact ⟨Units.mk0 ((‖v‖⁻¹ : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))), rfl⟩

/-! ### 3. Gram Matrix, Transition Probabilities, and Phase Comparisons -/

section QubitFamily

variable {N : ℕ}

/-- The **Gram matrix** $G = (g_{ij})_{1 \le i,j \le N} \in M_N(\mathbb{C})$ of transition
amplitudes $g_{ij} = \langle \psi_i, \psi_j \rangle$ of a family of qubit vectors. -/
noncomputable def qubitGramMatrix (ψ : Fin N → QubitVec) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.gram ℂ ψ

/-- Entrywise evaluation of `qubitGramMatrix`: $g_{ij} = \langle \psi_i, \psi_j \rangle$. -/
@[simp, grind =]
lemma qubitGramMatrix_apply (ψ : Fin N → QubitVec) (i j : Fin N) :
    qubitGramMatrix ψ i j = ⟪ψ i, ψ j⟫_ℂ := by rfl

/-- For normalized qubit vectors, every diagonal entry of the Gram matrix equals $1$. -/
theorem qubitGramMatrix_diag {ψ : Fin N → QubitVec}
    (hψ : ∀ i : Fin N, IsNormalizedState (ψ i)) (i : Fin N) :
    qubitGramMatrix ψ i i = 1 := by
  rw [qubitGramMatrix_apply, (hψ i).inner_self_eq_one]

/-- The Gram matrix of a qubit family is Hermitian: $g_{ji} = \overline{g_{ij}}$. -/
theorem qubitGramMatrix_isHermitian (ψ : Fin N → QubitVec) :
    (qubitGramMatrix ψ).IsHermitian :=
  Matrix.isHermitian_gram ℂ ψ

/-- Entrywise conjugate symmetry of the Gram matrix: $g_{ji} = \overline{g_{ij}}$. -/
theorem qubitGramMatrix_conj_symm (ψ : Fin N → QubitVec) (i j : Fin N) :
    qubitGramMatrix ψ j i = conj (qubitGramMatrix ψ i j) := by
  rw [qubitGramMatrix_apply, qubitGramMatrix_apply, inner_conj_symm]

/-- The Gram matrix of a qubit family is positive semidefinite. -/
theorem qubitGramMatrix_posSemidef (ψ : Fin N → QubitVec) :
    (qubitGramMatrix ψ).PosSemidef :=
  Matrix.posSemidef_gram ℂ ψ

/-- Because the vectors $\psi_1, \dots, \psi_N$ lie in $\mathbb{C}^2$, their Gram matrix has rank
at most $2$. -/
theorem qubitGramMatrix_rank_le_two (ψ : Fin N → QubitVec) :
    (qubitGramMatrix ψ).rank ≤ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hgram : qubitGramMatrix ψ =
      (Matrix.of fun (a : Fin 2) (j : Fin N) ↦ b.repr (ψ j) a)ᴴ *
        Matrix.of fun (a : Fin 2) (j : Fin N) ↦ b.repr (ψ j) a :=
    Matrix.gram_eq_conjTranspose_mul b ψ
  rw [hgram]
  calc
    ((Matrix.of fun (a : Fin 2) (j : Fin N) ↦ b.repr (ψ j) a)ᴴ *
        Matrix.of fun (a : Fin 2) (j : Fin N) ↦ b.repr (ψ j) a).rank
      ≤ (Matrix.of fun (a : Fin 2) (j : Fin N) ↦ b.repr (ψ j) a).rank :=
      Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_height _
    _ = 2 := Fintype.card_fin 2

/-- The **transition probability matrix** $P = (p_{ij})_{1 \le i,j \le N} \in M_N(\mathbb{R})$
with $p_{ij} = |g_{ij}|^2 = |\langle \psi_i, \psi_j \rangle|^2$. -/
noncomputable def transitionProbMatrix (ψ : Fin N → QubitVec) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2

/-- Entrywise evaluation of `transitionProbMatrix`:
$p_{ij} = \|\langle \psi_i, \psi_j \rangle\|^2$. -/
@[simp, grind =]
lemma transitionProbMatrix_apply (ψ : Fin N → QubitVec) (i j : Fin N) :
    transitionProbMatrix ψ i j = ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2 := by rfl

/-- Diagonal transition probabilities equal $1$ for normalized states: $p_{ii} = 1$. -/
theorem transitionProbMatrix_diag {ψ : Fin N → QubitVec}
    (hψ : ∀ i : Fin N, IsNormalizedState (ψ i)) (i : Fin N) :
    transitionProbMatrix ψ i i = 1 := by
  rw [transitionProbMatrix_apply, (hψ i).inner_self_eq_one, norm_one, one_pow]

/-- Symmetry of transition probabilities: $p_{ij} = p_{ji}$. -/
theorem transitionProbMatrix_symm (ψ : Fin N → QubitVec) (i j : Fin N) :
    transitionProbMatrix ψ i j = transitionProbMatrix ψ j i := by
  simp only [transitionProbMatrix_apply]
  rw [← inner_conj_symm, RCLike.norm_conj]

/-- Nonnegativity of transition probabilities: $0 \le p_{ij}$. -/
theorem transitionProbMatrix_nonneg (ψ : Fin N → QubitVec) (i j : Fin N) :
    0 ≤ transitionProbMatrix ψ i j :=
  sq_nonneg _

/-- Upper bound on transition probabilities for normalized states: $p_{ij} \le 1$. -/
theorem transitionProbMatrix_le_one {ψ : Fin N → QubitVec}
    (hψ : ∀ i : Fin N, IsNormalizedState (ψ i)) (i j : Fin N) :
    transitionProbMatrix ψ i j ≤ 1 := by
  rw [transitionProbMatrix_apply]
  have hcs : ‖⟪ψ i, ψ j⟫_ℂ‖ ≤ ‖ψ i‖ * ‖ψ j‖ := norm_inner_le_norm _ _
  rw [(hψ i).norm_eq_one, (hψ j).norm_eq_one, mul_one] at hcs
  nlinarith [norm_nonneg (⟪ψ i, ψ j⟫_ℂ)]

/-- A family $(\psi_i)_{1 \le i \le N}$ of qubit vectors is **non-orthogonal** if all pairwise
transition amplitudes are nonzero: $\langle \psi_i, \psi_j \rangle \ne 0$ for all $i, j$. -/
@[expose] def NonOrthogonalFamily (ψ : Fin N → QubitVec) : Prop :=
  ∀ i j : Fin N, ⟪ψ i, ψ j⟫_ℂ ≠ 0

/-- Equivalence characterization of `NonOrthogonalFamily`. -/
@[simp, grind =]
lemma nonOrthogonalFamily_iff (ψ : Fin N → QubitVec) :
    NonOrthogonalFamily ψ ↔ ∀ i j : Fin N, ⟪ψ i, ψ j⟫_ℂ ≠ 0 := Iff.rfl

/-- The normalized phase $z / \|z\| \in U(1)$ (`Circle`) of a nonzero complex number $z \ne 0$. -/
noncomputable def unitPhase (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / (‖z‖ : ℂ)
  property := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])

/-- Coercion of `unitPhase z hz` to $\mathbb{C}$ equals $z / \|z\|$. -/
@[simp, norm_cast]
lemma coe_unitPhase (z : ℂ) (hz : z ≠ 0) :
    ((unitPhase z hz : Circle) : ℂ) = z / (‖z‖ : ℂ) := by rfl

/-- The unit phase of $1 \in \mathbb{C}$ is $1 \in U(1)$. -/
@[simp]
lemma unitPhase_one : unitPhase (1 : ℂ) one_ne_zero = 1 := by
  ext
  simp

/-- Conjugating a nonzero complex number inverts its unit phase in $U(1)$. -/
@[simp]
lemma unitPhase_conj (z : ℂ) (hz : z ≠ 0) :
    unitPhase (conj z) (star_ne_zero.mpr hz) = (unitPhase z hz)⁻¹ := by
  ext
  rw [Circle.coe_inv_eq_conj, coe_unitPhase, coe_unitPhase, RCLike.norm_conj, map_div₀,
    Complex.conj_ofReal]

/-- Multiplying a nonzero complex number by a strictly positive real scalar leaves its unit phase
unchanged. -/
lemma unitPhase_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    unitPhase ((r : ℂ) * z) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz) =
      unitPhase z hz := by
  ext
  simp only [coe_unitPhase, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [mul_div_mul_left _ _ hrC]

/-- Multiplying a nonzero complex number by an element $u \in U(1)$ multiplies its unit phase by
$u$. -/
lemma unitPhase_circle_mul (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    unitPhase ((u : ℂ) * z) (mul_ne_zero u.coe_ne_zero hz) = u * unitPhase z hz := by
  ext
  simp only [coe_unitPhase, norm_mul, Circle.norm_coe, one_mul, Circle.coe_mul]
  ring

/-- The **phase comparison matrix** $U = (u_{ij})_{1 \le i,j \le N} \in \mathrm{PC}_N(U(1))$
associated with a non-orthogonal family of qubit states, defined by
$u_{ij} = \langle \psi_i, \psi_j \rangle / |\langle \psi_i, \psi_j \rangle|$. -/
noncomputable def phaseComparisonMatrix {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) : PhasePCMatrix N where
  entries := Matrix.of fun i j ↦ unitPhase ⟪ψ i, ψ j⟫_ℂ (hnonorth i j)
  diag_one i := by
    simp only [Matrix.of_apply]
    ext
    have hself : ⟪ψ i, ψ i⟫_ℂ = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    have hnorm_ne : ‖ψ i‖ ≠ 0 := by
      intro h0
      apply hnonorth i i
      rw [hself, h0]
      simp
    simp only [coe_unitPhase, hself, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Circle.coe_one]
    have hsq_ne : (((‖ψ i‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_ne)
    exact div_self hsq_ne
  recip i j := by
    simp only [Matrix.of_apply]
    have hconj : ⟪ψ j, ψ i⟫_ℂ = conj ⟪ψ i, ψ j⟫_ℂ := (inner_conj_symm _ _).symm
    have hunit : unitPhase ⟪ψ j, ψ i⟫_ℂ (hnonorth j i) =
        unitPhase (conj ⟪ψ i, ψ j⟫_ℂ) (star_ne_zero.mpr (hnonorth i j)) := by
      congr 1
    rw [hunit, unitPhase_conj]

/-- Entrywise evaluation of `phaseComparisonMatrix`. -/
@[simp, grind =]
lemma phaseComparisonMatrix_apply {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j : Fin N) :
    phaseComparisonMatrix hnonorth i j = unitPhase ⟪ψ i, ψ j⟫_ℂ (hnonorth i j) := by rfl

end QubitFamily

end Papers.arxiv_2605_04092
