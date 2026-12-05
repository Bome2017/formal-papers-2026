module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for QLS Query-Complexity Lower Bounds

Core mathematical definitions and simulation bridges for Section 2 (`sec:preliminaries`) of
Mori, Kikuchi, Benedetti, and Rosenkranz, *"Sparsity-dependent Complexity Lower Bound of Quantum
Linear System Solvers"* (`arXiv:2601.16697`).

## Main definitions

* `Papers.arxiv_2601_16697.matrixConditionNumber`: spectral condition number
  `κ(A) = ‖A‖ · ‖A⁻¹‖` under the Euclidean (`ℓ²`) operator norm.
* `Papers.arxiv_2601_16697.IsSparse`: row and column sparsity bound `s`.
* `Papers.arxiv_2601_16697.qlsTargetState`: normalized solution state
  `|x⟩ = A⁻¹|b⟩ / ‖A⁻¹|b⟩‖` (Problem 1, `prob:QLS`, Eq. `eq:QLS_x`).
* `Papers.arxiv_2601_16697.IsSparsePosOracle`, `sparsePosOracle`, `sparseValOracle`,
  `sparseOracleStep`, `SparseMatrixAlg`, `SolvesQLS`: quantum sparse-matrix oracle access
  `𝒫_A = (𝒫_A^pos, 𝒫_A^val)` (Definition 1, `def:A_oracle`) and `T`-query QLS algorithms.
* `Papers.arxiv_2601_16697.IsProjector`, `SolvesBooleanDensity`, `QuantumQuerySolvesWithBias`,
  `boundedQuantumQueryComplexity`, `unboundedQuantumQueryComplexity`: bounded- and
  unbounded-error quantum query complexity of partial Boolean functions (Problem 2,
  `def:boolean_problem`).
* `Papers.arxiv_2601_16697.parityFun`, `orPromise`, `partialOrFun`, `parityOrPromise`,
  `parityOrFun`: the `PARITY_n`, partial `OR_m`, and `PARITY_n ∘ OR_m` problems.
* `Papers.arxiv_2601_16697.parityBitOracle`, `parityOrBitOracle`: bit-query oracles
  `𝒪_X^{(1)}` and `𝒪_X^{(2)}` (Eqs. `eq:access_parity` and `eq:access_party_or`).

## Main results

* `Papers.arxiv_2601_16697.exists_measureProb_eq_of_reduced_projector`: diagonalizes
  any projective measurement on a reduced density matrix of a `T`-query quantum algorithm into a
  computational-basis measurement of a `T`-query algorithm with identical acceptance probabilities.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Spectral condition number, sparsity, and Problem 1 (`prob:QLS`) -/

/-- Spectral condition number `κ(A) := ‖A‖ · ‖A⁻¹‖` under the Euclidean `ℓ²` operator norm
(Problem 1, `prob:QLS`). -/
noncomputable def matrixConditionNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

/-- The spectral condition number is nonnegative. -/
theorem matrixConditionNumber_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : 0 ≤ matrixConditionNumber A :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Upper bound on the spectral condition number from norm bounds on `A` and `A⁻¹`. -/
theorem matrixConditionNumber_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c₁ c₂ : ℝ} (h₁ : ‖A‖ ≤ c₁) (h₂ : ‖A⁻¹‖ ≤ c₂) :
    matrixConditionNumber A ≤ c₁ * c₂ :=
  mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

/-- A complex matrix `A` is `s`-sparse if every row and every column has at most `s` nonzero
entries (Problem 1, `prob:QLS`). -/
def IsSparse {ι : Type*} (s : ℕ) (A : Matrix ι ι ℂ) : Prop :=
  (∀ i, ∃ S : Finset ι, S.card ≤ s ∧ ∀ j, A i j ≠ 0 → j ∈ S) ∧
  (∀ j, ∃ S : Finset ι, S.card ≤ s ∧ ∀ i, A i j ≠ 0 → i ∈ S)

/-- Characterization of `IsSparse` via filtered cardinality bounds. -/
theorem isSparse_iff_card {ι : Type*} [Fintype ι] {s : ℕ}
    {A : Matrix ι ι ℂ} :
    IsSparse s A ↔
      (∀ i, #{j : ι | A i j ≠ 0} ≤ s) ∧ (∀ j, #{i : ι | A i j ≠ 0} ≤ s) := by
  classical
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨S, hSc, hS⟩ := hrow i
      exact (card_le_card fun j hj => hS j (mem_filter.mp hj).2).trans hSc
    · obtain ⟨S, hSc, hS⟩ := hcol j
      exact (card_le_card fun i hi => hS i (mem_filter.mp hi).2).trans hSc
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun i => ⟨univ.filter fun j => A i j ≠ 0, hrow i,
        fun j hj => mem_filter.mpr ⟨mem_univ _, hj⟩⟩,
      fun j => ⟨univ.filter fun i => A i j ≠ 0, hcol j,
        fun i hi => mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩

/-- Monotonicity of matrix sparsity in the sparsity bound `s`. -/
theorem IsSparse.mono {ι : Type*} {s₁ s₂ : ℕ} {A : Matrix ι ι ℂ}
    (h : IsSparse s₁ A) (hs : s₁ ≤ s₂) : IsSparse s₂ A :=
  ⟨fun i => let ⟨S, hSc, hS⟩ := h.1 i; ⟨S, hSc.trans hs, hS⟩,
   fun j => let ⟨S, hSc, hS⟩ := h.2 j; ⟨S, hSc.trans hs, hS⟩⟩

/-- Action of a complex matrix on a Euclidean vector `EuclideanSpace ℂ ι`. -/
noncomputable def applyMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A v

/-- Coordinate formula for `applyMat A v`. -/
@[simp] theorem applyMat_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    (applyMat A v).ofLp i = (A *ᵥ v.ofLp) i := by
  change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)) i = _
  rw [Matrix.ofLp_toEuclideanCLM]

/-- Multiplicativity of `applyMat`. -/
theorem applyMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyMat (A * B) v = applyMat A (applyMat B v) := by
  simp [applyMat, map_mul]

/-- Identity matrix acts as identity under `applyMat`. -/
@[simp] theorem applyMat_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : applyMat (1 : Matrix ι ι ℂ) v = v := by
  simp [applyMat]

/-- Operator-norm upper bound from vector-norm inequalities. -/
theorem l2_opNorm_le_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℂ ι, ‖applyMat A v‖ ≤ c * ‖v‖) :
    ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) A]
  exact ContinuousLinearMap.opNorm_le_bound _ hc h

/-- If `‖applyMat A v‖ ≥ c * ‖v‖` for `c > 0`, then `A` is invertible and `‖A⁻¹‖ ≤ c⁻¹`. -/
theorem isUnit_det_and_l2_opNorm_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace ℂ ι, c * ‖v‖ ≤ ‖applyMat A v‖) :
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hinj : Function.Injective A.mulVecLin := by
    intro u w huw
    have hsub : A *ᵥ (u - w) = 0 := by
      change A.mulVecLin (u - w) = 0
      rw [map_sub, huw, sub_self]
    have hv : applyMat A (WithLp.toLp 2 (u - w)) = 0 := by
      ext i
      simpa [applyMat_ofLp] using congrFun hsub i
    have hle := h (WithLp.toLp 2 (u - w))
    rw [hv, norm_zero] at hle
    have hzero : ‖(WithLp.toLp 2 (u - w) : EuclideanSpace ℂ ι)‖ = 0 :=
      le_antisymm (by nlinarith) (norm_nonneg _)
    have hvec : (WithLp.toLp 2 (u - w) : EuclideanSpace ℂ ι) = 0 := norm_eq_zero.mp hzero
    funext i
    have hi := congrFun (congrArg WithLp.ofLp hvec) i
    simpa [sub_eq_zero] using hi
  have hdet : IsUnit A.det := by
    let e := LinearEquiv.ofBijective A.mulVecLin
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hmul : A.det * LinearMap.det e.symm.toLinearMap = 1 := by
      have h1 : A.det = LinearMap.det A.mulVecLin := (LinearMap.det_toLin' A).symm
      rw [h1, ← LinearMap.det_comp]
      have hcomp : A.mulVecLin.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun v => e.apply_symm_apply v
      rw [hcomp, LinearMap.det_id]
    exact isUnit_iff_exists_inv.mpr ⟨LinearMap.det e.symm.toLinearMap, hmul⟩
  refine ⟨hdet, l2_opNorm_le_of_mulVec (inv_nonneg.mpr hc.le) fun v => ?_⟩
  have hinv : applyMat A (applyMat A⁻¹ v) = v := by
    rw [← applyMat_mul, Matrix.mul_nonsing_inv A hdet, applyMat_one]
  have hv := h (applyMat A⁻¹ v)
  rw [hinv] at hv
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- Unnormalized linear-system solution `A⁻¹ |b⟩` (Problem 1, `prob:QLS`). -/
noncomputable def qlsRawSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  applyMat A⁻¹ b

/-- For an invertible matrix `A` and nonzero vector `b`, `A⁻¹ |b⟩ ≠ 0`. -/
theorem qlsRawSolution_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b : EuclideanSpace ℂ ι} (hb : b ≠ 0) :
    qlsRawSolution A b ≠ 0 := by
  intro hzero
  have h1 : applyMat A (qlsRawSolution A b) = b := by
    rw [qlsRawSolution, ← applyMat_mul, Matrix.mul_nonsing_inv A hA, applyMat_one]
  rw [hzero, applyMat, map_zero] at h1
  exact hb h1.symm

/-- Normalized target quantum state `|x⟩ = A⁻¹|b⟩ / ‖A⁻¹|b⟩‖` (Problem 1, `prob:QLS`,
Eq. `eq:QLS_x`). -/
noncomputable def qlsTargetState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖qlsRawSolution A b‖⁻¹ : ℝ) : ℂ) • qlsRawSolution A b

/-- The target QLS solution state has unit norm whenever `A` is invertible and `‖b‖ = 1`. -/
theorem norm_qlsTargetState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    ‖qlsTargetState A b‖ = 1 := by
  have hne : qlsRawSolution A b ≠ 0 := qlsRawSolution_ne_zero hA (by
    intro h0; rw [h0, norm_zero] at hb; norm_num at hb)
  have hpos : 0 < ‖qlsRawSolution A b‖ := norm_pos_iff.mpr hne
  rw [qlsTargetState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- If `A v = c • b` with `c ≠ 0` and `A` invertible, then `qlsTargetState A b` is the
normalization of `v` up to the phase of `c⁻¹`. -/
theorem qlsRawSolution_eq_of_applyMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b v : EuclideanSpace ℂ ι}
    (hv : applyMat A v = b) : qlsRawSolution A b = v := by
  rw [qlsRawSolution, ← hv, ← applyMat_mul, Matrix.nonsing_inv_mul A hA, applyMat_one]

/-- If `A v = b` and `A` is invertible, then `qlsTargetState A b = ‖v‖⁻¹ • v`. -/
theorem qlsTargetState_eq_of_applyMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A.det) {b v : EuclideanSpace ℂ ι}
    (hv : applyMat A v = b) :
    qlsTargetState A b = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  rw [qlsTargetState, qlsRawSolution_eq_of_applyMat hA hv]

/-! ### Sparse-matrix oracle model (Definition 1, `def:A_oracle`) -/

/-- Specification of a valid `s`-sparse position oracle `pos : Fin N → Fin s → Fin N` for `A`:
for every row `i`, every column `j` with `A i j ≠ 0` appears as `pos i ν` for some `ν : Fin s`
(Definition 1, `def:A_oracle`). -/
def IsSparsePosOracle {N : ℕ} (s : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (pos : Fin N → Fin s → Fin N) : Prop :=
  ∀ i j : Fin N, A i j ≠ 0 → ∃ ν : Fin s, pos i ν = j

/-- Characterization of `IsSparsePosOracle`. -/
theorem isSparsePosOracle_iff {N s : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {pos : Fin N → Fin s → Fin N} :
    IsSparsePosOracle s A pos ↔ ∀ i j : Fin N, A i j ≠ 0 → ∃ ν : Fin s, pos i ν = j :=
  Iff.rfl

/-- Modular addition on `Fin N` (totalized without `[NeZero N]`). -/
def finAddMod {N : ℕ} (a b : Fin N) : Fin N :=
  ⟨(a.val + b.val) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0))⟩

/-- Modular subtraction on `Fin N` (inverse to `finAddMod`). -/
def finSubMod {N : ℕ} (a b : Fin N) : Fin N :=
  ⟨(a.val + (N - b.val)) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0))⟩

/-- Value formula for `finAddMod`. -/
@[simp] theorem finAddMod_val {N : ℕ} (a b : Fin N) :
    (finAddMod a b).val = (a.val + b.val) % N := by
  rw [finAddMod]

/-- Value formula for `finSubMod`. -/
@[simp] theorem finSubMod_val {N : ℕ} (a b : Fin N) :
    (finSubMod a b).val = (a.val + (N - b.val)) % N := by
  rw [finSubMod]

/-- `finSubMod` is a left inverse to `finAddMod`. -/
theorem finSubMod_finAddMod {N : ℕ} (a b : Fin N) : finSubMod (finAddMod a b) b = a := by
  ext
  simp only [finSubMod, finAddMod]
  have h1 : ((a.val + b.val) % N + (N - b.val)) % N = (a.val + b.val + (N - b.val)) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show a.val + b.val + (N - b.val) = a.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt a.isLt]

/-- `finSubMod` is a right inverse to `finAddMod`. -/
theorem finAddMod_finSubMod {N : ℕ} (a b : Fin N) : finAddMod (finSubMod a b) b = a := by
  ext
  simp only [finSubMod, finAddMod]
  have h1 : ((a.val + (N - b.val)) % N + b.val) % N = (a.val + (N - b.val) + b.val) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show a.val + (N - b.val) + b.val = a.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt a.isLt]

/-- Left identity for `finAddMod` when `0 < N`. -/
theorem finAddMod_zero_left {N : ℕ} (hN : 0 < N) (a : Fin N) :
    finAddMod ⟨0, hN⟩ a = a := by
  ext
  simp [finAddMod, Nat.mod_eq_of_lt a.isLt]

/-- Basis permutation of the sparse position oracle `𝒫_A^pos` (Eq. `def:A_oracle`):
`|i, ν, j⟩ ↦ |i, ν, j + pos i ν mod N⟩`. -/
def sparsePosPerm {N s : ℕ} (pos : Fin N → Fin s → Fin N) :
    Equiv.Perm (Fin N × Fin s × Fin N) where
  toFun | (i, ν, j) => (i, ν, finAddMod j (pos i ν))
  invFun | (i, ν, j) => (i, ν, finSubMod j (pos i ν))
  left_inv | (i, ν, j) => by simp [finSubMod_finAddMod]
  right_inv | (i, ν, j) => by simp [finAddMod_finSubMod]

/-- Basis permutation of the sparse value oracle `𝒫_A^val` (Eq. `def:A_oracle`):
`|i, j, z⟩ ↦ |i, j, z ⊕ enc (A i j)⟩`. -/
def sparseValPerm {N b : ℕ} (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    Equiv.Perm (Fin N × Fin N × BitString b) where
  toFun := fun (i, j, z) => (i, j, fun k => z k ^^ enc (A i j) k)
  invFun := fun (i, j, z) => (i, j, fun k => z k ^^ enc (A i j) k)
  left_inv := fun (i, j, z) => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k; simp
  right_inv := fun (i, j, z) => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k; simp

/-- Operation selector tag allowing a sparse-matrix query step to invoke `𝒫_A^pos`,
`(𝒫_A^pos)†`, `𝒫_A^val`, or identity (including in quantum superposition). -/
inductive OracleOp where
  /-- Query the position oracle `𝒫_A^pos`. -/
  | pos
  /-- Query the inverse position oracle `(𝒫_A^pos)†`. -/
  | posInv
  /-- Query the value oracle `𝒫_A^val`. -/
  | val
  /-- Identity (no oracle call). -/
  | noop
  deriving DecidableEq

/-- Explicit equivalence `OracleOp ≃ Fin 4`. -/
def oracleOpEquivFin4 : OracleOp ≃ Fin 4 where
  toFun
    | .pos => 0
    | .posInv => 1
    | .val => 2
    | .noop => 3
  invFun
    | ⟨0, _⟩ => .pos
    | ⟨1, _⟩ => .posInv
    | ⟨2, _⟩ => .val
    | ⟨3, _⟩ => .noop
  left_inv
    | .pos => rfl
    | .posInv => rfl
    | .val => rfl
    | .noop => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

/-- `Fintype` instance for `OracleOp`. -/
instance : Fintype OracleOp := Fintype.ofEquiv (Fin 4) oracleOpEquivFin4.symm

/-- Auxiliary registers of a sparse-matrix quantum query algorithm alongside the solution register
`Fin N`: operation selector, column index, sparsity slot, value bit-string, and workspace `W`. -/
abbrev SparseAux (N s b : ℕ) (W : Type*) :=
  OracleOp × Fin N × Fin s × BitString b × W

/-- Full Hilbert space of a sparse-matrix quantum query algorithm: solution/row register `Fin N`
paired with `SparseAux N s b W`. -/
abbrev SparseState (N s b : ℕ) (W : Type*) :=
  EuclideanSpace ℂ (Fin N × SparseAux N s b W)

/-- Basis permutation implementing one superposed sparse-matrix oracle step `𝒫_A = (𝒫_A^pos,
𝒫_A^val)` (Definition 1, `def:A_oracle`). -/
def sparseOraclePerm {N s b : ℕ} {W : Type*}
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    Equiv.Perm (Fin N × SparseAux N s b W) where
  toFun := fun (i, op, j, ν, z, w) =>
    match op with
    | .pos => (i, .pos, finAddMod j (pos i ν), ν, z, w)
    | .posInv => (i, .posInv, finSubMod j (pos i ν), ν, z, w)
    | .val => (i, .val, j, ν, fun k => z k ^^ enc (A i j) k, w)
    | .noop => (i, .noop, j, ν, z, w)
  invFun := fun (i, op, j, ν, z, w) =>
    match op with
    | .pos => (i, .pos, finSubMod j (pos i ν), ν, z, w)
    | .posInv => (i, .posInv, finAddMod j (pos i ν), ν, z, w)
    | .val => (i, .val, j, ν, fun k => z k ^^ enc (A i j) k, w)
    | .noop => (i, .noop, j, ν, z, w)
  left_inv := fun (i, op, j, ν, z, w) => by
    cases op <;> simp [finSubMod_finAddMod, finAddMod_finSubMod]
  right_inv := fun (i, op, j, ν, z, w) => by
    cases op <;> simp [finSubMod_finAddMod, finAddMod_finSubMod]

/-- Inverse action of `sparseOraclePerm` on `.val` basis states. -/
@[simp] theorem sparseOraclePerm_symm_val {N s b : ℕ} {W : Type*}
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (ν : Fin s) (z : BitString b) (w : W) :
    (sparseOraclePerm pos enc A).symm (i, .val, j, ν, z, w) =
      (i, .val, j, ν, fun k => z k ^^ enc (A i j) k, w) := by
  rw [sparseOraclePerm]; rfl

/-- Inverse action of `sparseOraclePerm` on `.pos` basis states. -/
@[simp] theorem sparseOraclePerm_symm_pos {N s b : ℕ} {W : Type*}
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (ν : Fin s) (z : BitString b) (w : W) :
    (sparseOraclePerm pos enc A).symm (i, .pos, j, ν, z, w) =
      (i, .pos, finSubMod j (pos i ν), ν, z, w) := by
  rw [sparseOraclePerm]; rfl

/-- Inverse action of `sparseOraclePerm` on `.posInv` basis states. -/
@[simp] theorem sparseOraclePerm_symm_posInv {N s b : ℕ} {W : Type*}
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (ν : Fin s) (z : BitString b) (w : W) :
    (sparseOraclePerm pos enc A).symm (i, .posInv, j, ν, z, w) =
      (i, .posInv, finAddMod j (pos i ν), ν, z, w) := by
  rw [sparseOraclePerm]; rfl

/-- Inverse action of `sparseOraclePerm` on `.noop` basis states. -/
@[simp] theorem sparseOraclePerm_symm_noop {N s b : ℕ} {W : Type*}
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (ν : Fin s) (z : BitString b) (w : W) :
    (sparseOraclePerm pos enc A).symm (i, .noop, j, ν, z, w) =
      (i, .noop, j, ν, z, w) := by
  rw [sparseOraclePerm]; rfl

/-- Unitary sparse-matrix oracle operator `𝒫_A` on `SparseState N s b W`. -/
noncomputable def sparseOracleStep {N s b : ℕ} {W : Type*} [Fintype W]
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    SparseState N s b W ≃ₗᵢ[ℂ] SparseState N s b W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sparseOraclePerm pos enc A)

/-- Coordinate evaluation of `sparseOracleStep`. -/
@[simp] theorem sparseOracleStep_apply {N s b : ℕ} {W : Type*} [Fintype W]
    (pos : Fin N → Fin s → Fin N) (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ)
    (ψ : SparseState N s b W) (p : Fin N × SparseAux N s b W) :
    (sparseOracleStep pos enc A ψ).ofLp p =
      ψ.ofLp ((sparseOraclePerm pos enc A).symm p) := by
  rw [sparseOracleStep, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- A `T`-query quantum algorithm with sparse-matrix oracle access `𝒫_A` to an `N × N`
`s`-sparse matrix with `b`-bit entry encoding and finite workspace `W`. -/
@[ext] structure SparseMatrixAlg (N s b : ℕ) (W : Type*) [Fintype W] where
  /-- Number of oracle queries to `𝒫_A`. -/
  queries : ℕ
  /-- Input-independent unit initial state. -/
  init : SparseState N s b W
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Input-independent linear isometries applied before and after each oracle call. -/
  step : ℕ → SparseState N s b W →ₗᵢ[ℂ] SparseState N s b W

/-- State of a sparse-matrix query algorithm after `t` queries to `𝒫_A`. -/
noncomputable def runSparseAlgSteps {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → SparseState N s b W
  | 0 => alg.step 0 alg.init
  | t + 1 => alg.step (t + 1) (sparseOracleStep pos enc A (runSparseAlgSteps alg pos enc A t))

/-- Initial step of `runSparseAlgSteps`. -/
@[simp] theorem runSparseAlgSteps_zero {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    runSparseAlgSteps alg pos enc A 0 = alg.step 0 alg.init := by
  rw [runSparseAlgSteps]

/-- Inductive step of `runSparseAlgSteps`. -/
@[simp] theorem runSparseAlgSteps_succ {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) (t : ℕ) :
    runSparseAlgSteps alg pos enc A (t + 1) =
      alg.step (t + 1) (sparseOracleStep pos enc A (runSparseAlgSteps alg pos enc A t)) := by
  rw [runSparseAlgSteps]

/-- Final output state of a sparse-matrix query algorithm after all `alg.queries` queries. -/
noncomputable def runSparseAlg {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    SparseState N s b W :=
  runSparseAlgSteps alg pos enc A alg.queries

/-- Relation between `runSparseAlg` and `runSparseAlgSteps`. -/
theorem runSparseAlg_eq_steps {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    runSparseAlg alg pos enc A = runSparseAlgSteps alg pos enc A alg.queries := by
  rw [runSparseAlg]

/-- Sparse-matrix query algorithms preserve vector norms at every step. -/
theorem norm_runSparseAlgSteps {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) (t : ℕ) :
    ‖runSparseAlgSteps alg pos enc A t‖ = 1 := by
  induction t with
  | zero => rw [runSparseAlgSteps, LinearIsometry.norm_map, alg.norm_init]
  | succ t ih => rw [runSparseAlgSteps, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- The final state of a sparse-matrix query algorithm has unit norm. -/
theorem norm_runSparseAlg {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (pos : Fin N → Fin s → Fin N)
    (enc : ℂ → BitString b) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖runSparseAlg alg pos enc A‖ = 1 :=
  norm_runSparseAlgSteps alg pos enc A alg.queries

/-- Product (tensor) vector `|ψ⟩ ⊗ |φ⟩` in `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorVec {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * φ.ofLp p.2

/-- Coordinate formula for `tensorVec`. -/
@[simp] theorem tensorVec_ofLp {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ)
    (i : ι) (k : κ) : (tensorVec ψ φ).ofLp (i, k) = ψ.ofLp i * φ.ofLp k := by
  rw [tensorVec, WithLp.ofLp_toLp]

/-- Norm of a product vector `‖|ψ⟩ ⊗ |φ⟩‖ = ‖ψ‖ · ‖φ‖`. -/
theorem norm_tensorVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    ‖tensorVec ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorVec ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [tensorVec_ofLp, norm_mul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- A sparse-matrix algorithm `alg` solves Problem 1 (`prob:QLS`) on `(A, pos, b_vec)` to error `ε`
if its output state approximates `|x⟩ ⊗ |w⟩` within `ℓ²`-distance `ε` for some unit ancilla
state `|w⟩` (which covers exact pure output `|x̃⟩ ⊗ |0⟩` as well as global phase and arbitrary
disentangled auxiliary garbage). -/
def SolvesQLSInstance {N s b : ℕ} {W : Type*} [Fintype W]
    (alg : SparseMatrixAlg N s b W) (enc : ℂ → BitString b)
    (A : Matrix (Fin N) (Fin N) ℂ) (pos : Fin N → Fin s → Fin N)
    (b_vec : EuclideanSpace ℂ (Fin N)) (ε : ℝ) : Prop :=
  ∃ w : EuclideanSpace ℂ (SparseAux N s b W), ‖w‖ = 1 ∧
    ‖runSparseAlg alg pos enc A - tensorVec (qlsTargetState A b_vec) w‖ ≤ ε

/-- Characterization of `SolvesQLSInstance`. -/
theorem solvesQLSInstance_iff {N s b : ℕ} {W : Type*} [Fintype W]
    {alg : SparseMatrixAlg N s b W} {enc : ℂ → BitString b}
    {A : Matrix (Fin N) (Fin N) ℂ} {pos : Fin N → Fin s → Fin N}
    {b_vec : EuclideanSpace ℂ (Fin N)} {ε : ℝ} :
    SolvesQLSInstance alg enc A pos b_vec ε ↔
      ∃ w : EuclideanSpace ℂ (SparseAux N s b W), ‖w‖ = 1 ∧
        ‖runSparseAlg alg pos enc A - tensorVec (qlsTargetState A b_vec) w‖ ≤ ε :=
  Iff.rfl

/-- A sparse-matrix algorithm `alg` solves the QLS problem (Problem 1, `prob:QLS`) for parameters
`(N, s, κ, b_vec, ε)` over an entry domain `ValSet : Set ℂ` if it solves every invertible
`s`-sparse matrix `A` with entries in `ValSet`, condition number `κ(A) ≤ κ`, and every valid
`s`-sparse position oracle `pos`. -/
def SolvesQLS {N s b : ℕ} {W : Type*} [Fintype W] (ValSet : Set ℂ)
    (alg : SparseMatrixAlg N s b W) (enc : ℂ → BitString b)
    (κ : ℝ) (b_vec : EuclideanSpace ℂ (Fin N)) (ε : ℝ) : Prop :=
  ∀ (A : Matrix (Fin N) (Fin N) ℂ) (pos : Fin N → Fin s → Fin N),
    IsUnit A.det → IsSparse s A → IsSparsePosOracle s A pos →
    (∀ i j, A i j ∈ ValSet) →
    matrixConditionNumber A ≤ κ →
    SolvesQLSInstance alg enc A pos b_vec ε

/-- Characterization of `SolvesQLS`. -/
theorem solvesQLS_iff {N s b : ℕ} {W : Type*} [Fintype W] {ValSet : Set ℂ}
    {alg : SparseMatrixAlg N s b W} {enc : ℂ → BitString b}
    {κ : ℝ} {b_vec : EuclideanSpace ℂ (Fin N)} {ε : ℝ} :
    SolvesQLS ValSet alg enc κ b_vec ε ↔
      ∀ (A : Matrix (Fin N) (Fin N) ℂ) (pos : Fin N → Fin s → Fin N),
        IsUnit A.det → IsSparse s A → IsSparsePosOracle s A pos →
        (∀ i j, A i j ∈ ValSet) → matrixConditionNumber A ≤ κ →
        SolvesQLSInstance alg enc A pos b_vec ε :=
  Iff.rfl

/-! ### Bounded/unbounded-error quantum Boolean problems (Problem 2, `def:boolean_problem`) -/

/-- An orthogonal projection operator `proj` (`proj† = proj` and `proj² = proj`). -/
def IsProjector {ι : Type*} [Fintype ι] (proj : Matrix ι ι ℂ) : Prop :=
  proj.IsHermitian ∧ proj * proj = proj

/-- Characterization of `IsProjector`. -/
theorem isProjector_iff {ι : Type*} [Fintype ι] {proj : Matrix ι ι ℂ} :
    IsProjector proj ↔ proj.IsHermitian ∧ proj * proj = proj :=
  Iff.rfl

/-- A family of density matrices `ρ` and orthogonal projector `proj` solve a partial Boolean
function `(P, f)` with bias `ε > 0` (Problem 2, `def:boolean_problem`, Eqs.
`eq:unbounded_parity_even` and `eq:unbounded_parity_odd`). -/
def SolvesBooleanDensity {N : ℕ} {ι : Type*} [Fintype ι]
    (P : BitString N → Prop) (f : BitString N → Bool)
    (ρ : BitString N → Matrix ι ι ℂ) (proj : Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ IsProjector proj ∧
    (∀ x, P x → IsDensityMatrix (ρ x)) ∧
    (∀ x, P x → f x = true → (1 / 2 : ℝ) + ε ≤ ((ρ x) * proj).trace.re) ∧
    (∀ x, P x → f x = false → ((ρ x) * proj).trace.re ≤ (1 / 2 : ℝ) - ε)

/-- Characterization of `SolvesBooleanDensity`. -/
theorem solvesBooleanDensity_iff {N : ℕ} {ι : Type*} [Fintype ι]
    {P : BitString N → Prop} {f : BitString N → Bool}
    {ρ : BitString N → Matrix ι ι ℂ} {proj : Matrix ι ι ℂ} {ε : ℝ} :
    SolvesBooleanDensity P f ρ proj ε ↔
      0 < ε ∧ IsProjector proj ∧
        (∀ x, P x → IsDensityMatrix (ρ x)) ∧
        (∀ x, P x → f x = true → (1 / 2 : ℝ) + ε ≤ ((ρ x) * proj).trace.re) ∧
        (∀ x, P x → f x = false → ((ρ x) * proj).trace.re ≤ (1 / 2 : ℝ) - ε) :=
  Iff.rfl

/-- A `T`-query quantum algorithm (in `Cslib.Quantum.run`) produces a reduced density matrix `ρ(x)`
on system `O` (tracing out an environment `E`) that solves `(P, f)` with bias `ε` under
projective measurement `proj` (Problem 2, `def:boolean_problem`). -/
def QuantumQuerySolvesWithBias {N : ℕ} (P : BitString N → Prop) (f : BitString N → Bool)
    (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (W O E : Type) (_ : Fintype W) (_ : Fintype O) (_ : Fintype E) (_ : DecidableEq O)
    (e : Fin N × Bool × W ≃ O × E)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (proj : Matrix O O ℂ),
    ‖ψ₀‖ = 1 ∧
    SolvesBooleanDensity P f
      (fun x => partialTraceRight
        (pureState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (run U ψ₀ x T))))
      proj ε

/-- Characterization of `QuantumQuerySolvesWithBias`. -/
theorem quantumQuerySolvesWithBias_iff {N : ℕ} {P : BitString N → Prop} {f : BitString N → Bool}
    {T : ℕ} {ε : ℝ} :
    QuantumQuerySolvesWithBias P f T ε ↔
      ∃ (W O E : Type) (_ : Fintype W) (_ : Fintype O) (_ : Fintype E) (_ : DecidableEq O)
        (e : Fin N × Bool × W ≃ O × E)
        (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (proj : Matrix O O ℂ),
        ‖ψ₀‖ = 1 ∧
        SolvesBooleanDensity P f
          (fun x => partialTraceRight
            (pureState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (run U ψ₀ x T))))
          proj ε :=
  Iff.rfl

/-- Unbounded-error quantum query complexity `UQ(P, f)` (Problem 2, `def:boolean_problem`):
minimum query count `T` for which some bias `ε > 0` achieves Eqs. `eq:unbounded_parity_even`
and `eq:unbounded_parity_odd`. -/
noncomputable def unboundedQuantumQueryComplexity {N : ℕ}
    (P : BitString N → Prop) (f : BitString N → Bool) : ℕ :=
  sInf {T : ℕ | ∃ ε : ℝ, QuantumQuerySolvesWithBias P f T ε}

/-- Upper bound on `unboundedQuantumQueryComplexity` from an explicit algorithm. -/
theorem unboundedQuantumQueryComplexity_le {N : ℕ} {P : BitString N → Prop}
    {f : BitString N → Bool} {T : ℕ} {ε : ℝ} (h : QuantumQuerySolvesWithBias P f T ε) :
    unboundedQuantumQueryComplexity P f ≤ T :=
  Nat.sInf_le ⟨ε, h⟩

/-- Lower bound on `unboundedQuantumQueryComplexity` when the witness set is nonempty. -/
theorem le_unboundedQuantumQueryComplexity {N : ℕ} {P : BitString N → Prop}
    {f : BitString N → Bool} {c : ℕ}
    (hne : ∃ T ε, QuantumQuerySolvesWithBias P f T ε)
    (hlb : ∀ T ε, QuantumQuerySolvesWithBias P f T ε → c ≤ T) :
    c ≤ unboundedQuantumQueryComplexity P f :=
  le_csInf (let ⟨T, ε, h⟩ := hne; ⟨T, ε, h⟩) fun T ⟨ε, h⟩ => hlb T ε h

/-- Bounded-error quantum query complexity `Q_ε(P, f)` at bias `ε > 0` (Problem 2,
`def:boolean_problem`; standard error `1/3` corresponds to `ε = 1/6`). -/
noncomputable def boundedQuantumQueryComplexity {N : ℕ}
    (P : BitString N → Prop) (f : BitString N → Bool) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | QuantumQuerySolvesWithBias P f T ε}

/-- Upper bound on `boundedQuantumQueryComplexity` from an explicit algorithm. -/
theorem boundedQuantumQueryComplexity_le {N : ℕ} {P : BitString N → Prop}
    {f : BitString N → Bool} {T : ℕ} {ε : ℝ} (h : QuantumQuerySolvesWithBias P f T ε) :
    boundedQuantumQueryComplexity P f ε ≤ T :=
  Nat.sInf_le h

/-- Lower bound on `boundedQuantumQueryComplexity` when the witness set is nonempty. -/
theorem le_boundedQuantumQueryComplexity {N : ℕ} {P : BitString N → Prop}
    {f : BitString N → Bool} {ε : ℝ} {c : ℕ}
    (hne : ∃ T, QuantumQuerySolvesWithBias P f T ε)
    (hlb : ∀ T, QuantumQuerySolvesWithBias P f T ε → c ≤ T) :
    c ≤ boundedQuantumQueryComplexity P f ε :=
  le_csInf hne hlb

/-- A computational-basis `T`-query algorithm solving `(P, f)` with bias `ε > 0` immediately
satisfies `QuantumQuerySolvesWithBias P f T ε` (taking `O = Fin N × Bool × W`, `E = Unit`, and
diagonal projector onto `S`). -/
theorem quantumQuerySolvesWithBias_of_measureProb {N : ℕ} {W : Type} [Fintype W]
    {P : BitString N → Prop} {f : BitString N → Bool} {T : ℕ} {ε : ℝ}
    (hε : 0 < ε) (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (S : Finset (Fin N × Bool × W))
    (h1 : ∀ x, P x → f x = true → (1 / 2 : ℝ) + ε ≤ measureProb (run U ψ₀ x T) S)
    (h0 : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S ≤ (1 / 2 : ℝ) - ε) :
    QuantumQuerySolvesWithBias P f T ε := by
  classical
  let e : Fin N × Bool × W ≃ (Fin N × Bool × W) × Unit := (Equiv.prodPUnit _).symm
  let proj : Matrix (Fin N × Bool × W) (Fin N × Bool × W) ℂ :=
    Matrix.diagonal fun p => if p ∈ S then (1 : ℂ) else 0
  have hproj_herm : proj.IsHermitian := by
    ext p q
    simp only [proj, conjTranspose_apply, diagonal_apply]
    by_cases h : p = q
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hproj_idem : proj * proj = proj := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext p; split_ifs <;> simp
  have htrace (x : BitString N) :
      ((partialTraceRight
        (pureState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (run U ψ₀ x T)))) * proj).trace.re =
        measureProb (run U ψ₀ x T) S := by
    simp only [trace, diag_apply, Matrix.mul_apply, partialTraceRight_apply, pureState_apply,
      Fintype.sum_unique, proj, diagonal_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e,
      Equiv.symm_symm, Equiv.prodPUnit_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, measureProb]
    rw [Complex.re_sum]
    simp only [apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re, sum_ite_mem, univ_inter]
  refine ⟨W, Fin N × Bool × W, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    e, U, ψ₀, proj, hψ₀, hε, ⟨hproj_herm, hproj_idem⟩, fun x _ => ?_, fun x hx hf => ?_,
    fun x hx hf => ?_⟩
  · exact (isDensityMatrix_pureState (by
      rw [LinearIsometryEquiv.norm_map, norm_run, hψ₀])).partialTraceRight
  · rw [htrace]; exact h1 x hx hf
  · rw [htrace]; exact h0 x hx hf

/-- **Diagonalization bridge**: any `T`-query algorithm producing a reduced density matrix and
measuring an arbitrary orthogonal projector `proj` can be converted into a `T`-query algorithm on
the same workspace with a computational-basis acceptance set `S` having the exact same
acceptance probability on every input `x`. -/
theorem exists_measureProb_eq_of_reduced_projector {N : ℕ} {W O E : Type*}
    [Fintype W] [Fintype O] [Fintype E]
    (e : Fin N × Bool × W ≃ O × E)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (T : ℕ)
    {proj : Matrix O O ℂ} (hproj : IsProjector proj) :
    ∃ (U' : ℕ → State N W →ₗᵢ[ℂ] State N W) (S : Finset (Fin N × Bool × W)),
      ∀ x : BitString N,
        measureProb (run U' ψ₀ x T) S =
          ((partialTraceRight
            (pureState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (run U ψ₀ x T)))) *
            proj).trace.re :=
  by
  classical
  -- Diagonalize `proj` using its orthonormal eigenbasis unitary `V`.
  let V : Matrix O O ℂ := hproj.1.eigenvectorUnitary
  have hV_mem : V ∈ unitaryGroup O ℂ := hproj.1.eigenvectorUnitary.2
  have hVhV : Vᴴ * V = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hVVh : V * Vᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_mem)
  have hdiag : Vᴴ * proj * V = Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) := by
    simpa [V, star_eq_conjTranspose, Function.comp_def] using
      hproj.1.conjStarAlgAut_star_eigenvectorUnitary
  have hproj_eq : proj = V * Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) * Vᴴ := by
    calc proj = (V * Vᴴ) * proj * (V * Vᴴ) := by rw [hVVh, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * proj * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) * Vᴴ := by rw [hdiag]
  -- Eigenvalues of an idempotent Hermitian matrix lie in `{0, 1}`.
  have heig_bool : ∀ o : O, hproj.1.eigenvalues o = 0 ∨ hproj.1.eigenvalues o = 1 := by
    intro o
    have hsq : Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) *
        Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) =
        Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) := by
      calc _ = (Vᴴ * proj * V) * (Vᴴ * proj * V) := by rw [hdiag]
        _ = Vᴴ * proj * (V * Vᴴ) * proj * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (proj * proj) * V := by rw [hVVh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * proj * V := by rw [hproj.2]
        _ = _ := hdiag
    have ho := congrFun (congrFun hsq o) o
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at ho
    have hreal : hproj.1.eigenvalues o * hproj.1.eigenvalues o = hproj.1.eigenvalues o := by
      exact_mod_cast ho
    have hfac : hproj.1.eigenvalues o * (hproj.1.eigenvalues o - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  -- Build the linear isometry `R` on `State N W` applying `Vᴴ ⊗ I_E` in `O × E` coordinates.
  let eIso : State N W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (O × E) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let rotMat : Matrix (O × E) (O × E) ℂ := Vᴴ ⊗ₖ (1 : Matrix E E ℂ)
  have hrot_unit : rotMatᴴ * rotMat = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      ← mul_kronecker_mul, hVVh, Matrix.one_mul, one_kronecker_one]
  let rotLI : EuclideanSpace ℂ (O × E) →ₗᵢ[ℂ] EuclideanSpace ℂ (O × E) :=
    { toLinearMap := (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat).toLinearMap
      norm_map' := fun ψ => by
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ]
          change (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat ψ)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat ψ)).re = (inner ℂ ψ ψ).re
          have hinner : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat ψ)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat ψ) = inner ℂ ψ ψ := by
            rw [PiLp.inner_apply, PiLp.inner_apply]
            simp only [RCLike.inner_apply', Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
            calc ∑ a, (starRingEnd ℂ) (∑ b, rotMat a b * ψ.ofLp b) *
                    (∑ c, rotMat a c * ψ.ofLp c)
                = ∑ a, ∑ b, ∑ c, ((starRingEnd ℂ) (rotMat a b) * rotMat a c) *
                    ((starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp c) := by
                    refine sum_congr rfl fun a _ => ?_
                    rw [map_sum, sum_mul]
                    refine sum_congr rfl fun b _ => ?_
                    rw [mul_sum]
                    refine sum_congr rfl fun c _ => ?_
                    rw [map_mul]; ring
              _ = ∑ b, ∑ c, (∑ a, (rotMatᴴ b a) * rotMat a c) *
                    ((starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp c) := by
                    rw [sum_comm]
                    refine sum_congr rfl fun b _ => ?_
                    rw [sum_comm]
                    refine sum_congr rfl fun c _ => ?_
                    rw [sum_mul]
                    refine sum_congr rfl fun a _ => ?_
                    simp [conjTranspose_apply]
              _ = ∑ b, ∑ c, (1 : Matrix (O × E) (O × E) ℂ) b c *
                    ((starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp c) := by
                    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
                    rw [← Matrix.mul_apply, hrot_unit]
              _ = ∑ b, (starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp b := by
                    refine sum_congr rfl fun b _ => ?_
                    simp [Matrix.one_apply]
          rw [hinner]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let R : State N W →ₗᵢ[ℂ] State N W :=
    eIso.symm.toLinearIsometry.comp (rotLI.comp eIso.toLinearIsometry)
  let U' : ℕ → State N W →ₗᵢ[ℂ] State N W := fun t => if t = T then R.comp (U T) else U t
  let S : Finset (Fin N × Bool × W) := univ.filter fun p => hproj.1.eigenvalues (e p).1 = 1
  -- Show `run U' ψ₀ x t = run U ψ₀ x t` for `t < T`, hence `run U' ψ₀ x T = R (run U ψ₀ x T)`.
  have hrun_T (x : BitString N) : run U' ψ₀ x T = R (run U ψ₀ x T) := by
    cases T with
    | zero => simp [run, U']
    | succ T =>
      have hprev : run U' ψ₀ x T = run U ψ₀ x T := by
        have hlt : ∀ t ≤ T, run U' ψ₀ x t = run U ψ₀ x t := by
          intro t ht
          induction t with
          | zero => simp [run, U']
          | succ t ih =>
            simp only [run, U', show t + 1 ≠ T + 1 by omega, ↓reduceIte, ih (by omega)]
        exact hlt T le_rfl
      simp only [run, U', ↓reduceIte, LinearIsometry.coe_comp, Function.comp_apply, hprev]
  refine ⟨U', S, fun x => ?_⟩
  set φ : EuclideanSpace ℂ (O × E) := eIso (run U ψ₀ x T)
  have hrot_phi : eIso (run U' ψ₀ x T) = rotLI φ := by
    rw [hrun_T]
    simp [R, φ]
  -- Compute LHS: `measureProb (run U' ψ₀ x T) S` in `O × E` coordinates.
  have hlhs : measureProb (run U' ψ₀ x T) S =
      ∑ o : O, hproj.1.eigenvalues o * ∑ r : E, ‖(rotLI φ).ofLp (o, r)‖ ^ 2 := by
    have h1 : measureProb (run U' ψ₀ x T) S =
        ∑ p : Fin N × Bool × W,
          (if hproj.1.eigenvalues (e p).1 = 1 then
            ‖(eIso (run U' ψ₀ x T)).ofLp (e p)‖ ^ 2 else 0) :=
      by
      rw [measureProb, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [eIso]
    rw [h1, hrot_phi]
    have h2 := Fintype.sum_equiv e
      (fun p => if hproj.1.eigenvalues (e p).1 = 1 then ‖(rotLI φ).ofLp (e p)‖ ^ 2 else 0)
      (fun q : O × E => if hproj.1.eigenvalues q.1 = 1 then ‖(rotLI φ).ofLp q‖ ^ 2 else 0)
      (fun _ => rfl)
    rw [h2, Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => ?_
    rcases heig_bool o with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Compute RHS: `((partialTraceRight (pureState φ)) * proj).trace.re`.
  have hrot_coord (o : O) (r : E) :
      (rotLI φ).ofLp (o, r) = ∑ o' : O, Vᴴ o o' * φ.ofLp (o', r) := by
    change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) rotMat φ)) (o, r) = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun o' _ => ?_
    simp [rotMat, Matrix.one_apply]
  have hrhs_c : ((partialTraceRight (pureState φ)) * proj).trace =
      ((∑ o : O, hproj.1.eigenvalues o * ∑ r : E, ‖(rotLI φ).ofLp (o, r)‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hproj_eq]
    have hcyc : ((partialTraceRight (pureState φ)) *
        (V * Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ)) * Vᴴ)).trace =
        ((Vᴴ * partialTraceRight (pureState φ) * V) *
          Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ))).trace := by
      calc _ = (Vᴴ * (partialTraceRight (pureState φ) *
              (V * Matrix.diagonal (fun o => (hproj.1.eigenvalues o : ℂ))))).trace := by
            rw [← Matrix.mul_assoc, ← Matrix.trace_mul_comm Vᴴ]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
    push_cast
    refine sum_congr rfl fun o _ => ?_
    rw [mul_comm]
    congr 1
    simp only [partialTraceRight_apply, pureState_apply]
    calc ∑ o₁ : O, (∑ o₂ : O, Vᴴ o o₂ * ∑ r : E, φ.ofLp (o₂, r) * star (φ.ofLp (o₁, r))) *
            V o₁ o
        = ∑ r : E, (∑ o₂ : O, Vᴴ o o₂ * φ.ofLp (o₂, r)) *
            (∑ o₁ : O, star (Vᴴ o o₁ * φ.ofLp (o₁, r))) := by
            simp only [mul_sum, sum_mul]
            calc ∑ o₁, ∑ o₂, ∑ r, Vᴴ o o₂ * (φ.ofLp (o₂, r) * star (φ.ofLp (o₁, r))) * V o₁ o
                = ∑ r, ∑ o₂, ∑ o₁,
                    Vᴴ o o₂ * (φ.ofLp (o₂, r) * star (φ.ofLp (o₁, r))) * V o₁ o := by
                    conv_lhs => enter [2, o₁]; rw [sum_comm]
                    rw [sum_comm]
                    refine sum_congr rfl fun r _ => ?_
                    rw [sum_comm]
              _ = ∑ r, ∑ o₂, ∑ o₁, (Vᴴ o o₂ * φ.ofLp (o₂, r)) *
                    star (Vᴴ o o₁ * φ.ofLp (o₁, r)) := by
                    refine sum_congr rfl fun r _ => sum_congr rfl fun o₂ _ =>
                      sum_congr rfl fun o₁ _ => ?_
                    simp [conjTranspose_apply, star_mul]
                    ring
              _ = _ := by
                    refine sum_congr rfl fun r _ => sum_comm
      _ = ∑ r : E, ((‖(rotLI φ).ofLp (o, r)‖ : ℝ) : ℂ) ^ 2 := by
            refine sum_congr rfl fun r _ => ?_
            rw [← star_sum, ← hrot_coord, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
            push_cast
            rfl
  rw [hlhs, hrhs_c, Complex.ofReal_re]

/-- Corollary of `exists_measureProb_eq_of_reduced_projector`: any witness of
`QuantumQuerySolvesWithBias P f T ε` yields a computational-basis `T`-query algorithm solving
`(P, f)` with the same bias `ε`. -/
theorem exists_measureProb_of_quantumQuerySolvesWithBias {N : ℕ}
    {P : BitString N → Prop} {f : BitString N → Bool} {T : ℕ} {ε : ℝ}
    (h : QuantumQuerySolvesWithBias P f T ε) :
    ∃ (W : Type) (_ : Fintype W) (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧ 0 < ε ∧
      (∀ x, P x → f x = true → (1 / 2 : ℝ) + ε ≤ measureProb (run U ψ₀ x T) S) ∧
      (∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S ≤ (1 / 2 : ℝ) - ε) := by
  obtain ⟨W, O, E, hW, hO, hE, hDecO, e, U, ψ₀, proj, hψ₀, hε, hproj, _, h1, h0⟩ := h
  obtain ⟨U', S, hEq⟩ := exists_measureProb_eq_of_reduced_projector e U ψ₀ T hproj
  exact ⟨W, hW, U', ψ₀, S, hψ₀, hε, fun x hx hf => by rw [hEq]; exact h1 x hx hf,
    fun x hx hf => by rw [hEq]; exact h0 x hx hf⟩

/-! ### Boolean problems `PARITY_n`, partial `OR_m`, and `PARITY_n ∘ OR_m` -/

/-- The `PARITY_n` Boolean function `f_PAR(X) = ⊕_{t=1}^n x_t` (Section 2, line 167). -/
def parityFun (n : ℕ) : BooleanFunction n := Cslib.parity n

/-- Pointwise evaluation of `parityFun`. -/
theorem parityFun_apply {n : ℕ} (x : BitString n) : parityFun n x = Cslib.parity n x := by
  rw [parityFun]

/-- Promise for the partial `OR_m` function: at most one bit of `x : BitString m` is `true`
(Section 2, line 185). -/
def orPromise (m : ℕ) (x : BitString m) : Prop :=
  ∀ i j : Fin m, x i = true → x j = true → i = j

/-- Characterization of `orPromise`. -/
theorem orPromise_iff {m : ℕ} {x : BitString m} :
    orPromise m x ↔ ∀ i j : Fin m, x i = true → x j = true → i = j :=
  Iff.rfl

/-- Characterization of `orPromise m x` as Hamming weight at most `1`. -/
theorem orPromise_iff_card_le_one {m : ℕ} {x : BitString m} :
    orPromise m x ↔ #{i : Fin m | x i = true} ≤ 1 := by
  rw [Finset.card_le_one_iff]
  constructor
  · intro h i j hi hj
    exact h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro h i j hi hj
    exact h (mem_filter.mpr ⟨mem_univ i, hi⟩) (mem_filter.mpr ⟨mem_univ j, hj⟩)

/-- The `OR_m` Boolean function `f_OR(x) = x_1 ∨ ⋯ ∨ x_m` (Section 2, line 185). -/
def partialOrFun (m : ℕ) (x : BitString m) : Bool :=
  decide (∃ i : Fin m, x i = true)

/-- `partialOrFun m x = true` iff some bit of `x` is `true`. -/
theorem partialOrFun_eq_true_iff {m : ℕ} {x : BitString m} :
    partialOrFun m x = true ↔ ∃ i : Fin m, x i = true := by
  simp [partialOrFun]

/-- `partialOrFun m x = false` iff every bit of `x` is `false`. -/
theorem partialOrFun_eq_false_iff {m : ℕ} {x : BitString m} :
    partialOrFun m x = false ↔ ∀ i : Fin m, x i = false := by
  simp [partialOrFun]

/-- `partialOrFun m` coincides with `Cslib.threshold m 1`. -/
theorem partialOrFun_eq_threshold {m : ℕ} (x : BitString m) :
    partialOrFun m x = Cslib.threshold m 1 x := by
  simp only [partialOrFun, Cslib.threshold_one_right]

/-- Under `orPromise m x`, `f_OR(x)` equals the sum `∑ i, x_i` as a real number
(Eq. `4.4`, line 387). -/
theorem bitVal_partialOrFun_eq_sum {m : ℕ} {x : BitString m} (hx : orPromise m x) :
    Cslib.BitString.bitVal ℝ (partialOrFun m x) =
      ∑ i : Fin m, Cslib.BitString.bitVal ℝ (x i) := by
  by_cases h : ∃ i : Fin m, x i = true
  · obtain ⟨i₀, hi₀⟩ := h
    have hval : partialOrFun m x = true := decide_eq_true ⟨i₀, hi₀⟩
    rw [hval, Cslib.BitString.bitVal_true, sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hj
      have hfalse : x j = false := by
        cases hxj : x j
        · rfl
        · exact absurd (hx j i₀ hxj hi₀) hj
      simp [hfalse]
    · intro habs; exact absurd (mem_univ i₀) habs
  · push Not at h
    have hfalse : ∀ i : Fin m, x i = false := fun i => Bool.eq_false_iff.mpr (h i)
    have hval : partialOrFun m x = false :=
      decide_eq_false (by rintro ⟨i, hi⟩; exact h i hi)
    simp [hval, hfalse]

/-- Extract the `t`-th `m`-bit block `X_t = (x_{t,1}, …, x_{t,m})` from `X : BitString (n * m)`. -/
def blockOf (n m : ℕ) (X : BitString (n * m)) (t : Fin n) : BitString m :=
  fun i => X (finProdFinEquiv (t, i))

/-- Coordinate formula for `blockOf`. -/
@[simp] theorem blockOf_apply {n m : ℕ} (X : BitString (n * m)) (t : Fin n) (i : Fin m) :
    blockOf n m X t i = X (finProdFinEquiv (t, i)) := by
  rw [blockOf]

/-- Promise for `PARITY_n ∘ OR_m`: each of the `n` blocks has at most one `true` bit
(Section 2, line 185). -/
def parityOrPromise (n m : ℕ) (X : BitString (n * m)) : Prop :=
  ∀ t : Fin n, orPromise m (blockOf n m X t)

/-- Characterization of `parityOrPromise`. -/
theorem parityOrPromise_iff {n m : ℕ} {X : BitString (n * m)} :
    parityOrPromise n m X ↔ ∀ t : Fin n, orPromise m (blockOf n m X t) :=
  Iff.rfl

/-- The composed Boolean function `f_{PAR-OR}(X) = f_PAR(f_OR(X_1), …, f_OR(X_n))`
(Section 2, line 184). -/
def parityOrFun (n m : ℕ) (X : BitString (n * m)) : Bool :=
  parityFun n fun t => partialOrFun m (blockOf n m X t)

/-- Evaluation formula for `parityOrFun`. -/
theorem parityOrFun_apply {n m : ℕ} (X : BitString (n * m)) :
    parityOrFun n m X = parityFun n fun t => partialOrFun m (blockOf n m X t) := by
  rw [parityOrFun]

/-- Bit-query oracle `𝒪_X^{(1)}` for `PARITY_n`: `|t, k, w⟩ ↦ |t, k ⊕ x_t, w⟩`
(Eq. `eq:access_parity`). -/
noncomputable def parityBitOracle {n : ℕ} {W : Type*} [Fintype W] (x : BitString n) :
    State n W ≃ₗᵢ[ℂ] State n W :=
  permute (bitFlip x)

/-- Bit-query oracle `𝒪_X^{(2)}` for `PARITY_n ∘ OR_m`:
`|(t, i), k, w⟩ ↦ |(t, i), k ⊕ x_{t,i}, w⟩` (Eq. `eq:access_party_or`). -/
noncomputable def parityOrBitOracle {n m : ℕ} {W : Type*} [Fintype W] (X : BitString (n * m)) :
    State (n * m) W ≃ₗᵢ[ℂ] State (n * m) W :=
  permute (bitFlip X)

/-- Equivalence between `parityBitOracle` and `phaseOracle` via Hadamard conjugation on the
control bit (one bit query equals one phase query). -/
theorem hadCtrl_phaseOracle_hadCtrl_eq_parityBitOracle {n : ℕ} {W : Type*} [Fintype W]
    (x : BitString n) (ψ : State n W) :
    hadCtrl (phaseOracle x (hadCtrl ψ)) = parityBitOracle x ψ :=
  hadCtrl_phaseOracle_hadCtrl_eq_permute x ψ

end Papers.arxiv_2601_16697
