module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, Swarnalakshmi
   Lakshmanan, "Unbounded length minimal synchronizing words for quantum channels over qutrits",
   arXiv:2603.00861 (v1), https://arxiv.org/abs/2603.00861v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.DeterministicMortality
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Qutrit Quantum Channel Automata `𝓜_n` and `𝓜_n'`

This module defines the qutrit basis states, Kraus operators, quantum channels `A` and `B_n`,
the two-letter alphabet `{A, B_n}`, and the deterministic automata `𝓜_n` and `𝓜_n'` from
Section 2 (Construction, Definition 3, Equation (1)) of Bjørn Kjos-Hanssen and Swarnalakshmi
Lakshmanan, *Unbounded length minimal synchronizing words for quantum channels over qutrits*
(`arXiv:2603.00861v1`), using canonical `Mathlib` and `PaperLib` carriers (`DFA`,
`Matrix.IsDensityMatrix`, `Matrix.IsQuantumChannel`, `Matrix.krausChannel`, and
`Matrix.unitaryChannel`).

## Main declarations

- `Papers.arxiv_2603_00861.qutritBasisState`,
  `Papers.arxiv_2603_00861.isDensityMatrix_qutritBasisState`:
  pure computational basis states `|e_i⟩⟨e_i|` on `ℂ³`.
- `Papers.arxiv_2603_00861.krausA1`, `Papers.arxiv_2603_00861.krausA2`,
  `Papers.arxiv_2603_00861.krausAFamily`,
  `Papers.arxiv_2603_00861.sum_conjTranspose_mul_krausA`,
  `Papers.arxiv_2603_00861.channelA`,
  `Papers.arxiv_2603_00861.isQuantumChannel_channelA`:
  the two-Kraus qutrit quantum channel `A(ρ) = A₁ ρ A₁^* + A₂ ρ A₂^*`.
- `Papers.arxiv_2603_00861.realRotMatrixB`, `Papers.arxiv_2603_00861.rotMatrixB`,
  `Papers.arxiv_2603_00861.thetaN`, `Papers.arxiv_2603_00861.realMatrixBn`,
  `Papers.arxiv_2603_00861.matrixBn`, `Papers.arxiv_2603_00861.conjTranspose_mul_matrixBn`,
  `Papers.arxiv_2603_00861.channelB`, `Papers.arxiv_2603_00861.channelBn`,
  `Papers.arxiv_2603_00861.isQuantumChannel_channelBn`:
  the planar rotation unitary `B_n = B(π / (2n))` and channel `B_n(ρ) = B_n ρ B_n^*`.
- `Papers.arxiv_2603_00861.QutritLetter`, `Papers.arxiv_2603_00861.QutritDensityMatrix`,
  `Papers.arxiv_2603_00861.qutritDA`, `Papers.arxiv_2603_00861.ReachableSet`,
  `Papers.arxiv_2603_00861.ReachableState`, `Papers.arxiv_2603_00861.qutritSubDA`,
  `Papers.arxiv_2603_00861.wordABA`, `Papers.arxiv_2603_00861.syncWord`.

## Source correspondence

- `conference_101719.tex`, lines 93–124:
  `krausA1`, `krausA2`, `krausAFamily`, `channelA`, `thetaN`, `realRotMatrixB`, `rotMatrixB`,
  `realMatrixBn`, `matrixBn`, `channelB`, `channelBn`, `qutritBasisState`.
- `conference_101719.tex`, lines 126–143 (Definition 3 and
  Equation (1)):
  `QutritLetter`, `QutritDensityMatrix`, `qutritDA`, `ReachableSet`, `ReachableState`,
  `countable_reachableState`, `qutritSubDA`, `sum_conjTranspose_mul_krausA`,
  `conjTranspose_mul_matrixBn`, `isQuantumChannel_channelA`, `isQuantumChannel_channelBn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_00861

open Complex Matrix
open scoped Matrix ComplexOrder

/-! ### 1. Qutrit basis states and Kraus channels `A` and `B_n` -/

section QutritChannels

/-- The `i`-th computational basis pure state `|e_i⟩⟨e_i|` in `Matrix (Fin 3) (Fin 3) ℂ`
(`i ∈ {0, 1, 2}` corresponding to `e₁, e₂, e₃`). -/
def qutritBasisState (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single i i 1

/-- Definitional unfolding of `qutritBasisState`. -/
theorem qutritBasisState_def (i : Fin 3) :
    qutritBasisState i = Matrix.single i i 1 := by rfl

/-- Entrywise evaluation of `qutritBasisState i`. -/
@[simp, grind =]
theorem qutritBasisState_apply (i j k : Fin 3) :
    qutritBasisState i j k = if j = i ∧ k = i then 1 else 0 := by
  simp [qutritBasisState, Matrix.single, eq_comm]

/-- Each computational basis state `|e_i⟩⟨e_i|` is a density matrix. -/
theorem isDensityMatrix_qutritBasisState (i : Fin 3) :
    (qutritBasisState i).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hvec : qutritBasisState i =
        Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
      ext j k
      simp only [qutritBasisState_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))
  · simp [Matrix.trace, Matrix.diag, qutritBasisState_apply]

/-- Distinct computational basis indices yield distinct pure basis density matrices. -/
theorem qutritBasisState_injective : Function.Injective qutritBasisState := by
  intro i j h
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i i) h
  simpa [qutritBasisState_apply] using hij

/-- The first Kraus matrix `A₁ = |e₂⟩⟨e₁|` of the channel `A`, with `(1, 0)`-entry equal to `1` and
all other entries `0`. -/
def krausA1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single 1 0 1

/-- Definitional unfolding of `krausA1`. -/
theorem krausA1_def : krausA1 = Matrix.single 1 0 1 := by rfl

/-- Entrywise evaluation of `krausA1`. -/
@[simp, grind =]
theorem krausA1_apply (i j : Fin 3) :
    krausA1 i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  simp [krausA1, Matrix.single, eq_comm]

/-- The second Kraus matrix `A₂ = |e₃⟩⟨e₂| - |e₂⟩⟨e₃|` of the channel `A`, with `(1, 2)`-entry `-1`,
`(2, 1)`-entry `1`, and all other entries `0`. -/
def krausA2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single 2 1 1 - Matrix.single 1 2 1

/-- Definitional unfolding of `krausA2`. -/
theorem krausA2_def :
    krausA2 = Matrix.single 2 1 1 - Matrix.single 1 2 1 := by rfl

/-- Entrywise evaluation of `krausA2`. -/
@[simp, grind =]
theorem krausA2_apply (i j : Fin 3) :
    krausA2 i j = (if i = 2 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 2 then 1 else 0) := by
  simp [krausA2, Matrix.single, eq_comm]

/-- The two-element Kraus family `Fin 2 → Matrix (Fin 3) (Fin 3) ℂ` for the channel `A`,
sending `0 ↦ A₁` and `1 ↦ A₂`. -/
def krausAFamily : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => krausA1
  | 1 => krausA2

/-- Evaluation of `krausAFamily` at `0`. -/
@[simp, grind =]
theorem krausAFamily_zero : krausAFamily 0 = krausA1 := by rfl

/-- Evaluation of `krausAFamily` at `1`. -/
@[simp, grind =]
theorem krausAFamily_one : krausAFamily 1 = krausA2 := by rfl

/-- **Equation (1)** for `A`: the Kraus operators `A₁, A₂` satisfy
`A₁^* A₁ + A₂^* A₂ = 1`. -/
theorem sum_conjTranspose_mul_krausA :
    ∑ s : Fin 2, (krausAFamily s)ᴴ * krausAFamily s = 1 := by
  ext i j
  rw [Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, krausAFamily_zero, krausAFamily_one,
    krausA1_apply, krausA2_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The qutrit quantum channel `A(ρ) = A₁ ρ A₁^* + A₂ ρ A₂^*`. -/
def channelA : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.krausChannel krausAFamily

/-- Definitional unfolding of `channelA`. -/
theorem channelA_def :
    channelA = Matrix.krausChannel krausAFamily := by rfl

/-- `channelA` is a quantum channel (completely positive and trace-preserving). -/
theorem isQuantumChannel_channelA : Matrix.IsQuantumChannel channelA :=
  Matrix.isQuantumChannel_krausChannel sum_conjTranspose_mul_krausA

/-- Evaluation of `channelA` as `A₁ ρ A₁^* + A₂ ρ A₂^*`. -/
theorem channelA_apply (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelA ρ = krausA1 * ρ * krausA1ᴴ + krausA2 * ρ * krausA2ᴴ := by
  rw [channelA_def, Matrix.krausChannel_apply, Fin.sum_univ_two,
    krausAFamily_zero, krausAFamily_one]

/-- Entrywise formula for `channelA ρ`:
`A(ρ)` has `(1, 1)`-entry `ρ 0 0 + ρ 2 2`, `(1, 2)`-entry `-ρ 2 1`, `(2, 1)`-entry `-ρ 1 2`,
`(2, 2)`-entry `ρ 1 1`, and `0` in row `0` and column `0`. -/
theorem channelA_apply_entry (ρ : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    channelA ρ i j =
      (if i = 1 ∧ j = 1 then ρ 0 0 + ρ 2 2 else 0) +
      (if i = 1 ∧ j = 2 then -ρ 2 1 else 0) +
      (if i = 2 ∧ j = 1 then -ρ 1 2 else 0) +
      (if i = 2 ∧ j = 2 then ρ 1 1 else 0) := by
  rw [channelA_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, krausA1_apply, krausA2_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `channelA` maps `|e₁⟩⟨e₁|` to `|e₂⟩⟨e₂|`. -/
@[simp]
theorem channelA_qutritBasisState_zero :
    channelA (qutritBasisState 0) = qutritBasisState 1 := by
  ext i j
  rw [channelA_apply_entry]
  fin_cases i <;> fin_cases j <;> simp [qutritBasisState_apply]

/-- `channelA` maps `|e₂⟩⟨e₂|` to `|e₃⟩⟨e₃|`. -/
@[simp]
theorem channelA_qutritBasisState_one :
    channelA (qutritBasisState 1) = qutritBasisState 2 := by
  ext i j
  rw [channelA_apply_entry]
  fin_cases i <;> fin_cases j <;> simp [qutritBasisState_apply]

/-- `channelA` maps `|e₃⟩⟨e₃|` to `|e₂⟩⟨e₂|`. -/
@[simp]
theorem channelA_qutritBasisState_two :
    channelA (qutritBasisState 2) = qutritBasisState 1 := by
  ext i j
  rw [channelA_apply_entry]
  fin_cases i <;> fin_cases j <;> simp [qutritBasisState_apply]

/-- Real `3 × 3` planar rotation matrix `B(θ)` rotating the `(0, 1)`-plane by angle `θ` and fixing
the `2`-axis. -/
def realRotMatrixB (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else if i = 1 ∧ j = 1 then Real.cos θ
    else if i = 2 ∧ j = 2 then 1
    else 0

/-- Definitional unfolding of `realRotMatrixB`. -/
theorem realRotMatrixB_def (θ : ℝ) :
    realRotMatrixB θ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then Real.cos θ
      else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ
      else if i = 1 ∧ j = 1 then Real.cos θ
      else if i = 2 ∧ j = 2 then 1
      else 0 := by rfl

/-- Entrywise evaluation of `realRotMatrixB θ`. -/
@[simp, grind =]
theorem realRotMatrixB_apply (θ : ℝ) (i j : Fin 3) :
    realRotMatrixB θ i j =
      if i = 0 ∧ j = 0 then Real.cos θ
      else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ
      else if i = 1 ∧ j = 1 then Real.cos θ
      else if i = 2 ∧ j = 2 then 1
      else 0 := by rfl

/-- Complex `3 × 3` rotation matrix `B(θ)` in `Matrix (Fin 3) (Fin 3) ℂ`. -/
def rotMatrixB (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (realRotMatrixB θ).map Complex.ofReal

/-- Definitional unfolding of `rotMatrixB`. -/
theorem rotMatrixB_def (θ : ℝ) :
    rotMatrixB θ = (realRotMatrixB θ).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `rotMatrixB θ`. -/
@[simp, grind =]
theorem rotMatrixB_apply (θ : ℝ) (i j : Fin 3) :
    rotMatrixB θ i j = (realRotMatrixB θ i j : ℂ) := by rfl

/-- The angle `θ_n = π / (2n)` for a positive integer `n`. -/
def thetaN (n : ℕ) : ℝ :=
  Real.pi / (2 * (n : ℝ))

/-- Definitional unfolding of `thetaN`. -/
theorem thetaN_def (n : ℕ) : thetaN n = Real.pi / (2 * (n : ℝ)) := by rfl

/-- The real rotation matrix `B_n = B(π / (2n))`. -/
def realMatrixBn (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  realRotMatrixB (thetaN n)

/-- Definitional unfolding of `realMatrixBn`. -/
theorem realMatrixBn_def (n : ℕ) : realMatrixBn n = realRotMatrixB (thetaN n) := by rfl

/-- The complex rotation matrix `B_n = B(π / (2n))` in `Matrix (Fin 3) (Fin 3) ℂ`. -/
def matrixBn (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rotMatrixB (thetaN n)

/-- Definitional unfolding of `matrixBn`. -/
theorem matrixBn_def (n : ℕ) : matrixBn n = rotMatrixB (thetaN n) := by rfl

/-- Orthogonality of `realRotMatrixB θ`: `B(θ)ᵀ * B(θ) = 1`. -/
theorem transpose_mul_realRotMatrixB (θ : ℝ) :
    (realRotMatrixB θ)ᵀ * realRotMatrixB θ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    realRotMatrixB_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp
  · simpa [sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa [sq, add_comm] using Real.sin_sq_add_cos_sq θ

/-- Unitarity of `rotMatrixB θ`: `B(θ)^* * B(θ) = 1`. -/
theorem conjTranspose_mul_rotMatrixB (θ : ℝ) :
    (rotMatrixB θ)ᴴ * rotMatrixB θ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    rotMatrixB_apply, realRotMatrixB_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · norm_cast; simpa [sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · norm_cast; simpa [sq, add_comm] using Real.sin_sq_add_cos_sq θ

/-- **Equation (1)** for `B_n`: `B_n^* * B_n = 1`. -/
theorem conjTranspose_mul_matrixBn (n : ℕ) :
    (matrixBn n)ᴴ * matrixBn n = 1 :=
  conjTranspose_mul_rotMatrixB (thetaN n)

/-- The unitary qutrit quantum channel `B(θ)(ρ) = B(θ) ρ B(θ)^*`. -/
def channelB (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.unitaryChannel (rotMatrixB θ)

/-- Definitional unfolding of `channelB`. -/
theorem channelB_def (θ : ℝ) :
    channelB θ = Matrix.unitaryChannel (rotMatrixB θ) := by rfl

/-- `channelB θ` is a quantum channel. -/
theorem isQuantumChannel_channelB (θ : ℝ) : Matrix.IsQuantumChannel (channelB θ) :=
  Matrix.isQuantumChannel_unitaryChannel (conjTranspose_mul_rotMatrixB θ)

/-- Pointwise evaluation of `channelB θ` at `ρ`. -/
theorem channelB_apply (θ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelB θ ρ = rotMatrixB θ * ρ * (rotMatrixB θ)ᴴ := by rfl

/-- The qutrit quantum channel `B_n(ρ) = B_n ρ B_n^*` with `θ = π / (2n)`. -/
def channelBn (n : ℕ) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  channelB (thetaN n)

/-- Definitional unfolding of `channelBn`. -/
theorem channelBn_def (n : ℕ) : channelBn n = channelB (thetaN n) := by rfl

/-- `channelBn n` is a quantum channel. -/
theorem isQuantumChannel_channelBn (n : ℕ) : Matrix.IsQuantumChannel (channelBn n) :=
  isQuantumChannel_channelB (thetaN n)

/-- Pointwise evaluation of `channelBn n` at `ρ`. -/
theorem channelBn_apply (n : ℕ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    channelBn n ρ = matrixBn n * ρ * (matrixBn n)ᴴ := by rfl

/-- Every planar rotation channel `channelB θ` fixes `|e₃⟩⟨e₃|`. -/
@[simp]
theorem channelB_qutritBasisState_two (θ : ℝ) :
    channelB θ (qutritBasisState 2) = qutritBasisState 2 := by
  ext i j
  rw [channelB_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    rotMatrixB_apply, realRotMatrixB_apply, qutritBasisState_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- For every `n`, `channelBn n` fixes `|e₃⟩⟨e₃|`. -/
@[simp]
theorem channelBn_qutritBasisState_two (n : ℕ) :
    channelBn n (qutritBasisState 2) = qutritBasisState 2 :=
  channelB_qutritBasisState_two (thetaN n)

end QutritChannels

/-! ### 2. Qutrit deterministic automata `𝓜_n` and `𝓜_n'` -/

section QutritAutomata

/-- The two-letter alphabet `{A, B_n}` of the qutrit quantum channel automaton `𝓜_n`. -/
inductive QutritLetter : Type
  /-- The non-injective two-Kraus qutrit channel `A`. -/
  | letterA : QutritLetter
  /-- The unitary rotation qutrit channel `B_n`. -/
  | letterB : QutritLetter
  deriving DecidableEq, Repr

instance : Fintype QutritLetter where
  elems := {QutritLetter.letterA, QutritLetter.letterB}
  complete x := by cases x <;> simp

instance : Countable QutritLetter := Finite.to_countable

/-- The quantum channel associated to a letter in `{A, B_n}` at parameter `n`. -/
def letterChannel (n : ℕ) :
    QutritLetter → (Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
  | .letterA => channelA
  | .letterB => channelBn n

/-- Evaluation of `letterChannel n` on `letterA`. -/
@[simp, grind =]
theorem letterChannel_letterA (n : ℕ) : letterChannel n .letterA = channelA := by rfl

/-- Evaluation of `letterChannel n` on `letterB`. -/
@[simp, grind =]
theorem letterChannel_letterB (n : ℕ) : letterChannel n .letterB = channelBn n := by rfl

/-- Every letter in `{A, B_n}` acts by a quantum channel. -/
theorem isQuantumChannel_letterChannel (n : ℕ) (c : QutritLetter) :
    Matrix.IsQuantumChannel (letterChannel n c) := by
  cases c
  · exact isQuantumChannel_channelA
  · exact isQuantumChannel_channelBn n

/-- The state space of `𝓜_n`: `3 × 3` complex qutrit density matrices. -/
abbrev QutritDensityMatrix : Type :=
  { ρ : Matrix (Fin 3) (Fin 3) ℂ // ρ.IsDensityMatrix }

/-- The `i`-th computational basis pure state `|e_i⟩⟨e_i|` as a member of `QutritDensityMatrix`. -/
def qutritDensityState (i : Fin 3) : QutritDensityMatrix :=
  ⟨qutritBasisState i, isDensityMatrix_qutritBasisState i⟩

/-- Underlying matrix of `qutritDensityState i`. -/
@[simp, grind =]
theorem coe_qutritDensityState (i : Fin 3) :
    (qutritDensityState i : Matrix (Fin 3) (Fin 3) ℂ) = qutritBasisState i := by rfl

/-- Distinct basis indices give distinct elements of `QutritDensityMatrix`. -/
theorem qutritDensityState_injective : Function.Injective qutritDensityState :=
  fun _ _ h ↦ qutritBasisState_injective (congrArg Subtype.val h)

scoped instance instNontrivialQutritDensityMatrix : Nontrivial QutritDensityMatrix :=
  ⟨⟨qutritDensityState 1, qutritDensityState 2, fun h ↦ by
    have h12 := qutritDensityState_injective h
    exact absurd h12 (by decide)⟩⟩

/-- Transition step of a qutrit density matrix under a letter `C ∈ {A, B_n}`. -/
def qutritStep (n : ℕ) (ρ : QutritDensityMatrix) (c : QutritLetter) : QutritDensityMatrix :=
  ⟨letterChannel n c ρ.1, (isQuantumChannel_letterChannel n c).isDensityMatrix ρ.2⟩

/-- Underlying matrix of `qutritStep n ρ c`. -/
@[simp, grind =]
theorem coe_qutritStep (n : ℕ) (ρ : QutritDensityMatrix) (c : QutritLetter) :
    (qutritStep n ρ c : Matrix (Fin 3) (Fin 3) ℂ) = letterChannel n c ρ.1 := by rfl

/-- The deterministic automaton `𝓜_n` whose states are qutrit density matrices over `ℂ³`, whose
alphabet is `{A, B_n}`, and whose transition function is `δ(ρ, C) = C(ρ)` (Definition 3). -/
def qutritDA (n : ℕ) : DFA QutritLetter QutritDensityMatrix where
  step := qutritStep n
  start := qutritDensityState 0
  accept := Set.univ

/-- Transition step of `qutritDA n`. -/
@[simp, grind =]
theorem qutritDA_step (n : ℕ) (ρ : QutritDensityMatrix) (c : QutritLetter) :
    (qutritDA n).step ρ c = qutritStep n ρ c := by rfl

/-- Start state of `qutritDA n`. -/
@[simp, grind =]
theorem qutritDA_start (n : ℕ) : (qutritDA n).start = qutritDensityState 0 := by rfl

/-- The set of qutrit density matrices reachable from `|e₁⟩⟨e₁|` in `𝓜_n` using words in
`{A, B_n}^*` (Definition 3). -/
def ReachableSet (n : ℕ) : Set QutritDensityMatrix :=
  Set.range fun w : List QutritLetter ↦ (qutritDA n).evalFrom (qutritDensityState 0) w

/-- Definitional unfolding of `ReachableSet`. -/
theorem reachableSet_def (n : ℕ) :
    ReachableSet n =
      Set.range fun w : List QutritLetter ↦ (qutritDA n).evalFrom (qutritDensityState 0) w := by
  rfl

/-- Membership characterization for `ReachableSet n`. -/
@[simp, grind =]
theorem mem_reachableSet_iff {n : ℕ} {ρ : QutritDensityMatrix} :
    ρ ∈ ReachableSet n ↔
      ∃ w : List QutritLetter, (qutritDA n).evalFrom (qutritDensityState 0) w = ρ := by rfl

/-- The state type of the reachable subautomaton `𝓜_n'`. -/
abbrev ReachableState (n : ℕ) : Type :=
  { ρ : QutritDensityMatrix // ρ ∈ ReachableSet n }

/-- The reachable state space `ReachableState n` of `𝓜_n'` is countable. -/
instance countable_reachableState (n : ℕ) : Countable (ReachableState n) := by
  have hsurj : Function.Surjective (fun w : List QutritLetter ↦
      (⟨(qutritDA n).evalFrom (qutritDensityState 0) w, ⟨w, rfl⟩⟩ : ReachableState n)) :=
    fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩
  exact hsurj.countable

/-- The reachable set `ReachableSet n` is closed under transitions `qutritStep n`. -/
theorem qutritStep_mem_reachableSet {n : ℕ} {ρ : QutritDensityMatrix} (hρ : ρ ∈ ReachableSet n)
    (c : QutritLetter) : qutritStep n ρ c ∈ ReachableSet n := by
  rcases hρ with ⟨w, rfl⟩
  exact ⟨w ++ [c], by simp⟩

/-- The initial state `|e₁⟩⟨e₁|` belongs to `ReachableSet n` (via the empty word `[]`). -/
theorem qutritDensityState_zero_mem_reachableSet (n : ℕ) :
    qutritDensityState 0 ∈ ReachableSet n :=
  ⟨[], rfl⟩

/-- The basis state `|e₂⟩⟨e₂|` belongs to `ReachableSet n` (via the one-letter word `[A]`). -/
theorem qutritDensityState_one_mem_reachableSet (n : ℕ) :
    qutritDensityState 1 ∈ ReachableSet n := by
  refine ⟨[.letterA], ?_⟩
  apply Subtype.ext
  simp

/-- The basis state `|e₃⟩⟨e₃|` belongs to `ReachableSet n` (via the two-letter word `[A, A]`). -/
theorem qutritDensityState_two_mem_reachableSet (n : ℕ) :
    qutritDensityState 2 ∈ ReachableSet n := by
  refine ⟨[.letterA, .letterA], ?_⟩
  apply Subtype.ext
  simp

/-- The three basis states `|e₁⟩⟨e₁|, |e₂⟩⟨e₂|, |e₃⟩⟨e₃|` viewed as states of `𝓜_n'`. -/
def reachableBasisState (n : ℕ) (i : Fin 3) : ReachableState n :=
  ⟨qutritDensityState i, by
    fin_cases i
    · exact qutritDensityState_zero_mem_reachableSet n
    · exact qutritDensityState_one_mem_reachableSet n
    · exact qutritDensityState_two_mem_reachableSet n⟩

/-- Underlying `QutritDensityMatrix` of `reachableBasisState n i`. -/
@[simp, grind =]
theorem coe_reachableBasisState (n : ℕ) (i : Fin 3) :
    (reachableBasisState n i : QutritDensityMatrix) = qutritDensityState i := by rfl

instance (n : ℕ) : Nontrivial (ReachableState n) :=
  ⟨⟨reachableBasisState n 1, reachableBasisState n 2, fun h ↦ by
    have h12 := qutritDensityState_injective (congrArg Subtype.val h)
    exact absurd h12 (by decide)⟩⟩

/-- The countable subautomaton `𝓜_n'` on `ReachableState n` reachable from `|e₁⟩⟨e₁|`
(Definition 3). -/
def qutritSubDA (n : ℕ) : DFA QutritLetter (ReachableState n) where
  step q c := ⟨qutritStep n q.1 c, qutritStep_mem_reachableSet q.2 c⟩
  start := reachableBasisState n 0
  accept := Set.univ

/-- Transition step of `qutritSubDA n`. -/
@[simp, grind =]
theorem coe_qutritSubDA_step (n : ℕ) (q : ReachableState n) (c : QutritLetter) :
    ((qutritSubDA n).step q c : QutritDensityMatrix) = qutritStep n q.1 c := by rfl

/-- Evaluating a word `w` in `qutritSubDA n` commutes with the coercion to `QutritDensityMatrix`. -/
@[simp, grind =]
theorem coe_evalFrom_qutritSubDA (n : ℕ) (q : ReachableState n) (w : List QutritLetter) :
    ((qutritSubDA n).evalFrom q w : QutritDensityMatrix) = (qutritDA n).evalFrom q.1 w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    simp only [DFA.evalFrom_append_singleton, coe_qutritSubDA_step, qutritDA_step]
    exact congrArg (fun ρ ↦ qutritStep n ρ c) ih

/-- The length-3 word `A B A` over `QutritLetter`. -/
def wordABA : List QutritLetter :=
  [.letterA, .letterB, .letterA]

/-- Definitional unfolding of `wordABA`. -/
theorem wordABA_def : wordABA = [.letterA, .letterB, .letterA] := by rfl

/-- The word `A B_n^n A` of length `n + 2` over `{A, B_n}`. -/
def syncWord (n : ℕ) : List QutritLetter :=
  [.letterA] ++ List.replicate n .letterB ++ [.letterA]

/-- Definitional unfolding of `syncWord`. -/
theorem syncWord_def (n : ℕ) :
    syncWord n = [.letterA] ++ List.replicate n .letterB ++ [.letterA] := by rfl

/-- The length of `syncWord n` is `n + 2`. -/
@[simp]
theorem length_syncWord (n : ℕ) : (syncWord n).length = n + 2 := by
  simp [syncWord]

end QutritAutomata

end Papers.arxiv_2603_00861
