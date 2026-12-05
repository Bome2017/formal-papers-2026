module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions for Random-Matching Stabilizer Codes

This module collects the foundational definitions, matrix carriers, projective equivalence
quotients, and hypothesis structures used across the formalization of Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford
Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.twoBitWeight`, `Papers.arxiv_2608_18536.twoBitStatDist`,
  `Papers.arxiv_2608_18536.IsReversibleTwoBitKernel`: two-bit Hamming weight, the stationary
  distribution $\pi' = (1/5, 1/5, 3/5)$ on $\{0, 1\}^2 \setminus \{00\}$, and the standing
  reversibility/isolation/entangling hypotheses on a two-bit Markov transition kernel $K$.
* `Papers.arxiv_2608_18536.singlePauli`, `Papers.arxiv_2608_18536.pauliString`,
  `Papers.arxiv_2608_18536.IsPauliGroupElem`, `Papers.arxiv_2608_18536.IsCliffordSingle`,
  `Papers.arxiv_2608_18536.IsClifford`: single-qubit and $n$-qubit Pauli matrices, the Pauli
  group $\mathcal{P}_n$, and the Clifford group normalizer condition.
* `Papers.arxiv_2608_18536.swapPerm`, `Papers.arxiv_2608_18536.swapMat`,
  `Papers.arxiv_2608_18536.IsEntanglingGate2`: the two-qubit SWAP gate and predicate for a
  two-qubit unitary gate not factoring as $W \otimes V$ or $\mathrm{SWAP}(W \otimes V)$.
* `Papers.arxiv_2608_18536.AreProjectivelyEq`, `Papers.arxiv_2608_18536.ProjectiveMatrix`,
  `Papers.arxiv_2608_18536.ProjectiveUnitary`,
  `Papers.arxiv_2608_18536.ProjectiveClifford1`,
  `Papers.arxiv_2608_18536.UniversalityConditions`: projective quotients modulo $U(1)$ and the
  three regularity conditions (Definition 2.1).

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.1 (lines 105–128): `singlePauli`, `pauliString`, `swapMat`, `IsPauliGroupElem`,
    `IsCliffordSingle`, `IsClifford`, `ProjectiveUnitary`, `ProjectiveClifford1`.
  - Section 2.1, Definition 2.1 (`\label{def:universality-conditions}`, lines 253–260):
    `UniversalityConditions`, `IsEntanglingGate2`.
  - Section 3 (lines 595–627): `twoBitWeight`, `twoBitStatDist`, `IsReversibleTwoBitKernel`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

/-! ### 1. Two-Bit Kernels and Reversibility (Section 3) -/

/-- Hamming weight of a two-bit pair $p \in \{0, 1\}^2$, taking values in $\{0, 1, 2\}$. -/
def twoBitWeight (p : Bool × Bool) : ℕ :=
  (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

/-- Unfolding lemma for `twoBitWeight`. -/
lemma twoBitWeight_def (p : Bool × Bool) :
    twoBitWeight p = (if p.1 then 1 else 0) + (if p.2 then 1 else 0) := rfl

/-- The two-bit pair $(0, 0)$ has weight $0$. -/
@[simp, grind =] lemma twoBitWeight_false_false : twoBitWeight (false, false) = 0 := rfl
/-- The two-bit pair $(0, 1)$ has weight $1$. -/
@[simp, grind =] lemma twoBitWeight_false_true : twoBitWeight (false, true) = 1 := rfl
/-- The two-bit pair $(1, 0)$ has weight $1$. -/
@[simp, grind =] lemma twoBitWeight_true_false : twoBitWeight (true, false) = 1 := rfl
/-- The two-bit pair $(1, 1)$ has weight $2$. -/
@[simp, grind =] lemma twoBitWeight_true_true : twoBitWeight (true, true) = 2 := rfl

/-- Swapping the two bits of a pair preserves its Hamming weight. -/
@[simp, grind =]
lemma twoBitWeight_swap (p : Bool × Bool) : twoBitWeight (p.2, p.1) = twoBitWeight p := by
  simp [twoBitWeight_def, Nat.add_comm]

/-- Stationary distribution $\pi'$ on $\{0, 1\}^2 \setminus \{00\}$, assigning weight $0$ to $00$,
$1/5$ to $01$ and $10$, and $3/5$ to $11$. -/
def twoBitStatDist (p : Bool × Bool) : ℝ :=
  if p = (false, false) then 0 else (3 : ℝ) ^ (twoBitWeight p - 1) / 5

/-- Unfolding lemma for `twoBitStatDist`. -/
lemma twoBitStatDist_def (p : Bool × Bool) :
    twoBitStatDist p =
      if p = (false, false) then 0 else (3 : ℝ) ^ (twoBitWeight p - 1) / 5 := rfl

/-- Value of `twoBitStatDist` at $(0, 0)$. -/
@[simp, grind =] lemma twoBitStatDist_false_false : twoBitStatDist (false, false) = 0 := by
  simp [twoBitStatDist_def]
/-- Value of `twoBitStatDist` at $(0, 1)$. -/
@[simp, grind =] lemma twoBitStatDist_false_true : twoBitStatDist (false, true) = 1 / 5 := by
  norm_num [twoBitStatDist_def]
/-- Value of `twoBitStatDist` at $(1, 0)$. -/
@[simp, grind =] lemma twoBitStatDist_true_false : twoBitStatDist (true, false) = 1 / 5 := by
  norm_num [twoBitStatDist_def]
/-- Value of `twoBitStatDist` at $(1, 1)$. -/
@[simp, grind =] lemma twoBitStatDist_true_true : twoBitStatDist (true, true) = 3 / 5 := by
  norm_num [twoBitStatDist_def]

/-- For non-zero $p \in \{0, 1\}^2 \setminus \{00\}$, $\pi'(p) = 3^{w(p)} / 15$. -/
lemma twoBitStatDist_eq_three_pow_div_fifteen {p : Bool × Bool} (hp : p ≠ (false, false)) :
    twoBitStatDist p = (3 : ℝ) ^ twoBitWeight p / 15 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> [contradiction; norm_num; norm_num; norm_num]

/-- The stationary distribution $\pi'$ on $\{0, 1\}^2$ sums to $1$. -/
lemma sum_twoBitStatDist : ∑ p : Bool × Bool, twoBitStatDist p = 1 := by
  rw [Fintype.sum_prod_type]; norm_num [Fintype.sum_bool]

/-- Standing hypotheses on a $4 \times 4$ two-bit transition kernel $K$ (Section 3, lines 595–604):
$K$ is row-stochastic with non-negative entries, isolates $00$, its $3 \times 3$ non-zero corner
$K'$ satisfies detailed balance with respect to $\pi' = (1/5, 1/5, 3/5)$, and
$0 < p_{11 \to 11} < 1$. -/
structure IsReversibleTwoBitKernel (K : (Bool × Bool) → (Bool × Bool) → ℝ) : Prop where
  nonneg : ∀ p q, 0 ≤ K p q
  row_sum : ∀ p, ∑ q : Bool × Bool, K p q = 1
  zero_to_zero : K (false, false) (false, false) = 1
  nonzero_to_zero : ∀ p, p ≠ (false, false) → K p (false, false) = 0
  detailed_balance :
    ∀ p q, p ≠ (false, false) → q ≠ (false, false) →
      twoBitStatDist p * K p q = twoBitStatDist q * K q p
  p11_pos : 0 < K (true, true) (true, true)
  p11_lt_one : K (true, true) (true, true) < 1

namespace IsReversibleTwoBitKernel

variable {K : (Bool × Bool) → (Bool × Bool) → ℝ}

/-- Every entry of a reversible two-bit transition kernel $K$ is at most $1$. -/
lemma le_one (hK : IsReversibleTwoBitKernel K) (p q : Bool × Bool) : K p q ≤ 1 := by
  rw [← hK.row_sum p]
  exact Finset.single_le_sum (fun r _ ↦ hK.nonneg p r) (Finset.mem_univ q)

/-- Transition probability from $00$ to any non-zero two-bit state $q \ne 00$ vanishes. -/
lemma zero_to_nonzero (hK : IsReversibleTwoBitKernel K) {q : Bool × Bool}
    (hq : q ≠ (false, false)) : K (false, false) q = 0 := by
  have hrow := hK.row_sum (false, false)
  rw [Fintype.sum_prod_type] at hrow
  simp only [Fintype.sum_bool, hK.zero_to_zero] at hrow
  have h01 := hK.nonneg (false, false) (false, true)
  have h10 := hK.nonneg (false, false) (true, false)
  have h11 := hK.nonneg (false, false) (true, true)
  rcases q with ⟨_ | _, _ | _⟩ <;> [contradiction; linarith; linarith; linarith]

/-- Unnormalized detailed balance $3^{w(p)} K(p, q) = 3^{w(q)} K(q, p)$ on all of $\{0, 1\}^2$. -/
lemma three_pow_twoBitWeight_mul_comm (hK : IsReversibleTwoBitKernel K) (p q : Bool × Bool) :
    (3 : ℝ) ^ twoBitWeight p * K p q = (3 : ℝ) ^ twoBitWeight q * K q p := by
  by_cases hp : p = (false, false)
  · subst hp
    by_cases hq : q = (false, false)
    · subst hq; rfl
    · rw [hK.zero_to_nonzero hq, hK.nonzero_to_zero q hq, mul_zero, mul_zero]
  · by_cases hq : q = (false, false)
    · subst hq; rw [hK.nonzero_to_zero p hp, hK.zero_to_nonzero hp, mul_zero, mul_zero]
    · have hdb := hK.detailed_balance p q hp hq
      rw [twoBitStatDist_eq_three_pow_div_fifteen hp,
        twoBitStatDist_eq_three_pow_div_fifteen hq] at hdb
      linarith

/-- Sum of transition probabilities out of $11$ into $\{01, 10\}$ equals $1 - p_{11 \to 11}$. -/
lemma add_transition_from_11 (hK : IsReversibleTwoBitKernel K) :
    K (true, true) (false, true) + K (true, true) (true, false) =
      1 - K (true, true) (true, true) := by
  have hrow := hK.row_sum (true, true)
  rw [Fintype.sum_prod_type] at hrow
  simp only [Fintype.sum_bool, hK.nonzero_to_zero (true, true) (by decide)] at hrow; linarith

/-- Detailed balance relation $p_{01 \to 11} = 3 p_{11 \to 01}$. -/
lemma transition_01_to_11 (hK : IsReversibleTwoBitKernel K) :
    K (false, true) (true, true) = 3 * K (true, true) (false, true) := by
  have h := hK.three_pow_twoBitWeight_mul_comm (false, true) (true, true)
  simp only [twoBitWeight_false_true, twoBitWeight_true_true] at h; linarith

/-- Detailed balance relation $p_{10 \to 11} = 3 p_{11 \to 10}$. -/
lemma transition_10_to_11 (hK : IsReversibleTwoBitKernel K) :
    K (true, false) (true, true) = 3 * K (true, true) (true, false) := by
  have h := hK.three_pow_twoBitWeight_mul_comm (true, false) (true, true)
  simp only [twoBitWeight_true_false, twoBitWeight_true_true] at h; linarith

/-- Sum of transition probabilities into $11$ from $\{01, 10\}$ equals $3 (1 - p_{11 \to 11})$. -/
lemma add_transition_to_11 (hK : IsReversibleTwoBitKernel K) :
    K (false, true) (true, true) + K (true, false) (true, true) =
      3 - 3 * K (true, true) (true, true) := by
  rw [hK.transition_01_to_11, hK.transition_10_to_11]; linarith [hK.add_transition_from_11]

/-- For any reversible two-bit kernel $K$, $p_{11 \to 11} \ge 1 / 3$. -/
lemma one_third_le_p11 (hK : IsReversibleTwoBitKernel K) :
    1 / 3 ≤ K (true, true) (true, true) := by
  linarith [hK.le_one (false, true) (true, true), hK.le_one (true, false) (true, true),
    hK.add_transition_to_11]

end IsReversibleTwoBitKernel

/-! ### 2. Pauli Strings, Clifford Groups, and Projective Quotients -/

/-- The four single-qubit Pauli matrices $\sigma_0 = I, \sigma_1 = X, \sigma_2 = Y, \sigma_3 = Z$
in $\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def singlePauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
  | 2 => QuantumInformation.pauliYMat
  | 3 => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional expansion of `singlePauli`. -/
lemma singlePauli_def (a : Fin 4) :
    singlePauli a =
      match a with
      | 0 => 1
      | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
      | 2 => QuantumInformation.pauliYMat
      | 3 => QuantumInformation.pauliZMat.map Complex.ofReal := rfl

/-- The $n$-qubit Pauli string $\sigma_\nu = \sigma_{\nu_1} \otimes \cdots \otimes \sigma_{\nu_n}$
indexed by $\nu : \mathrm{Fin}\,n \to \mathrm{Fin}\,4$. -/
def pauliString {n : ℕ} (ν : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker (fun i ↦ singlePauli (ν i))

/-- Definitional expansion of `pauliString` as a multi-factor Kronecker product. -/
lemma pauliString_def {n : ℕ} (ν : Fin n → Fin 4) :
    pauliString ν = Matrix.piKronecker (fun i ↦ singlePauli (ν i)) := rfl

/-- Predicate asserting that an $n$-qubit matrix $P$ belongs to the $n$-qubit Pauli group
$\mathcal{P}_n = \{\pm 1, \pm i\} \cdot \{\sigma_0, \sigma_1, \sigma_2, \sigma_3\}^{\otimes n}$. -/
def IsPauliGroupElem {n : ℕ} (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ∃ (k : Fin 4) (ν : Fin n → Fin 4), P = (Complex.I ^ (k : ℕ)) • pauliString ν

/-- Unfolding characterization of `IsPauliGroupElem`. -/
@[simp, grind =]
lemma isPauliGroupElem_iff {n : ℕ} (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    IsPauliGroupElem P ↔
      ∃ (k : Fin 4) (ν : Fin n → Fin 4), P = (Complex.I ^ (k : ℕ)) • pauliString ν := Iff.rfl

/-- Single-qubit Clifford predicate on `Matrix (Fin 2) (Fin 2) ℂ`: $U$ is unitary and
conjugation by $U$ permutes $\sigma_0, \sigma_1, \sigma_2, \sigma_3$ up to sign $\pm 1$. -/
def IsCliffordSingle (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ∀ a : Fin 4, ∃ (s : Bool) (b : Fin 4),
      U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b

/-- Unfolding characterization of `IsCliffordSingle`. -/
@[grind =] lemma isCliffordSingle_iff (U : Matrix (Fin 2) (Fin 2) ℂ) :
    IsCliffordSingle U ↔
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        ∀ a : Fin 4, ∃ (s : Bool) (b : Fin 4),
          U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b := Iff.rfl

/-- Predicate asserting that an $n$-qubit matrix $U$ belongs to the $n$-qubit Clifford group:
$U$ is unitary and conjugation by $U$ maps every Pauli string $\sigma_\nu$ to a signed Pauli
string $\pm \sigma_\mu$. -/
def IsClifford {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
    ∀ ν : Fin n → Fin 4, ∃ (s : Bool) (μ : Fin n → Fin 4),
      U * pauliString ν * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ

/-- Unfolding characterization of `IsClifford`. -/
@[grind =]
lemma isClifford_iff {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    IsClifford U ↔
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
        ∀ ν : Fin n → Fin 4, ∃ (s : Bool) (μ : Fin n → Fin 4),
          U * pauliString ν * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ := Iff.rfl

/-- The two-qubit coordinate SWAP permutation $|a, b\rangle \mapsto |b, a\rangle$ on
`Fin 2 → Fin 2`. -/
def swapPerm : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2) :=
  Equiv.piCongrLeft' (fun _ ↦ Fin 2) (Equiv.swap (0 : Fin 2) 1)

/-- Coordinate evaluation of `swapPerm`. -/
@[simp, grind =] lemma swapPerm_apply (x : Fin 2 → Fin 2) (i : Fin 2) :
    swapPerm x i = x (Equiv.swap (0 : Fin 2) 1 i) := by
  fin_cases i <;> rfl

/-- The two-qubit SWAP gate acting on `Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ` by
$|a, b\rangle \mapsto |b, a\rangle$. -/
def swapMat : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x = swapPerm y then 1 else 0

/-- Definitional expansion of `swapMat`. -/
lemma swapMat_def : swapMat = Matrix.of fun x y ↦ if x = swapPerm y then 1 else 0 := rfl

/-- Predicate asserting that a two-qubit unitary matrix $U$ is entangling: it does not factor as
$W \otimes V$ or $\mathrm{SWAP}(W \otimes V)$ for single-qubit unitaries $W, V$. -/
def IsEntanglingGate2 (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ ∧
    ¬ ∃ W V : Matrix (Fin 2) (Fin 2) ℂ,
      W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        (U = Matrix.piKronecker ![W, V] ∨ U = swapMat * Matrix.piKronecker ![W, V])

/-- Unfolding characterization of `IsEntanglingGate2`. -/
@[simp, grind =]
lemma isEntanglingGate2_iff (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    IsEntanglingGate2 U ↔
      U ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ ∧
        ¬ ∃ W V : Matrix (Fin 2) (Fin 2) ℂ,
          W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
            (U = Matrix.piKronecker ![W, V] ∨ U = swapMat * Matrix.piKronecker ![W, V]) :=
  Iff.rfl

/-- Projective equivalence modulo global phase $U(1)$: $U = z V$ for some unit-norm scalar
$z \in \mathbb{C}$ with $\|z\| = 1$. -/
def AreProjectivelyEq {α : Type*} (U V : Matrix α α ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ U = z • V

/-- Unfolding lemma for `AreProjectivelyEq`. -/
lemma areProjectivelyEq_iff {α : Type*} (U V : Matrix α α ℂ) :
    AreProjectivelyEq U V ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ U = z • V := Iff.rfl

lemma areProjectivelyEq_equivalence (α : Type*) :
    Equivalence (AreProjectivelyEq (α := α)) where
  refl _ := ⟨1, norm_one, (one_smul _ _).symm⟩
  symm := by
    rintro U V ⟨z, hz, rfl⟩
    refine ⟨z⁻¹, by simp [hz], ?_⟩
    rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)), one_smul]
  trans := by
    rintro U V W ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], smul_smul _ _ _⟩

/-- Setoid on `Matrix α α ℂ` identifying matrices that differ by a unit-norm global phase. -/
def projMatrixSetoid (α : Type*) : Setoid (Matrix α α ℂ) where
  r := AreProjectivelyEq
  iseqv := areProjectivelyEq_equivalence α

/-- Quotient of $2^n \times 2^n$ (or general `α × α`) complex matrices modulo global phase
$U(1)$. -/
def ProjectiveMatrix (α : Type*) : Type _ := Quotient (projMatrixSetoid α)

/-- Canonical projection from matrices to `ProjectiveMatrix α`. -/
def toProjMatrix {α : Type*} (A : Matrix α α ℂ) : ProjectiveMatrix α :=
  Quotient.mk (projMatrixSetoid α) A

/-- Definitional unfolding of `toProjMatrix`. -/
lemma toProjMatrix_def {α : Type*} (A : Matrix α α ℂ) :
    toProjMatrix A = Quotient.mk (projMatrixSetoid α) A := rfl

lemma toProjMatrix_eq_iff {α : Type*} {A B : Matrix α α ℂ} :
    toProjMatrix A = toProjMatrix B ↔ AreProjectivelyEq A B :=
  Quotient.eq (r := projMatrixSetoid α)

section ProjectiveOps

instance instOneProjectiveMatrix (α : Type*) [DecidableEq α] :
    One (ProjectiveMatrix α) where
  one := toProjMatrix (1 : Matrix α α ℂ)

instance instMulProjectiveMatrix (α : Type*) [Fintype α] [DecidableEq α] :
    Mul (ProjectiveMatrix α) where
  mul := Quotient.lift₂ (fun A B ↦ toProjMatrix (A * B)) fun _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨z₁, hz₁, rfl⟩; rcases h₂ with ⟨z₂, hz₂, rfl⟩
    exact Quotient.sound ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], by
      rw [smul_mul_smul_comm]⟩

instance instStarProjectiveMatrix (α : Type*) : Star (ProjectiveMatrix α) where
  star := Quotient.lift (fun A ↦ toProjMatrix Aᴴ) fun _ _ h ↦ by
    rcases h with ⟨z, hz, rfl⟩
    exact Quotient.sound ⟨star z, by simpa using hz, by simp⟩

instance instMonoidProjectiveMatrix (α : Type*) [Fintype α] [DecidableEq α] :
    Monoid (ProjectiveMatrix α) where
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ by
    change toProjMatrix (_ * _ * _) = toProjMatrix (_ * (_ * _)); rw [Matrix.mul_assoc]
  one_mul a := Quotient.inductionOn a fun _ ↦ by
    change toProjMatrix (1 * _) = toProjMatrix _; rw [Matrix.one_mul]
  mul_one a := Quotient.inductionOn a fun _ ↦ by
    change toProjMatrix (_ * 1) = toProjMatrix _; rw [Matrix.mul_one]

@[simp] lemma toProjMatrix_one (α : Type*) [DecidableEq α] :
    toProjMatrix (1 : Matrix α α ℂ) = (1 : ProjectiveMatrix α) := rfl

@[simp] lemma toProjMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) :
    toProjMatrix (A * B) = toProjMatrix A * toProjMatrix B := rfl

@[simp] lemma toProjMatrix_conjTranspose {α : Type*} (A : Matrix α α ℂ) :
    toProjMatrix Aᴴ = star (toProjMatrix A) := rfl

/-- Kronecker tensor product on `ProjectiveMatrix (Fin 2)`. -/
def projTensor (a b : ProjectiveMatrix (Fin 2)) : ProjectiveMatrix (Fin 2 → Fin 2) :=
  Quotient.liftOn₂ a b (fun A B ↦ toProjMatrix (Matrix.piKronecker ![A, B])) fun _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨z₁, hz₁, rfl⟩; rcases h₂ with ⟨z₂, hz₂, rfl⟩
    refine Quotient.sound ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], ?_⟩
    ext x y; simp [Matrix.piKronecker_apply, Fin.prod_univ_two]; ring

@[simp] lemma projTensor_toProjMatrix (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    projTensor (toProjMatrix A) (toProjMatrix B) = toProjMatrix (Matrix.piKronecker ![A, B]) := rfl

/-- Unitary matrix setoid modulo global phase $U(1)$. -/
def projUnitarySetoid (α : Type*) [Fintype α] [DecidableEq α] :
    Setoid (Matrix.unitaryGroup α ℂ) where
  r U V := AreProjectivelyEq (U : Matrix α α ℂ) (V : Matrix α α ℂ)
  iseqv := {
    refl := fun _ ↦ (areProjectivelyEq_equivalence α).refl _
    symm := fun h ↦ (areProjectivelyEq_equivalence α).symm h
    trans := fun h₁ h₂ ↦ (areProjectivelyEq_equivalence α).trans h₁ h₂
  }

/-- Projective unitary group $U(2^n) / U(1)$ (or $U(\alpha) / U(1)$). -/
def ProjectiveUnitary (α : Type*) [Fintype α] [DecidableEq α] : Type _ :=
  Quotient (projUnitarySetoid α)

/-- Canonical projection from unitary matrices to `ProjectiveUnitary α`. -/
def toProjUnitary {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix.unitaryGroup α ℂ) :
    ProjectiveUnitary α :=
  Quotient.mk (projUnitarySetoid α) U

instance instGroupProjectiveUnitary (α : Type*) [Fintype α] [DecidableEq α] :
    Group (ProjectiveUnitary α) where
  one := toProjUnitary 1
  mul := Quotient.lift₂ (fun U V ↦ toProjUnitary (U * V)) fun _ _ _ _ h₁ h₂ ↦ by
    rcases h₁ with ⟨z₁, hz₁, h₁⟩; rcases h₂ with ⟨z₂, hz₂, h₂⟩
    exact Quotient.sound ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], by
      change (_ : Matrix α α ℂ) * _ = _
      rw [h₁, h₂, smul_mul_smul_comm]; rfl⟩
  inv := Quotient.lift (fun U ↦ toProjUnitary U⁻¹) fun U V h ↦ by
    rcases h with ⟨z, hz, h⟩
    exact Quotient.sound ⟨star z, by simpa using hz, by
      have hU : ((U⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = (U : Matrix α α ℂ)ᴴ := by
        rw [← Unitary.star_eq_inv]; rfl
      have hV : ((V⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = (V : Matrix α α ℂ)ᴴ := by
        rw [← Unitary.star_eq_inv]; rfl
      change ((U⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) =
        star z • ((V⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ)
      rw [hU, hV, h, conjTranspose_smul]⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ by
    change toProjUnitary (_ * _ * _) = toProjUnitary (_ * (_ * _)); rw [mul_assoc]
  one_mul a := Quotient.inductionOn a fun _ ↦ by
    change toProjUnitary (1 * _) = toProjUnitary _; rw [one_mul]
  mul_one a := Quotient.inductionOn a fun _ ↦ by
    change toProjUnitary (_ * 1) = toProjUnitary _; rw [mul_one]
  inv_mul_cancel a := Quotient.inductionOn a fun _ ↦ by
    change toProjUnitary (_⁻¹ * _) = toProjUnitary 1; rw [inv_mul_cancel]

/-- Forgetful embedding `ProjectiveUnitary α → ProjectiveMatrix α`. -/
def projectiveUnitaryToMatrix {α : Type*} [Fintype α] [DecidableEq α] (u : ProjectiveUnitary α) :
    ProjectiveMatrix α :=
  Quotient.liftOn u (fun U ↦ toProjMatrix (U : Matrix α α ℂ)) fun _ _ h ↦ Quotient.sound h

@[simp] lemma projectiveUnitaryToMatrix_toProjUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) :
    projectiveUnitaryToMatrix (toProjUnitary U) = toProjMatrix (U : Matrix α α ℂ) := rfl

end ProjectiveOps

private lemma singlePauli_trace_mul (a b : Fin 4) :
    (singlePauli a * singlePauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlePauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singlePauli_mul_self' (a : Fin 4) : singlePauli a * singlePauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singlePauli_conjTranspose' (a : Fin 4) : (singlePauli a)ᴴ = singlePauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [singlePauli]

private lemma signed_singlePauli_inj {s₁ s₂ : Bool} {b₁ b₂ : Fin 4}
    (h : (if s₁ then (-1 : ℂ) else 1) • singlePauli b₁ =
      (if s₂ then (-1 : ℂ) else 1) • singlePauli b₂) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  have htr := congrArg (fun M ↦ (M * singlePauli b₂).trace) h
  simp only [smul_mul_assoc, trace_smul, singlePauli_trace_mul, ↓reduceIte, smul_eq_mul] at htr
  have hb : b₁ = b₂ := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at htr
    rcases mul_eq_zero.mp htr.symm with hs | h2
    · cases s₂ <;> norm_num at hs
    · norm_num at h2
  subst hb; simp only [↓reduceIte] at htr
  have hs := mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htr
  refine ⟨?_, rfl⟩; cases s₁ <;> cases s₂ <;> norm_num at hs <;> rfl

lemma isCliffordSingle_smul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCliffordSingle U) : IsCliffordSingle (z • U) := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
      smul_mul_smul_comm, hzz, one_smul]
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU.1
  · obtain ⟨s, b, h⟩ := hU.2 a
    refine ⟨s, b, ?_⟩
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hzz,
      one_smul, h]

lemma isCliffordSingle_mul {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsCliffordSingle U) (hV : IsCliffordSingle V) : IsCliffordSingle (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun a ↦ ?_⟩
  obtain ⟨s₁, b₁, h₁⟩ := hV.2 a; obtain ⟨s₂, b₂, h₂⟩ := hU.2 b₁
  refine ⟨xor s₁ s₂, b₂, ?_⟩
  calc
    (U * V) * singlePauli a * (U * V)ᴴ
      = U * (V * singlePauli a * Vᴴ) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = (if s₁ then (-1 : ℂ) else 1) • (U * singlePauli b₁ * Uᴴ) := by
        rw [h₁, Matrix.mul_smul, Matrix.smul_mul]
    _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • singlePauli b₂ := by
        rw [h₂, smul_smul]; congr 1; cases s₁ <;> cases s₂ <;> simp

lemma isCliffordSingle_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsCliffordSingle U) : IsCliffordSingle Uᴴ := by
  have hunitL : Uᴴ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU.1
  choose s f hf_eq using hU.2
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hfeq
    have h1 : singlePauli (f a₁) =
        (if s a₁ then (-1 : ℂ) else 1) • (U * singlePauli a₁ * Uᴴ) := by
      rw [hf_eq a₁, smul_smul]; cases s a₁ <;> simp
    have h2 : singlePauli (f a₁) =
        (if s a₂ then (-1 : ℂ) else 1) • (U * singlePauli a₂ * Uᴴ) := by
      rw [hfeq, hf_eq a₂, smul_smul]; cases s a₂ <;> simp
    have heq := congrArg (fun M ↦ Uᴴ * M * U) (h1.symm.trans h2)
    have hcancel (a : Fin 4) : Uᴴ * (U * singlePauli a * Uᴴ) * U = singlePauli a := by
      calc
        Uᴴ * (U * singlePauli a * Uᴴ) * U = (Uᴴ * U) * singlePauli a * (Uᴴ * U) := by
          simp [Matrix.mul_assoc]
        _ = singlePauli a := by simp [hunitL]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hcancel] at heq
    exact (signed_singlePauli_inj heq).2
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  refine ⟨?_, fun b ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hunitL
  · obtain ⟨a, rfl⟩ := hf_surj b
    refine ⟨s a, a, ?_⟩
    have h1 := congrArg (fun M ↦ Uᴴ * M * U) (hf_eq a)
    have hcancel : Uᴴ * (U * singlePauli a * Uᴴ) * U = singlePauli a := by
      calc
        Uᴴ * (U * singlePauli a * Uᴴ) * U = (Uᴴ * U) * singlePauli a * (Uᴴ * U) := by
          simp [Matrix.mul_assoc]
        _ = singlePauli a := by simp [hunitL]
    rw [hcancel, Matrix.mul_smul, Matrix.smul_mul] at h1
    rw [conjTranspose_conjTranspose, h1, smul_smul]; cases s a <;> simp

/-- Predicate lifting `IsCliffordSingle` cleanly to `ProjectiveUnitary (Fin 2)`. -/
def IsProjClifford1 (u : ProjectiveUnitary (Fin 2)) : Prop :=
  Quotient.liftOn u (fun U ↦ IsCliffordSingle (U : Matrix (Fin 2) (Fin 2) ℂ)) fun U V h ↦ by
    rcases h with ⟨z, hz, h⟩
    have hinv : (V : Matrix (Fin 2) (Fin 2) ℂ) = z⁻¹ • (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [h, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)),
        one_smul]
    exact propext
      ⟨fun hU ↦ by rw [hinv]; exact isCliffordSingle_smul_of_norm_eq_one (by simp [hz]) hU,
       fun hV ↦ by rw [h]; exact isCliffordSingle_smul_of_norm_eq_one hz hV⟩

@[simp] lemma isProjClifford1_toProjUnitary (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    IsProjClifford1 (toProjUnitary U) ↔ IsCliffordSingle (U : Matrix (Fin 2) (Fin 2) ℂ) := Iff.rfl

/-- The one-qubit projective Clifford group $\mathcal{C}_1 = N_{U(2)}(\mathcal{P}_1)/U(1)$ as a
subgroup of `ProjectiveUnitary (Fin 2)`. -/
def cliffordSubgroup1 : Subgroup (ProjectiveUnitary (Fin 2)) where
  carrier := {u | IsProjClifford1 u}
  one_mem' := ⟨by simp, fun a ↦ ⟨false, a, by simp⟩⟩
  mul_mem' {a b} := Quotient.inductionOn₂ a b fun U V hU hV ↦ isCliffordSingle_mul hU hV
  inv_mem' {a} := Quotient.inductionOn a fun U hU ↦ by
    have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      rw [← Unitary.star_eq_inv]; rfl
    change IsCliffordSingle ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hinv]
    exact isCliffordSingle_conjTranspose hU

/-- The type of elements of the one-qubit projective Clifford group $\mathcal{C}_1 / U(1)$. -/
abbrev ProjectiveClifford1 : Type := ↥cliffordSubgroup1

/-- Helper sending a `Matrix (Fin 2) (Fin 2) ℂ` witnessing `IsCliffordSingle U` to its canonical
element of `ProjectiveClifford1`. -/
def mkProjClifford1 {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsCliffordSingle U) :
    ProjectiveClifford1 :=
  ⟨toProjUnitary ⟨U, hU.1⟩, show IsProjClifford1 (toProjUnitary ⟨U, hU.1⟩) from hU⟩

/-- **Definition 2.1 (`\label{def:universality-conditions}`, lines 253–260)**:
Three regularity conditions on a distribution $p_2$ on two-qubit Clifford gates $\mathcal{C}_2$:
1. **Bi-invariance**: there exists a subgroup $\mathcal{H} \le \mathcal{C}_1$ acting transitively
   on $\{X, Y, Z\}$ up to sign such that $p_2$ (viewed in $\mathcal{C}_2$) is invariant under left
   and right multiplication by $\mathcal{H} \otimes \mathcal{H}$;
2. **Positive Entanglement**: $p_2$ assigns positive probability to an entangling gate;
3. **Reversibility**: for $U \sim p_2$, $U^\dagger \sim p_2$ up to global phase. -/
structure UniversalityConditions
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) : Prop where
  supp_clifford : ∀ U ∈ p₂.support, IsClifford U
  bi_invariant : ∃ H : Subgroup ProjectiveClifford1,
    (∀ a b : Fin 4, a ≠ 0 → b ≠ 0 →
      ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsCliffordSingle U),
        mkProjClifford1 hU ∈ H ∧
        ∃ s : Bool, U * singlePauli a * Uᴴ = (if s then (-1 : ℂ) else 1) • singlePauli b) ∧
    (∀ h₁ h₂ : ProjectiveClifford1, h₁ ∈ H → h₂ ∈ H →
      PMF.map
        (fun g ↦ projTensor (projectiveUnitaryToMatrix h₁.1)
          (projectiveUnitaryToMatrix h₂.1) * g)
        (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂) ∧
    (∀ h₁ h₂ : ProjectiveClifford1, h₁ ∈ H → h₂ ∈ H →
      PMF.map
        (fun g ↦ g * projTensor (projectiveUnitaryToMatrix h₁.1)
          (projectiveUnitaryToMatrix h₂.1))
        (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂)
  pos_entangling : ∃ U ∈ p₂.support, IsEntanglingGate2 U
  reversible : PMF.map star (PMF.map toProjMatrix p₂) = PMF.map toProjMatrix p₂

end Papers.arxiv_2608_18536
