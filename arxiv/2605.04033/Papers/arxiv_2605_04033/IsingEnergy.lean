module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melki Bino, "Probabilistic-bit Guided CDCL
   for SAT Solving using Ising Consensus Assumptions", arXiv:2605.04033,
   https://arxiv.org/abs/2605.04033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# CNF-to-Ising Energy, Rosenberg Quadratization, and p-bit Update Dynamics

Formalizes the Boolean-to-spin encoding, clause violation energy, quadratic Ising Hamiltonian with
Rosenberg quadratization, and p-bit local-field Gibbs update dynamics from Sections 2 and 3.1–3.2
of Melki Bino, *"Probabilistic-bit Guided CDCL for SAT Solving using Ising Consensus Assumptions"*
(`arXiv:2605.04033`, `main.tex:338-345`, `451-487`, `512-531`).

## Main definitions

* `boolToBit`, `boolToSpin`, `spinToBool`, `assignmentToSpin`, `spinToAssignment`: Boolean
  `{0, 1}` to spin `{-1, +1}` bijection `s_i = 2 x_i - 1` (`main.tex:457-461`, Eq. 6).
* `clauseViolation`, `totalViolation`, `spinViolation`: clause violation indicator `v_a(s)` and
  total violation count `V(s) = ∑ v_a(s)` built directly on `Cslib.Logic.PL.CNF.countUnsat`
  (`main.tex:340-343`, `462-474`, Eqs. 4, 7, 8).
* `IsingHamiltonian`, `IsingHamiltonian.energy`, `IsingHamiltonian.IsCanonical`: quadratic Ising
  Hamiltonian `E(y) = E₀ + hᵀ y + (1/2) yᵀ J y` (`main.tex:476-480`, Eq. 9).
* `rosenbergPenalty`, `rosenbergQuad3`, `cnf3ToIsing`: exact Rosenberg quadratization of clauses
  of length at most `3` into a canonical symmetric zero-diagonal quadratic Ising Hamiltonian over
  combined spins `y = [s; z]` (`main.tex:478-487`).
* `IsingHamiltonian.localField`, `pbitUpdateProb`: effective local field
  `ℓ̃_i = -h_i - ∑_j J_{ij} y_j` and p-bit update probability `(1/2)(1 + tanh(β ℓ̃_i))`
  (`main.tex:518-526`, Eqs. 10, 11).

## Main results

* `totalViolation_eq_sum_clauseViolation`, `totalViolation_eq_zero_iff`: `V(s) = 0 ↔ s ⊨ F`.
* `cnf3ToIsing_isCanonical`, `cnf3ToIsing_energy_ge_violation`,
  `cnf3ToIsing_min_energy_eq_violation`, `cnf3ToIsing_zero_energy_iff`: exact ground-state
  correspondence between the Rosenberg quadratic Ising Hamiltonian and direct CNF violations.
* `energy_diff_eq_two_mul_localField`, `pbitUpdateProb_eq_gibbsConditional`,
  `pbit_detailed_balance`, `pbitUpdateProb_tendsto_one_of_pos`,
  `pbitUpdateProb_tendsto_zero_of_neg`: exact Gibbs conditional identity, detailed balance, and
  hot/cold annealing limits of the p-bit update rule.
-/

public section

namespace Papers.arxiv_2605_04033

open Cslib.Logic.PL
open scoped BigOperators

/-! ### Boolean-to-spin mapping (`main.tex:457-461`, Eq. 6) -/

/-- Boolean value encoded as a real bit in `{0, 1}`. -/
@[expose] def boolToBit (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Boolean value encoded as an Ising spin `s = 2x - 1 ∈ {-1, +1}` (`main.tex:460`, Eq. 6). -/
@[expose] def boolToSpin (b : Bool) : ℝ :=
  2 * boolToBit b - 1

/-- Decode a real spin back to a Boolean value via its sign (`+1 ↦ true`, `-1 ↦ false`). -/
@[expose] noncomputable def spinToBool (s : ℝ) : Bool :=
  decide (0 ≤ s)

/-- Map a Boolean assignment `σ : V → Bool` to its Ising spin vector `s_i = 2 x_i - 1`. -/
@[expose] def assignmentToSpin {V : Type*} (σ : V → Bool) (v : V) : ℝ :=
  boolToSpin (σ v)

/-- Decode a real spin vector `s : V → ℝ` back to a Boolean assignment. -/
@[expose] noncomputable def spinToAssignment {V : Type*} (s : V → ℝ) (v : V) : Bool :=
  spinToBool (s v)

@[simp] theorem boolToBit_true : boolToBit true = 1 := rfl

@[simp] theorem boolToBit_false : boolToBit false = 0 := rfl

@[simp] theorem boolToSpin_true : boolToSpin true = 1 := by
  norm_num [boolToSpin, boolToBit]

@[simp] theorem boolToSpin_false : boolToSpin false = -1 := by
  norm_num [boolToSpin, boolToBit]

/-- Every encoded spin satisfies `s ∈ {-1, +1}`. -/
theorem boolToSpin_eq_one_or_neg_one (b : Bool) : boolToSpin b = 1 ∨ boolToSpin b = -1 := by
  cases b <;> simp

/-- Every encoded spin has unit absolute value. -/
@[simp] theorem abs_boolToSpin (b : Bool) : |boolToSpin b| = 1 := by
  cases b <;> simp

/-- Every encoded spin squares to `1`. -/
@[simp] theorem boolToSpin_sq (b : Bool) : boolToSpin b ^ 2 = 1 := by
  cases b <;> simp

/-- Every encoded spin satisfies `s * s = 1`. -/
@[simp] theorem boolToSpin_mul_self (b : Bool) : boolToSpin b * boolToSpin b = 1 := by
  cases b <;> simp

/-- Encoding a Boolean value as a spin is injective. -/
theorem boolToSpin_injective : Function.Injective boolToSpin := by
  intro a b h
  cases a <;> cases b <;> simp_all <;> norm_num at h

/-- `spinToBool` is a left inverse to `boolToSpin`. -/
@[simp] theorem spinToBool_boolToSpin (b : Bool) : spinToBool (boolToSpin b) = b := by
  cases b <;> norm_num [spinToBool]

/-- `boolToSpin` recovers any spin `s ∈ {-1, +1}` from `spinToBool s`. -/
theorem boolToSpin_spinToBool {s : ℝ} (hs : s = 1 ∨ s = -1) :
    boolToSpin (spinToBool s) = s := by
  rcases hs with rfl | rfl <;> norm_num [spinToBool]

/-- `spinToAssignment` is a left inverse to `assignmentToSpin`. -/
@[simp] theorem spinToAssignment_assignmentToSpin {V : Type*} (σ : V → Bool) :
    spinToAssignment (assignmentToSpin σ) = σ := by
  funext v
  exact spinToBool_boolToSpin (σ v)

/-- `assignmentToSpin` recovers any `{-1, +1}` spin vector from `spinToAssignment`. -/
theorem assignmentToSpin_spinToAssignment {V : Type*} {s : V → ℝ}
    (hs : ∀ v, s v = 1 ∨ s v = -1) :
    assignmentToSpin (spinToAssignment s) = s := by
  funext v
  exact boolToSpin_spinToBool (hs v)

/-! ### Clause violation energy (`main.tex:340-343`, `462-474`, Eqs. 4, 7, 8) -/

/-- Clause violation indicator `v_a(s) ∈ {0, 1}`: `1` if `c` is falsified by `σ`, `0` if
satisfied (`main.tex:464-468`, Eq. 7). -/
@[expose] def clauseViolation {V : Type*} (σ : V → Bool) (c : Clause V) : ℕ :=
  if c.eval σ then 0 else 1

/-- Total CNF violation count `V(s) = ∑_{a=1}^m v_a(s)`, reusing `Cslib.Logic.PL.CNF.countUnsat`
(`main.tex:341`, `472`, Eqs. 4, 8). -/
@[expose] def totalViolation {V : Type*} (σ : V → Bool) (φ : CNF V) : ℕ :=
  φ.countUnsat σ

/-- Direct CNF violation count evaluated on a real spin vector `s : V → ℝ`. -/
@[expose] noncomputable def spinViolation {V : Type*} (s : V → ℝ) (φ : CNF V) : ℕ :=
  totalViolation (spinToAssignment s) φ

/-- `totalViolation` equals the sum of clause violation indicators `∑ v_a(s)`. -/
theorem totalViolation_eq_sum_clauseViolation {V : Type*} (σ : V → Bool) (φ : CNF V) :
    totalViolation σ φ = (φ.map (clauseViolation σ)).sum := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [totalViolation, CNF.countUnsat, List.countP_cons, List.map_cons, List.sum_cons,
      clauseViolation] at ih ⊢
    cases c.eval σ <;> simp [ih, Nat.add_comm]

/-- `V(s) = 0` if and only if `σ` satisfies `φ` (`main.tex:474`). -/
theorem totalViolation_eq_zero_iff {V : Type*} {σ : V → Bool} {φ : CNF V} :
    totalViolation σ φ = 0 ↔ φ.eval σ = true :=
  CNF.countUnsat_eq_zero_iff

/-- The total violation count never exceeds the number of clauses. -/
theorem totalViolation_le_length {V : Type*} (σ : V → Bool) (φ : CNF V) :
    totalViolation σ φ ≤ φ.length :=
  CNF.countUnsat_le_length σ φ

/-- Evaluating `spinViolation` on `assignmentToSpin σ` recovers `totalViolation σ φ`. -/
@[simp] theorem spinViolation_assignmentToSpin {V : Type*} (σ : V → Bool) (φ : CNF V) :
    spinViolation (assignmentToSpin σ) φ = totalViolation σ φ := by
  simp [spinViolation]

/-- A spin vector achieves zero violation count iff its decoded Boolean assignment satisfies `φ`. -/
theorem spinViolation_eq_zero_iff {V : Type*} {s : V → ℝ} {φ : CNF V} :
    spinViolation s φ = 0 ↔ φ.eval (spinToAssignment s) = true :=
  totalViolation_eq_zero_iff

/-! ### Quadratic Ising Hamiltonian (`main.tex:476-480`, Eq. 9) -/

/-- A quadratic Ising Hamiltonian `E(y) = E₀ + hᵀ y + (1/2) yᵀ J y` over spin index type `ι`
(`main.tex:478`, Eq. 9). -/
@[ext]
structure IsingHamiltonian (ι : Type*) where
  /-- Constant energy offset `E₀`. -/
  offset : ℝ
  /-- Linear bias vector `h`. -/
  bias : ι → ℝ
  /-- Quadratic coupling matrix `J`. -/
  coupling : Matrix ι ι ℝ

namespace IsingHamiltonian

variable {ι : Type*}

/-- Canonical Ising coupling condition: `J` is symmetric with zero diagonal (`J_{ii} = 0`). -/
def IsCanonical (H : IsingHamiltonian ι) : Prop :=
  H.coupling.IsSymm ∧ ∀ i, H.coupling i i = 0

/-- Energy `E(y) = E₀ + hᵀ y + (1/2) yᵀ J y` of a spin configuration `y : ι → ℝ`
(`main.tex:478`, Eq. 9). -/
noncomputable def energy [Fintype ι] (H : IsingHamiltonian ι) (y : ι → ℝ) : ℝ :=
  H.offset + ∑ i : ι, H.bias i * y i +
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, y i * H.coupling i j * y j

/-- Effective local field `ℓ̃_i = -h_i - ∑_j J_{ij} y_j` at spin `i` (`main.tex:519`, Eq. 10). -/
def localField [Fintype ι] (H : IsingHamiltonian ι) (y : ι → ℝ) (i : ι) : ℝ :=
  -H.bias i - ∑ j : ι, H.coupling i j * y j

/-- Zero Hamiltonian with vanishing offset, biases, and couplings. -/
def zero : IsingHamiltonian ι :=
  ⟨0, fun _ ↦ 0, 0⟩

/-- Constant energy Hamiltonian `E(y) = c`. -/
def const (c : ℝ) : IsingHamiltonian ι :=
  ⟨c, fun _ ↦ 0, 0⟩

/-- Single-spin linear Hamiltonian `E(y) = c · y_i`. -/
def linear [DecidableEq ι] (i : ι) (c : ℝ) : IsingHamiltonian ι :=
  ⟨0, fun k ↦ if k = i then c else 0, 0⟩

/-- Quadratic pair Hamiltonian representing `c · y_i · y_j` on `{-1, +1}` spins while keeping
`J` symmetric with zero diagonal: diagonal products `y_i² = 1` are folded into `offset`. -/
def pair [DecidableEq ι] (i j : ι) (c : ℝ) : IsingHamiltonian ι :=
  if i = j then
    const c
  else
    ⟨0, fun _ ↦ 0, Matrix.of fun a b ↦ if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else 0⟩

/-- Pointwise sum of two Ising Hamiltonians. -/
def add (H₁ H₂ : IsingHamiltonian ι) : IsingHamiltonian ι :=
  ⟨H₁.offset + H₂.offset, fun i ↦ H₁.bias i + H₂.bias i, H₁.coupling + H₂.coupling⟩

/-- Scalar multiple of an Ising Hamiltonian. -/
def smul (r : ℝ) (H : IsingHamiltonian ι) : IsingHamiltonian ι :=
  ⟨r * H.offset, fun i ↦ r * H.bias i, r • H.coupling⟩

/-- Quadratic Hamiltonian for the product `(α₁ + β₁ y_{i₁})(α₂ + β₂ y_{i₂})` on `{-1, +1}`
spins. -/
def affineMul [DecidableEq ι] (α₁ β₁ : ℝ) (i₁ : ι) (α₂ β₂ : ℝ) (i₂ : ι) :
    IsingHamiltonian ι :=
  add (add (const (α₁ * α₂)) (linear i₁ (β₁ * α₂)))
    (add (linear i₂ (α₁ * β₂)) (pair i₁ i₂ (β₁ * β₂)))

theorem isCanonical_zero : (zero : IsingHamiltonian ι).IsCanonical := by
  refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem isCanonical_const (c : ℝ) : (const (ι := ι) c).IsCanonical := by
  refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem isCanonical_linear [DecidableEq ι] (i : ι) (c : ℝ) :
    (linear i c).IsCanonical := by
  refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem isCanonical_pair [DecidableEq ι] (i j : ι) (c : ℝ) :
    (pair i j c).IsCanonical := by
  unfold pair
  split_ifs with h
  · exact isCanonical_const c
  · refine ⟨Matrix.IsSymm.ext fun a b ↦ ?_, fun a ↦ ?_⟩
    · simp only [Matrix.of_apply]
      by_cases hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · have hba : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
        simp [hab, hba]
      · have hba : ¬((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
        simp [hab, hba]
    · simp only [Matrix.of_apply]
      have hne : ¬((a = i ∧ a = j) ∨ (a = j ∧ a = i)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h rfl
      simp [hne]

theorem isCanonical_add {H₁ H₂ : IsingHamiltonian ι}
    (h₁ : H₁.IsCanonical) (h₂ : H₂.IsCanonical) : (add H₁ H₂).IsCanonical := by
  refine ⟨h₁.1.add h₂.1, fun i ↦ ?_⟩
  simp [add, h₁.2 i, h₂.2 i]

theorem isCanonical_smul (r : ℝ) {H : IsingHamiltonian ι} (h : H.IsCanonical) :
    (smul r H).IsCanonical := by
  refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp [smul, h.1.apply i j]
  · simp [smul, h.2 i]

theorem isCanonical_affineMul [DecidableEq ι] (α₁ β₁ : ℝ) (i₁ : ι) (α₂ β₂ : ℝ) (i₂ : ι) :
    (affineMul α₁ β₁ i₁ α₂ β₂ i₂).IsCanonical :=
  isCanonical_add
    (isCanonical_add (isCanonical_const _) (isCanonical_linear _ _))
    (isCanonical_add (isCanonical_linear _ _) (isCanonical_pair _ _ _))

@[simp] theorem energy_zero [Fintype ι] (y : ι → ℝ) :
    (zero : IsingHamiltonian ι).energy y = 0 := by
  simp [energy, zero]

@[simp] theorem energy_const [Fintype ι] (c : ℝ) (y : ι → ℝ) :
    (const (ι := ι) c).energy y = c := by
  simp [energy, const]

@[simp] theorem energy_linear [Fintype ι] [DecidableEq ι] (i : ι) (c : ℝ) (y : ι → ℝ) :
    (linear i c).energy y = c * y i := by
  simp [energy, linear]

theorem energy_pair [Fintype ι] [DecidableEq ι] (i j : ι) (c : ℝ) {y : ι → ℝ}
    (hy : ∀ k, y k * y k = 1) :
    (pair i j c).energy y = c * y i * y j := by
  unfold pair
  split_ifs with h
  · subst h
    simp [energy_const, mul_assoc, hy i]
  · simp only [energy, zero_add, zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]
    have hsum : ∑ a : ι, ∑ b : ι,
        y a * (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else 0) * y b =
        y i * c * y j + y j * c * y i := by
      have hinner : ∀ a : ι,
          (∑ b : ι, y a * (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else 0) * y b) =
            (if a = i then y i * c * y j else 0) + (if a = j then y j * c * y i else 0) := by
        intro a
        by_cases hai : a = i
        · subst hai
          simp [h]
        · by_cases haj : a = j
          · subst haj
            simp [hai]
          · simp [hai, haj]
      simp_rw [hinner, Finset.sum_add_distrib]
      simp
    rw [hsum]
    ring

theorem energy_add [Fintype ι] (H₁ H₂ : IsingHamiltonian ι) (y : ι → ℝ) :
    (add H₁ H₂).energy y = H₁.energy y + H₂.energy y := by
  simp only [energy, add, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem energy_smul [Fintype ι] (r : ℝ) (H : IsingHamiltonian ι) (y : ι → ℝ) :
    (smul r H).energy y = r * H.energy y := by
  simp only [energy, smul, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∑ i : ι, r * H.bias i * y i = r * ∑ i : ι, H.bias i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : ι, ∑ j : ι, y i * (r * H.coupling i j) * y j =
      r * ∑ i : ι, ∑ j : ι, y i * H.coupling i j * y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

theorem energy_affineMul [Fintype ι] [DecidableEq ι] (α₁ β₁ : ℝ) (i₁ : ι) (α₂ β₂ : ℝ) (i₂ : ι)
    {y : ι → ℝ} (hy : ∀ k, y k * y k = 1) :
    (affineMul α₁ β₁ i₁ α₂ β₂ i₂).energy y = (α₁ + β₁ * y i₁) * (α₂ + β₂ * y i₂) := by
  simp only [affineMul, energy_add, energy_const, energy_linear, energy_pair _ _ _ hy]
  ring

/-! ### Local field and Gibbs energy difference (`main.tex:518-526`, Eqs. 10, 11) -/

/-- When `J_{ii} = 0`, the local field at spin `i` is independent of the value of `y_i`. -/
theorem localField_update_self [Fintype ι] [DecidableEq ι] {H : IsingHamiltonian ι} {i : ι}
    (hdiag : H.coupling i i = 0) (y : ι → ℝ) (c : ℝ) :
    H.localField (Function.update y i c) i = H.localField y i := by
  unfold localField
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp [hdiag]
  · simp [Function.update_of_ne hj]

/-- For a canonical Ising Hamiltonian (`Jᵀ = J`, `J_{ii} = 0`), flipping spin `i` from `+1` to
`-1` changes the energy by `2 ℓ̃_i`. -/
theorem energy_diff_eq_two_mul_localField [Fintype ι] [DecidableEq ι]
    {H : IsingHamiltonian ι} (hH : H.IsCanonical) (y : ι → ℝ) (i : ι) :
    H.energy (Function.update y i (-1)) - H.energy (Function.update y i 1) =
      2 * H.localField y i := by
  obtain ⟨hsymm, hdiag⟩ := hH
  let yneg := Function.update y i (-1)
  let ypos := Function.update y i 1
  have hlin : (∑ k : ι, H.bias k * yneg k) - (∑ k : ι, H.bias k * ypos k) =
      -2 * H.bias i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [yneg, ypos]; ring
    · intro k _ hki
      simp [yneg, ypos, Function.update_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad_term : ∀ a b : ι,
      yneg a * H.coupling a b * yneg b - ypos a * H.coupling a b * ypos b =
        (if a = i then -2 * (H.coupling i b * y b) else 0) +
        (if b = i then -2 * (H.coupling i a * y a) else 0) := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb
      simp [hdiag]
    · subst ha
      simp only [↓reduceIte, hb, add_zero, yneg, ypos, Function.update_self,
        Function.update_of_ne hb]
      ring
    · subst hb
      simp only [ha, ↓reduceIte, zero_add, yneg, ypos, Function.update_self,
        Function.update_of_ne ha, hsymm.apply b a]
      ring
    · simp [ha, hb, yneg, ypos]
  have hquad : (∑ a : ι, ∑ b : ι, yneg a * H.coupling a b * yneg b) -
      (∑ a : ι, ∑ b : ι, ypos a * H.coupling a b * ypos b) =
      -4 * ∑ j : ι, H.coupling i j * y j := by
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ a : ι,
        (∑ b : ι, yneg a * H.coupling a b * yneg b) -
          (∑ b : ι, ypos a * H.coupling a b * ypos b) =
          (if a = i then -2 * ∑ b : ι, H.coupling i b * y b else 0) +
          -2 * (H.coupling i a * y a) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      simp_rw [hquad_term a, Finset.sum_add_distrib]
      congr 1
      · split_ifs <;> simp [Finset.mul_sum]
      · simp
    simp_rw [hstep, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    ring
  simp only [energy, localField]
  linarith

end IsingHamiltonian

/-! ### Rosenberg quadratization of `(≤ 3)`-CNF formulas (`main.tex:476-487`, Eq. 9) -/

/-- Rosenberg quadratization penalty `P(u₁, u₂, w) = u₁ u₂ - 2 u₁ w - 2 u₂ w + 3 w` enforcing
`w = u₁ u₂` on `{0, 1}` variables (`main.tex:481-482`). -/
@[expose] def rosenbergPenalty (u₁ u₂ w : ℝ) : ℝ :=
  u₁ * u₂ - 2 * u₁ * w - 2 * u₂ * w + 3 * w

/-- Rosenberg quadratic energy for a 3-literal clause falsification product `u₁ u₂ u₃` with
auxiliary binary variable `w` and penalty weight `M`. -/
@[expose] def rosenbergQuad3 (M u₁ u₂ u₃ w : ℝ) : ℝ :=
  w * u₃ + M * rosenbergPenalty u₁ u₂ w

/-- On binary inputs `u₁, u₂, w ∈ {0, 1}`, the Rosenberg penalty is nonnegative. -/
theorem rosenbergPenalty_nonneg (b₁ b₂ bw : Bool) :
    0 ≤ rosenbergPenalty (boolToBit b₁) (boolToBit b₂) (boolToBit bw) := by
  cases b₁ <;> cases b₂ <;> cases bw <;> norm_num [rosenbergPenalty]

/-- On binary inputs, the Rosenberg penalty vanishes iff `bw = (b₁ && b₂)`. -/
theorem rosenbergPenalty_eq_zero_iff (b₁ b₂ bw : Bool) :
    rosenbergPenalty (boolToBit b₁) (boolToBit b₂) (boolToBit bw) = 0 ↔ bw = (b₁ && b₂) := by
  cases b₁ <;> cases b₂ <;> cases bw <;> norm_num [rosenbergPenalty]

/-- On binary inputs, any mismatch `bw ≠ (b₁ && b₂)` incurs Rosenberg penalty at least `1`. -/
theorem rosenbergPenalty_ge_one_of_ne {b₁ b₂ bw : Bool} (h : bw ≠ (b₁ && b₂)) :
    1 ≤ rosenbergPenalty (boolToBit b₁) (boolToBit b₂) (boolToBit bw) := by
  cases b₁ <;> cases b₂ <;> cases bw <;> simp_all [rosenbergPenalty] <;> norm_num

/-- For penalty weight `M ≥ 1`, the Rosenberg quadratic 3-clause energy always upper-bounds the
exact cubic falsification product `u₁ u₂ u₃`. -/
theorem rosenbergQuad3_ge_prod {M : ℝ} (hM : 1 ≤ M) (b₁ b₂ b₃ bw : Bool) :
    boolToBit b₁ * boolToBit b₂ * boolToBit b₃ ≤
      rosenbergQuad3 M (boolToBit b₁) (boolToBit b₂) (boolToBit b₃) (boolToBit bw) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases bw <;>
    simp [rosenbergQuad3, rosenbergPenalty] <;> linarith

/-- Setting the auxiliary bit to `b₁ && b₂` achieves exact equality `rosenbergQuad3 = u₁ u₂ u₃`. -/
theorem rosenbergQuad3_eq_prod_of_eq (M : ℝ) (b₁ b₂ b₃ : Bool) :
    rosenbergQuad3 M (boolToBit b₁) (boolToBit b₂) (boolToBit b₃) (boolToBit (b₁ && b₂)) =
      boolToBit b₁ * boolToBit b₂ * boolToBit b₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num [rosenbergQuad3, rosenbergPenalty]

/-- For `M > 1`, achieving zero Rosenberg 3-clause energy forces both clause satisfaction
(`u₁ u₂ u₃ = 0`) and exact auxiliary-bit consistency (`bw = (b₁ && b₂)`). -/
theorem rosenbergQuad3_eq_zero_iff {M : ℝ} (hM : 1 < M) (b₁ b₂ b₃ bw : Bool) :
    rosenbergQuad3 M (boolToBit b₁) (boolToBit b₂) (boolToBit b₃) (boolToBit bw) = 0 ↔
      (b₁ && b₂ && b₃) = false ∧ bw = (b₁ && b₂) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases bw <;>
    simp only [rosenbergQuad3, rosenbergPenalty, boolToBit_true, boolToBit_false] <;>
    constructor <;> intro h <;>
    first | decide | linarith | exact absurd h (by decide)

/-- Falsification Boolean of a single literal `l` under assignment `σ`. -/
@[expose] def litFalsified {V : Type*} (σ : V → Bool) (l : Literal V) : Bool :=
  !Literal.eval σ l

/-- The real falsification bit of `l = (v, b)` equals `(1 - boolToSpin b * boolToSpin (σ v)) / 2`.
-/
theorem boolToBit_litFalsified {V : Type*} (σ : V → Bool) (l : Literal V) :
    boolToBit (litFalsified σ l) =
      (1 / 2 : ℝ) + (-(boolToSpin l.2) / 2) * assignmentToSpin σ l.1 := by
  obtain ⟨v, b⟩ := l
  cases h : σ v <;> cases b <;>
    simp [litFalsified, Literal.eval, assignmentToSpin, h] <;> norm_num

/-- Clause violation indicator as a real product of literal falsification bits for `c.length ≤ 3`.
-/
theorem clauseViolation_cast_eq_prod_three {V : Type*} (σ : V → Bool) (l₁ l₂ l₃ : Literal V) :
    (clauseViolation σ [l₁, l₂, l₃] : ℝ) =
      boolToBit (litFalsified σ l₁) * boolToBit (litFalsified σ l₂) *
        boolToBit (litFalsified σ l₃) := by
  simp only [clauseViolation, Clause.eval_cons, Clause.eval_nil, Bool.or_false, litFalsified]
  cases Literal.eval σ l₁ <;> cases Literal.eval σ l₂ <;> cases Literal.eval σ l₃ <;>
    norm_num

/-- Clause violation indicator as a real product for binary clauses. -/
theorem clauseViolation_cast_eq_prod_two {V : Type*} (σ : V → Bool) (l₁ l₂ : Literal V) :
    (clauseViolation σ [l₁, l₂] : ℝ) =
      boolToBit (litFalsified σ l₁) * boolToBit (litFalsified σ l₂) := by
  simp only [clauseViolation, Clause.eval_cons, Clause.eval_nil, Bool.or_false, litFalsified]
  cases Literal.eval σ l₁ <;> cases Literal.eval σ l₂ <;> norm_num

/-- Clause violation indicator as a real bit for unit clauses. -/
theorem clauseViolation_cast_eq_one {V : Type*} (σ : V → Bool) (l₁ : Literal V) :
    (clauseViolation σ [l₁] : ℝ) = boolToBit (litFalsified σ l₁) := by
  simp only [clauseViolation, Clause.eval_cons, Clause.eval_nil, Bool.or_false, litFalsified]
  cases Literal.eval σ l₁ <;> norm_num

/-- Canonical quadratic Ising Hamiltonian encoding a single clause of length `≤ 3` over combined
spins `y = [s; z] : Fin n ⊕ Fin m`, using auxiliary spin `Sum.inr a` for 3-literal clauses via
Rosenberg quadratization (`main.tex:478-487`). -/
noncomputable def clauseToIsing {n m : ℕ} (M : ℝ) (a : Fin m) :
    Clause (Fin n) → IsingHamiltonian (Fin n ⊕ Fin m)
  | [] => IsingHamiltonian.const 1
  | [l₁] =>
      IsingHamiltonian.add (IsingHamiltonian.const (1 / 2))
        (IsingHamiltonian.linear (Sum.inl l₁.1) (-(boolToSpin l₁.2) / 2))
  | [l₁, l₂] =>
      IsingHamiltonian.affineMul
        (1 / 2) (-(boolToSpin l₁.2) / 2) (Sum.inl l₁.1)
        (1 / 2) (-(boolToSpin l₂.2) / 2) (Sum.inl l₂.1)
  | [l₁, l₂, l₃] =>
      let Hwu3 := IsingHamiltonian.affineMul
        (1 / 2) (1 / 2) (Sum.inr a)
        (1 / 2) (-(boolToSpin l₃.2) / 2) (Sum.inl l₃.1)
      let Hu1u2 := IsingHamiltonian.affineMul
        (1 / 2) (-(boolToSpin l₁.2) / 2) (Sum.inl l₁.1)
        (1 / 2) (-(boolToSpin l₂.2) / 2) (Sum.inl l₂.1)
      let Hu1w := IsingHamiltonian.affineMul
        (1 / 2) (-(boolToSpin l₁.2) / 2) (Sum.inl l₁.1)
        (1 / 2) (1 / 2) (Sum.inr a)
      let Hu2w := IsingHamiltonian.affineMul
        (1 / 2) (-(boolToSpin l₂.2) / 2) (Sum.inl l₂.1)
        (1 / 2) (1 / 2) (Sum.inr a)
      let Hw := IsingHamiltonian.add (IsingHamiltonian.const (1 / 2))
        (IsingHamiltonian.linear (Sum.inr a) (1 / 2))
      let Hpen := IsingHamiltonian.add
        (IsingHamiltonian.add Hu1u2 (IsingHamiltonian.smul (-2) Hu1w))
        (IsingHamiltonian.add (IsingHamiltonian.smul (-2) Hu2w) (IsingHamiltonian.smul 3 Hw))
      IsingHamiltonian.add Hwu3 (IsingHamiltonian.smul M Hpen)
  | _ :: _ :: _ :: _ :: _ => IsingHamiltonian.zero

/-- Optimal Rosenberg auxiliary bit for clause `c` under assignment `σ` (`false` when no auxiliary
spin is needed). -/
@[expose] def optimalAuxBit {n : ℕ} (σ : Fin n → Bool) : Clause (Fin n) → Bool
  | [l₁, l₂, _] => litFalsified σ l₁ && litFalsified σ l₂
  | _ => false

theorem clauseToIsing_isCanonical {n m : ℕ} (M : ℝ) (a : Fin m) (c : Clause (Fin n)) :
    (clauseToIsing M a c).IsCanonical := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, rest⟩⟩⟩⟩
  · exact IsingHamiltonian.isCanonical_const 1
  · exact IsingHamiltonian.isCanonical_add (IsingHamiltonian.isCanonical_const _)
      (IsingHamiltonian.isCanonical_linear _ _)
  · exact IsingHamiltonian.isCanonical_affineMul _ _ _ _ _ _
  · exact IsingHamiltonian.isCanonical_add
      (IsingHamiltonian.isCanonical_affineMul _ _ _ _ _ _)
      (IsingHamiltonian.isCanonical_smul M
        (IsingHamiltonian.isCanonical_add
          (IsingHamiltonian.isCanonical_add
            (IsingHamiltonian.isCanonical_affineMul _ _ _ _ _ _)
            (IsingHamiltonian.isCanonical_smul _
              (IsingHamiltonian.isCanonical_affineMul _ _ _ _ _ _)))
          (IsingHamiltonian.isCanonical_add
            (IsingHamiltonian.isCanonical_smul _
              (IsingHamiltonian.isCanonical_affineMul _ _ _ _ _ _))
            (IsingHamiltonian.isCanonical_smul _
              (IsingHamiltonian.isCanonical_add (IsingHamiltonian.isCanonical_const _)
                (IsingHamiltonian.isCanonical_linear _ _))))))
  · exact IsingHamiltonian.isCanonical_zero

/-- Helper: every entry of `Sum.elim (assignmentToSpin s) (assignmentToSpin z)` squares to `1`. -/
private theorem combinedSpin_mul_self {n m : ℕ} (s : Fin n → Bool) (z : Fin m → Bool)
    (k : Fin n ⊕ Fin m) :
    Sum.elim (assignmentToSpin s) (assignmentToSpin z) k *
      Sum.elim (assignmentToSpin s) (assignmentToSpin z) k = 1 := by
  cases k with
  | inl i => exact boolToSpin_mul_self (s i)
  | inr a => exact boolToSpin_mul_self (z a)

/-- Helper: `(1 / 2) + (1 / 2) * boolToSpin b = boolToBit b`. -/
private theorem half_add_half_boolToSpin (b : Bool) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * boolToSpin b = boolToBit b := by
  cases b <;> norm_num

/-- Helper: Rosenberg energy formula for a 3-literal clause. -/
private theorem clauseToIsing_three_energy {n m : ℕ} (M : ℝ) (a : Fin m)
    (l₁ l₂ l₃ : Literal (Fin n)) (s : Fin n → Bool) (z : Fin m → Bool) :
    (clauseToIsing M a [l₁, l₂, l₃]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) =
      rosenbergQuad3 M (boolToBit (litFalsified s l₁)) (boolToBit (litFalsified s l₂))
        (boolToBit (litFalsified s l₃)) (boolToBit (z a)) := by
  have hy := combinedSpin_mul_self s z
  have hw : (1 / 2 : ℝ) + (1 / 2 : ℝ) * assignmentToSpin z a = boolToBit (z a) :=
    half_add_half_boolToSpin (z a)
  simp only [clauseToIsing, IsingHamiltonian.energy_add, IsingHamiltonian.energy_smul,
    IsingHamiltonian.energy_const, IsingHamiltonian.energy_linear,
    IsingHamiltonian.energy_affineMul _ _ _ _ _ _ hy, Sum.elim_inl, Sum.elim_inr,
    ← boolToBit_litFalsified, hw, rosenbergQuad3, rosenbergPenalty]
  ring

/-- Exact energy formula for `clauseToIsing` on any clause of length `≤ 3`. -/
theorem clauseToIsing_energy_ge {n m : ℕ} {M : ℝ} (hM : 1 ≤ M) (a : Fin m)
    {c : Clause (Fin n)} (hc : c.length ≤ 3) (s : Fin n → Bool) (z : Fin m → Bool) :
    (clauseViolation s c : ℝ) ≤
      (clauseToIsing M a c).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) := by
  have hy := combinedSpin_mul_self s z
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, rest⟩⟩⟩⟩
  · simp [clauseToIsing, clauseViolation]
  · rw [clauseViolation_cast_eq_one, boolToBit_litFalsified]
    simp [clauseToIsing, IsingHamiltonian.energy_add]
  · rw [clauseViolation_cast_eq_prod_two, boolToBit_litFalsified, boolToBit_litFalsified]
    simp [clauseToIsing, IsingHamiltonian.energy_affineMul _ _ _ _ _ _ hy]
  · rw [clauseViolation_cast_eq_prod_three, clauseToIsing_three_energy]
    exact rosenbergQuad3_ge_prod hM _ _ _ _
  · simp at hc; omega

/-- Optimal auxiliary spin matches the exact clause violation indicator for every clause of
length `≤ 3`. -/
theorem clauseToIsing_energy_optimal {n m : ℕ} (M : ℝ) (a : Fin m)
    {c : Clause (Fin n)} (hc : c.length ≤ 3) (s : Fin n → Bool) (z : Fin m → Bool)
    (hz : z a = optimalAuxBit s c) :
    (clauseToIsing M a c).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) =
      (clauseViolation s c : ℝ) := by
  have hy := combinedSpin_mul_self s z
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, rest⟩⟩⟩⟩
  · simp [clauseToIsing, clauseViolation]
  · rw [clauseViolation_cast_eq_one, boolToBit_litFalsified]
    simp [clauseToIsing, IsingHamiltonian.energy_add]
  · rw [clauseViolation_cast_eq_prod_two, boolToBit_litFalsified, boolToBit_litFalsified]
    simp [clauseToIsing, IsingHamiltonian.energy_affineMul _ _ _ _ _ _ hy]
  · rw [clauseViolation_cast_eq_prod_three, clauseToIsing_three_energy, hz, optimalAuxBit,
      rosenbergQuad3_eq_prod_of_eq]
  · simp at hc; omega

/-- Sum a list of Ising Hamiltonians. -/
def sumHamiltonians {ι : Type*} : List (IsingHamiltonian ι) → IsingHamiltonian ι
  | [] => IsingHamiltonian.zero
  | H :: Hs => IsingHamiltonian.add H (sumHamiltonians Hs)

theorem isCanonical_sumHamiltonians {ι : Type*} {Hs : List (IsingHamiltonian ι)}
    (h : ∀ H ∈ Hs, H.IsCanonical) : (sumHamiltonians Hs).IsCanonical := by
  induction Hs with
  | nil => exact IsingHamiltonian.isCanonical_zero
  | cons H Hs ih =>
    exact IsingHamiltonian.isCanonical_add (h H List.mem_cons_self)
      (ih fun H' hH' ↦ h H' (List.mem_cons_of_mem _ hH'))

theorem energy_sumHamiltonians {ι : Type*} [Fintype ι] (Hs : List (IsingHamiltonian ι))
    (y : ι → ℝ) :
    (sumHamiltonians Hs).energy y = (Hs.map (fun H ↦ H.energy y)).sum := by
  induction Hs with
  | nil => simp [sumHamiltonians]
  | cons H Hs ih =>
    simp [sumHamiltonians, IsingHamiltonian.energy_add, ih]

/-- Rosenberg quadratic Ising Hamiltonian for any CNF formula `φ` over `Fin n` with clauses of
length `≤ 3`, using one auxiliary spin per clause (`main.tex:476-487`, Eq. 9). -/
noncomputable def cnf3ToIsing {n : ℕ} (M : ℝ) (φ : CNF (Fin n)) :
    IsingHamiltonian (Fin n ⊕ Fin φ.length) :=
  sumHamiltonians ((List.finRange φ.length).map fun a ↦ clauseToIsing M a φ[a.1])

/-- `cnf3ToIsing` always produces a canonical (`Jᵀ = J`, `J_{ii} = 0`) Ising Hamiltonian. -/
theorem cnf3ToIsing_isCanonical {n : ℕ} (M : ℝ) (φ : CNF (Fin n)) :
    (cnf3ToIsing M φ).IsCanonical := by
  refine isCanonical_sumHamiltonians fun H hH ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hH
  exact clauseToIsing_isCanonical M a φ[a.1]

/-- Helper expressing `totalViolation` as a `Fin φ.length` sum. -/
private theorem totalViolation_cast_eq_finSum {n : ℕ} (s : Fin n → Bool) (φ : CNF (Fin n)) :
    (totalViolation s φ : ℝ) = ∑ a : Fin φ.length, (clauseViolation s φ[a.1] : ℝ) := by
  rw [totalViolation_eq_sum_clauseViolation, Nat.cast_list_sum, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- For `M ≥ 1`, the Rosenberg Ising Hamiltonian energy `E(s, z)` upper-bounds the direct CNF
violation count `V(s)` for every original spin vector `s` and every auxiliary spin vector `z`. -/
theorem cnf3ToIsing_energy_ge_violation {n : ℕ} {M : ℝ} (hM : 1 ≤ M) {φ : CNF (Fin n)}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (s : Fin n → Bool) (z : Fin φ.length → Bool) :
    (totalViolation s φ : ℝ) ≤
      (cnf3ToIsing M φ).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) := by
  rw [cnf3ToIsing, energy_sumHamiltonians, List.map_map, Function.comp_def,
    totalViolation_cast_eq_finSum]
  have hsum : (List.map (fun a : Fin φ.length ↦
      (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z))) (List.finRange φ.length)).sum =
      ∑ a : Fin φ.length, (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  exact Finset.sum_le_sum fun a _ ↦
    clauseToIsing_energy_ge hM a (h3 φ[a.1] (List.getElem_mem a.2)) s z

/-- Exact ground-state correspondence: for every original assignment `s`, minimizing over auxiliary
spins `z` recovers the exact direct CNF violation count `V(s)` (`main.tex:478-487`). -/
theorem cnf3ToIsing_min_energy_eq_violation {n : ℕ} (M : ℝ) {φ : CNF (Fin n)}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (s : Fin n → Bool) :
    ∃ z : Fin φ.length → Bool,
      (cnf3ToIsing M φ).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) =
        (totalViolation s φ : ℝ) := by
  refine ⟨fun a ↦ optimalAuxBit s φ[a.1], ?_⟩
  rw [cnf3ToIsing, energy_sumHamiltonians, List.map_map, Function.comp_def,
    totalViolation_cast_eq_finSum]
  have hsum : (List.map (fun a : Fin φ.length ↦
      (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s)
          (assignmentToSpin (fun a' : Fin φ.length ↦ optimalAuxBit s φ[a'.1]))))
      (List.finRange φ.length)).sum =
      ∑ a : Fin φ.length, (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s)
          (assignmentToSpin (fun a' : Fin φ.length ↦ optimalAuxBit s φ[a'.1]))) := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦
    clauseToIsing_energy_optimal M a (h3 φ[a.1] (List.getElem_mem a.2)) s _ rfl

/-- Zero-energy characterization of the Rosenberg Ising Hamiltonian for `M > 1`:
`E(s, z) = 0` iff `s` satisfies `φ` and every 3-literal clause's auxiliary spin matches its
Rosenberg product. -/
theorem cnf3ToIsing_zero_energy_iff {n : ℕ} {M : ℝ} (hM : 1 < M) {φ : CNF (Fin n)}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (s : Fin n → Bool) (z : Fin φ.length → Bool) :
    (cnf3ToIsing M φ).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) = 0 ↔
      φ.eval s = true ∧
        ∀ (a : Fin φ.length) (l₁ l₂ l₃ : Literal (Fin n)),
          φ[a.1] = [l₁, l₂, l₃] → z a = (litFalsified s l₁ && litFalsified s l₂) := by
  have hM1 : 1 ≤ M := le_of_lt hM
  have hEsum : (cnf3ToIsing M φ).energy (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) =
      ∑ a : Fin φ.length, (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) := by
    rw [cnf3ToIsing, energy_sumHamiltonians, List.map_map, Function.comp_def, Fin.sum_univ_def]
  have hterm_nonneg : ∀ a : Fin φ.length,
      0 ≤ (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) := fun a ↦
    le_trans (Nat.cast_nonneg _)
      (clauseToIsing_energy_ge hM1 a (h3 φ[a.1] (List.getElem_mem a.2)) s z)
  rw [hEsum, Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hterm_nonneg a)]
  constructor
  · intro hzero
    refine ⟨?_, ?_⟩
    · rw [← totalViolation_eq_zero_iff]
      have hle : (totalViolation s φ : ℝ) ≤ 0 := by
        have h := cnf3ToIsing_energy_ge_violation hM1 h3 s z
        rw [hEsum] at h
        simpa [Finset.sum_eq_zero (fun a ha ↦ hzero a ha)] using h
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    · intro a l₁ l₂ l₃ hca
      have ha0 := hzero a (Finset.mem_univ a)
      rw [hca, clauseToIsing_three_energy, rosenbergQuad3_eq_zero_iff hM] at ha0
      exact ha0.2
  · rintro ⟨hsat, haux⟩ a _
    have hcv : clauseViolation s φ[a.1] = 0 := by
      have hce := (CNF.eval_eq_true_iff s φ).mp hsat φ[a.1] (List.getElem_mem a.2)
      simp [clauseViolation, hce]
    have hca_len := h3 φ[a.1] (List.getElem_mem a.2)
    have hopt : (clauseToIsing M a φ[a.1]).energy
        (Sum.elim (assignmentToSpin s) (assignmentToSpin z)) =
        (clauseViolation s φ[a.1] : ℝ) := by
      cases hcl : φ[a.1] with
      | nil =>
        have hce := (CNF.eval_eq_true_iff s φ).mp hsat φ[a.1] (List.getElem_mem a.2)
        simp [hcl] at hce
      | cons l₁ r₁ =>
        cases r₁ with
        | nil =>
          rw [clauseViolation_cast_eq_one, boolToBit_litFalsified]
          simp [clauseToIsing, IsingHamiltonian.energy_add]
        | cons l₂ r₂ =>
          cases r₂ with
          | nil =>
            have hy := combinedSpin_mul_self s z
            rw [clauseViolation_cast_eq_prod_two, boolToBit_litFalsified, boolToBit_litFalsified]
            simp [clauseToIsing, IsingHamiltonian.energy_affineMul _ _ _ _ _ _ hy]
          | cons l₃ r₃ =>
            cases r₃ with
            | nil =>
              exact clauseToIsing_energy_optimal M a (by simp) s z (by
                simpa [optimalAuxBit] using haux a l₁ l₂ l₃ hcl)
            | cons l₄ r₄ =>
              rw [hcl] at hca_len
              simp at hca_len
              omega
    rw [hopt, hcv]
    norm_num

/-! ### p-bit update probability and Gibbs detailed balance (`main.tex:518-528`, Eqs. 10, 11) -/

/-- p-bit conditional update probability `Pr(y_i = +1 | y_{\setminus i}) = (1/2)(1 + tanh(β ℓ̃_i))`
(`main.tex:523-525`, Eq. 11). -/
noncomputable def pbitUpdateProb (β ℓ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.tanh (β * ℓ))

/-- The p-bit update probability is strictly positive. -/
theorem pbitUpdateProb_pos (β ℓ : ℝ) : 0 < pbitUpdateProb β ℓ := by
  unfold pbitUpdateProb
  have h : -1 < Real.tanh (β * ℓ) := by
    have hlt := Real.tanh_lt_one (-(β * ℓ))
    rw [Real.tanh_neg] at hlt
    linarith
  linarith

/-- The p-bit update probability is strictly less than `1`. -/
theorem pbitUpdateProb_lt_one (β ℓ : ℝ) : pbitUpdateProb β ℓ < 1 := by
  unfold pbitUpdateProb
  have h := Real.tanh_lt_one (β * ℓ)
  linarith

/-- Complement probability `Pr(y_i = -1 | y_{\setminus i}) = (1/2)(1 - tanh(β ℓ̃_i))`. -/
theorem one_sub_pbitUpdateProb (β ℓ : ℝ) :
    1 - pbitUpdateProb β ℓ = pbitUpdateProb β (-ℓ) := by
  unfold pbitUpdateProb
  rw [mul_neg, Real.tanh_neg]
  ring

/-- At inverse temperature `β = 0` (hot limit), the p-bit samples uniformly with probability `1/2`.
-/
@[simp] theorem pbitUpdateProb_zero_beta (ℓ : ℝ) : pbitUpdateProb 0 ℓ = 1 / 2 := by
  simp [pbitUpdateProb]

/-- At zero local field `ℓ = 0`, the p-bit samples uniformly with probability `1/2`. -/
@[simp] theorem pbitUpdateProb_zero_field (β : ℝ) : pbitUpdateProb β 0 = 1 / 2 := by
  simp [pbitUpdateProb]

/-- At positive inverse temperature `β > 0`, the update probability is strictly increasing in the
local field `ℓ`. -/
theorem pbitUpdateProb_strictMono {β : ℝ} (hβ : 0 < β) :
    StrictMono (pbitUpdateProb β) := by
  intro ℓ₁ ℓ₂ hlt
  unfold pbitUpdateProb
  have hmul : β * ℓ₁ < β * ℓ₂ := mul_lt_mul_of_pos_left hlt hβ
  have ht := Real.tanh_strictMono hmul
  linarith

/-- Logistic form `Pr(y_i = +1 | y_{\setminus i}) = (1 + exp(-2 β ℓ))⁻¹`. -/
theorem pbitUpdateProb_eq_logistic (β ℓ : ℝ) :
    pbitUpdateProb β ℓ = (1 + Real.exp (-(2 * β * ℓ)))⁻¹ := by
  unfold pbitUpdateProb
  rw [Real.tanh_eq]
  have hpos1 : 0 < Real.exp (β * ℓ) + Real.exp (-(β * ℓ)) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-(2 * β * ℓ)) := by positivity
  have hexp : Real.exp (-(2 * β * ℓ)) = Real.exp (-(β * ℓ)) * Real.exp (-(β * ℓ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul : Real.exp (β * ℓ) * Real.exp (-(β * ℓ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp]
  field_simp
  linear_combination 2 * Real.exp (-(β * ℓ)) * hmul

/-- Exact Gibbs conditional identity: for a canonical Ising Hamiltonian, the p-bit update rule
Eq. (11) equals the exact Boltzmann conditional probability at inverse temperature `β`. -/
theorem pbitUpdateProb_eq_gibbsConditional {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : IsingHamiltonian ι} (hH : H.IsCanonical) (β : ℝ) (y : ι → ℝ) (i : ι) :
    pbitUpdateProb β (H.localField y i) =
      Real.exp (-β * H.energy (Function.update y i 1)) /
        (Real.exp (-β * H.energy (Function.update y i 1)) +
          Real.exp (-β * H.energy (Function.update y i (-1)))) := by
  rw [pbitUpdateProb_eq_logistic]
  have hdiff := H.energy_diff_eq_two_mul_localField hH y i
  have hposE : 0 < Real.exp (-β * H.energy (Function.update y i 1)) := Real.exp_pos _
  have hratio : Real.exp (-β * H.energy (Function.update y i (-1))) =
      Real.exp (-β * H.energy (Function.update y i 1)) *
        Real.exp (-(2 * β * H.localField y i)) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -β * hdiff
  rw [hratio]
  have hden : 0 < 1 + Real.exp (-(2 * β * H.localField y i)) := by positivity
  field_simp

/-- Single-site detailed balance of the p-bit update rule with respect to the Boltzmann weights
`exp(-β E(y))`. -/
theorem pbit_detailed_balance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : IsingHamiltonian ι} (hH : H.IsCanonical) (β : ℝ) (y : ι → ℝ) (i : ι) :
    Real.exp (-β * H.energy (Function.update y i 1)) *
        (1 - pbitUpdateProb β (H.localField y i)) =
      Real.exp (-β * H.energy (Function.update y i (-1))) *
        pbitUpdateProb β (H.localField y i) := by
  rw [pbitUpdateProb_eq_gibbsConditional hH β y i]
  have hpos : 0 < Real.exp (-β * H.energy (Function.update y i 1)) +
      Real.exp (-β * H.energy (Function.update y i (-1))) := by positivity
  field_simp
  ring

/-- Cold exploitative limit (`β → +∞`, `main.tex:527-528`): positive local field drives the p-bit
update probability to `1`. -/
theorem pbitUpdateProb_tendsto_one_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Filter.Tendsto (fun β ↦ pbitUpdateProb β ℓ) Filter.atTop (nhds 1) := by
  have hfn : (fun β ↦ pbitUpdateProb β ℓ) = fun β ↦ (1 + Real.exp (-(2 * β * ℓ)))⁻¹ := by
    funext β
    exact pbitUpdateProb_eq_logistic β ℓ
  rw [hfn]
  have hmul : Filter.Tendsto (fun β : ℝ ↦ -(2 * β * ℓ)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun β : ℝ ↦ (2 * ℓ) * β) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun β : ℝ ↦ -((2 * ℓ) * β)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    refine h2.congr fun β ↦ by ring
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-(2 * β * ℓ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hadd : Filter.Tendsto (fun β : ℝ ↦ 1 + Real.exp (-(2 * β * ℓ))) Filter.atTop (nhds 1) := by
    simpa using hexp.const_add (1 : ℝ)
  simpa using hadd.inv₀ one_ne_zero

/-- Cold exploitative limit (`β → +∞`, `main.tex:527-528`): negative local field drives the p-bit
update probability to `0`. -/
theorem pbitUpdateProb_tendsto_zero_of_neg {ℓ : ℝ} (hℓ : ℓ < 0) :
    Filter.Tendsto (fun β ↦ pbitUpdateProb β ℓ) Filter.atTop (nhds 0) := by
  have hpos : 0 < -ℓ := by linarith
  have h1 := pbitUpdateProb_tendsto_one_of_pos hpos
  have h2 : Filter.Tendsto (fun β ↦ 1 - pbitUpdateProb β (-ℓ)) Filter.atTop (nhds (1 - 1)) :=
    h1.const_sub 1
  simp only [sub_self] at h2
  refine h2.congr fun β ↦ ?_
  have hsym := one_sub_pbitUpdateProb β (-ℓ)
  rw [neg_neg] at hsym
  exact hsym

end Papers.arxiv_2605_04033
