module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.MarkovChain.Transient.Occupation

/-!
# Boolean Matrices, Closed Classes, and Finite-State Stochastic Support

This module develops the Boolean algebra and structural state-space classification of finite square
binary matrices `Matrix E E BoolSemifield`, together with the support bridge to finite real
row-stochastic matrices `Matrix.rowStochastic ℝ E` and `ProbabilityTheory.Kernel E E` Markov
kernels, formalizing the binary-matrix foundations of Gallesco, Genovese Huss Oliveira, and
Takahashi (`arXiv:2601.06674v2`).

## Main declarations

* `instBooleanAlgebraBoolSemifield`, `instBooleanAlgebraMatrixBoolSemifield`,
  `matrix_booleanAlgebra_sup_eq_add`: scoped Boolean algebra structures on `BoolSemifield` and
  square binary matrices `Matrix m n BoolSemifield`.
* `IsBoolRowTotal`, `BoolReaches`, `BoolCommunicates`, `boolCommunicatingClass`: row-totality,
  reachability, mutual communication, and communicating classes for finite square binary matrices.
* `IsBoolClosedSet`, `IsBoolClosedClass`, `boolClosedClasses`, `boolTransientStates`,
  `bool_partition_closedClasses`: closed sets, closed communicating classes, and the canonical
  partition of a finite nonempty state space into disjoint closed classes and transient states.
* `boolReturnLengths`, `boolStatePeriod`, `boolClassPeriod`,
  `eventually_mem_boolReturnLengths_of_pos`, `IsBoolClosedClass.boolClassPeriod_pos`: positive
  return lengths and `Nat.setGcd`-based state and class periods for binary matrices.
* `exists_pos_pow_le_card_of_boolReaches_ne`, `exists_pos_pow_le_card_of_mem_isBoolClosedClass`,
  `existsUnique_isBoolClosedClass_iff_exists_col_ones`: shortest positive walk bounds and the
  all-ones column criterion for uniqueness of a closed class.
* `boolSupport`, `existsUnique_closedClass_boolSupport_iff_exists_col_pos`,
  `toNNRealRowStochastic`, `rowStochasticToKernel`, `rowStochasticToKernel_isRecurrent_iff`,
  `rowStochasticToKernel_period_eq`,
  `existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass`: support and Markov-kernel
  bridges identifying closed classes, recurrence, periods, irreducibility, and existence and
  uniqueness of stationary probability measures.

## Source correspondence

* `main.tex` (Section 2, lines 104–107): Boolean algebra of square
  binary matrices (`instBooleanAlgebraBoolSemifield`, `matrix_booleanAlgebra_sup_eq_add`),
  communicating classes (`boolCommunicatingClass`), closed classes (`IsBoolClosedSet`,
  `IsBoolClosedClass`), periods (`boolStatePeriod`, `boolClassPeriod`), and canonical
  state-space partition (`bool_partition_closedClasses`).
* `main.tex` (, proof lines 143–147): eventual
  realizability of multiples of the period (`eventually_mem_boolReturnLengths_of_dvd`,
  `eventually_mem_boolReturnLengths_of_pos`).
* `main.tex` (Section 2, line 154): uniqueness of the invariant
  probability measure for finite chains with a unique recurrent/closed class
  (`existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass`).
* `main.tex` (, lines 175–182): column-of-ones
  criterion for uniqueness of a closed class of a row-total binary matrix
  (`existsUnique_isBoolClosedClass_iff_exists_col_ones`).
* `main.tex` (, lines 402–405): strictly positive
  column criterion for uniqueness of a recurrent/closed class of a finite row-stochastic matrix
  (`existsUnique_closedClass_boolSupport_iff_exists_col_pos`).
-/

public section

namespace Papers.arxiv_2601_06674

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ### Boolean Algebra on `BoolSemifield` and Binary Square Matrices -/

/-- `BoolSemifield` forms a Boolean algebra with join given by Boolean addition (`||`), meet given
by Boolean multiplication (`&&`), and complement given by Boolean negation (`!`). -/
scoped instance instBooleanAlgebraBoolSemifield :
    BooleanAlgebra BoolSemifield where
  __ := (inferInstance : DistribLattice BoolSemifield)
  __ := (inferInstance : OrderBot BoolSemifield)
  __ := (inferInstance : OrderTop BoolSemifield)
  compl x := ⟨!x.val⟩
  sdiff x y := ⟨x.val && !y.val⟩
  himp x y := ⟨!x.val || y.val⟩
  inf_compl_le_bot x := by cases x with | mk x => cases x <;> decide
  top_le_sup_compl x := by cases x with | mk x => cases x <;> decide
  sdiff_eq x y := by
    cases x with | mk x => cases y with | mk y => cases x <;> cases y <;> rfl
  himp_eq x y := by
    cases x with | mk x => cases y with | mk y => cases x <;> cases y <;> rfl

/-- Binary matrices over `BoolSemifield` form a Boolean algebra under entrywise disjunction,
conjunction, and complementation. -/
scoped instance instBooleanAlgebraMatrixBoolSemifield {m n : Type*} :
    BooleanAlgebra (Matrix m n BoolSemifield) :=
  inferInstanceAs (BooleanAlgebra (m → n → BoolSemifield))

open scoped Papers.arxiv_2601_06674

/-- The underlying `Bool` of a complement in `BoolSemifield` is Boolean negation. -/
@[simp]
theorem boolSemifield_compl_val (x : BoolSemifield) : xᶜ.val = !x.val := rfl

/-- In `BoolSemifield`, lattice supremum coincides with Boolean addition. -/
@[simp]
theorem boolSemifield_sup_eq_add (x y : BoolSemifield) : x ⊔ y = x + y := by
  cases x with | mk x => cases y with | mk y => cases x <;> cases y <;> rfl

/-- In `BoolSemifield`, lattice infimum coincides with Boolean multiplication. -/
@[simp]
theorem boolSemifield_inf_eq_mul (x y : BoolSemifield) : x ⊓ y = x * y := by
  cases x with | mk x => cases y with | mk y => cases x <;> cases y <;> rfl

/-- The bottom element of `BoolSemifield` is `0`. -/
@[simp]
theorem boolSemifield_bot_eq_zero : (⊥ : BoolSemifield) = 0 := rfl

/-- The top element of `BoolSemifield` is `1`. -/
@[simp]
theorem boolSemifield_top_eq_one : (⊤ : BoolSemifield) = 1 := rfl

/-- On square binary matrices over `BoolSemifield`, the lattice join of the induced Boolean algebra
coincides with entrywise Boolean matrix addition. -/
theorem matrix_booleanAlgebra_sup_eq_add {E : Type*} (B₁ B₂ : Matrix E E BoolSemifield) :
    B₁ ⊔ B₂ = B₁ + B₂ :=
  Matrix.ext fun i j ↦ boolSemifield_sup_eq_add (B₁ i j) (B₂ i j)

/-! ### Boolean Matrix Arithmetic Helpers -/

/-- A finite sum in `BoolSemifield` equals `1` if and only if at least one summand equals `1`. -/
theorem bool_sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemifield) :
    ∑ x ∈ s, f x = 1 ↔ ∃ x ∈ s, f x = 1 := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, ne_eq, Finset.sum_eq_zero_iff_of_isZeroSumFree]
  simp only [not_forall, exists_prop, BoolSemifield.ne_zero_iff_eq_one]

/-- A finite product in `BoolSemifield` equals `1` if and only if every factor equals `1`. -/
theorem bool_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemifield) :
    ∏ x ∈ s, f x = 1 ↔ ∀ x ∈ s, f x = 1 := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, Finset.prod_ne_zero_iff]
  simp only [BoolSemifield.ne_zero_iff_eq_one]

private theorem bool_mul_eq_one_iff {x y : BoolSemifield} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  cases x with | mk x => cases y with | mk y => cases x <;> cases y <;> decide

/-- Entry `(i, j)` of a Boolean matrix product `B₁ * B₂` equals `1` if and only if there exists an
intermediate state `k` with `B₁ i k = 1` and `B₂ k j = 1`. -/
theorem bool_mul_apply_eq_one_iff {E : Type*} [Fintype E]
    (B₁ B₂ : Matrix E E BoolSemifield) (i j : E) :
    (B₁ * B₂) i j = 1 ↔ ∃ k : E, B₁ i k = 1 ∧ B₂ k j = 1 := by
  rw [Matrix.mul_apply, bool_sum_eq_one_iff]
  simp only [Finset.mem_univ, true_and, bool_mul_eq_one_iff]

/-- Entry `(i, j)` of `B ^ (m + n)` equals `1` if and only if there exists an intermediate state
`k` reached in `m` steps from `i` from which `j` is reached in `n` steps. -/
theorem bool_pow_add_apply_eq_one_iff {E : Type*} [Fintype E] [DecidableEq E]
    (B : Matrix E E BoolSemifield) (m n : ℕ) (i j : E) :
    (B ^ (m + n)) i j = 1 ↔ ∃ k : E, (B ^ m) i k = 1 ∧ (B ^ n) k j = 1 := by
  rw [pow_add, bool_mul_apply_eq_one_iff]

/-! ### Row-Totality, Reachability, Communication, and Communicating Classes -/

/-- A square binary matrix `B` is row-total if every row contains at least one `1`. -/
def IsBoolRowTotal {E : Type*} (B : Matrix E E BoolSemifield) : Prop :=
  ∀ i : E, ∃ j : E, B i j = 1

/-- Unfolding characterization of `IsBoolRowTotal`. -/
theorem isBoolRowTotal_def {E : Type*} (B : Matrix E E BoolSemifield) :
    IsBoolRowTotal B ↔ ∀ i : E, ∃ j : E, B i j = 1 := Iff.rfl

section Reachability

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- State `j` is reachable from `i` under a square binary matrix `B` if `(B ^ n) i j = 1` for some
nonnegative integer `n` (including `n = 0`). -/
def BoolReaches (B : Matrix E E BoolSemifield) (i j : E) : Prop :=
  ∃ n : ℕ, (B ^ n) i j = 1

/-- Unfolding characterization of `BoolReaches`. -/
theorem boolReaches_iff (B : Matrix E E BoolSemifield) (i j : E) :
    BoolReaches B i j ↔ ∃ n : ℕ, (B ^ n) i j = 1 := Iff.rfl

/-- Every state reaches itself in zero steps under any square binary matrix. -/
@[simp]
theorem BoolReaches.refl {B : Matrix E E BoolSemifield} (i : E) : BoolReaches B i i :=
  ⟨0, by simp⟩

/-- Binary-matrix reachability is transitive. -/
theorem BoolReaches.trans {B : Matrix E E BoolSemifield} {i j k : E}
    (hij : BoolReaches B i j) (hjk : BoolReaches B j k) : BoolReaches B i k := by
  obtain ⟨m, hm⟩ := hij
  obtain ⟨n, hn⟩ := hjk
  exact ⟨m + n, (bool_pow_add_apply_eq_one_iff B m n i k).mpr ⟨j, hm, hn⟩⟩

/-- A one-step transition `B i j = 1` implies reachability `BoolReaches B i j`. -/
theorem boolReaches_of_eq_one {B : Matrix E E BoolSemifield} {i j : E}
    (h : B i j = 1) : BoolReaches B i j :=
  ⟨1, by simpa only [pow_one] using h⟩

/-- Two states `i` and `j` communicate under `B` if each is reachable from the other. -/
def BoolCommunicates (B : Matrix E E BoolSemifield) (i j : E) : Prop :=
  BoolReaches B i j ∧ BoolReaches B j i

/-- Unfolding characterization of `BoolCommunicates`. -/
theorem boolCommunicates_iff (B : Matrix E E BoolSemifield) (i j : E) :
    BoolCommunicates B i j ↔ BoolReaches B i j ∧ BoolReaches B j i := Iff.rfl

/-- Every state communicates with itself. -/
@[simp]
theorem BoolCommunicates.refl {B : Matrix E E BoolSemifield} (i : E) : BoolCommunicates B i i :=
  ⟨BoolReaches.refl i, BoolReaches.refl i⟩

/-- Mutual communication under a binary matrix is symmetric. -/
theorem BoolCommunicates.symm {B : Matrix E E BoolSemifield} {i j : E}
    (h : BoolCommunicates B i j) : BoolCommunicates B j i :=
  ⟨h.2, h.1⟩

/-- Mutual communication under a binary matrix is transitive. -/
theorem BoolCommunicates.trans {B : Matrix E E BoolSemifield} {i j k : E}
    (hij : BoolCommunicates B i j) (hjk : BoolCommunicates B j k) : BoolCommunicates B i k :=
  ⟨hij.1.trans hjk.1, hjk.2.trans hij.2⟩

/-- Mutual communication `BoolCommunicates B` is an equivalence relation on `E`. -/
theorem boolCommunicates_equivalence (B : Matrix E E BoolSemifield) :
    Equivalence (BoolCommunicates B) :=
  ⟨fun i ↦ BoolCommunicates.refl i, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The communicating class of a state `i` under a binary matrix `B`. -/
def boolCommunicatingClass (B : Matrix E E BoolSemifield) (i : E) : Set E :=
  {j | BoolCommunicates B i j}

/-- State `j` belongs to `boolCommunicatingClass B i` if and only if `i` and `j` communicate. -/
@[simp]
theorem mem_boolCommunicatingClass_iff (B : Matrix E E BoolSemifield) (i j : E) :
    j ∈ boolCommunicatingClass B i ↔ BoolCommunicates B i j := Iff.rfl

/-- Every state belongs to its own communicating class. -/
theorem self_mem_boolCommunicatingClass (B : Matrix E E BoolSemifield) (i : E) :
    i ∈ boolCommunicatingClass B i :=
  BoolCommunicates.refl i

/-- Two communicating classes coincide if and only if their representatives communicate. -/
theorem boolCommunicatingClass_eq_iff (B : Matrix E E BoolSemifield) (i j : E) :
    boolCommunicatingClass B i = boolCommunicatingClass B j ↔ BoolCommunicates B i j := by
  constructor
  · intro h
    have hj : j ∈ boolCommunicatingClass B i := h ▸ self_mem_boolCommunicatingClass B j
    exact hj
  · intro hij
    ext k
    exact ⟨fun hik ↦ hij.symm.trans hik, fun hjk ↦ hij.trans hjk⟩

/-- Communicating classes of non-communicating states are disjoint. -/
theorem disjoint_boolCommunicatingClass_of_not_communicates {B : Matrix E E BoolSemifield}
    {i j : E} (h : ¬ BoolCommunicates B i j) :
    Disjoint (boolCommunicatingClass B i) (boolCommunicatingClass B j) :=
  Set.disjoint_left.mpr fun _ hki hkj ↦ h (hki.trans hkj.symm)

/-! ### Closed Sets, Closed Communicating Classes, and State-Space Partition -/

/-- A subset `C` of states is closed under `B` if `(B ^ n) i j = 0` for all `i ∈ C`, `n ≥ 1`, and
`j ∉ C`. -/
def IsBoolClosedSet (B : Matrix E E BoolSemifield) (C : Set E) : Prop :=
  ∀ i ∈ C, ∀ n : ℕ, 1 ≤ n → ∀ j ∉ C, (B ^ n) i j = 0

/-- Unfolding characterization of `IsBoolClosedSet`. -/
theorem isBoolClosedSet_def (B : Matrix E E BoolSemifield) (C : Set E) :
    IsBoolClosedSet B C ↔ ∀ i ∈ C, ∀ n : ℕ, 1 ≤ n → ∀ j ∉ C, (B ^ n) i j = 0 := Iff.rfl

/-- A set `C` is closed under all positive powers of `B` if and only if no one-step transition
leaves `C`. -/
theorem isBoolClosedSet_iff_one_step (B : Matrix E E BoolSemifield) (C : Set E) :
    IsBoolClosedSet B C ↔ ∀ i ∈ C, ∀ j ∉ C, B i j = 0 := by
  constructor
  · intro h i hi j hj
    simpa only [pow_one] using h i hi 1 le_rfl j hj
  · intro h i hi n hn
    induction n with
    | zero => exact absurd hn (by omega)
    | succ m ih =>
      intro j hj
      rcases m with _ | m
      · simpa only [zero_add, pow_one] using h i hi j hj
      · by_contra hne
        have hone : (B ^ (m + 1 + 1)) i j = 1 := BoolSemifield.ne_zero_iff_eq_one.mp hne
        obtain ⟨k, hmk, hkj⟩ := (bool_pow_add_apply_eq_one_iff B (m + 1) 1 i j).mp hone
        rw [pow_one] at hkj
        by_cases hk : k ∈ C
        · exact one_ne_zero (hkj.symm.trans (h k hk j hj))
        · exact one_ne_zero (hmk.symm.trans (ih (by omega) k hk))

/-- A set `C` is closed under `B` if and only if every state reachable from an element of `C`
belongs to `C`. -/
theorem isBoolClosedSet_iff_forall_reaches (B : Matrix E E BoolSemifield) (C : Set E) :
    IsBoolClosedSet B C ↔ ∀ i ∈ C, ∀ j, BoolReaches B i j → j ∈ C := by
  constructor
  · intro hC i hi j ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · by_cases hij : i = j
      · exact hij ▸ hi
      · simp [hij] at hn
    · by_contra hj
      exact one_ne_zero (hn.symm.trans (hC i hi n hpos j hj))
  · intro h i hi n _ j hj
    by_contra hne
    exact hj (h i hi j ⟨n, BoolSemifield.ne_zero_iff_eq_one.mp hne⟩)

/-- A subset `C` of `E` is a closed communicating class of `B` if `C` is the communicating class of
some state and `C` is closed under `B`. -/
def IsBoolClosedClass (B : Matrix E E BoolSemifield) (C : Set E) : Prop :=
  (∃ i : E, C = boolCommunicatingClass B i) ∧ IsBoolClosedSet B C

/-- Unfolding characterization of `IsBoolClosedClass`. -/
theorem isBoolClosedClass_def (B : Matrix E E BoolSemifield) (C : Set E) :
    IsBoolClosedClass B C ↔
      (∃ i : E, C = boolCommunicatingClass B i) ∧ IsBoolClosedSet B C := Iff.rfl

/-- Every closed communicating class is nonempty. -/
theorem IsBoolClosedClass.nonempty {B : Matrix E E BoolSemifield} {C : Set E}
    (hC : IsBoolClosedClass B C) : C.Nonempty := by
  obtain ⟨⟨i, rfl⟩, -⟩ := hC
  exact ⟨i, self_mem_boolCommunicatingClass B i⟩

/-- Any state reachable from a member of a closed communicating class belongs to that class. -/
theorem IsBoolClosedClass.mem_of_boolReaches {B : Matrix E E BoolSemifield} {C : Set E}
    (hC : IsBoolClosedClass B C) {i j : E} (hi : i ∈ C) (hij : BoolReaches B i j) : j ∈ C :=
  (isBoolClosedSet_iff_forall_reaches B C).mp hC.2 i hi j hij

/-- Any two members of a closed communicating class communicate with each other. -/
theorem IsBoolClosedClass.boolCommunicates_of_mem {B : Matrix E E BoolSemifield} {C : Set E}
    (hC : IsBoolClosedClass B C) {i j : E} (hi : i ∈ C) (hj : j ∈ C) :
    BoolCommunicates B i j := by
  obtain ⟨⟨x, rfl⟩, -⟩ := hC
  exact hi.symm.trans hj

/-- Any two closed communicating classes are either disjoint or equal. -/
theorem IsBoolClosedClass.disjoint_or_eq {B : Matrix E E BoolSemifield} {C₁ C₂ : Set E}
    (hC₁ : IsBoolClosedClass B C₁) (hC₂ : IsBoolClosedClass B C₂) :
    Disjoint C₁ C₂ ∨ C₁ = C₂ := by
  obtain ⟨⟨i₁, rfl⟩, -⟩ := hC₁
  obtain ⟨⟨i₂, rfl⟩, -⟩ := hC₂
  by_cases h : BoolCommunicates B i₁ i₂
  · exact Or.inr ((boolCommunicatingClass_eq_iff B i₁ i₂).mpr h)
  · exact Or.inl (disjoint_boolCommunicatingClass_of_not_communicates h)

/-- From every state `i` of a finite state space, one can reach some closed communicating class of
`B`. -/
theorem exists_boolReaches_isBoolClosedClass (B : Matrix E E BoolSemifield) (i : E) :
    ∃ C, IsBoolClosedClass B C ∧ ∃ j ∈ C, BoolReaches B i j := by
  obtain ⟨j, hij, hmin⟩ := (Set.toFinite {y : E | BoolReaches B i y}).exists_minimalFor
    (fun y ↦ {z : E | BoolReaches B y z}) _ ⟨i, BoolReaches.refl i⟩
  have hret : ∀ z, BoolReaches B j z → BoolReaches B z j := fun z hjz ↦
    hmin (hij.trans hjz) (fun _ hzw ↦ hjz.trans hzw) (BoolReaches.refl j)
  refine ⟨boolCommunicatingClass B j, ⟨⟨j, rfl⟩, ?_⟩, j, self_mem_boolCommunicatingClass B j, hij⟩
  rw [isBoolClosedSet_iff_forall_reaches]
  intro y hy z hyz
  exact ⟨hy.1.trans hyz, hret z (hy.1.trans hyz)⟩

/-- Every binary square matrix on a finite nonempty state space admits at least one closed
communicating class. -/
theorem exists_isBoolClosedClass [Nonempty E] (B : Matrix E E BoolSemifield) :
    ∃ C, IsBoolClosedClass B C := by
  obtain ⟨i⟩ := ‹Nonempty E›
  obtain ⟨C, hC, -⟩ := exists_boolReaches_isBoolClosedClass B i
  exact ⟨C, hC⟩

/-- The set of all closed communicating classes of a binary square matrix `B`. -/
def boolClosedClasses (B : Matrix E E BoolSemifield) : Set (Set E) :=
  {C | IsBoolClosedClass B C}

/-- Membership in `boolClosedClasses B` is `IsBoolClosedClass B`. -/
@[simp]
theorem mem_boolClosedClasses_iff (B : Matrix E E BoolSemifield) (C : Set E) :
    C ∈ boolClosedClasses B ↔ IsBoolClosedClass B C := Iff.rfl

/-- The set of transient states of a binary square matrix `B`, defined as the complement of the
union of all closed communicating classes. -/
def boolTransientStates (B : Matrix E E BoolSemifield) : Set E :=
  (⋃₀ boolClosedClasses B)ᶜ

/-- A state belongs to `boolTransientStates B` if and only if it belongs to no closed
communicating class of `B`. -/
theorem mem_boolTransientStates_iff (B : Matrix E E BoolSemifield) (i : E) :
    i ∈ boolTransientStates B ↔ ∀ C, IsBoolClosedClass B C → i ∉ C := by
  simp [boolTransientStates]

/-- Canonical partition of a finite nonempty state space under a binary square matrix `B` into
`N ≥ 1` pairwise disjoint closed communicating classes and a disjoint set of transient states
containing no closed communicating class. -/
theorem bool_partition_closedClasses [Nonempty E] (B : Matrix E E BoolSemifield) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (C : Fin N → Set E),
      Function.Injective C ∧
      (∀ k, IsBoolClosedClass B (C k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
      Set.range C = boolClosedClasses B ∧
      Disjoint (⋃ k, C k) (boolTransientStates B) ∧
      (∀ D ⊆ boolTransientStates B, ¬ IsBoolClosedClass B D) ∧
      (⋃ k, C k) ∪ boolTransientStates B = Set.univ := by
  classical
  have hfin : (boolClosedClasses B).Finite := Set.toFinite _
  let S : Finset (Set E) := hfin.toFinset
  obtain ⟨C₀, hC₀⟩ := exists_isBoolClosedClass B
  have hN : 1 ≤ S.card := Finset.one_le_card.mpr ⟨C₀, hfin.mem_toFinset.mpr hC₀⟩
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  let C : Fin S.card → Set E := fun k ↦ (e k).val
  have hC_inj : Function.Injective C := Subtype.val_injective.comp e.injective
  have hC_closed : ∀ k, IsBoolClosedClass B (C k) :=
    fun k ↦ hfin.mem_toFinset.mp (e k).property
  have hC_range : Set.range C = boolClosedClasses B := by
    ext D
    simp only [Set.mem_range, C, mem_boolClosedClasses_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact hC_closed k
    · intro hD
      exact ⟨e.symm ⟨D, hfin.mem_toFinset.mpr hD⟩, by simp⟩
  have hiUnion : (⋃ k, C k) = ⋃₀ boolClosedClasses B := by
    rw [← hC_range, Set.sUnion_range]
  refine ⟨S.card, hN, C, hC_inj, hC_closed, ?_, hC_range, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    exact ((hC_closed k₁).disjoint_or_eq (hC_closed k₂)).resolve_right fun hEq ↦ hk (hC_inj hEq)
  · rw [hiUnion, boolTransientStates]
    exact disjoint_compl_right
  · intro D hD hD_closed
    obtain ⟨x, hxD⟩ := hD_closed.nonempty
    exact (mem_boolTransientStates_iff B x).mp (hD hxD) D hD_closed hxD
  · rw [hiUnion, boolTransientStates, Set.union_compl_self]

/-! ### Return Lengths and Periods -/

/-- The positive return lengths of state `i` under a binary square matrix `B`. -/
def boolReturnLengths (B : Matrix E E BoolSemifield) (i : E) : Set ℕ :=
  {n | 0 < n ∧ (B ^ n) i i = 1}

/-- A natural number `n` belongs to `boolReturnLengths B i` iff `0 < n` and `(B ^ n) i i = 1`. -/
@[simp]
theorem mem_boolReturnLengths_iff (B : Matrix E E BoolSemifield) (i : E) (n : ℕ) :
    n ∈ boolReturnLengths B i ↔ 0 < n ∧ (B ^ n) i i = 1 := Iff.rfl

/-- The set of positive return lengths of any state is closed under addition. -/
theorem add_mem_boolReturnLengths {B : Matrix E E BoolSemifield} {i : E} {m n : ℕ}
    (hm : m ∈ boolReturnLengths B i) (hn : n ∈ boolReturnLengths B i) :
    m + n ∈ boolReturnLengths B i :=
  ⟨Nat.add_pos_left hm.1 n, (bool_pow_add_apply_eq_one_iff B m n i i).mpr ⟨i, hm.2, hn.2⟩⟩

/-- The period of a state `i` under a binary square matrix `B`, defined as the greatest common
divisor of its positive return lengths (`0` if `i` has no positive return walk). -/
noncomputable def boolStatePeriod (B : Matrix E E BoolSemifield) (i : E) : ℕ :=
  Nat.setGcd (boolReturnLengths B i)

/-- Unfolding equation for `boolStatePeriod`. -/
theorem boolStatePeriod_def (B : Matrix E E BoolSemifield) (i : E) :
    boolStatePeriod B i = Nat.setGcd (boolReturnLengths B i) := by rfl

/-- The state period divides every positive return length of `i`. -/
theorem boolStatePeriod_dvd_of_mem_boolReturnLengths {B : Matrix E E BoolSemifield}
    {i : E} {n : ℕ} (hn : n ∈ boolReturnLengths B i) :
    boolStatePeriod B i ∣ n :=
  Nat.setGcd_dvd_of_mem hn

/-- A natural number `d` divides `boolStatePeriod B i` if and only if `d` divides every positive
return length of `i`. -/
theorem dvd_boolStatePeriod_iff {B : Matrix E E BoolSemifield} {i : E} {d : ℕ} :
    d ∣ boolStatePeriod B i ↔ ∀ n ∈ boolReturnLengths B i, d ∣ n :=
  Nat.dvd_setGcd_iff

private theorem boolStatePeriod_dvd_of_boolCommunicates {B : Matrix E E BoolSemifield}
    {i j : E} (h : BoolCommunicates B i j) :
    boolStatePeriod B i ∣ boolStatePeriod B j := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have hab_one : (B ^ (a + b)) i i = 1 :=
    (bool_pow_add_apply_eq_one_iff B a b i i).mpr ⟨j, ha, hb⟩
  have hdvd_ab : boolStatePeriod B i ∣ a + b := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · simp [h0]
    · exact boolStatePeriod_dvd_of_mem_boolReturnLengths ⟨hpos, hab_one⟩
  refine dvd_boolStatePeriod_iff.mpr fun n hn ↦ ?_
  have hanb : a + n + b ∈ boolReturnLengths B i := by
    refine ⟨by have := hn.1; omega, ?_⟩
    exact (bool_pow_add_apply_eq_one_iff B (a + n) b i i).mpr
      ⟨j, (bool_pow_add_apply_eq_one_iff B a n i j).mpr ⟨j, ha, hn.2⟩, hb⟩
  have hdvd_anb := boolStatePeriod_dvd_of_mem_boolReturnLengths hanb
  rw [show a + n + b = n + (a + b) by omega] at hdvd_anb
  exact (Nat.dvd_add_left hdvd_ab).mp hdvd_anb

/-- Communicating states have the same period under any binary square matrix. -/
theorem BoolCommunicates.boolStatePeriod_eq {B : Matrix E E BoolSemifield} {i j : E}
    (h : BoolCommunicates B i j) : boolStatePeriod B i = boolStatePeriod B j :=
  Nat.dvd_antisymm (boolStatePeriod_dvd_of_boolCommunicates h)
    (boolStatePeriod_dvd_of_boolCommunicates h.symm)

/-- Every sufficiently large multiple of `boolStatePeriod B i` is a positive return length of `i`
(vacuously when `boolStatePeriod B i = 0`). -/
theorem eventually_mem_boolReturnLengths_of_dvd (B : Matrix E E BoolSemifield) (i : E) :
    ∀ᶠ m in atTop, boolStatePeriod B i ∣ m → m ∈ boolReturnLengths B i :=
  Nat.eventually_mem_of_setGcd_dvd fun _ ha _ hb ↦ add_mem_boolReturnLengths ha hb

/-- If `0 < boolStatePeriod B i`, then for all sufficiently large `k`, `k * boolStatePeriod B i`
belongs to `boolReturnLengths B i`. -/
theorem eventually_mem_boolReturnLengths_of_pos {B : Matrix E E BoolSemifield} {i : E}
    (h : 0 < boolStatePeriod B i) :
    ∀ᶠ k in atTop, k * boolStatePeriod B i ∈ boolReturnLengths B i := by
  have hmem := eventually_mem_boolReturnLengths_of_dvd B i
  rw [eventually_atTop] at hmem ⊢
  obtain ⟨N, hN⟩ := hmem
  exact ⟨N, fun k hk ↦ hN (k * boolStatePeriod B i)
    (hk.trans (Nat.le_mul_of_pos_right k h)) (dvd_mul_left _ _)⟩

/-- Every state in a closed communicating class of a row-total binary matrix has strictly positive
period. -/
theorem boolStatePeriod_pos_of_mem_isBoolClosedClass {B : Matrix E E BoolSemifield}
    (hB : IsBoolRowTotal B) {C : Set E} (hC : IsBoolClosedClass B C) {i : E} (hi : i ∈ C) :
    0 < boolStatePeriod B i := by
  obtain ⟨j, hij⟩ := hB i
  have hjC : j ∈ C := hC.mem_of_boolReaches hi (boolReaches_of_eq_one hij)
  obtain ⟨m, hji⟩ := (hC.boolCommunicates_of_mem hi hjC).2
  have hret : 1 + m ∈ boolReturnLengths B i := ⟨by omega,
    (bool_pow_add_apply_eq_one_iff B 1 m i i).mpr ⟨j, by simpa only [pow_one] using hij, hji⟩⟩
  exact Nat.pos_of_dvd_of_pos (boolStatePeriod_dvd_of_mem_boolReturnLengths hret) (by omega)

/-- The period of a subset `C` of states under `B`, defined as the greatest common divisor of all
positive return lengths of states in `C`. -/
noncomputable def boolClassPeriod (B : Matrix E E BoolSemifield) (C : Set E) : ℕ :=
  Nat.setGcd {n : ℕ | ∃ i ∈ C, n ∈ boolReturnLengths B i}

/-- Unfolding equation for `boolClassPeriod`. -/
theorem boolClassPeriod_def (B : Matrix E E BoolSemifield) (C : Set E) :
    boolClassPeriod B C = Nat.setGcd {n : ℕ | ∃ i ∈ C, n ∈ boolReturnLengths B i} := by rfl

/-- On any set of pairwise communicating states, the class period agrees with the state period of
each member. -/
theorem boolClassPeriod_eq_boolStatePeriod {B : Matrix E E BoolSemifield} {C : Set E}
    (hcomm : ∀ x ∈ C, ∀ y ∈ C, BoolCommunicates B x y) {i : E} (hi : i ∈ C) :
    boolClassPeriod B C = boolStatePeriod B i := by
  apply Nat.dvd_antisymm
  · exact dvd_boolStatePeriod_iff.mpr fun n hn ↦ Nat.setGcd_dvd_of_mem ⟨i, hi, hn⟩
  · refine Nat.dvd_setGcd_iff.mpr ?_
    rintro n ⟨j, hj, hn⟩
    rw [(hcomm i hi j hj).boolStatePeriod_eq]
    exact boolStatePeriod_dvd_of_mem_boolReturnLengths hn

/-- The period of a closed communicating class equals the state period of any of its members. -/
theorem IsBoolClosedClass.boolClassPeriod_eq_boolStatePeriod {B : Matrix E E BoolSemifield}
    {C : Set E} (hC : IsBoolClosedClass B C) {i : E} (hi : i ∈ C) :
    boolClassPeriod B C = boolStatePeriod B i :=
  Papers.arxiv_2601_06674.boolClassPeriod_eq_boolStatePeriod
    (fun _ hx _ hy ↦ hC.boolCommunicates_of_mem hx hy) hi

/-- Every closed communicating class of a row-total binary matrix has strictly positive period. -/
theorem IsBoolClosedClass.boolClassPeriod_pos {B : Matrix E E BoolSemifield}
    (hB : IsBoolRowTotal B) {C : Set E} (hC : IsBoolClosedClass B C) :
    0 < boolClassPeriod B C := by
  obtain ⟨i, hi⟩ := hC.nonempty
  rw [hC.boolClassPeriod_eq_boolStatePeriod hi]
  exact boolStatePeriod_pos_of_mem_isBoolClosedClass hB hC hi

/-! ### Shortest Positive Walk Bounds and Unique Closed Class Column Criterion -/

private theorem bool_pow_apply_eq_one_iff_walk (B : Matrix E E BoolSemifield) (n : ℕ) (i j : E) :
    (B ^ n) i j = 1 ↔
      ∃ f : ℕ → E, f 0 = i ∧ f n = j ∧ ∀ t < n, B (f t) (f (t + 1)) = 1 := by
  induction n generalizing i j with
  | zero =>
    constructor
    · intro h
      have hij : i = j := by
        by_contra hne
        simp [hne] at h
      exact ⟨fun _ ↦ i, rfl, hij, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    · rintro ⟨f, hf0, hfn, -⟩
      have hij : i = j := hf0.symm.trans hfn
      simp [hij]
  | succ m ih =>
    rw [show m + 1 = m + 1 from rfl, bool_pow_add_apply_eq_one_iff B m 1 i j, pow_one]
    constructor
    · rintro ⟨k, hmk, hkj⟩
      obtain ⟨f, hf0, hfm, hstep⟩ := (ih i k).mp hmk
      refine ⟨fun t ↦ if t ≤ m then f t else j, by simp [hf0], by simp, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have h1 : t ≤ m := Nat.le_of_lt hlt
        have h2 : t + 1 ≤ m := hlt
        simp only [h1, h2, ↓reduceIte]
        exact hstep t hlt
      · simp [hfm, hkj]
    · rintro ⟨f, hf0, hfm1, hstep⟩
      exact ⟨f m, (ih i (f m)).mpr ⟨f, hf0, rfl, fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)⟩,
        hfm1 ▸ hstep m (Nat.lt_succ_self m)⟩

/-- Any reachable state `j ≠ i` can be reached from `i` in `n` steps with
`1 ≤ n ≤ Fintype.card E - 1`. -/
theorem exists_pos_pow_le_card_of_boolReaches_ne {B : Matrix E E BoolSemifield} {i j : E}
    (hij : i ≠ j) (h : BoolReaches B i j) :
    ∃ n ∈ Finset.Icc 1 (Fintype.card E - 1), (B ^ n) i j = 1 := by
  classical
  let n := Nat.find h
  have hn : (B ^ n) i j = 1 := Nat.find_spec h
  have hn_pos : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      rw [h0] at hn
      simp [hij] at hn
    · exact hpos
  obtain ⟨f, hf0, hfn, hstep⟩ := (bool_pow_apply_eq_one_iff_walk B n i j).mp hn
  have hinj : Function.Injective (fun s : Fin (n + 1) ↦ f s.val) := by
    intro s₁ s₂ hfs
    by_contra hne
    wlog hlt : s₁.val < s₂.val generalizing s₁ s₂
    · exact this hfs.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hfs' : f s₁.val = f s₂.val := hfs
    let d := s₂.val - s₁.val
    let m := n - d
    have hm_lt : m < n := by omega
    let f' : ℕ → E := fun t ↦ if t < s₁.val then f t else f (t + d)
    have hf'0 : f' 0 = i := by
      dsimp only [f']
      split_ifs with h0
      · exact hf0
      · have hs1 : s₁.val = 0 := by omega
        have hd : 0 + d = s₂.val := by omega
        rw [hd, ← hfs', hs1, hf0]
    have hf'm : f' m = j := by
      dsimp only [f']
      have hnot : ¬ m < s₁.val := by omega
      simp only [hnot, ↓reduceIte]
      rw [show m + d = n by omega, hfn]
    have hstep' : ∀ t < m, B (f' t) (f' (t + 1)) = 1 := by
      intro t ht
      dsimp only [f']
      by_cases ht1 : t + 1 < s₁.val
      · have ht0 : t < s₁.val := by omega
        simp only [ht0, ht1, ↓reduceIte]
        exact hstep t (by omega)
      · by_cases ht0 : t < s₁.val
        · have hteq : t + 1 = s₁.val := by omega
          simp only [ht0, ht1, ↓reduceIte]
          rw [show t + 1 + d = s₂.val by omega, ← hfs', ← hteq]
          exact hstep t (by omega)
        · simp only [ht0, ht1, ↓reduceIte]
          rw [show t + 1 + d = (t + d) + 1 by omega]
          exact hstep (t + d) (by omega)
    exact Nat.find_min h hm_lt
      ((bool_pow_apply_eq_one_iff_walk B m i j).mpr ⟨f', hf'0, hf'm, hstep'⟩)
  have hcard : n + 1 ≤ Fintype.card E := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, by omega⟩, hn⟩

/-- If `j₀` belongs to a closed communicating class `C` of a row-total binary matrix `B` and `i`
reaches `j₀`, then `j₀` is reached from `i` in `n` steps for some `1 ≤ n ≤ Fintype.card E`. -/
theorem exists_pos_pow_le_card_of_mem_isBoolClosedClass {B : Matrix E E BoolSemifield}
    (hB : IsBoolRowTotal B) {C : Set E} (hC : IsBoolClosedClass B C) {j₀ : E} (hj₀ : j₀ ∈ C)
    {i : E} (hi : BoolReaches B i j₀) :
    ∃ n ∈ Finset.Icc 1 (Fintype.card E), (B ^ n) i j₀ = 1 := by
  by_cases hij : i = j₀
  · subst hij
    have hcard_pos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨i⟩
    obtain ⟨k, hik⟩ := hB i
    by_cases hki : k = i
    · subst hki
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hcard_pos⟩, by simpa only [pow_one] using hik⟩
    · have hkC : k ∈ C := hC.mem_of_boolReaches hj₀ (boolReaches_of_eq_one hik)
      have hreach_ki : BoolReaches B k i := (hC.boolCommunicates_of_mem hkC hj₀).1
      obtain ⟨m, hmIcc, hmk⟩ := exists_pos_pow_le_card_of_boolReaches_ne hki hreach_ki
      rw [Finset.mem_Icc] at hmIcc
      refine ⟨1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact (bool_pow_add_apply_eq_one_iff B 1 m i i).mpr
        ⟨k, by simpa only [pow_one] using hik, hmk⟩
  · obtain ⟨n, hnIcc, hn⟩ := exists_pos_pow_le_card_of_boolReaches_ne hij hi
    rw [Finset.mem_Icc] at hnIcc
    exact ⟨n, Finset.mem_Icc.mpr ⟨hnIcc.1, hnIcc.2.trans (Nat.sub_le _ _)⟩, hn⟩

/-- A row-total binary square matrix `B` on a finite state space `E` has a unique closed
communicating class if and only if `∑ n ∈ Finset.Icc 1 (Fintype.card E), B ^ n` has a column of all
`1`s. -/
theorem existsUnique_isBoolClosedClass_iff_exists_col_ones {B : Matrix E E BoolSemifield}
    (hB : IsBoolRowTotal B) :
    (∃! C : Set E, IsBoolClosedClass B C) ↔
      ∃ j : E, ∀ i : E, (∑ n ∈ Finset.Icc 1 (Fintype.card E), B ^ n) i j = 1 := by
  constructor
  · rintro ⟨C, hC, hC_uniq⟩
    obtain ⟨j₀, hj₀⟩ := hC.nonempty
    refine ⟨j₀, fun i ↦ ?_⟩
    obtain ⟨C', hC', k, hkC', hik⟩ := exists_boolReaches_isBoolClosedClass B i
    have hkC : k ∈ C := hC_uniq C' hC' ▸ hkC'
    have hij₀ : BoolReaches B i j₀ := hik.trans (hC.boolCommunicates_of_mem hkC hj₀).1
    obtain ⟨n, hnIcc, hn⟩ := exists_pos_pow_le_card_of_mem_isBoolClosedClass hB hC hj₀ hij₀
    rw [Matrix.sum_apply, bool_sum_eq_one_iff]
    exact ⟨n, hnIcc, hn⟩
  · rintro ⟨j₀, hj₀⟩
    have hreach : ∀ i : E, BoolReaches B i j₀ := fun i ↦ by
      have h1 := hj₀ i
      rw [Matrix.sum_apply, bool_sum_eq_one_iff] at h1
      obtain ⟨n, -, hn⟩ := h1
      exact ⟨n, hn⟩
    obtain ⟨C, hC, k, hkC, -⟩ := exists_boolReaches_isBoolClosedClass B j₀
    have hj₀C : j₀ ∈ C := hC.mem_of_boolReaches hkC (hreach k)
    refine ⟨C, hC, fun C' hC' ↦ ?_⟩
    obtain ⟨x, hxC'⟩ := hC'.nonempty
    have hj₀C' : j₀ ∈ C' := hC'.mem_of_boolReaches hxC' (hreach x)
    exact (hC'.disjoint_or_eq hC).resolve_left
      (Set.not_disjoint_iff.mpr ⟨j₀, hj₀C', hj₀C⟩)

end Reachability

/-! ### Support Bridge to Real Row-Stochastic Matrices and Markov Kernels -/

/-- The Boolean support matrix of a real square matrix `P`, with entry `1` where `0 < P i j` and
`0` otherwise. -/
noncomputable def boolSupport {E : Type*} (P : Matrix E E ℝ) : Matrix E E BoolSemifield :=
  Matrix.of fun i j ↦ @ite _ (0 < P i j) (Classical.propDecidable _) 1 0

/-- Entrywise unfolding formula for `boolSupport`. -/
theorem boolSupport_def {E : Type*} (P : Matrix E E ℝ) (i j : E) :
    boolSupport P i j = @ite _ (0 < P i j) (Classical.propDecidable _) 1 0 := by rfl

/-- Entry `(i, j)` of `boolSupport P` equals `1` if and only if `0 < P i j`. -/
@[simp]
theorem boolSupport_eq_one_iff {E : Type*} (P : Matrix E E ℝ) (i j : E) :
    boolSupport P i j = 1 ↔ 0 < P i j := by
  classical
  change (if 0 < P i j then (1 : BoolSemifield) else 0) = 1 ↔ 0 < P i j
  split_ifs with h <;> simp [h]

/-- For an entrywise nonnegative real matrix `P`, `boolSupport P i j = 0` holds if and only if
`P i j = 0`. -/
theorem boolSupport_eq_zero_iff_of_nonneg {E : Type*} {P : Matrix E E ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (i j : E) :
    boolSupport P i j = 0 ↔ P i j = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero, ne_eq, boolSupport_eq_one_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (hP i j), fun h ↦ h.le⟩

/-- For an entrywise nonnegative real matrix `P`, `(boolSupport P ^ n) i j = 1` holds if and only
if `0 < (P ^ n) i j`. -/
theorem boolSupport_pow_eq_one_iff {E : Type*} [Fintype E] [DecidableEq E] {P : Matrix E E ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (n : ℕ) (i j : E) :
    (boolSupport P ^ n) i j = 1 ↔ 0 < (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ m ih =>
    rw [bool_pow_add_apply_eq_one_iff (boolSupport P) m 1 i j, pow_one, pow_succ, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP m i k) (hP k j))]
    simp only [Finset.mem_univ, true_and, boolSupport_eq_one_iff]
    refine exists_congr fun k ↦ ?_
    rw [ih i k]
    constructor
    · rintro ⟨h1, h2⟩
      exact mul_pos h1 h2
    · intro hmul
      have h1_nn : 0 ≤ (P ^ m) i k := Matrix.pow_apply_nonneg hP m i k
      have h2_nn : 0 ≤ P k j := hP k j
      refine ⟨lt_of_le_of_ne h1_nn fun h0 ↦ ?_, lt_of_le_of_ne h2_nn fun h0 ↦ ?_⟩
      · exact hmul.ne' (by simp [← h0])
      · exact hmul.ne' (by simp [← h0])

/-- The Boolean support of any real row-stochastic matrix is row-total. -/
theorem isBoolRowTotal_boolSupport_of_mem_rowStochastic {E : Type*} [Fintype E] [DecidableEq E]
    {P : Matrix E E ℝ} (hP : P ∈ Matrix.rowStochastic ℝ E) :
    IsBoolRowTotal (boolSupport P) := by
  intro i
  have hsum : ∑ j : E, P i j = 1 := Matrix.sum_row_of_mem_rowStochastic hP i
  by_contra! h
  have hzero : ∀ j : E, P i j = 0 := fun j ↦
    (boolSupport_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP) i j).mp
      (BoolSemifield.ne_one_iff_eq_zero.mp (h j))
  simp [hzero] at hsum

/-- A real row-stochastic matrix `P` is irreducible if and only if every state reaches every state
in `boolSupport P`. -/
theorem isIrreducible_iff_forall_boolReaches {E : Type*} [Fintype E] [DecidableEq E]
    {P : Matrix E E ℝ} (hP : P ∈ Matrix.rowStochastic ℝ E) :
    P.IsIrreducible ↔ ∀ i j : E, BoolReaches (boolSupport P) i j := by
  have hnn : ∀ i j, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  constructor
  · intro h i j
    obtain ⟨k, _, hk⟩ := h i j
    exact ⟨k, (boolSupport_pow_eq_one_iff hnn k i j).mpr hk⟩
  · intro h i j
    obtain ⟨k, hk⟩ := isBoolRowTotal_boolSupport_of_mem_rowStochastic hP i
    obtain ⟨m, hm⟩ := h k j
    refine ⟨1 + m, by omega, (boolSupport_pow_eq_one_iff hnn (1 + m) i j).mp ?_⟩
    exact (bool_pow_add_apply_eq_one_iff (boolSupport P) 1 m i j).mpr
      ⟨k, by simpa only [pow_one] using hk, hm⟩

/-- A real row-stochastic matrix `P` on a finite state space `E` has a unique closed communicating
class in `boolSupport P` if and only if `∑ n ∈ Finset.Icc 1 (Fintype.card E), P ^ n` has a column
with strictly positive entries. -/
theorem existsUnique_closedClass_boolSupport_iff_exists_col_pos {E : Type*} [Fintype E]
    [DecidableEq E] {P : Matrix E E ℝ} (hP : P ∈ Matrix.rowStochastic ℝ E) :
    (∃! C : Set E, IsBoolClosedClass (boolSupport P) C) ↔
      ∃ j : E, ∀ i : E, 0 < (∑ n ∈ Finset.Icc 1 (Fintype.card E), P ^ n) i j := by
  have hnn : ∀ i j, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [existsUnique_isBoolClosedClass_iff_exists_col_ones
    (isBoolRowTotal_boolSupport_of_mem_rowStochastic hP)]
  refine exists_congr fun j ↦ forall_congr' fun i ↦ ?_
  rw [Matrix.sum_apply, Matrix.sum_apply, bool_sum_eq_one_iff,
    Finset.sum_pos_iff_of_nonneg (fun n _ ↦ Matrix.pow_apply_nonneg hnn n i j)]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ boolSupport_pow_eq_one_iff hnn n i j

/-- Convert a real row-stochastic matrix `P` into a `ℝ≥0`-valued row-stochastic matrix. -/
noncomputable def toNNRealRowStochastic {E : Type*} [Fintype E] [DecidableEq E]
    (P : Matrix E E ℝ) (hP : P ∈ Matrix.rowStochastic ℝ E) :
    Matrix.rowStochastic ℝ≥0 E :=
  ⟨Matrix.of fun i j ↦ ⟨P i j, Matrix.nonneg_of_mem_rowStochastic hP⟩, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ ?_⟩
    ext
    simp only [NNReal.coe_sum, NNReal.coe_one]
    exact Matrix.sum_row_of_mem_rowStochastic hP i⟩

/-- Coercing an entry of `toNNRealRowStochastic P hP` back to `ℝ` recovers `P i j`. -/
@[simp]
theorem coe_toNNRealRowStochastic_apply {E : Type*} [Fintype E] [DecidableEq E]
    (P : Matrix E E ℝ) (hP : P ∈ Matrix.rowStochastic ℝ E) (i j : E) :
    (((toNNRealRowStochastic P hP).val i j : ℝ≥0) : ℝ) = P i j := by rfl

/-- Coercing an entry of `(toNNRealRowStochastic P hP) ^ n` to `ℝ` recovers `(P ^ n) i j`. -/
theorem coe_toNNRealRowStochastic_pow_apply {E : Type*} [Fintype E] [DecidableEq E]
    (P : Matrix E E ℝ) (hP : P ∈ Matrix.rowStochastic ℝ E) (n : ℕ) (i j : E) :
    (((toNNRealRowStochastic P hP ^ n).val i j : ℝ≥0) : ℝ) = (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ m ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
      NNReal.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [NNReal.coe_mul, ih i k, coe_toNNRealRowStochastic_apply]

section KernelBridge

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The Markov transition kernel on `E` associated with a real row-stochastic matrix `P`. -/
noncomputable def rowStochasticToKernel (P : Matrix E E ℝ) (hP : P ∈ Matrix.rowStochastic ℝ E) :
    Kernel E E :=
  Matrix.rowStochastic.toKernel (toNNRealRowStochastic P hP)

/-- Unfolding equation for `rowStochasticToKernel`. -/
theorem rowStochasticToKernel_def (P : Matrix E E ℝ) (hP : P ∈ Matrix.rowStochastic ℝ E) :
    rowStochasticToKernel P hP = Matrix.rowStochastic.toKernel (toNNRealRowStochastic P hP) := by
  rfl

/-- The kernel `rowStochasticToKernel P hP` is a Markov kernel. -/
scoped instance instIsMarkovKernelRowStochasticToKernel (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) :
    IsMarkovKernel (rowStochasticToKernel P hP) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- One-step singleton transition mass of `rowStochasticToKernel P hP` equals
`ENNReal.ofReal (P i j)`. -/
@[simp]
theorem rowStochasticToKernel_apply_singleton (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (i j : E) :
    rowStochasticToKernel P hP i {j} = ENNReal.ofReal (P i j) := by
  rw [rowStochasticToKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, coe_toNNRealRowStochastic_apply]

/-- Singleton transition mass of the `n`-th power of `rowStochasticToKernel P hP` equals
`ENNReal.ofReal ((P ^ n) i j)`. -/
theorem rowStochasticToKernel_pow_apply_singleton (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (n : ℕ) (i j : E) :
    ((rowStochasticToKernel P hP) ^ n) i {j} = ENNReal.ofReal ((P ^ n) i j) := by
  rw [rowStochasticToKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
    coe_toNNRealRowStochastic_pow_apply]

/-- Kernel reachability under `rowStochasticToKernel P hP` coincides with binary-matrix
reachability in `boolSupport P`. -/
theorem rowStochasticToKernel_reaches_iff (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (i j : E) :
    (rowStochasticToKernel P hP).Reaches i j ↔ BoolReaches (boolSupport P) i j := by
  have hnn : ∀ a b, 0 ≤ P a b := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [Kernel.reaches_def, boolReaches_iff]
  refine exists_congr fun n ↦ ?_
  rw [rowStochasticToKernel_pow_apply_singleton, ENNReal.ofReal_pos,
    boolSupport_pow_eq_one_iff hnn n i j]

/-- Communicating classes of `rowStochasticToKernel P hP` agree with communicating classes of
`boolSupport P`. -/
theorem rowStochasticToKernel_communicatingClass_eq (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (i : E) :
    (rowStochasticToKernel P hP).communicatingClass i =
      boolCommunicatingClass (boolSupport P) i := by
  ext j
  simp only [Kernel.mem_communicatingClass_iff, Kernel.communicates_def,
    mem_boolCommunicatingClass_iff, boolCommunicates_iff, rowStochasticToKernel_reaches_iff]

/-- Closed sets of states for `rowStochasticToKernel P hP` coincide with closed sets of
`boolSupport P`. -/
theorem rowStochasticToKernel_isClosedSet_iff (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (C : Set E) :
    (rowStochasticToKernel P hP).IsClosedSet C ↔ IsBoolClosedSet (boolSupport P) C := by
  rw [Kernel.isClosedSet_iff_forall_reaches_mem, isBoolClosedSet_iff_forall_reaches]
  simp_rw [rowStochasticToKernel_reaches_iff]

/-- A state `i` is recurrent for `rowStochasticToKernel P hP` if and only if its communicating
class in `boolSupport P` is a closed communicating class. -/
theorem rowStochasticToKernel_isRecurrent_iff (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (i : E) :
    (rowStochasticToKernel P hP).IsRecurrent i ↔
      IsBoolClosedClass (boolSupport P) (boolCommunicatingClass (boolSupport P) i) := by
  let κ := rowStochasticToKernel P hP
  have hclass_iff :
      IsBoolClosedClass (boolSupport P) (boolCommunicatingClass (boolSupport P) i) ↔
        κ.IsClosedSet (κ.communicatingClass i) := by
    rw [isBoolClosedClass_def, ← rowStochasticToKernel_isClosedSet_iff P hP,
      rowStochasticToKernel_communicatingClass_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨i, rfl⟩, h⟩⟩
  rw [hclass_iff]
  constructor
  · exact fun hx ↦ hx.isClosedSet_communicatingClass
  · intro hclosed
    let hs := κ.measurableSet_communicatingClass i
    have _ : IsMarkovKernel (κ.subtype hs) :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed
    have _ : Kernel.IsIrreducible Measure.count (κ.subtype hs) :=
      Kernel.isIrreducible_subtype_communicatingClass i
    let x₀ : κ.communicatingClass i :=
      ⟨i, (Kernel.mem_communicatingClass_iff i i).mpr (Kernel.Communicates.refl i)⟩
    exact (Kernel.isRecurrent_subtype_iff κ hs x₀).mp
      (Kernel.isRecurrent_of_finite (κ := κ.subtype hs) x₀)

/-- State periods of `rowStochasticToKernel P hP` agree with state periods of `boolSupport P`. -/
theorem rowStochasticToKernel_period_eq (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) (i : E) :
    (rowStochasticToKernel P hP).period i = boolStatePeriod (boolSupport P) i := by
  have hnn : ∀ a b, 0 ≤ P a b := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [Kernel.period_def, boolStatePeriod_def]
  congr 1
  ext n
  simp only [Kernel.mem_returnLengths, mem_boolReturnLengths_iff,
    rowStochasticToKernel_pow_apply_singleton, ENNReal.ofReal_pos,
    boolSupport_pow_eq_one_iff hnn n i i]

/-- Counting-measure irreducibility of `rowStochasticToKernel P hP` is equivalent to matrix
irreducibility `P.IsIrreducible`. -/
theorem rowStochasticToKernel_isIrreducible_iff (P : Matrix E E ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ E) :
    Kernel.IsIrreducible Measure.count (rowStochasticToKernel P hP) ↔ P.IsIrreducible := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches, isIrreducible_iff_forall_boolReaches hP]
  simp_rw [rowStochasticToKernel_reaches_iff]

/-- Every finite Markov chain whose transition matrix `P` has a unique closed communicating class
in `boolSupport P` admits a unique invariant probability measure. -/
theorem existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass
    {P : Matrix E E ℝ} (hP : P ∈ Matrix.rowStochastic ℝ E)
    (huniq : ∃! C : Set E, IsBoolClosedClass (boolSupport P) C) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ (rowStochasticToKernel P hP).Invariant π := by
  let κ := rowStochasticToKernel P hP
  obtain ⟨C, hC_bool, hC_uniq⟩ := huniq
  obtain ⟨⟨x₀, rfl⟩, hC_closed_bool⟩ := hC_bool
  let s : Set E := κ.communicatingClass x₀
  have hs_eq : s = boolCommunicatingClass (boolSupport P) x₀ :=
    rowStochasticToKernel_communicatingClass_eq P hP x₀
  have hs : MeasurableSet s := κ.measurableSet_communicatingClass x₀
  have hclosed : κ.IsClosedSet s :=
    (rowStochasticToKernel_isClosedSet_iff P hP s).mpr (hs_eq ▸ hC_closed_bool)
  have _ : IsMarkovKernel (κ.subtype hs) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed
  have _ : Kernel.IsIrreducible Measure.count (κ.subtype hs) :=
    Kernel.isIrreducible_subtype_communicatingClass x₀
  have _ : Nonempty s :=
    ⟨⟨x₀, (Kernel.mem_communicatingClass_iff x₀ x₀).mpr (Kernel.Communicates.refl x₀)⟩⟩
  obtain ⟨ν₀, ⟨hν₀_prob, hν₀_inv⟩, hν₀_uniq⟩ :=
    Kernel.existsUnique_invariant_probability (κ.subtype hs)
  have _ : IsProbabilityMeasure ν₀ := hν₀_prob
  refine ⟨ν₀.map Subtype.val,
    ⟨inferInstance, (Kernel.invariant_subtype_iff κ hs hclosed ν₀).mp hν₀_inv⟩, ?_⟩
  rintro π ⟨hπ_prob, hπ_inv⟩
  have _ : IsProbabilityMeasure π := hπ_prob
  have hπ_compl : π sᶜ = 0 := by
    refine (measure_null_iff_singleton (Set.to_countable sᶜ)).mpr fun y hy ↦ ?_
    by_contra hy_ne
    have hrec : κ.IsRecurrent y := hπ_inv.isRecurrent_of_apply_singleton_ne_zero hy_ne
    have hy_closed : IsBoolClosedClass (boolSupport P) (boolCommunicatingClass (boolSupport P) y) :=
      (rowStochasticToKernel_isRecurrent_iff P hP y).mp hrec
    have hy_eq :
        boolCommunicatingClass (boolSupport P) y = boolCommunicatingClass (boolSupport P) x₀ :=
      hC_uniq _ hy_closed
    exact hy (hs_eq.symm ▸ hy_eq ▸ self_mem_boolCommunicatingClass (boolSupport P) y)
  have hae : ∀ᵐ x ∂π, x ∈ Set.range (Subtype.val : s → E) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hπ_compl : ∀ᵐ x ∂π, x ∈ s)
  have hπ_sub_prob : IsProbabilityMeasure (π.comap Subtype.val) :=
    (MeasurableEmbedding.subtype_coe hs).isProbabilityMeasure_comap hae
  have hπ_sub_inv : (κ.subtype hs).Invariant (π.comap Subtype.val) :=
    (Kernel.invariant_comap_subtype_iff κ hs hclosed π hπ_compl).mpr hπ_inv
  have hcomap_eq : π.comap Subtype.val = ν₀ := hν₀_uniq _ ⟨hπ_sub_prob, hπ_sub_inv⟩
  calc
    π = π.restrict s := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hπ_compl)).symm
    _ = (π.comap Subtype.val).map Subtype.val := (map_comap_subtype_coe hs π).symm
    _ = ν₀.map Subtype.val := by rw [hcomap_eq]

end KernelBridge

/-! ### Non-Vacuity Witness on `Fin 3` -/

private noncomputable def fin3PeriodTwoTransientMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 0 => 1 / 2
    | 2, 2 => 1 / 2
    | _, _ => 0

private theorem fin3PeriodTwoTransientMatrix_mem_rowStochastic :
    fin3PeriodTwoTransientMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [fin3PeriodTwoTransientMatrix]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, fin3PeriodTwoTransientMatrix]

/-- Non-vacuity witness on `Fin 3`: there exists a genuine row-stochastic matrix `P` with
non-binary transition probabilities having `{0, 1}` as a unique closed communicating class of
period `2`, `{2}` as a nonempty transient state set (so `P` is essentially irreducible yet not
irreducible), and a unique stationary probability measure. -/
theorem exists_fin3_rowStochastic_period_two_and_transient :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)),
      IsBoolClosedClass (boolSupport P) ({0, 1} : Set (Fin 3)) ∧
      boolClassPeriod (boolSupport P) ({0, 1} : Set (Fin 3)) = 2 ∧
      boolTransientStates (boolSupport P) = {(2 : Fin 3)} ∧
      ¬ P.IsIrreducible ∧
      (∃! C : Set (Fin 3), IsBoolClosedClass (boolSupport P) C) ∧
      ∃! π : Measure (Fin 3),
        IsProbabilityMeasure π ∧ (rowStochasticToKernel P hP).Invariant π := by
  let P := fin3PeriodTwoTransientMatrix
  let hP := fin3PeriodTwoTransientMatrix_mem_rowStochastic
  let B := boolSupport P
  have hB01 : B 0 1 = 1 := by simp [B, P, fin3PeriodTwoTransientMatrix]
  have hB10 : B 1 0 = 1 := by simp [B, P, fin3PeriodTwoTransientMatrix]
  have hB20 : B 2 0 = 1 := by simp [B, P, fin3PeriodTwoTransientMatrix]
  have hB00 : B 0 0 = 0 := by
    rw [boolSupport_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)]
    simp [fin3PeriodTwoTransientMatrix]
  have hB02 : B 0 2 = 0 := by
    rw [boolSupport_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)]
    simp [fin3PeriodTwoTransientMatrix]
  have hB11 : B 1 1 = 0 := by
    rw [boolSupport_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)]
    simp [fin3PeriodTwoTransientMatrix]
  have hB12 : B 1 2 = 0 := by
    rw [boolSupport_eq_zero_iff_of_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)]
    simp [fin3PeriodTwoTransientMatrix]
  have hC_closed_set : IsBoolClosedSet B ({0, 1} : Set (Fin 3)) := by
    rw [isBoolClosedSet_iff_one_step]
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all
  have hnot02 : ¬ BoolReaches B 0 2 := fun h02 ↦ by
    have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      (isBoolClosedSet_iff_forall_reaches B _).mp hC_closed_set 0 (by simp) 2 h02
    simp at this
  have hcomm0 : boolCommunicatingClass B 0 = ({0, 1} : Set (Fin 3)) := by
    ext j
    fin_cases j
    · simp
    · rw [mem_boolCommunicatingClass_iff, boolCommunicates_iff]
      exact ⟨fun _ ↦ by decide,
        fun _ ↦ ⟨boolReaches_of_eq_one hB01, boolReaches_of_eq_one hB10⟩⟩
    · simp [boolCommunicates_iff, hnot02]
  have hC_class : IsBoolClosedClass B ({0, 1} : Set (Fin 3)) :=
    ⟨⟨0, hcomm0.symm⟩, hC_closed_set⟩
  have huniq : ∃! C : Set (Fin 3), IsBoolClosedClass B C := by
    refine ⟨{0, 1}, hC_class, fun C' hC' ↦ ?_⟩
    obtain ⟨x, hx⟩ := hC'.nonempty
    have h0C' : (0 : Fin 3) ∈ C' := by
      fin_cases x
      · exact hx
      · exact hC'.mem_of_boolReaches hx (boolReaches_of_eq_one hB10)
      · exact hC'.mem_of_boolReaches hx (boolReaches_of_eq_one hB20)
    exact (hC'.disjoint_or_eq hC_class).resolve_left
      (Set.not_disjoint_iff.mpr ⟨0, h0C', by simp⟩)
  have htrans : boolTransientStates B = {(2 : Fin 3)} := by
    ext x
    rw [mem_boolTransientStates_iff]
    constructor
    · intro hx
      have hxnot : x ∉ ({0, 1} : Set (Fin 3)) := hx {0, 1} hC_class
      fin_cases x
      · exfalso; exact hxnot (by decide)
      · exfalso; exact hxnot (by decide)
      · rfl
    · intro hx C' hC' hxC'
      have hEq : C' = ({0, 1} : Set (Fin 3)) := huniq.unique hC' hC_class
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hEq] at hxC'
      simp at hxC'
  have hpow_even_odd : ∀ k : ℕ,
      ((B ^ (2 * k)) 0 0 = 1 ∧ (B ^ (2 * k)) 0 1 = 0) ∧
      ((B ^ (2 * k + 1)) 0 0 = 0 ∧ (B ^ (2 * k + 1)) 0 1 = 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      simp [pow_one, hB00, hB01]
    | succ m ih =>
      obtain ⟨⟨he0, he1⟩, ⟨ho0, ho1⟩⟩ := ih
      have h2m2_0 : (B ^ (2 * (m + 1))) 0 0 = 1 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, bool_pow_add_apply_eq_one_iff]
        exact ⟨1, ho1, by simpa only [pow_one] using hB10⟩
      have h2m2_1 : (B ^ (2 * (m + 1))) 0 1 = 0 := by
        by_contra hne
        have hone := BoolSemifield.ne_zero_iff_eq_one.mp hne
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, bool_pow_add_apply_eq_one_iff] at hone
        obtain ⟨z, hz1, hz2⟩ := hone
        rw [pow_one] at hz2
        fin_cases z
        · exact one_ne_zero (hz1.symm.trans ho0)
        · exact one_ne_zero (hz2.symm.trans hB11)
        · exact hnot02 ⟨2 * m + 1, hz1⟩
      have h2m3_0 : (B ^ (2 * (m + 1) + 1)) 0 0 = 0 := by
        by_contra hne
        have hone := BoolSemifield.ne_zero_iff_eq_one.mp hne
        rw [bool_pow_add_apply_eq_one_iff B (2 * (m + 1)) 1 0 0] at hone
        obtain ⟨z, hz1, hz2⟩ := hone
        rw [pow_one] at hz2
        fin_cases z
        · exact one_ne_zero (hz2.symm.trans hB00)
        · exact one_ne_zero (hz1.symm.trans h2m2_1)
        · exact hnot02 ⟨2 * (m + 1), hz1⟩
      have h2m3_1 : (B ^ (2 * (m + 1) + 1)) 0 1 = 1 := by
        rw [bool_pow_add_apply_eq_one_iff B (2 * (m + 1)) 1 0 1]
        exact ⟨0, h2m2_0, by simpa only [pow_one] using hB01⟩
      exact ⟨⟨h2m2_0, h2m2_1⟩, ⟨h2m3_0, h2m3_1⟩⟩
  have hper0 : boolStatePeriod B 0 = 2 := by
    apply Nat.dvd_antisymm
    · exact boolStatePeriod_dvd_of_mem_boolReturnLengths ⟨by omega, (hpow_even_odd 1).1.1⟩
    · refine dvd_boolStatePeriod_iff.mpr fun n ⟨_, hn1⟩ ↦ ?_
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact dvd_mul_right 2 k
      · exact absurd (hn1.symm.trans (hpow_even_odd k).2.1) one_ne_zero
  have hperC : boolClassPeriod B ({0, 1} : Set (Fin 3)) = 2 := by
    rw [hC_class.boolClassPeriod_eq_boolStatePeriod (i := 0) (by simp), hper0]
  have hnot_irr : ¬ P.IsIrreducible := by
    rw [isIrreducible_iff_forall_boolReaches hP]
    intro hall
    exact hnot02 (hall 0 2)
  exact ⟨P, hP, hC_class, hperC, htrans, hnot_irr, huniq,
    existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass hP huniq⟩

end Papers.arxiv_2601_06674
