module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima and Jorge Vielma,
   "Goldbach and Alexandroff Shake Hands", arXiv:2610.25573 (v1, 2026-10-18),
   https://arxiv.org/abs/2610.25573v1. Original paper copyright (c) 2026 Lourival Lima and Jorge
   Vielma, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties of any kind (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md. -/

public import PaperLib.NumberTheory.Prime.Goldbach.Basic
public import Papers.arxiv_2610_25573.RelationalCore

/-!
# The Goldbach Relational Alexandroff Topology

This module formalizes Section 4 of Lourival Lima and Jorge Vielma,
*Goldbach and Alexandroff Shake Hands* (`arXiv:2610.25573v1`), under standard Lean axioms,
building on `PaperLib.NumberTheory.Goldbach` and `Papers.arxiv_2610_25573.RelationalCore`.

We construct the ambient carrier $E_6 = \{2n : n \ge 3\} = \{6, 8, 10, \dots\}$ both as the set
`GoldbachAlexandroff.E6Set` in `ℕ` and as the dedicated structure `GoldbachAlexandroff.EvenGeSix`,
define the Goldbach prime set $S(m)$, the shifted multivalued Goldbach map
$F_G(m) = \{p + 3 : p \in S(m)\}$, and the induced binary Goldbach relation $\mathcal{R}_G$ on
$E_6$, equip `EvenGeSix` with the Goldbach relational Alexandroff topology $\tau_G$, and establish
the arithmetic-topological reachability and singleton-closure properties of the distinguished point
$6$ alongside the isolation of hypothetical Goldbach exceptions.

## Main declarations

- **Ambient carrier $E_6 = \{6, 8, 10, \dots\}$**:
  - `GoldbachAlexandroff.E6Set`, `GoldbachAlexandroff.e6Set_def`,
    `GoldbachAlexandroff.mem_e6Set_iff`, `GoldbachAlexandroff.mem_e6Set_iff_exists_three_le`,
    `GoldbachAlexandroff.e6Set_infinite`.
  - `GoldbachAlexandroff.EvenGeSix`, `GoldbachAlexandroff.instCoeOutEvenGeSixNat`,
    `GoldbachAlexandroff.EvenGeSix.even_val`, `GoldbachAlexandroff.EvenGeSix.six_le_val`,
    `GoldbachAlexandroff.EvenGeSix.val_mem_e6Set`, `GoldbachAlexandroff.EvenGeSix.two_lt_val`,
    `GoldbachAlexandroff.EvenGeSix.val_injective`, `GoldbachAlexandroff.EvenGeSix.val_inj`,
    `GoldbachAlexandroff.EvenGeSix.equivE6Set`, `GoldbachAlexandroff.EvenGeSix.equivE6Set_apply`,
    `GoldbachAlexandroff.EvenGeSix.equivE6Set_symm_apply`.
  - `GoldbachAlexandroff.EvenGeSix.six`, `GoldbachAlexandroff.EvenGeSix.eight`,
    `GoldbachAlexandroff.EvenGeSix.ten`, `GoldbachAlexandroff.EvenGeSix.six_val`,
    `GoldbachAlexandroff.EvenGeSix.eight_val`, `GoldbachAlexandroff.EvenGeSix.ten_val`,
    `GoldbachAlexandroff.EvenGeSix.six_ne_eight`, `GoldbachAlexandroff.EvenGeSix.eight_ne_six`,
    `GoldbachAlexandroff.EvenGeSix.six_ne_ten`, `GoldbachAlexandroff.EvenGeSix.ten_ne_six`,
    `GoldbachAlexandroff.EvenGeSix.eight_ne_ten`, `GoldbachAlexandroff.EvenGeSix.ten_ne_eight`.
  - `GoldbachAlexandroff.instInhabitedEvenGeSix`, `GoldbachAlexandroff.instNontrivialEvenGeSix`,
    `GoldbachAlexandroff.instInfiniteEvenGeSix`, `GoldbachAlexandroff.instCountableEvenGeSix`,
    `GoldbachAlexandroff.goldbachConjecture_iff_forall_evenGeSix`.
- **Goldbach prime sets $S(m)$**:
  - `GoldbachAlexandroff.goldbachPrimeSet`, `GoldbachAlexandroff.goldbachPrimeSet_def`,
    `GoldbachAlexandroff.mem_goldbachPrimeSet_iff`, `GoldbachAlexandroff.goldbachPrimeSet_six`,
    `GoldbachAlexandroff.goldbachPrimeSet_eight`, `GoldbachAlexandroff.goldbachPrimeSet_ten`.
  - `GoldbachAlexandroff.EvenGeSix.primeSet`, `GoldbachAlexandroff.EvenGeSix.primeSet_def`,
    `GoldbachAlexandroff.EvenGeSix.primeSet_eq_goldbachPrimeSet`,
    `GoldbachAlexandroff.EvenGeSix.mem_primeSet_iff`,
    `GoldbachAlexandroff.EvenGeSix.mem_primeSet_iff_exists_prime_add`,
    `GoldbachAlexandroff.EvenGeSix.primeSet_nonempty_iff_isSumOfTwoPrimes`,
    `GoldbachAlexandroff.EvenGeSix.primeSet_finite`,
    `GoldbachAlexandroff.EvenGeSix.six_primeSet`, `GoldbachAlexandroff.EvenGeSix.eight_primeSet`,
    `GoldbachAlexandroff.EvenGeSix.ten_primeSet`,
    `GoldbachAlexandroff.goldbachConjecture_iff_forall_primeSet_nonempty`.
- **Multivalued Goldbach map $F_G$ and Goldbach relation $\mathcal{R}_G$**:
  - `GoldbachAlexandroff.goldbachMultiMapNat`, `GoldbachAlexandroff.goldbachMultiMapNat_def`,
    `GoldbachAlexandroff.mem_goldbachMultiMapNat_iff`,
    `GoldbachAlexandroff.EvenGeSix.odd_of_mem_primeSet`,
    `GoldbachAlexandroff.EvenGeSix.two_notMem_primeSet`,
    `GoldbachAlexandroff.EvenGeSix.three_le_of_mem_primeSet`,
    `GoldbachAlexandroff.EvenGeSix.add_three_mem_e6Set`,
    `GoldbachAlexandroff.EvenGeSix.shiftThree`,
    `GoldbachAlexandroff.goldbachMultiMapNat_subset_e6Set`.
  - `GoldbachAlexandroff.goldbachMultiMap`, `GoldbachAlexandroff.goldbachMultiMap_def`,
    `GoldbachAlexandroff.mem_goldbachMultiMap_iff`,
    `GoldbachAlexandroff.image_val_goldbachMultiMap`,
    `GoldbachAlexandroff.goldbachMultiMap_nonempty_iff`,
    `GoldbachAlexandroff.goldbachMultiMap_finite`.
  - `GoldbachAlexandroff.goldbachRel`, `GoldbachAlexandroff.goldbachRel_def`,
    `GoldbachAlexandroff.goldbachRel_iff_mem_goldbachMultiMap`,
    `GoldbachAlexandroff.goldbachRel_iff_exists_prime`,
    `GoldbachAlexandroff.primeSet_nonempty_of_goldbachRel_left`,
    `GoldbachAlexandroff.three_mem_primeSet_of_goldbachRel_right`,
    `GoldbachAlexandroff.primeSet_nonempty_of_goldbachRel_right`,
    `GoldbachAlexandroff.not_goldbachRel_of_primeSet_eq_empty_right`,
    `GoldbachAlexandroff.goldbachMultiMap_eight`, `GoldbachAlexandroff.goldbachMultiMap_ten`,
    `GoldbachAlexandroff.goldbachRel_ten_six`, `GoldbachAlexandroff.goldbachRel_ten_eight`,
    `GoldbachAlexandroff.goldbachRel_ten_ten`.
- **Goldbach relational topology $(E_6, \tau_G)$**:
  - `GoldbachAlexandroff.goldbachPredecessor`, `GoldbachAlexandroff.goldbachPredecessor_def`,
    `GoldbachAlexandroff.mem_goldbachPredecessor_iff`,
    `GoldbachAlexandroff.instTopologicalSpaceEvenGeSix`,
    `GoldbachAlexandroff.instIsRelationalTopologyEvenGeSix`,
    `GoldbachAlexandroff.isOpen_evenGeSix_iff`,
    `GoldbachAlexandroff.isOpen_evenGeSix_iff_forall`,
    `GoldbachAlexandroff.IsOpen.mem_of_reachable`,
    `GoldbachAlexandroff.isClosed_evenGeSix_iff`,
    `GoldbachAlexandroff.instAlexandrovDiscreteEvenGeSix`.
- **Reachability to $6$, singleton closure of $6$, and Goldbach-exception singletons**:
  - `GoldbachAlexandroff.goldbachRel_six_of_three_mem_primeSet`,
    `GoldbachAlexandroff.exists_goldbachRel_two_step_six`,
    `GoldbachAlexandroff.reachableInAtMost_two_six`,
    `GoldbachAlexandroff.reachable_six_of_primeSet_nonempty`,
    `GoldbachAlexandroff.six_mem_closure_singleton_of_primeSet_nonempty`.
  - `GoldbachAlexandroff.goldbachMultiMap_six`, `GoldbachAlexandroff.goldbachRel_six_iff`,
    `GoldbachAlexandroff.reflTransGen_goldbachRel_six_iff`,
    `GoldbachAlexandroff.reachable_from_six_iff`,
    `GoldbachAlexandroff.closure_singleton_six`,
    `GoldbachAlexandroff.isClosed_singleton_six`,
    `GoldbachAlexandroff.six_ne_of_primeSet_eq_empty`.
  - `GoldbachAlexandroff.goldbachMultiMap_eq_empty_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.not_goldbachRel_of_primeSet_eq_empty_left`,
    `GoldbachAlexandroff.closure_singleton_eq_self_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.reachable_iff_eq_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.goldbachPredecessor_singleton_eq_empty_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.isClosed_singleton_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.isOpen_singleton_of_primeSet_eq_empty`,
    `GoldbachAlexandroff.isClopen_singleton_of_primeSet_eq_empty`.

## Source correspondence

Source file: `paper.tex` (`arXiv:2610.25573v1`).

- Section 4, ambient set $E_6 = \{2n : n \ge 3\} = \{6, 8, 10, \dots\}$ and reduction from $m > 2$
  via $4 = 2 + 2$:
  `GoldbachAlexandroff.E6Set`, `GoldbachAlexandroff.mem_e6Set_iff_exists_three_le`,
  `GoldbachAlexandroff.EvenGeSix`, `GoldbachAlexandroff.EvenGeSix.equivE6Set`,
  `GoldbachAlexandroff.goldbachConjecture_iff_forall_evenGeSix`.
- Section 4, Definition 4.1 (Goldbach prime set $S(m) = \{p \in \mathbb{P} : m - p \in \mathbb{P}\}$
  and $S(10) = \{3, 5, 7\}$):
  `GoldbachAlexandroff.goldbachPrimeSet`, `GoldbachAlexandroff.EvenGeSix.primeSet`,
  `GoldbachAlexandroff.EvenGeSix.mem_primeSet_iff`,
  `GoldbachAlexandroff.EvenGeSix.primeSet_nonempty_iff_isSumOfTwoPrimes`,
  `GoldbachAlexandroff.goldbachPrimeSet_ten`, `GoldbachAlexandroff.EvenGeSix.ten_primeSet`.
- Section 4, Definition 4.2, Remark 4.3, and Example 1 (multivalued Goldbach map
  $F_G(m) = \{p + 3 : p \in S(m)\}$, stability $F_G(m) \subseteq E_6$, Goldbach relation
  $\mathcal{R}_G$, and $F_G(10) = \{6, 8, 10\}$):
  `GoldbachAlexandroff.goldbachMultiMapNat`, `GoldbachAlexandroff.EvenGeSix.odd_of_mem_primeSet`,
  `GoldbachAlexandroff.EvenGeSix.two_notMem_primeSet`,
  `GoldbachAlexandroff.EvenGeSix.add_three_mem_e6Set`,
  `GoldbachAlexandroff.goldbachMultiMapNat_subset_e6Set`,
  `GoldbachAlexandroff.goldbachMultiMap`, `GoldbachAlexandroff.goldbachRel`,
  `GoldbachAlexandroff.goldbachMultiMap_ten`, `GoldbachAlexandroff.goldbachRel_ten_six`,
  `GoldbachAlexandroff.goldbachRel_ten_eight`, `GoldbachAlexandroff.goldbachRel_ten_ten`.
- Section 4, Definition 4.4 and Corollary 4.5 (predecessor operator $\mathcal{R}_G^*(A)$, Goldbach
  relational topology $\tau_G$, and Alexandroff property):
  `GoldbachAlexandroff.goldbachPredecessor`, `GoldbachAlexandroff.instTopologicalSpaceEvenGeSix`,
  `GoldbachAlexandroff.instIsRelationalTopologyEvenGeSix`,
  `GoldbachAlexandroff.isOpen_evenGeSix_iff`, `GoldbachAlexandroff.isClosed_evenGeSix_iff`,
  `GoldbachAlexandroff.instAlexandrovDiscreteEvenGeSix`.
- Section 4, Lemma 4.6:
  `GoldbachAlexandroff.exists_goldbachRel_two_step_six`,
  `GoldbachAlexandroff.reachableInAtMost_two_six`,
  `GoldbachAlexandroff.reachable_six_of_primeSet_nonempty`.
- Section 4, Corollary 4.7:
  `GoldbachAlexandroff.six_mem_closure_singleton_of_primeSet_nonempty`.
- Section 4, Lemma 4.8:
  `GoldbachAlexandroff.EvenGeSix.six_primeSet`, `GoldbachAlexandroff.goldbachMultiMap_six`,
  `GoldbachAlexandroff.goldbachRel_six_iff`, `GoldbachAlexandroff.reachable_from_six_iff`,
  `GoldbachAlexandroff.closure_singleton_six`, `GoldbachAlexandroff.isClosed_singleton_six`,
  `GoldbachAlexandroff.six_ne_of_primeSet_eq_empty`.
- Section 4, Proposition 4.9:
  `GoldbachAlexandroff.goldbachMultiMap_eq_empty_of_primeSet_eq_empty`,
  `GoldbachAlexandroff.not_goldbachRel_of_primeSet_eq_empty_left`,
  `GoldbachAlexandroff.closure_singleton_eq_self_of_primeSet_eq_empty`,
  `GoldbachAlexandroff.isClosed_singleton_of_primeSet_eq_empty`,
  `GoldbachAlexandroff.isOpen_singleton_of_primeSet_eq_empty`,
  `GoldbachAlexandroff.isClopen_singleton_of_primeSet_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set

namespace GoldbachAlexandroff

/-! ### 1. The ambient carrier $E_6 = \{2n : n \ge 3\} = \{6, 8, 10, \dots\}$ -/

/-- The subset $E_6 = \{m \in \mathbb{N} : m\text{ is even and }6 \le m\} = \{6, 8, 10, \dots\}$ of
even natural numbers greater than or equal to `6`. -/
def E6Set : Set ℕ :=
  {m : ℕ | Even m ∧ 6 ≤ m}

/-- Explicit set-builder unfolding of `GoldbachAlexandroff.E6Set`. -/
theorem e6Set_def : E6Set = {m : ℕ | Even m ∧ 6 ≤ m} :=
  rfl

/-- Membership characterization for `GoldbachAlexandroff.E6Set`. -/
@[simp, grind =]
theorem mem_e6Set_iff {m : ℕ} : m ∈ E6Set ↔ Even m ∧ 6 ≤ m :=
  Iff.rfl

/-- Parametric characterization $E_6 = \{2n : n \ge 3\}$ of `GoldbachAlexandroff.E6Set`. -/
theorem mem_e6Set_iff_exists_three_le {m : ℕ} :
    m ∈ E6Set ↔ ∃ n : ℕ, 3 ≤ n ∧ m = 2 * n := by
  constructor
  · rintro ⟨⟨n, rfl⟩, h6⟩
    exact ⟨n, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, by omega⟩, by omega⟩

/-- The set $E_6$ is infinite. -/
theorem e6Set_infinite : E6Set.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 6 + 2 * k)
    (fun a b hab ↦ by dsimp at hab; omega) fun k ↦ ?_
  exact ⟨⟨3 + k, by omega⟩, by omega⟩

/-- Concrete carrier type representing an element of $E_6 = \{2n : n \ge 3\} = \{6, 8, 10, \dots\}$,
consisting of a natural number `val` equipped with witnesses `Even val` and `6 ≤ val`. -/
@[ext]
structure EvenGeSix where
  /-- The underlying even natural number $m \ge 6$. -/
  val : ℕ
  /-- Parity witness stating that `val` is even. -/
  even : Even val
  /-- Lower bound witness stating that `6 ≤ val`. -/
  six_le : 6 ≤ val
  deriving DecidableEq

/-- Coercion from `GoldbachAlexandroff.EvenGeSix` to `ℕ` via `EvenGeSix.val`. -/
instance instCoeOutEvenGeSixNat : CoeOut EvenGeSix ℕ :=
  ⟨EvenGeSix.val⟩

namespace EvenGeSix

@[simp]
theorem even_val (m : EvenGeSix) : Even m.val :=
  m.even

@[simp]
theorem six_le_val (m : EvenGeSix) : 6 ≤ m.val :=
  m.six_le

/-- For every `m : EvenGeSix`, its underlying natural number `m.val` belongs to `E6Set`. -/
theorem val_mem_e6Set (m : EvenGeSix) : m.val ∈ E6Set :=
  ⟨m.even, m.six_le⟩

/-- Every `m : EvenGeSix` satisfies `2 < m.val`. -/
theorem two_lt_val (m : EvenGeSix) : 2 < m.val := by
  have h6 := m.six_le
  omega

/-- The projection `EvenGeSix.val : EvenGeSix → ℕ` is injective. -/
theorem val_injective : Function.Injective EvenGeSix.val :=
  fun _ _ h ↦ EvenGeSix.ext h

@[simp]
theorem val_inj {m n : EvenGeSix} : m.val = n.val ↔ m = n :=
  ⟨fun h ↦ EvenGeSix.ext h, congrArg val⟩

/-- Canonical equivalence between `EvenGeSix` and the subtype `E6Set`. -/
def equivE6Set : EvenGeSix ≃ E6Set where
  toFun m := ⟨m.val, m.val_mem_e6Set⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivE6Set_apply (m : EvenGeSix) :
    equivE6Set m = ⟨m.val, m.val_mem_e6Set⟩ :=
  rfl

@[simp]
theorem equivE6Set_symm_apply (x : E6Set) :
    equivE6Set.symm x = ⟨x.1, x.2.1, x.2.2⟩ :=
  rfl

/-- The distinguished base point $6 \in E_6$. -/
def six : EvenGeSix :=
  ⟨6, ⟨3, rfl⟩, le_rfl⟩

/-- The element $8 \in E_6$. -/
def eight : EvenGeSix :=
  ⟨8, ⟨4, rfl⟩, by decide⟩

/-- The element $10 \in E_6$. -/
def ten : EvenGeSix :=
  ⟨10, ⟨5, rfl⟩, by decide⟩

@[simp]
theorem six_val : six.val = 6 :=
  rfl

@[simp]
theorem eight_val : eight.val = 8 :=
  rfl

@[simp]
theorem ten_val : ten.val = 10 :=
  rfl

/-- The points `6` and `8` in `EvenGeSix` are distinct. -/
theorem six_ne_eight : six ≠ eight := by decide

/-- The points `8` and `6` in `EvenGeSix` are distinct. -/
theorem eight_ne_six : eight ≠ six := by decide

/-- The points `6` and `10` in `EvenGeSix` are distinct. -/
theorem six_ne_ten : six ≠ ten := by decide

/-- The points `10` and `6` in `EvenGeSix` are distinct. -/
theorem ten_ne_six : ten ≠ six := by decide

/-- The points `8` and `10` in `EvenGeSix` are distinct. -/
theorem eight_ne_ten : eight ≠ ten := by decide

/-- The points `10` and `8` in `EvenGeSix` are distinct. -/
theorem ten_ne_eight : ten ≠ eight := by decide

end EvenGeSix

/-- `EvenGeSix` is inhabited with default element `EvenGeSix.six`. -/
instance instInhabitedEvenGeSix : Inhabited EvenGeSix :=
  ⟨EvenGeSix.six⟩

/-- `EvenGeSix` contains at least two distinct elements (`6` and `8`). -/
instance instNontrivialEvenGeSix : Nontrivial EvenGeSix :=
  ⟨⟨EvenGeSix.six, EvenGeSix.eight, EvenGeSix.six_ne_eight⟩⟩

/-- `EvenGeSix` is countably infinite (`Infinite`). -/
instance instInfiniteEvenGeSix : Infinite EvenGeSix :=
  Infinite.of_injective
    (fun k : ℕ ↦ (⟨6 + 2 * k, ⟨3 + k, by omega⟩, by omega⟩ : EvenGeSix))
    (fun a b hab ↦ by
      have hval := congrArg EvenGeSix.val hab
      dsimp at hval
      omega)

/-- `EvenGeSix` is countable via its injective embedding `EvenGeSix.val : EvenGeSix → ℕ`. -/
instance instCountableEvenGeSix : Countable EvenGeSix :=
  EvenGeSix.val_injective.countable

/-- Since `4 = 2 + 2` is unconditionally a sum of two primes (`Goldbach.isSumOfTwoPrimes_four`),
`GoldbachConjecture` holds if and only if `Goldbach.primes m.val` is nonempty for every
`m : EvenGeSix`. -/
theorem goldbachConjecture_iff_forall_evenGeSix :
    GoldbachConjecture ↔ ∀ m : EvenGeSix, (Goldbach.primes m.val).Nonempty := by
  rw [goldbachConjecture_iff_six_le_primes_nonempty]
  exact ⟨fun h m ↦ h m.val m.even m.six_le, fun h m heven h6 ↦ h ⟨m, heven, h6⟩⟩

/-! ### 2. Goldbach prime sets $S(m)$ -/

/-- For a natural number `m`, the Goldbach prime set $S(m) = \{p \in \mathbb{P} : m - p \in
\mathbb{P}\}$, defined as `Goldbach.primes m`. -/
def goldbachPrimeSet (m : ℕ) : Set ℕ :=
  Goldbach.primes m

/-- Definitional identification of `GoldbachAlexandroff.goldbachPrimeSet` with `Goldbach.primes`. -/
theorem goldbachPrimeSet_def (m : ℕ) :
    goldbachPrimeSet m = Goldbach.primes m :=
  rfl

@[simp, grind =]
theorem mem_goldbachPrimeSet_iff {m p : ℕ} :
    p ∈ goldbachPrimeSet m ↔ p.Prime ∧ (m - p).Prime :=
  Goldbach.mem_primes_iff

/-- Exact evaluation $S(6) = \{3\}$ on `ℕ`. -/
theorem goldbachPrimeSet_six : goldbachPrimeSet 6 = {3} := by
  rw [goldbachPrimeSet_def]
  exact Goldbach.primes_six

/-- Exact evaluation $S(8) = \{3, 5\}$ on `ℕ`. -/
theorem goldbachPrimeSet_eight : goldbachPrimeSet 8 = {3, 5} := by
  rw [goldbachPrimeSet_def]
  exact Goldbach.primes_eight

/-- Exact evaluation $S(10) = \{3, 5, 7\}$ on `ℕ` ($10 = 3 + 7 = 5 + 5 = 7 + 3$). -/
theorem goldbachPrimeSet_ten : goldbachPrimeSet 10 = {3, 5, 7} := by
  rw [goldbachPrimeSet_def]
  exact Goldbach.primes_ten

namespace EvenGeSix

/-- For `m : EvenGeSix`, its Goldbach prime set $S(m) = \{p \in \mathbb{P} : m - p \in \mathbb{P}\}$
is `Goldbach.primes m.val`. -/
def primeSet (m : EvenGeSix) : Set ℕ :=
  Goldbach.primes m.val

/-- Definitional identification of `EvenGeSix.primeSet` with `Goldbach.primes m.val`. -/
theorem primeSet_def (m : EvenGeSix) :
    m.primeSet = Goldbach.primes m.val :=
  rfl

/-- Compatibility of `EvenGeSix.primeSet` with `GoldbachAlexandroff.goldbachPrimeSet`. -/
theorem primeSet_eq_goldbachPrimeSet (m : EvenGeSix) :
    m.primeSet = goldbachPrimeSet m.val :=
  rfl

@[simp, grind =]
theorem mem_primeSet_iff {m : EvenGeSix} {p : ℕ} :
    p ∈ m.primeSet ↔ p.Prime ∧ (m.val - p).Prime :=
  Goldbach.mem_primes_iff

/-- Truncated-subtraction-free characterization of membership in `EvenGeSix.primeSet`: `p` belongs
to `m.primeSet` if and only if `p` is prime and `m.val = p + q` for some prime `q`. -/
theorem mem_primeSet_iff_exists_prime_add {m : EvenGeSix} {p : ℕ} :
    p ∈ m.primeSet ↔ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ m.val = p + q :=
  Goldbach.mem_primes_iff_exists_prime_add

/-- For `m : EvenGeSix`, `m.primeSet` is nonempty if and only if `m.val` is the sum of two primes.
-/
theorem primeSet_nonempty_iff_isSumOfTwoPrimes {m : EvenGeSix} :
    m.primeSet.Nonempty ↔ Goldbach.IsSumOfTwoPrimes m.val :=
  Goldbach.primes_nonempty_iff_isSumOfTwoPrimes

/-- For every `m : EvenGeSix`, the Goldbach prime set `m.primeSet` is finite. -/
theorem primeSet_finite (m : EvenGeSix) : m.primeSet.Finite :=
  Goldbach.primes_finite m.val

/-- Exact Goldbach prime set at `6`: $S(6) = \{3\}$ since $6 = 3 + 3$. -/
theorem six_primeSet : EvenGeSix.six.primeSet = {3} := by
  rw [primeSet_def, six_val]
  exact Goldbach.primes_six

/-- Exact Goldbach prime set at `8`: $S(8) = \{3, 5\}$ since $8 = 3 + 5 = 5 + 3$. -/
theorem eight_primeSet : EvenGeSix.eight.primeSet = {3, 5} := by
  rw [primeSet_def, eight_val]
  exact Goldbach.primes_eight

/-- Exact Goldbach prime set at `10`: $S(10) = \{3, 5, 7\}$ since $10 = 3 + 7 = 5 + 5 = 7 + 3$. -/
theorem ten_primeSet : EvenGeSix.ten.primeSet = {3, 5, 7} := by
  rw [primeSet_def, ten_val]
  exact Goldbach.primes_ten

end EvenGeSix

/-- `GoldbachConjecture` holds if and only if `m.primeSet` is nonempty for every `m : EvenGeSix`. -/
theorem goldbachConjecture_iff_forall_primeSet_nonempty :
    GoldbachConjecture ↔ ∀ m : EvenGeSix, m.primeSet.Nonempty :=
  goldbachConjecture_iff_forall_evenGeSix

/-! ### 3. The multivalued Goldbach map $F_G$ and the Goldbach relation $\mathcal{R}_G$ -/

/-- Natural-number realization of the multivalued Goldbach map
$F_G(m) = \{p + 3 : p \in S(m)\}$. -/
def goldbachMultiMapNat (m : ℕ) : Set ℕ :=
  (· + 3) '' goldbachPrimeSet m

/-- Definitional unfolding of `GoldbachAlexandroff.goldbachMultiMapNat`. -/
theorem goldbachMultiMapNat_def (m : ℕ) :
    goldbachMultiMapNat m = (· + 3) '' goldbachPrimeSet m :=
  rfl

@[simp, grind =]
theorem mem_goldbachMultiMapNat_iff {m n : ℕ} :
    n ∈ goldbachMultiMapNat m ↔ ∃ p ∈ goldbachPrimeSet m, n = p + 3 := by
  rw [goldbachMultiMapNat_def]
  simp [eq_comm]

namespace EvenGeSix

/-- For `m : EvenGeSix`, every prime `p ∈ m.primeSet` is odd (since `p = 2` would make `m.val - 2`
an even integer at least `4`, hence composite). -/
theorem odd_of_mem_primeSet {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) : Odd p :=
  Goldbach.odd_of_mem_primes m.even m.six_le (by rwa [← m.primeSet_def])

/-- For every `m : EvenGeSix`, `2` does not belong to `m.primeSet`. -/
theorem two_notMem_primeSet (m : EvenGeSix) : 2 ∉ m.primeSet := by
  rw [m.primeSet_def]
  exact Goldbach.two_notMem_primes m.even m.six_le

/-- For `m : EvenGeSix`, every prime `p ∈ m.primeSet` satisfies `3 ≤ p`. -/
theorem three_le_of_mem_primeSet {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) : 3 ≤ p :=
  Goldbach.three_le_of_mem_primes m.even m.six_le (by rwa [← m.primeSet_def])

/-- If `m : EvenGeSix` and `p ∈ m.primeSet`, then `p + 3` is an even integer at least `6`, i.e.,
`p + 3 ∈ E6Set`. -/
theorem add_three_mem_e6Set {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) : p + 3 ∈ E6Set :=
  mem_e6Set_iff.mpr
    (Goldbach.even_add_three_of_mem_primes m.even m.six_le (by rwa [← m.primeSet_def]))

/-- The element $p + 3 \in E_6$ associated with a Goldbach prime `p ∈ m.primeSet` of
`m : EvenGeSix`. -/
def shiftThree {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) : EvenGeSix :=
  ⟨p + 3, (m.add_three_mem_e6Set hp).1, (m.add_three_mem_e6Set hp).2⟩

@[simp]
theorem shiftThree_val {m : EvenGeSix} {p : ℕ} (hp : p ∈ m.primeSet) :
    (m.shiftThree hp).val = p + 3 :=
  rfl

end EvenGeSix

/-- For every `m : EvenGeSix`, the shifted Goldbach set $F_G(m) = \{p + 3 : p \in S(m)\}$ is
contained in $E_6$. -/
theorem goldbachMultiMapNat_subset_e6Set (m : EvenGeSix) :
    goldbachMultiMapNat m.val ⊆ E6Set := by
  rintro n hn
  rcases mem_goldbachMultiMapNat_iff.mp hn with ⟨p, hp, rfl⟩
  rw [← m.primeSet_eq_goldbachPrimeSet] at hp
  exact m.add_three_mem_e6Set hp

/-- The multivalued Goldbach map $F_G : E_6 \to \mathcal{P}(E_6)$ sending `m : EvenGeSix` to
$\{n \in E_6 : \exists p \in S(m),\, n = p + 3\}$. -/
def goldbachMultiMap (m : EvenGeSix) : Set EvenGeSix :=
  {n : EvenGeSix | ∃ p ∈ m.primeSet, n.val = p + 3}

/-- Explicit set-builder unfolding of `GoldbachAlexandroff.goldbachMultiMap`. -/
theorem goldbachMultiMap_def (m : EvenGeSix) :
    goldbachMultiMap m = {n : EvenGeSix | ∃ p ∈ m.primeSet, n.val = p + 3} :=
  rfl

@[simp, grind =]
theorem mem_goldbachMultiMap_iff {m n : EvenGeSix} :
    n ∈ goldbachMultiMap m ↔ ∃ p ∈ m.primeSet, n.val = p + 3 :=
  Iff.rfl

/-- Projecting `goldbachMultiMap m` to `ℕ` via `EvenGeSix.val` recovers
`goldbachMultiMapNat m.val`. -/
@[simp]
theorem image_val_goldbachMultiMap (m : EvenGeSix) :
    EvenGeSix.val '' goldbachMultiMap m = goldbachMultiMapNat m.val := by
  ext k
  simp only [mem_image, mem_goldbachMultiMap_iff, mem_goldbachMultiMapNat_iff,
    ← m.primeSet_eq_goldbachPrimeSet]
  constructor
  · rintro ⟨n, ⟨p, hp, hnp⟩, rfl⟩
    exact ⟨p, hp, hnp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨m.shiftThree hp, ⟨p, hp, rfl⟩, rfl⟩

/-- `goldbachMultiMap m` is nonempty if and only if `m.primeSet` is nonempty. -/
theorem goldbachMultiMap_nonempty_iff {m : EvenGeSix} :
    (goldbachMultiMap m).Nonempty ↔ m.primeSet.Nonempty := by
  constructor
  · rintro ⟨n, hn⟩
    rcases mem_goldbachMultiMap_iff.mp hn with ⟨p, hp, -⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨m.shiftThree hp, mem_goldbachMultiMap_iff.mpr ⟨p, hp, rfl⟩⟩

/-- For every `m : EvenGeSix`, the image set `goldbachMultiMap m` is finite. -/
theorem goldbachMultiMap_finite (m : EvenGeSix) : (goldbachMultiMap m).Finite := by
  refine Finite.of_finite_image ?_ EvenGeSix.val_injective.injOn
  rw [image_val_goldbachMultiMap, goldbachMultiMapNat_def, ← m.primeSet_eq_goldbachPrimeSet]
  exact m.primeSet_finite.image (· + 3)

/-- The Goldbach binary relation $\mathcal{R}_G$ on `EvenGeSix`: `goldbachRel m n` holds if and only
if `n ∈ goldbachMultiMap m` (equivalently, `n.val = p + 3` for some `p ∈ m.primeSet`). -/
def goldbachRel (m n : EvenGeSix) : Prop :=
  n ∈ goldbachMultiMap m

/-- Definitional unfolding of `GoldbachAlexandroff.goldbachRel`. -/
theorem goldbachRel_def (m n : EvenGeSix) :
    goldbachRel m n = (n ∈ goldbachMultiMap m) :=
  rfl

@[grind =]
theorem goldbachRel_iff_mem_goldbachMultiMap {m n : EvenGeSix} :
    goldbachRel m n ↔ n ∈ goldbachMultiMap m :=
  Iff.rfl

/-- Arithmetic characterization of `goldbachRel`: `goldbachRel m n` holds if and only if there
exists `p ∈ m.primeSet` with `n.val = p + 3`. -/
theorem goldbachRel_iff_exists_prime {m n : EvenGeSix} :
    goldbachRel m n ↔ ∃ p ∈ m.primeSet, n.val = p + 3 :=
  Iff.rfl

/-- Any source `m` of a `goldbachRel`-transition `goldbachRel m n` has nonempty `m.primeSet`. -/
theorem primeSet_nonempty_of_goldbachRel_left {m n : EvenGeSix} (h : goldbachRel m n) :
    m.primeSet.Nonempty := by
  rcases goldbachRel_iff_exists_prime.mp h with ⟨p, hp, -⟩
  exact ⟨p, hp⟩

/-- Every target `n` of a `goldbachRel`-transition `goldbachRel m n` satisfies `3 ∈ n.primeSet`,
since `n.val = p + 3` with `p` prime makes `n.val - 3 = p` prime. -/
theorem three_mem_primeSet_of_goldbachRel_right {m n : EvenGeSix} (h : goldbachRel m n) :
    3 ∈ n.primeSet := by
  rcases goldbachRel_iff_exists_prime.mp h with ⟨p, hp, hn⟩
  rw [EvenGeSix.mem_primeSet_iff, hn, Nat.add_sub_cancel]
  exact ⟨Nat.prime_three, (EvenGeSix.mem_primeSet_iff.mp hp).1⟩

/-- Every target `n` of a `goldbachRel`-transition `goldbachRel m n` has nonempty `n.primeSet`. -/
theorem primeSet_nonempty_of_goldbachRel_right {m n : EvenGeSix} (h : goldbachRel m n) :
    n.primeSet.Nonempty :=
  ⟨3, three_mem_primeSet_of_goldbachRel_right h⟩

/-- If `c.primeSet = ∅`, then `c` has no incoming `goldbachRel`-transitions from any
`m : EvenGeSix`. -/
theorem not_goldbachRel_of_primeSet_eq_empty_right {m c : EvenGeSix} (hc : c.primeSet = ∅) :
    ¬ goldbachRel m c := by
  intro h
  have h3 := three_mem_primeSet_of_goldbachRel_right h
  rw [hc] at h3
  exact notMem_empty 3 h3

/-- Exact evaluation $F_G(8) = \{6, 8\}$ from $S(8) = \{3, 5\}$. -/
theorem goldbachMultiMap_eight :
    goldbachMultiMap EvenGeSix.eight = {EvenGeSix.six, EvenGeSix.eight} := by
  ext n
  rw [mem_goldbachMultiMap_iff, EvenGeSix.eight_primeSet]
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    ← EvenGeSix.val_inj, EvenGeSix.six_val, EvenGeSix.eight_val]

/-- Exact evaluation $F_G(10) = \{6, 8, 10\}$ from $S(10) = \{3, 5, 7\}$. -/
theorem goldbachMultiMap_ten :
    goldbachMultiMap EvenGeSix.ten = {EvenGeSix.six, EvenGeSix.eight, EvenGeSix.ten} := by
  ext n
  rw [mem_goldbachMultiMap_iff, EvenGeSix.ten_primeSet]
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    ← EvenGeSix.val_inj, EvenGeSix.six_val, EvenGeSix.eight_val, EvenGeSix.ten_val]

/-- Transition $10\,\mathcal{R}_G\,6$ witnessed by $3 \in S(10)$. -/
theorem goldbachRel_ten_six : goldbachRel EvenGeSix.ten EvenGeSix.six := by
  rw [goldbachRel_iff_mem_goldbachMultiMap, goldbachMultiMap_ten]
  simp

/-- Transition $10\,\mathcal{R}_G\,8$ witnessed by $5 \in S(10)$. -/
theorem goldbachRel_ten_eight : goldbachRel EvenGeSix.ten EvenGeSix.eight := by
  rw [goldbachRel_iff_mem_goldbachMultiMap, goldbachMultiMap_ten]
  simp

/-- Self-transition $10\,\mathcal{R}_G\,10$ witnessed by $7 \in S(10)$. -/
theorem goldbachRel_ten_ten : goldbachRel EvenGeSix.ten EvenGeSix.ten := by
  rw [goldbachRel_iff_mem_goldbachMultiMap, goldbachMultiMap_ten]
  simp

/-! ### 4. The Goldbach relational topology $(E_6, \tau_G)$ -/

/-- The Goldbach predecessor operator
$\mathcal{R}_G^*(A) = \{m \in E_6 : \exists n \in A,\, m\,\mathcal{R}_G\,n\}$ on subsets of
`EvenGeSix`. -/
def goldbachPredecessor (A : Set EvenGeSix) : Set EvenGeSix :=
  relPredecessor goldbachRel A

/-- Definitional identification of `GoldbachAlexandroff.goldbachPredecessor` with
`relPredecessor goldbachRel`. -/
theorem goldbachPredecessor_def (A : Set EvenGeSix) :
    goldbachPredecessor A = relPredecessor goldbachRel A :=
  rfl

@[simp, grind =]
theorem mem_goldbachPredecessor_iff {A : Set EvenGeSix} {m : EvenGeSix} :
    m ∈ goldbachPredecessor A ↔ ∃ n ∈ A, goldbachRel m n :=
  mem_relPredecessor_iff

/-- The Goldbach relational topology $\tau_G = \{U \subseteq E_6 : \mathcal{R}_G^*(U) \subseteq U\}$
on `EvenGeSix`, defined as `Topology.relational goldbachRel`. -/
instance instTopologicalSpaceEvenGeSix : TopologicalSpace EvenGeSix :=
  Topology.relational goldbachRel

/-- `EvenGeSix` equipped with $\tau_G$ satisfies `Topology.IsRelationalTopology goldbachRel`. -/
instance instIsRelationalTopologyEvenGeSix : Topology.IsRelationalTopology goldbachRel :=
  ⟨rfl⟩

/-- A subset `U ⊆ EvenGeSix` is open in the Goldbach relational topology if and only if
`goldbachPredecessor U ⊆ U`. -/
theorem isOpen_evenGeSix_iff {U : Set EvenGeSix} :
    IsOpen U ↔ goldbachPredecessor U ⊆ U := by
  rw [goldbachPredecessor_def]
  exact isOpen_iff_relPredecessor_subset goldbachRel

/-- Pointwise backward-invariance characterization of open subsets of `EvenGeSix`: `U` is open if
and only if `n ∈ U` and `goldbachRel m n` imply `m ∈ U`. -/
theorem isOpen_evenGeSix_iff_forall {U : Set EvenGeSix} :
    IsOpen U ↔ ∀ ⦃m n : EvenGeSix⦄, n ∈ U → goldbachRel m n → m ∈ U :=
  (Topology.IsRelationalTopology.isOpen_iff_isBackwardInvariant goldbachRel).trans
    TopologicalSpace.isBackwardInvariant_iff

/-- Every open subset `U` of `EvenGeSix` is backward-invariant along multi-step reachability
`Reachable goldbachRel`. -/
theorem IsOpen.mem_of_reachable {U : Set EvenGeSix} (hU : IsOpen U) {m n : EvenGeSix}
    (hn : n ∈ U) (hmn : Reachable goldbachRel m n) :
    m ∈ U :=
  ((Topology.IsRelationalTopology.isOpen_iff_reflTransGen goldbachRel).mp hU) hn
    (reachable_iff_reflTransGen.mp hmn)

/-- A subset `C ⊆ EvenGeSix` is closed in the Goldbach relational topology if and only if it is
forward-invariant under `goldbachRel` (`m ∈ C` and `goldbachRel m n` imply `n ∈ C`). -/
theorem isClosed_evenGeSix_iff {C : Set EvenGeSix} :
    IsClosed C ↔ ∀ ⦃m n : EvenGeSix⦄, m ∈ C → goldbachRel m n → n ∈ C :=
  isClosed_iff_forward_invariant goldbachRel

/-- The Goldbach relational topology $\tau_G$ on `EvenGeSix` is an Alexandroff topology
(`AlexandrovDiscrete`). -/
instance instAlexandrovDiscreteEvenGeSix : AlexandrovDiscrete EvenGeSix :=
  Topology.IsRelationalTopology.alexandrovDiscrete goldbachRel

/-! ### 5. Reachability to $6$, singleton closure of $6$, and isolated Goldbach exceptions -/

/-- Whenever `3 ∈ n.primeSet`, `n` transitions directly to `EvenGeSix.six` under `goldbachRel`. -/
theorem goldbachRel_six_of_three_mem_primeSet {n : EvenGeSix} (h3 : 3 ∈ n.primeSet) :
    goldbachRel n EvenGeSix.six :=
  goldbachRel_iff_exists_prime.mpr ⟨3, h3, rfl⟩

/-- Every `m : EvenGeSix` with nonempty Goldbach prime set `m.primeSet` admits a two-step
`goldbachRel` transition $m\,\mathcal{R}_G\,n\,\mathcal{R}_G\,6$ (taking $n = p + 3$ for any
$p \in S(m)$). -/
theorem exists_goldbachRel_two_step_six {m : EvenGeSix} (hm : m.primeSet.Nonempty) :
    ∃ n : EvenGeSix, goldbachRel m n ∧ goldbachRel n EvenGeSix.six := by
  rcases hm with ⟨p, hp⟩
  have hmn : goldbachRel m (m.shiftThree hp) := goldbachRel_iff_exists_prime.mpr ⟨p, hp, rfl⟩
  exact ⟨m.shiftThree hp, hmn,
    goldbachRel_six_of_three_mem_primeSet (three_mem_primeSet_of_goldbachRel_right hmn)⟩

/-- If `m.primeSet` is nonempty, then `EvenGeSix.six` is reachable from `m` in at most two
`goldbachRel`-steps. -/
theorem reachableInAtMost_two_six {m : EvenGeSix} (hm : m.primeSet.Nonempty) :
    ReachableInAtMost goldbachRel 2 m EvenGeSix.six := by
  rcases exists_goldbachRel_two_step_six hm with ⟨n, hmn, hn6⟩
  exact ReachableInAtMost.two_steps le_rfl hmn hn6

/-- If `m.primeSet` is nonempty, then `EvenGeSix.six` is `goldbachRel`-reachable from `m`. -/
theorem reachable_six_of_primeSet_nonempty {m : EvenGeSix} (hm : m.primeSet.Nonempty) :
    Reachable goldbachRel m EvenGeSix.six :=
  (reachableInAtMost_two_six hm).reachable

/-- If `m.primeSet` is nonempty, then `EvenGeSix.six` belongs to the closure of `{m}` in the
Goldbach relational topology. -/
theorem six_mem_closure_singleton_of_primeSet_nonempty {m : EvenGeSix}
    (hm : m.primeSet.Nonempty) :
    EvenGeSix.six ∈ closure ({m} : Set EvenGeSix) :=
  (mem_closure_singleton_iff_reachable goldbachRel).mpr (reachable_six_of_primeSet_nonempty hm)

/-- At the base point $6 \in E_6$, the multivalued Goldbach map satisfies $F_G(6) = \{6\}$. -/
theorem goldbachMultiMap_six :
    goldbachMultiMap EvenGeSix.six = {EvenGeSix.six} := by
  ext n
  rw [mem_goldbachMultiMap_iff, EvenGeSix.six_primeSet]
  simp only [mem_singleton_iff, exists_eq_left, ← EvenGeSix.val_inj, EvenGeSix.six_val]

/-- The only outgoing `goldbachRel`-transition from `EvenGeSix.six` is the self-loop at `six`. -/
@[simp]
theorem goldbachRel_six_iff {n : EvenGeSix} :
    goldbachRel EvenGeSix.six n ↔ n = EvenGeSix.six := by
  rw [goldbachRel_iff_mem_goldbachMultiMap, goldbachMultiMap_six, mem_singleton_iff]

@[simp]
theorem reflTransGen_goldbachRel_six_iff {n : EvenGeSix} :
    Relation.ReflTransGen goldbachRel EvenGeSix.six n ↔ n = EvenGeSix.six := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      exact goldbachRel_six_iff.mp hstep
  · rintro rfl
    exact .refl

/-- The only point of `EvenGeSix` reachable from `EvenGeSix.six` under `goldbachRel` is
`EvenGeSix.six` itself. -/
@[grind =]
theorem reachable_from_six_iff {n : EvenGeSix} :
    Reachable goldbachRel EvenGeSix.six n ↔ n = EvenGeSix.six := by
  rw [reachable_iff_reflTransGen, reflTransGen_goldbachRel_six_iff]

/-- In the Goldbach relational space `(EvenGeSix, τ_G)`, the singleton `{6}` equals its own closure:
$\overline{\{6\}} = \{6\}$. -/
@[simp]
theorem closure_singleton_six :
    closure ({EvenGeSix.six} : Set EvenGeSix) = {EvenGeSix.six} := by
  ext n
  rw [mem_closure_singleton_iff_reachable goldbachRel, reachable_from_six_iff, mem_singleton_iff]

/-- The singleton `{EvenGeSix.six}` is closed in the Goldbach relational topology. -/
theorem isClosed_singleton_six : IsClosed ({EvenGeSix.six} : Set EvenGeSix) :=
  closure_eq_iff_isClosed.mp closure_singleton_six

/-- Any element `m : EvenGeSix` with `m.primeSet = ∅` is distinct from `EvenGeSix.six` (since
`3 ∈ EvenGeSix.six.primeSet`). -/
theorem six_ne_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    m ≠ EvenGeSix.six := by
  rintro rfl
  rw [EvenGeSix.six_primeSet] at hm
  exact singleton_ne_empty 3 hm

/-- If `m : EvenGeSix` admits no Goldbach representation (`m.primeSet = ∅`), then
`goldbachMultiMap m = ∅`. -/
theorem goldbachMultiMap_eq_empty_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    goldbachMultiMap m = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_goldbachMultiMap_iff.mp hn with ⟨p, hp, -⟩
  rw [hm] at hp
  exact notMem_empty p hp

/-- If `m.primeSet = ∅`, then no outgoing `goldbachRel`-transition starts at `m`. -/
theorem not_goldbachRel_of_primeSet_eq_empty_left {m n : EvenGeSix} (hm : m.primeSet = ∅) :
    ¬ goldbachRel m n := by
  rw [goldbachRel_iff_mem_goldbachMultiMap, goldbachMultiMap_eq_empty_of_primeSet_eq_empty hm]
  exact notMem_empty n

/-- If `m : EvenGeSix` has empty Goldbach prime set (`m.primeSet = ∅`), then
$\overline{\{m\}} = \{m\}$ in `(EvenGeSix, τ_G)`. -/
theorem closure_singleton_eq_self_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    closure ({m} : Set EvenGeSix) = {m} :=
  closure_singleton_eq_self_of_forall_not_rel goldbachRel fun _ ↦
    not_goldbachRel_of_primeSet_eq_empty_left hm

/-- If `m.primeSet = ∅`, then the only point reachable from `m` under `goldbachRel` is `m` itself.
-/
theorem reachable_iff_eq_of_primeSet_eq_empty {m n : EvenGeSix} (hm : m.primeSet = ∅) :
    Reachable goldbachRel m n ↔ n = m := by
  rw [← mem_closure_singleton_iff_reachable goldbachRel,
    closure_singleton_eq_self_of_primeSet_eq_empty hm, mem_singleton_iff]

/-- If `m.primeSet = ∅`, then `{m}` has empty Goldbach predecessor:
$\mathcal{R}_G^*(\{m\}) = \emptyset$. -/
theorem goldbachPredecessor_singleton_eq_empty_of_primeSet_eq_empty {m : EvenGeSix}
    (hm : m.primeSet = ∅) :
    goldbachPredecessor ({m} : Set EvenGeSix) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro n hn
  rcases mem_goldbachPredecessor_iff.mp hn with ⟨x, hx, hnx⟩
  rw [mem_singleton_iff] at hx
  subst hx
  exact not_goldbachRel_of_primeSet_eq_empty_right hm hnx

/-- If `m.primeSet = ∅`, then the singleton `{m}` is closed in `(EvenGeSix, τ_G)`. -/
theorem isClosed_singleton_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    IsClosed ({m} : Set EvenGeSix) :=
  closure_eq_iff_isClosed.mp (closure_singleton_eq_self_of_primeSet_eq_empty hm)

/-- If `m.primeSet = ∅`, then the singleton `{m}` is open in `(EvenGeSix, τ_G)`. -/
theorem isOpen_singleton_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    IsOpen ({m} : Set EvenGeSix) :=
  Topology.IsRelationalTopology.isOpen_singleton_of_forall_not_rel goldbachRel fun _ ↦
    not_goldbachRel_of_primeSet_eq_empty_right hm

/-- If `m.primeSet = ∅`, then the singleton `{m}` is clopen in `(EvenGeSix, τ_G)`. -/
theorem isClopen_singleton_of_primeSet_eq_empty {m : EvenGeSix} (hm : m.primeSet = ∅) :
    IsClopen ({m} : Set EvenGeSix) :=
  ⟨isClosed_singleton_of_primeSet_eq_empty hm, isOpen_singleton_of_primeSet_eq_empty hm⟩

end GoldbachAlexandroff
