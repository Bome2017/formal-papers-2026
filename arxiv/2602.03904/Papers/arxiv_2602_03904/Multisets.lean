module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debjyoti Chatterjee, Shashi Bajaj
   Mukherjee, "Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces",
   arXiv:2602.03904 (v1), https://arxiv.org/abs/2602.03904. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Lattice.Nat

/-!
# Multisets and Multi Points

Formalizes the foundational multiset operations (Section 2.1) and multi-point constructions
(Section 3) from Chatterjee and Mukherjee, *Frequency Sensitive Duplicate Detection Using
Multi-Metric Spaces* (`arXiv:2602.03904v1`).

## Main declarations

- `Mset`: multiset over a universe `X`, represented by its multiplicity function `count : X → ℕ`.
- `Mset.support`: root/support set `{x : X | 0 < M.count x}`.
- `Mset.card`: cardinality `∑ x, M.count x` over a finite universe `X`.
- `Mset.IsBounded` and `BoundedMset`: bounded multiset space `[X]^w` with multiplicities at most
  `w`.
- `Mset.iUnion`, `Mset.iInter`, and `Mset.compl`: indexed union, indexed intersection, and
  complement in `[X]^w`.
- `multiPoint` and `Mset.multiPoints`: multi points $P_x^k$ and the multi-point collection
  $M_{pt}$ of a multiset $M$.

## Source correspondence

- Section 2.1 (`main.tex:122-142`, `\label{subsec2}`): `Mset`, equality, submultiset `≤`, union
  `⊔`, intersection `⊓`, addition `+`, subtraction `-`, `Mset.support`, `Mset.IsEmpty`,
  `Mset.card`, `Mset.IsBounded`, `BoundedMset`, `Mset.iUnion`, `Mset.iInter`, `Mset.compl`.
- Section 3 (`main.tex:163-171`): `multiPoint`, `Mset.multiPoints`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_03904

/-- A multiset (mset) $M$ drawn from a universal set $X$, represented by its multiplicity
function $C_M : X \to \mathbb{N}$. -/
@[ext]
structure Mset (X : Type*) where
  /-- Multiplicity $C_M(x) \in \mathbb{N}$ of each element $x \in X$. -/
  count : X → ℕ

namespace Mset

variable {X : Type*}

/-- Empty multiset $\varnothing$ with zero count everywhere. -/
instance instZero : Zero (Mset X) where
  zero := ⟨fun _ ↦ 0⟩

@[simp]
theorem zero_count (x : X) : (0 : Mset X).count x = 0 := rfl

/-- Submultiset relation $P \subseteq Q$, defined pointwise by $C_P(x) \le C_Q(x)$. -/
instance instLE : LE (Mset X) where
  le P Q := ∀ x, P.count x ≤ Q.count x

theorem le_iff {P Q : Mset X} : P ≤ Q ↔ ∀ x, P.count x ≤ Q.count x := Iff.rfl

/-- Multiset union $P \cup Q$, defined pointwise by $\max(C_P(x), C_Q(x))$. -/
instance instMax : Max (Mset X) where
  max P Q := ⟨fun x ↦ max (P.count x) (Q.count x)⟩

@[simp]
theorem max_count (P Q : Mset X) (x : X) : (P ⊔ Q).count x = max (P.count x) (Q.count x) := rfl

/-- Multiset intersection $P \cap Q$, defined pointwise by $\min(C_P(x), C_Q(x))$. -/
instance instMin : Min (Mset X) where
  min P Q := ⟨fun x ↦ min (P.count x) (Q.count x)⟩

@[simp]
theorem min_count (P Q : Mset X) (x : X) : (P ⊓ Q).count x = min (P.count x) (Q.count x) := rfl

/-- Multiset addition $P \oplus Q$, defined pointwise by $C_P(x) + C_Q(x)$. -/
instance instAdd : Add (Mset X) where
  add P Q := ⟨fun x ↦ P.count x + Q.count x⟩

@[simp]
theorem add_count (P Q : Mset X) (x : X) : (P + Q).count x = P.count x + Q.count x := rfl

/-- Multiset subtraction $Q \ominus P$, defined pointwise by $\max(C_Q(x) - C_P(x), 0)$. -/
instance instSub : Sub (Mset X) where
  sub Q P := ⟨fun x ↦ Q.count x - P.count x⟩

@[simp]
theorem sub_count (Q P : Mset X) (x : X) : (Q - P).count x = Q.count x - P.count x := rfl

instance instLattice : Lattice (Mset X) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl _ _ := le_refl _
  le_trans _ _ _ h₁ h₂ x := le_trans (h₁ x) (h₂ x)
  le_antisymm _ _ h₁ h₂ := Mset.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))
  le_sup_left _ _ _ := Nat.le_max_left _ _
  le_sup_right _ _ _ := Nat.le_max_right _ _
  sup_le _ _ _ h₁ h₂ x := max_le (h₁ x) (h₂ x)
  inf_le_left _ _ _ := Nat.min_le_left _ _
  inf_le_right _ _ _ := Nat.min_le_right _ _
  le_inf _ _ _ h₁ h₂ x := le_min (h₁ x) (h₂ x)

instance instOrderBot : OrderBot (Mset X) where
  bot := 0
  bot_le _ _ := Nat.zero_le _

@[simp]
theorem bot_eq_zero : (⊥ : Mset X) = 0 := rfl

/-- Support set (root set) $M^* = \{x \in X : C_M(x) > 0\}$ of a multiset $M$. -/
def support (M : Mset X) : Set X := {x | 0 < M.count x}

@[simp]
theorem mem_support_iff {M : Mset X} {x : X} : x ∈ M.support ↔ 0 < M.count x := Iff.rfl

/-- Predicate asserting that a multiset $M$ is empty ($C_M(x) = 0$ for all $x \in X$). -/
def IsEmpty (M : Mset X) : Prop := ∀ x, M.count x = 0

theorem isEmpty_iff_eq_zero {M : Mset X} : M.IsEmpty ↔ M = 0 := by
  simp [IsEmpty, Mset.ext_iff, funext_iff]

theorem isEmpty_iff_support_eq_empty {M : Mset X} : M.IsEmpty ↔ M.support = ∅ := by
  simp [IsEmpty, support, Set.eq_empty_iff_forall_notMem]

/-- Cardinality $|M| = \sum_{x \in X} C_M(x)$ of a multiset over a finite universe $X$. -/
def card [Fintype X] (M : Mset X) : ℕ := ∑ x, M.count x

theorem card_def [Fintype X] (M : Mset X) : M.card = ∑ x, M.count x := by
  unfold card
  rfl

@[simp]
theorem card_zero [Fintype X] : (0 : Mset X).card = 0 := by
  simp [card]

@[simp]
theorem card_add [Fintype X] (P Q : Mset X) : (P + Q).card = P.card + Q.card := by
  simp [card, Finset.sum_add_distrib]

/-- Predicate asserting that every element in $M$ has multiplicity at most $w \in \mathbb{N}$. -/
def IsBounded (w : ℕ) (M : Mset X) : Prop := ∀ x, M.count x ≤ w

theorem isBounded_zero (w : ℕ) : (0 : Mset X).IsBounded w := fun _ ↦ Nat.zero_le w

theorem IsBounded.mono {w : ℕ} {P Q : Mset X} (hQ : Q.IsBounded w) (hPQ : P ≤ Q) :
    P.IsBounded w :=
  fun x ↦ le_trans (hPQ x) (hQ x)

/-- Bounded multiset space $[X]^w$ of multisets over $X$ with multiplicities at most $w$. -/
abbrev BoundedMset (X : Type*) (w : ℕ) := {M : Mset X // M.IsBounded w}

/-- Indexed multiset union $\bigcup_{i \in \Omega} M_i$ defined pointwise by
$\sup_{i \in \Omega} C_{M_i}(x)$. -/
noncomputable def iUnion {ι : Type*} (M : ι → Mset X) : Mset X :=
  ⟨fun x ↦ ⨆ i, (M i).count x⟩

theorem iUnion_count {ι : Type*} (M : ι → Mset X) (x : X) :
    (iUnion M).count x = ⨆ i, (M i).count x := by
  unfold iUnion
  rfl

theorem le_iUnion_of_isBounded {ι : Type*} {w : ℕ} {M : ι → Mset X}
    (hM : ∀ i, (M i).IsBounded w) (i : ι) : M i ≤ iUnion M := by
  intro x
  rw [iUnion_count]
  exact le_ciSup ⟨w, Set.forall_mem_range.mpr fun j ↦ hM j x⟩ i

theorem iUnion_le {ι : Type*} {M : ι → Mset X} {U : Mset X} (hU : ∀ i, M i ≤ U) :
    iUnion M ≤ U := by
  intro x
  rw [iUnion_count]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ciSup_le fun i ↦ hU i x

theorem iUnion_isBounded {ι : Type*} {w : ℕ} {M : ι → Mset X}
    (hM : ∀ i, (M i).IsBounded w) : (iUnion M).IsBounded w := by
  intro x
  rw [iUnion_count]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ciSup_le fun i ↦ hM i x

/-- Indexed multiset intersection $\bigcap_{i \in \Omega} M_i$ defined pointwise by
$\inf_{i \in \Omega} C_{M_i}(x)$. -/
noncomputable def iInter {ι : Type*} (M : ι → Mset X) : Mset X :=
  ⟨fun x ↦ ⨅ i, (M i).count x⟩

theorem iInter_count {ι : Type*} (M : ι → Mset X) (x : X) :
    (iInter M).count x = ⨅ i, (M i).count x := by
  unfold iInter
  rfl

theorem iInter_le {ι : Type*} (M : ι → Mset X) (i : ι) :
    iInter M ≤ M i := by
  intro x
  rw [iInter_count]
  exact ciInf_le (OrderBot.bddBelow _) i

theorem le_iInter {ι : Type*} [Nonempty ι] {M : ι → Mset X} {U : Mset X}
    (hU : ∀ i, U ≤ M i) : U ≤ iInter M := by
  intro x
  rw [iInter_count]
  exact le_ciInf fun i ↦ hU i x

/-- Complement $M^c$ of a multiset $M$ inside the bounded multiset space $[X]^w$, defined
pointwise by $C_{M^c}(x) = w - C_M(x)$. -/
def compl (w : ℕ) (M : Mset X) : Mset X :=
  ⟨fun x ↦ w - M.count x⟩

@[simp]
theorem compl_count (w : ℕ) (M : Mset X) (x : X) : (M.compl w).count x = w - M.count x := by
  unfold compl
  rfl

theorem compl_isBounded (w : ℕ) (M : Mset X) : (M.compl w).IsBounded w :=
  fun _ ↦ Nat.sub_le _ _

theorem compl_compl {w : ℕ} {M : Mset X} (hM : M.IsBounded w) :
    (M.compl w).compl w = M := by
  ext x
  exact Nat.sub_sub_self (hM x)

end Mset

section MultiPoints

variable {X : Type*} [DecidableEq X]

/-- Multi point $P_x^k$ with base $x \in X$ and multiplicity $k \in \mathbb{N}$, assigning
count $k$ at $x$ and $0$ elsewhere. -/
def multiPoint (x : X) (k : ℕ) : Mset X :=
  ⟨fun y ↦ if y = x then k else 0⟩

@[simp]
theorem multiPoint_count_self (x : X) (k : ℕ) : (multiPoint x k).count x = k := by
  simp [multiPoint]

@[simp]
theorem multiPoint_count_of_ne {x y : X} (hyx : y ≠ x) (k : ℕ) :
    (multiPoint x k).count y = 0 := by
  simp [multiPoint, hyx]

theorem multiPoint_count (x y : X) (k : ℕ) :
    (multiPoint x k).count y = if y = x then k else 0 := by
  unfold multiPoint
  rfl

theorem multiPoint_inj {x y : X} {k ℓ : ℕ} (hk : 0 < k) :
    multiPoint x k = multiPoint y ℓ ↔ x = y ∧ k = ℓ := by
  constructor
  · intro h
    have hx : (multiPoint x k).count x = (multiPoint y ℓ).count x := congrArg (·.count x) h
    simp only [multiPoint_count_self, multiPoint_count] at hx
    split_ifs at hx with hxy
    · exact ⟨hxy, hx⟩
    · omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Collection $M_{pt} = \{P_x^k : x \in M^*, 0 < k \le C_M(x)\}$ of all multi points of a
multiset $M$. -/
def Mset.multiPoints (M : Mset X) : Set (Mset X) :=
  {P | ∃ x ∈ M.support, ∃ k, 0 < k ∧ k ≤ M.count x ∧ P = multiPoint x k}

theorem Mset.mem_multiPoints_iff {M : Mset X} {P : Mset X} :
    P ∈ M.multiPoints ↔ ∃ x, ∃ k, 0 < k ∧ k ≤ M.count x ∧ P = multiPoint x k := by
  simp only [Mset.multiPoints, Mset.mem_support_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, _, k, hk, hkM, hP⟩
    exact ⟨x, k, hk, hkM, hP⟩
  · rintro ⟨x, k, hk, hkM, hP⟩
    exact ⟨x, lt_of_lt_of_le hk hkM, k, hk, hkM, hP⟩

theorem Mset.multiPoint_mem_multiPoints {M : Mset X} {x : X} {k : ℕ}
    (hk : 0 < k) (hkM : k ≤ M.count x) :
    multiPoint x k ∈ M.multiPoints :=
  Mset.mem_multiPoints_iff.mpr ⟨x, k, hk, hkM, rfl⟩

theorem Mset.multiPoints_mono {P Q : Mset X} (hPQ : P ≤ Q) :
    P.multiPoints ⊆ Q.multiPoints := by
  intro p hp
  rcases Mset.mem_multiPoints_iff.mp hp with ⟨x, k, hk, hkP, rfl⟩
  exact Mset.multiPoint_mem_multiPoints hk (le_trans hkP (hPQ x))

@[simp]
theorem Mset.multiPoints_zero : (0 : Mset X).multiPoints = ∅ := by
  ext p
  simp [Mset.mem_multiPoints_iff]

theorem Mset.multiPoints_iUnion_of_isBounded {ι : Type*} {w : ℕ} {M : ι → Mset X}
    (hM : ∀ i, (M i).IsBounded w) :
    (Mset.iUnion M).multiPoints = ⋃ i, (M i).multiPoints := by
  ext p
  simp only [Mset.mem_multiPoints_iff, Set.mem_iUnion, Mset.iUnion_count]
  constructor
  · rintro ⟨x, k, hk, hkSup, rfl⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp at hkSup
      omega
    · have hex : ∃ i, k ≤ (M i).count x := by
        by_contra! hall
        have hle : (⨆ i, (M i).count x) ≤ k - 1 :=
          ciSup_le fun i ↦ Nat.le_sub_one_of_lt (hall i)
        omega
      rcases hex with ⟨i, hi⟩
      exact ⟨i, x, k, hk, hi, rfl⟩
  · rintro ⟨i, x, k, hk, hki, rfl⟩
    have hbdd : BddAbove (Set.range fun j ↦ (M j).count x) :=
      ⟨w, Set.forall_mem_range.mpr fun j ↦ hM j x⟩
    exact ⟨x, k, hk, le_trans hki (le_ciSup hbdd i), rfl⟩

theorem Mset.multiPoints_iInter {ι : Type*} [Nonempty ι] (M : ι → Mset X) :
    (Mset.iInter M).multiPoints = ⋂ i, (M i).multiPoints := by
  ext p
  simp only [Mset.mem_multiPoints_iff, Set.mem_iInter, Mset.iInter_count]
  constructor
  · rintro ⟨x, k, hk, hkInf, rfl⟩ i
    exact ⟨x, k, hk, le_trans hkInf (ciInf_le (OrderBot.bddBelow _) i), rfl⟩
  · intro hall
    inhabit ι
    rcases hall default with ⟨x, k, hk, _, rfl⟩
    refine ⟨x, k, hk, le_ciInf fun i ↦ ?_, rfl⟩
    rcases hall i with ⟨y, ℓ, _, hℓi, heq⟩
    rcases (multiPoint_inj hk).mp heq with ⟨rfl, rfl⟩
    exact hℓi

theorem Mset.multiPoints_inf (P Q : Mset X) :
    (P ⊓ Q).multiPoints = P.multiPoints ∩ Q.multiPoints := by
  ext p
  simp only [Mset.mem_multiPoints_iff, Set.mem_inter_iff, Mset.min_count, le_min_iff]
  constructor
  · rintro ⟨x, k, hk, ⟨hkP, hkQ⟩, rfl⟩
    exact ⟨⟨x, k, hk, hkP, rfl⟩, ⟨x, k, hk, hkQ, rfl⟩⟩
  · rintro ⟨⟨x, k, hk, hkP, rfl⟩, ⟨y, ℓ, _, hℓQ, heq⟩⟩
    rcases (multiPoint_inj hk).mp heq with ⟨rfl, rfl⟩
    exact ⟨x, k, hk, ⟨hkP, hℓQ⟩, rfl⟩

end MultiPoints

end Papers.arxiv_2602_03904
