module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Removing $m$ from $m$-pile
   Divisor Nim", arXiv:2610.06925 (v1), https://arxiv.org/abs/2610.06925. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Divisors

/-!
# Foundations of $m$-Pile Divisor Nim

This module defines the game rules, Sprague--Grundy function, board invariants, and baseline
bounds for $m$-pile Divisor Nim on multisets of positive integers (`Multiset ℕ`), built on
`Digraph.grundy` from `PaperLib.Combinatorics.ImpartialGame.Grundy`.

## Main declarations

- `Papers.«arxiv-2610.06925».IsValidBoard`: predicate requiring every heap in a board to be
  strictly positive.
- `Papers.«arxiv-2610.06925».FixedStep`: single legal move $A \xrightarrow{d} Q$ removing `d`
  stones from one heap while dividing all remaining heaps.
- `Papers.«arxiv-2610.06925».divisorNimDigraph`: the impartial game digraph of Divisor Nim on
  `Multiset ℕ`, together with reverse-move well-foundedness and out-local finiteness.
- `Papers.«arxiv-2610.06925».grundy`: the Sprague--Grundy value `g(P)` of a Divisor Nim board,
  with evaluations on the empty board (`grundy_zero`), singletons (`grundy_singleton`), and
  `{1, 100}` (`grundy_pair_one_hundred`).
- `Papers.«arxiv-2610.06925».minHeap`, `Papers.«arxiv-2610.06925».maxHeap`,
  `Papers.«arxiv-2610.06925».oddHeapCount`, `Papers.«arxiv-2610.06925».heapDepth`,
  `Papers.«arxiv-2610.06925».minDepth`, `Papers.«arxiv-2610.06925».minDepthCount`,
  `Papers.«arxiv-2610.06925».attachHeap`: canonical board parameters and operations.
- `Papers.«arxiv-2610.06925».morisawa_sg_bound`: Morisawa's divisor-counting SG upper bound
  `g(P) ≤ h + (P.card - 1) * τ(h)` for every heap `h ∈ P`.

## Source correspondence

- `Removing_m_from_m_Pile_Divisor_Nim.tex` (`arXiv:2610.06925v1`):
  - `\label{sec:intro}`, `\label{eq:rule}`, `\label{eq:mex}`: `IsValidBoard`, `FixedStep`,
    `divisorNimDigraph`, `grundy`, `grundy_zero`, `grundy_singleton`, `grundy_pair_one_hundred`.
  - `\label{eq:oldbound}`: `morisawa_sg_bound`, `morisawa_sg_bound_minHeap`.
  - `\label{eq:depth}`: `heapDepth`, `minDepth`, `minDepthCount`.
-/

public section

namespace Papers.arxiv_2610_06925

open Function Set

private lemma add_singleton_erase (B : Multiset ℕ) (h : ℕ) : (B + {h}).erase h = B := by
  rw [add_comm]
  exact Multiset.erase_cons_head h B

/-! ### 1. Valid boards, legal moves, and game digraph -/

/-- A multiset `P : Multiset ℕ` is a valid Divisor Nim position when every heap is strictly
positive (empty heaps are omitted from the board). -/
def IsValidBoard (P : Multiset ℕ) : Prop :=
  ∀ h ∈ P, 0 < h

/-- Definitional unfolding of `IsValidBoard`. -/
lemma isValidBoard_def (P : Multiset ℕ) :
    IsValidBoard P = ∀ h ∈ P, 0 < h := (rfl)

/-- Characterization of `IsValidBoard`. -/
lemma isValidBoard_iff {P : Multiset ℕ} :
    IsValidBoard P ↔ ∀ h ∈ P, 0 < h := (Iff.rfl)

/-- The empty multiset is a valid Divisor Nim board. -/
@[simp]
theorem isValidBoard_zero : IsValidBoard 0 := by
  intro h hh
  exact (Multiset.notMem_zero h hh).elim

/-- A singleton `{h}` is a valid board if and only if `0 < h`. -/
@[simp]
theorem isValidBoard_singleton {h : ℕ} : IsValidBoard ({h} : Multiset ℕ) ↔ 0 < h := by
  simp [isValidBoard_def]

/-- Adding two multisets preserves board validity if and only if both are valid. -/
@[simp]
theorem isValidBoard_add {A B : Multiset ℕ} :
    IsValidBoard (A + B) ↔ IsValidBoard A ∧ IsValidBoard B := by
  simp only [isValidBoard_def, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨hA, hB⟩ x hx ↦ hx.elim (hA x) (hB x)⟩

/-- Erasing a heap preserves board validity. -/
theorem IsValidBoard.erase {P : Multiset ℕ} (hP : IsValidBoard P) (h : ℕ) :
    IsValidBoard (P.erase h) :=
  fun x hx ↦ hP x (Multiset.mem_of_mem_erase hx)

/-- Mapping all heaps by `· / 2` preserves validity on all-even valid boards. -/
theorem IsValidBoard.map_div_two {P : Multiset ℕ} (hP : IsValidBoard P)
    (heven : ∀ h ∈ P, Even h) : IsValidBoard (P.map (· / 2)) := by
  intro y hy
  rcases Multiset.mem_map.mp hy with ⟨h, hh, rfl⟩
  have hh0 : 0 < h := hP h hh
  obtain ⟨k, hk⟩ := heven h hh
  omega

/-- A single legal move $A \xrightarrow{d} Q$ in Divisor Nim: removing `d ≥ 1` stones from one
heap `h` of `A` such that `d ≤ h` and `d` divides every other heap in `A`, omitting the
modified heap if `d = h`. -/
def FixedStep (A : Multiset ℕ) (d : ℕ) (Q : Multiset ℕ) : Prop :=
  ∃ (h : ℕ) (B : Multiset ℕ),
    A = B + {h} ∧ 0 < h ∧ 1 ≤ d ∧ d ≤ h ∧ (∀ y ∈ B, d ∣ y) ∧
      Q = if d = h then B else B + {h - d}

/-- Definitional unfolding of `FixedStep`. -/
lemma fixedStep_def (A : Multiset ℕ) (d : ℕ) (Q : Multiset ℕ) :
    FixedStep A d Q =
      ∃ (h : ℕ) (B : Multiset ℕ),
        A = B + {h} ∧ 0 < h ∧ 1 ≤ d ∧ d ≤ h ∧ (∀ y ∈ B, d ∣ y) ∧
          Q = if d = h then B else B + {h - d} := (rfl)

/-- Characterization of `FixedStep`. -/
lemma fixedStep_iff {A : Multiset ℕ} {d : ℕ} {Q : Multiset ℕ} :
    FixedStep A d Q ↔
      ∃ (h : ℕ) (B : Multiset ℕ),
        A = B + {h} ∧ 0 < h ∧ 1 ≤ d ∧ d ≤ h ∧ (∀ y ∈ B, d ∣ y) ∧
          Q = if d = h then B else B + {h - d} := (Iff.rfl)

/-- No legal move starts from the empty board. -/
@[simp]
theorem not_fixedStep_zero (d : ℕ) (Q : Multiset ℕ) : ¬ FixedStep 0 d Q := by
  rintro ⟨h, B, h0, _⟩
  have hmem : h ∈ (0 : Multiset ℕ) :=
    h0 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
  exact Multiset.notMem_zero h hmem

/-- Every step $A \xrightarrow{d} Q$ preserves board validity. -/
theorem IsValidBoard.of_fixedStep {A Q : Multiset ℕ} {d : ℕ} (hA : IsValidBoard A)
    (hstep : FixedStep A d Q) : IsValidBoard Q := by
  rcases hstep with ⟨h, B, rfl, hh, hd1, hdh, _, rfl⟩
  have hB : IsValidBoard B := (isValidBoard_add.mp hA).1
  split_ifs with hdeq
  · exact hB
  · refine isValidBoard_add.mpr ⟨hB, isValidBoard_singleton.mpr ?_⟩
    omega

/-- Every step $A \xrightarrow{d} Q$ strictly decreases total stone count. -/
theorem sum_lt_of_fixedStep {A Q : Multiset ℕ} {d : ℕ} (hstep : FixedStep A d Q) :
    Q.sum < A.sum := by
  rcases hstep with ⟨h, B, rfl, _, hd1, hdh, _, rfl⟩
  rw [Multiset.sum_add, Multiset.sum_singleton]
  split_ifs with hdeq
  · omega
  · rw [Multiset.sum_add, Multiset.sum_singleton]
    omega

/-- The impartial game digraph of $m$-pile Divisor Nim on `Multiset ℕ`. -/
def divisorNimDigraph : Digraph (Multiset ℕ) where
  Adj P Q := ∃ d : ℕ, FixedStep P d Q

/-- Definitional unfolding of `divisorNimDigraph`. -/
lemma divisorNimDigraph_def :
    divisorNimDigraph = ⟨fun P Q ↦ ∃ d : ℕ, FixedStep P d Q⟩ := (rfl)

/-- Adjacency characterization in `divisorNimDigraph`. -/
@[simp]
theorem divisorNimDigraph_adj_iff {P Q : Multiset ℕ} :
    divisorNimDigraph.Adj P Q ↔ ∃ d : ℕ, FixedStep P d Q := (Iff.rfl)

/-- Reverse adjacency in `divisorNimDigraph` is well-founded because total stones strictly
decrease along every move. -/
theorem divisorNim_wellFounded_flip : WellFounded (flip divisorNimDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := Multiset.sum) fun ⟨_, hstep⟩ ↦
    sum_lt_of_fixedStep hstep

/-- Every position in `divisorNimDigraph` has finitely many outgoing moves. -/
theorem divisorNim_isOutLocallyFinite : divisorNimDigraph.IsOutLocallyFinite := by
  intro P
  classical
  let stepImg : Finset (Multiset ℕ) :=
    (P.toFinset ×ˢ Finset.Icc 1 P.sum).image fun p ↦
      if p.2 = p.1 then P.erase p.1 else P.erase p.1 + {p.1 - p.2}
  refine stepImg.finite_toSet.subset ?_
  intro Q hQ
  rcases hQ with ⟨d, h, B, rfl, hh, hd1, hdh, _, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(h, d), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hd1, ?_⟩⟩, ?_⟩
  · rw [Multiset.mem_toFinset]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
  · rw [Multiset.sum_add, Multiset.sum_singleton]
    omega
  · simp only [add_singleton_erase]

/-- Every move in `divisorNimDigraph` preserves board validity. -/
theorem IsValidBoard.of_adj {P Q : Multiset ℕ} (hP : IsValidBoard P)
    (hadj : divisorNimDigraph.Adj P Q) : IsValidBoard Q := by
  rcases hadj with ⟨d, hstep⟩
  exact hP.of_fixedStep hstep

/-- Every position reachable from a valid board is valid. -/
theorem IsValidBoard.of_reflTransGen {P R : Multiset ℕ} (hP : IsValidBoard P)
    (hreach : Relation.ReflTransGen divisorNimDigraph.Adj P R) : IsValidBoard R := by
  induction hreach with
  | refl => exact hP
  | tail _ hadj ih => exact ih.of_adj hadj

/-! ### 2. Sprague--Grundy function and basic evaluations -/

/-- The Sprague--Grundy (SG) value `g(P)` of a Divisor Nim position `P : Multiset ℕ`. -/
noncomputable def grundy (P : Multiset ℕ) : ℕ :=
  divisorNimDigraph.grundy divisorNim_wellFounded_flip divisorNim_isOutLocallyFinite P

/-- Definitional unfolding of `grundy`. -/
lemma grundy_def (P : Multiset ℕ) :
    grundy P =
      divisorNimDigraph.grundy divisorNim_wellFounded_flip divisorNim_isOutLocallyFinite P := (rfl)

/-- No successor of `P` has the same SG value as `P`. -/
theorem grundy_ne_of_adj {P Q : Multiset ℕ} (hadj : divisorNimDigraph.Adj P Q) :
    grundy Q ≠ grundy P :=
  Digraph.grundy_ne_of_adj hadj

/-- Every `b < grundy P` is attained as `grundy Q` for some successor `Q` of `P`. -/
theorem exists_adj_grundy_eq {P : Multiset ℕ} {b : ℕ} (hb : b < grundy P) :
    ∃ Q : Multiset ℕ, divisorNimDigraph.Adj P Q ∧ grundy Q = b :=
  Digraph.exists_adj_grundy_eq hb

/-- Uniqueness characterization of `grundy P`. -/
theorem grundy_eq_iff {P : Multiset ℕ} {m : ℕ} :
    grundy P = m ↔
      (∀ Q : Multiset ℕ, divisorNimDigraph.Adj P Q → grundy Q ≠ m) ∧
        ∀ b < m, ∃ Q : Multiset ℕ, divisorNimDigraph.Adj P Q ∧ grundy Q = b :=
  Digraph.grundy_eq_iff

/-- A board has SG value `0` if and only if it is a P-position of `divisorNimDigraph`. -/
theorem grundy_eq_zero_iff_isPPosition {P : Multiset ℕ} :
    grundy P = 0 ↔ divisorNimDigraph.IsPPosition divisorNim_wellFounded_flip P :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- A board has positive SG value if and only if it is an N-position of `divisorNimDigraph`. -/
theorem grundy_pos_iff_isNPosition {P : Multiset ℕ} :
    0 < grundy P ↔ divisorNimDigraph.IsNPosition divisorNim_wellFounded_flip P :=
  Digraph.grundy_pos_iff_isNPosition

/-- The empty board has SG value `0`. -/
@[simp, grind =]
theorem grundy_zero : grundy 0 = 0 :=
  Digraph.grundy_eq_zero_of_isSink fun Q ⟨d, hstep⟩ ↦ not_fixedStep_zero d Q hstep

/-- Adjacency from a singleton `{h}` (`0 < h`): moves reach `0` or `{k}` for `0 < k < h`. -/
theorem divisorNimDigraph_adj_singleton_iff {h : ℕ} (hh : 0 < h) {Q : Multiset ℕ} :
    divisorNimDigraph.Adj ({h} : Multiset ℕ) Q ↔
      Q = 0 ∨ ∃ k : ℕ, 0 < k ∧ k < h ∧ Q = ({k} : Multiset ℕ) := by
  constructor
  · rintro ⟨d, h', B, heq, _, hd1, hdh, _, rfl⟩
    have hcard : ({h} : Multiset ℕ).card = (B + {h'}).card := congrArg Multiset.card heq
    simp only [Multiset.card_singleton, Multiset.card_add] at hcard
    have hB0 : B = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hB0
    simp only [zero_add, Multiset.singleton_inj] at heq
    subst heq
    split_ifs with hdeq
    · exact Or.inl rfl
    · exact Or.inr ⟨h - d, by omega, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk0, hkh, rfl⟩)
    · refine ⟨h, h, 0, ?_, hh, hh, le_rfl, fun _ hy ↦ (Multiset.notMem_zero _ hy).elim, ?_⟩
      · simp
      · simp
    · refine ⟨h - k, h, 0, ?_, hh, by omega, by omega,
        fun _ hy ↦ (Multiset.notMem_zero _ hy).elim, ?_⟩
      · simp
      · have hne : h - k ≠ h := by omega
        have hsub : h - (h - k) = k := by omega
        simp [hne, hsub]

/-- A sole heap of size `h` (`0 < h`) has SG value `h`. -/
@[simp, grind =]
theorem grundy_singleton {h : ℕ} (hh : 0 < h) : grundy ({h} : Multiset ℕ) = h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    refine grundy_eq_iff.mpr ⟨fun Q hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases (divisorNimDigraph_adj_singleton_iff hh).mp hadj with rfl | ⟨k, hk0, hkh, rfl⟩
      · rw [grundy_zero]
        omega
      · rw [ih k hkh hk0]
        omega
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact ⟨0, (divisorNimDigraph_adj_singleton_iff hh).mpr (Or.inl rfl), grundy_zero⟩
      · exact ⟨{b}, (divisorNimDigraph_adj_singleton_iff hh).mpr (Or.inr ⟨b, hb0, hb, rfl⟩),
          ih b hb hb0⟩

/-! ### 3. Board invariants and operations -/

/-- The smallest heap size of `P` (`0` if `P` is empty). -/
def minHeap (P : Multiset ℕ) : ℕ :=
  if h : P = 0 then 0 else
    Finset.min' P.toFinset (Multiset.toFinset_nonempty.mpr h)

/-- Definitional unfolding of `minHeap`. -/
lemma minHeap_def (P : Multiset ℕ) :
    minHeap P = if h : P = 0 then 0 else
      Finset.min' P.toFinset (Multiset.toFinset_nonempty.mpr h) := (rfl)

/-- `minHeap 0 = 0`. -/
@[simp, grind =]
theorem minHeap_zero : minHeap 0 = 0 := by simp [minHeap_def]

/-- `minHeap {h} = h`. -/
@[simp, grind =]
theorem minHeap_singleton (h : ℕ) : minHeap ({h} : Multiset ℕ) = h := by
  have hne : ({h} : Multiset ℕ) ≠ 0 := Multiset.singleton_ne_zero h
  simp [minHeap_def, hne]

/-- If `P ≠ 0`, `minHeap P ∈ P`. -/
theorem minHeap_mem {P : Multiset ℕ} (hne : P ≠ 0) : minHeap P ∈ P := by
  simp only [minHeap_def, hne, ↓reduceDIte, ← Multiset.mem_toFinset]
  exact Finset.min'_mem _ _

/-- If `P` is a valid nonempty board, `0 < minHeap P`. -/
theorem minHeap_pos {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) : 0 < minHeap P :=
  hP (minHeap P) (minHeap_mem hne)

/-- `minHeap P ≤ h` for every `h ∈ P`. -/
theorem minHeap_le_of_mem {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : minHeap P ≤ h := by
  have hne : P ≠ 0 := by rintro rfl; exact Multiset.notMem_zero h hh
  simp only [minHeap_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hh)

/-- If `P ≠ 0`, `m ≤ minHeap P` if and only if `m ≤ h` for all `h ∈ P`. -/
theorem le_minHeap_iff {P : Multiset ℕ} (hne : P ≠ 0) {m : ℕ} :
    m ≤ minHeap P ↔ ∀ h ∈ P, m ≤ h :=
  ⟨fun hm _ hh ↦ hm.trans (minHeap_le_of_mem hh), fun hall ↦ hall (minHeap P) (minHeap_mem hne)⟩

/-- `minHeap (A + B) = min (minHeap A) (minHeap B)` for nonempty boards `A, B`. -/
theorem minHeap_add {A B : Multiset ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    minHeap (A + B) = min (minHeap A) (minHeap B) := by
  have hAB : A + B ≠ 0 := by simp [hA]
  refine le_antisymm (le_min ?_ ?_) ((le_minHeap_iff hAB).mpr fun h hh ↦ ?_)
  · exact minHeap_le_of_mem (Multiset.mem_add.mpr (Or.inl (minHeap_mem hA)))
  · exact minHeap_le_of_mem (Multiset.mem_add.mpr (Or.inr (minHeap_mem hB)))
  · rcases Multiset.mem_add.mp hh with hhA | hhB
    · exact (min_le_left _ _).trans (minHeap_le_of_mem hhA)
    · exact (min_le_right _ _).trans (minHeap_le_of_mem hhB)

/-- The largest heap size of `P` (`0` if `P` is empty). -/
def maxHeap (P : Multiset ℕ) : ℕ :=
  P.fold max 0

/-- Definitional unfolding of `maxHeap`. -/
lemma maxHeap_def (P : Multiset ℕ) : maxHeap P = P.fold max 0 := (rfl)

/-- `maxHeap 0 = 0`. -/
@[simp, grind =]
theorem maxHeap_zero : maxHeap 0 = 0 := (rfl)

/-- `maxHeap {h} = h`. -/
@[simp, grind =]
theorem maxHeap_singleton (h : ℕ) : maxHeap ({h} : Multiset ℕ) = h := by
  rw [maxHeap_def]
  exact (Multiset.fold_cons_left max 0 h 0).trans (Nat.max_zero h)

/-- `h ≤ maxHeap P` for every `h ∈ P`. -/
theorem le_maxHeap_of_mem {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : h ≤ maxHeap P := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  simp [maxHeap_def]

/-- `maxHeap (A + B) = max (maxHeap A) (maxHeap B)`. -/
@[simp]
theorem maxHeap_add (A B : Multiset ℕ) : maxHeap (A + B) = max (maxHeap A) (maxHeap B) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.cons_add, maxHeap_def, Multiset.fold_cons_left] at ih ⊢
    rw [ih, Nat.max_assoc]

/-- `maxHeap P ≤ M` if and only if every `h ∈ P` satisfies `h ≤ M`. -/
theorem maxHeap_le_iff {P : Multiset ℕ} {M : ℕ} : maxHeap P ≤ M ↔ ∀ h ∈ P, h ≤ M := by
  refine ⟨fun hP h hh ↦ (le_maxHeap_of_mem hh).trans hP, fun hall ↦ ?_⟩
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    rw [← Multiset.singleton_add, maxHeap_add, maxHeap_singleton]
    exact max_le (hall a (Multiset.mem_cons_self a P))
      (ih fun h hh ↦ hall h (Multiset.mem_cons_of_mem hh))

/-- If `P ≠ 0`, `maxHeap P ∈ P`. -/
theorem maxHeap_mem {P : Multiset ℕ} (hne : P ≠ 0) : maxHeap P ∈ P := by
  induction P using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a P ih =>
    by_cases hP0 : P = 0
    · subst hP0
      simp
    · have hch : maxHeap (a ::ₘ P) = a ∨ maxHeap (a ::ₘ P) = maxHeap P := by
        rw [← Multiset.singleton_add, maxHeap_add, maxHeap_singleton]
        exact max_choice a (maxHeap P)
      rcases hch with hmax | hmax
      · rw [hmax]
        exact Multiset.mem_cons_self a P
      · rw [hmax]
        exact Multiset.mem_cons_of_mem (ih hP0)

/-- If `P` is a valid nonempty board, `0 < maxHeap P`. -/
theorem maxHeap_pos {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) : 0 < maxHeap P := by
  obtain ⟨h, hh⟩ := Multiset.exists_mem_of_ne_zero hne
  exact lt_of_lt_of_le (hP h hh) (le_maxHeap_of_mem hh)

/-- `minHeap P ≤ maxHeap P` for every board `P`. -/
theorem minHeap_le_maxHeap (P : Multiset ℕ) : minHeap P ≤ maxHeap P := by
  by_cases hne : P = 0
  · subst hne; simp
  · exact (minHeap_le_of_mem (minHeap_mem hne)).trans (le_maxHeap_of_mem (minHeap_mem hne))

/-- The number of odd heaps in `P`. -/
def oddHeapCount (P : Multiset ℕ) : ℕ :=
  (P.filter Odd).card

/-- Definitional unfolding of `oddHeapCount`. -/
lemma oddHeapCount_def (P : Multiset ℕ) : oddHeapCount P = (P.filter Odd).card := (rfl)

/-- `oddHeapCount 0 = 0`. -/
@[simp, grind =]
theorem oddHeapCount_zero : oddHeapCount 0 = 0 := (rfl)

/-- `oddHeapCount {h} = if Odd h then 1 else 0`. -/
@[simp]
theorem oddHeapCount_singleton (h : ℕ) :
    oddHeapCount ({h} : Multiset ℕ) = if Odd h then 1 else 0 := by
  rw [oddHeapCount_def]
  change (Multiset.filter Odd (h ::ₘ 0)).card = _
  split_ifs with hh
  · rw [Multiset.filter_cons_of_pos _ hh, Multiset.filter_zero, Multiset.card_cons,
      Multiset.card_zero]
  · rw [Multiset.filter_cons_of_neg _ hh, Multiset.filter_zero, Multiset.card_zero]

/-- `oddHeapCount` is additive under multiset join. -/
@[simp, grind =]
theorem oddHeapCount_add (A B : Multiset ℕ) :
    oddHeapCount (A + B) = oddHeapCount A + oddHeapCount B := by
  simp [oddHeapCount_def, Multiset.filter_add]

/-- `oddHeapCount P = 0` if and only if every heap in `P` is even. -/
theorem oddHeapCount_eq_zero_iff {P : Multiset ℕ} :
    oddHeapCount P = 0 ↔ ∀ h ∈ P, Even h := by
  simp only [oddHeapCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil,
    Nat.not_odd_iff_even]

/-- `0 < oddHeapCount P` if and only if `P` contains an odd heap. -/
theorem oddHeapCount_pos_iff {P : Multiset ℕ} :
    0 < oddHeapCount P ↔ ∃ h ∈ P, Odd h := by
  rw [Nat.pos_iff_ne_zero, ne_eq, oddHeapCount_eq_zero_iff]
  push Not
  rfl

/-- The 2-adic depth $v_2(h)$ of a heap size `h`. -/
def heapDepth (h : ℕ) : ℕ :=
  padicValNat 2 h

/-- Definitional unfolding of `heapDepth`. -/
lemma heapDepth_def (h : ℕ) : heapDepth h = padicValNat 2 h := (rfl)

/-- `heapDepth 0 = 0`. -/
@[simp]
theorem heapDepth_zero : heapDepth 0 = 0 := by
  simp [heapDepth_def, Nat.padicValNat_def]

/-- `heapDepth 1 = 0`. -/
@[simp]
theorem heapDepth_one : heapDepth 1 = 0 := by
  simp [heapDepth_def, Nat.padicValNat_def]

/-- `2 ^ heapDepth h` always divides `h`. -/
theorem pow_heapDepth_dvd (h : ℕ) : 2 ^ heapDepth h ∣ h := by
  rw [heapDepth_def]
  exact ⟨h.divMaxPow 2, by rw [Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩

/-- For `0 < h`, `2 ^ (heapDepth h + 1)` does not divide `h`. -/
theorem not_pow_succ_heapDepth_dvd {h : ℕ} (hh : 0 < h) : ¬ 2 ^ (heapDepth h + 1) ∣ h := by
  rw [heapDepth_def, Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity (by decide) hh.ne']
  omega

/-- For `0 < h`, `2 ^ k ∣ h` if and only if `k ≤ heapDepth h`. -/
theorem pow_dvd_iff_le_heapDepth {k h : ℕ} (hh : 0 < h) : 2 ^ k ∣ h ↔ k ≤ heapDepth h := by
  rw [heapDepth_def, Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hh.ne'

/-- For `0 < h`, `2 ^ heapDepth h ≤ h`. -/
theorem two_pow_heapDepth_le {h : ℕ} (hh : 0 < h) : 2 ^ heapDepth h ≤ h :=
  Nat.le_of_dvd hh (pow_heapDepth_dvd h)

/-- For `0 < h`, `heapDepth h = 0` if and only if `h` is odd. -/
theorem heapDepth_eq_zero_iff_odd {h : ℕ} (hh : 0 < h) : heapDepth h = 0 ↔ Odd h := by
  have h1 := (pow_dvd_iff_le_heapDepth (k := 1) hh).not
  rw [pow_one, not_le, Nat.lt_one_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd] at h1
  exact h1.symm

/-- For `0 < h`, `0 < heapDepth h` if and only if `h` is even. -/
theorem heapDepth_pos_iff_even {h : ℕ} (hh : 0 < h) : 0 < heapDepth h ↔ Even h := by
  rw [Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, ← pow_dvd_iff_le_heapDepth hh, pow_one,
    even_iff_two_dvd]

/-- For `0 < h`, `heapDepth (2 * h) = heapDepth h + 1`. -/
theorem heapDepth_two_mul {h : ℕ} (hh : 0 < h) : heapDepth (2 * h) = heapDepth h + 1 := by
  rw [heapDepth_def, Nat.padicValNat_def, multiplicity_base_mul (by decide) hh.ne',
    ← Nat.padicValNat_def, ← heapDepth_def]

/-- For `0 < h` even, `heapDepth (h / 2) = heapDepth h - 1`. -/
theorem heapDepth_div_two {h : ℕ} (hh : 0 < h) (heven : Even h) :
    heapDepth (h / 2) = heapDepth h - 1 := by
  obtain ⟨k, hk⟩ := heven
  have h2k : h = 2 * k := by omega
  have hk0 : 0 < k := by omega
  rw [h2k, Nat.mul_div_right _ (by decide), heapDepth_two_mul hk0]
  omega

/-- Subtracting `d` of strictly smaller 2-adic depth from `h` leaves depth `heapDepth d`. -/
theorem heapDepth_sub_of_lt {h d : ℕ} (hh : 0 < h) (hd : 0 < d) (hdh : d ≤ h)
    (hlt : heapDepth d < heapDepth h) : heapDepth (h - d) = heapDepth d := by
  have hd_lt : d < h := by
    rcases eq_or_lt_of_le hdh with rfl | hlt'
    · exact absurd hlt (lt_irrefl _)
    · exact hlt'
  have hsub0 : 0 < h - d := by omega
  have h1 : 2 ^ heapDepth d ∣ h - d :=
    Nat.dvd_sub ((pow_dvd_iff_le_heapDepth hh).mpr hlt.le) (pow_heapDepth_dvd d)
  have h2 : ¬ 2 ^ (heapDepth d + 1) ∣ h - d := by
    intro hdvd
    have hdvd_h : 2 ^ (heapDepth d + 1) ∣ h :=
      (pow_dvd_iff_le_heapDepth hh).mpr (Nat.succ_le_of_lt hlt)
    have hadd : (h - d) + d = h := Nat.sub_add_cancel hdh
    rw [← hadd] at hdvd_h
    exact not_pow_succ_heapDepth_dvd hd ((Nat.dvd_add_right hdvd).mp hdvd_h)
  have hle1 : heapDepth d ≤ heapDepth (h - d) := (pow_dvd_iff_le_heapDepth hsub0).mp h1
  have hle2 : ¬ heapDepth d + 1 ≤ heapDepth (h - d) := by
    rwa [← pow_dvd_iff_le_heapDepth hsub0]
  omega

/-- Subtracting `d < h` of equal 2-adic depth strictly increases the 2-adic depth. -/
theorem heapDepth_lt_sub_of_eq {h d : ℕ} (hd : 0 < d) (hdh : d < h)
    (heq : heapDepth h = heapDepth d) : heapDepth h < heapDepth (h - d) := by
  have hh : 0 < h := lt_trans hd hdh
  have hsub0 : 0 < h - d := by omega
  let k := heapDepth d
  have hkd : 2 ^ k ∣ d := pow_heapDepth_dvd d
  have hkh : 2 ^ k ∣ h := (pow_dvd_iff_le_heapDepth hh).mpr heq.symm.le
  obtain ⟨u, hu⟩ := hkh
  obtain ⟨v, hv⟩ := hkd
  have hu_odd : Odd u := by
    by_contra hnu
    have hev : Even u := Nat.not_odd_iff_even.mp hnu
    obtain ⟨w, hw⟩ := even_iff_two_dvd.mp hev
    have hdvd : 2 ^ (k + 1) ∣ h := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have := (pow_dvd_iff_le_heapDepth hh).mp hdvd
    omega
  have hv_odd : Odd v := by
    by_contra hnv
    have hev : Even v := Nat.not_odd_iff_even.mp hnv
    obtain ⟨w, hw⟩ := even_iff_two_dvd.mp hev
    have hdvd : 2 ^ (k + 1) ∣ d := ⟨w, by rw [hv, hw, pow_succ]; ring⟩
    exact not_pow_succ_heapDepth_dvd hd hdvd
  have hvu : v < u := by
    by_contra hle
    push Not at hle
    have : h ≤ d := by rw [hu, hv]; exact Nat.mul_le_mul_left _ hle
    omega
  have hev_sub : Even (u - v) := by
    obtain ⟨a, ha⟩ := hu_odd
    obtain ⟨b, hb⟩ := hv_odd
    exact ⟨a - b, by omega⟩
  obtain ⟨w, hw⟩ := even_iff_two_dvd.mp hev_sub
  have hpow : 2 ^ (k + 1) ∣ h - d := by
    refine ⟨w, ?_⟩
    rw [hu, hv, ← Nat.mul_sub_left_distrib, hw, pow_succ]
    ring
  rw [heq]
  exact Nat.succ_le_iff.mp ((pow_dvd_iff_le_heapDepth hsub0).mp hpow)

/-- Minimum 2-adic depth $k(P) = \min_{h \in P} v_2(h)$ of a board (`0` if empty). -/
def minDepth (P : Multiset ℕ) : ℕ :=
  if h : P = 0 then 0 else
    Finset.min' (P.toFinset.image heapDepth)
      ((Multiset.toFinset_nonempty.mpr h).image heapDepth)

/-- Definitional unfolding of `minDepth`. -/
lemma minDepth_def (P : Multiset ℕ) :
    minDepth P = if h : P = 0 then 0 else
      Finset.min' (P.toFinset.image heapDepth)
        ((Multiset.toFinset_nonempty.mpr h).image heapDepth) := (rfl)

/-- `minDepth 0 = 0`. -/
@[simp, grind =]
theorem minDepth_zero : minDepth 0 = 0 := by simp [minDepth_def]

/-- `minDepth {h} = heapDepth h`. -/
@[simp, grind =]
theorem minDepth_singleton (h : ℕ) : minDepth ({h} : Multiset ℕ) = heapDepth h := by
  have hne : ({h} : Multiset ℕ) ≠ 0 := Multiset.singleton_ne_zero h
  simp [minDepth_def, hne]

/-- `minDepth P ≤ heapDepth h` for every `h ∈ P`. -/
theorem minDepth_le_of_mem {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : minDepth P ≤ heapDepth h := by
  have hne : P ≠ 0 := by rintro rfl; exact Multiset.notMem_zero h hh
  simp only [minDepth_def, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hh))

/-- For `P ≠ 0`, there exists `h ∈ P` achieving `heapDepth h = minDepth P`. -/
theorem exists_mem_heapDepth_eq_minDepth {P : Multiset ℕ} (hne : P ≠ 0) :
    ∃ h ∈ P, heapDepth h = minDepth P := by
  simp only [minDepth_def, hne, ↓reduceDIte]
  have hmem := Finset.min'_mem (P.toFinset.image heapDepth)
    ((Multiset.toFinset_nonempty.mpr hne).image heapDepth)
  rcases Finset.mem_image.mp hmem with ⟨h, hh, hdepth⟩
  exact ⟨h, Multiset.mem_toFinset.mp hh, hdepth⟩

/-- If `P ≠ 0`, `m ≤ minDepth P` if and only if `m ≤ heapDepth h` for all `h ∈ P`. -/
theorem le_minDepth_iff {P : Multiset ℕ} (hne : P ≠ 0) {m : ℕ} :
    m ≤ minDepth P ↔ ∀ h ∈ P, m ≤ heapDepth h := by
  refine ⟨fun hm _ hh ↦ hm.trans (minDepth_le_of_mem hh), fun hall ↦ ?_⟩
  obtain ⟨h, hh, hdepth⟩ := exists_mem_heapDepth_eq_minDepth hne
  exact hdepth ▸ hall h hh

/-- For a valid nonempty board, `minDepth P = 0` if and only if `P` contains an odd heap. -/
theorem minDepth_eq_zero_iff {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) :
    minDepth P = 0 ↔ ∃ h ∈ P, Odd h := by
  constructor
  · intro hk
    obtain ⟨h, hh, hdepth⟩ := exists_mem_heapDepth_eq_minDepth hne
    exact ⟨h, hh, (heapDepth_eq_zero_iff_odd (hP h hh)).mp (hdepth.trans hk)⟩
  · rintro ⟨h, hh, hodd⟩
    exact Nat.eq_zero_of_le_zero
      ((minDepth_le_of_mem hh).trans_eq ((heapDepth_eq_zero_iff_odd (hP h hh)).mpr hodd))

/-- For a valid nonempty board, `1 ≤ minDepth P` if and only if every heap in `P` is even. -/
theorem one_le_minDepth_iff {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) :
    1 ≤ minDepth P ↔ ∀ h ∈ P, Even h := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, minDepth_eq_zero_iff hP hne]
  push Not
  rfl

/-- `minDepth (A + B) = min (minDepth A) (minDepth B)` for nonempty boards `A, B`. -/
theorem minDepth_add {A B : Multiset ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    minDepth (A + B) = min (minDepth A) (minDepth B) := by
  have hAB : A + B ≠ 0 := by simp [hA]
  refine le_antisymm ?_ ((le_minDepth_iff hAB).mpr fun h hh ↦ ?_)
  · obtain ⟨a, ha, ha_eq⟩ := exists_mem_heapDepth_eq_minDepth hA
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_heapDepth_eq_minDepth hB
    exact le_min (ha_eq ▸ minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inl ha)))
      (hb_eq ▸ minDepth_le_of_mem (Multiset.mem_add.mpr (Or.inr hb)))
  · rcases Multiset.mem_add.mp hh with hhA | hhB
    · exact (min_le_left _ _).trans (minDepth_le_of_mem hhA)
    · exact (min_le_right _ _).trans (minDepth_le_of_mem hhB)

/-- Halving all heaps of an all-even valid nonempty board decreases `minDepth` by `1`. -/
theorem minDepth_map_div_two {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0)
    (hk : 1 ≤ minDepth P) : minDepth (P.map (· / 2)) = minDepth P - 1 := by
  have hmap_ne : P.map (· / 2) ≠ 0 := by simpa using hne
  have hall_even : ∀ h ∈ P, Even h := (one_le_minDepth_iff hP hne).mp hk
  refine le_antisymm ?_ ((le_minDepth_iff hmap_ne).mpr fun y hy ↦ ?_)
  · obtain ⟨h, hh, hdepth⟩ := exists_mem_heapDepth_eq_minDepth hne
    have hmem : h / 2 ∈ P.map (· / 2) := Multiset.mem_map.mpr ⟨h, hh, rfl⟩
    calc minDepth (P.map (· / 2))
        ≤ heapDepth (h / 2) := minDepth_le_of_mem hmem
      _ = heapDepth h - 1 := heapDepth_div_two (hP h hh) (hall_even h hh)
      _ = minDepth P - 1 := by rw [hdepth]
  · rcases Multiset.mem_map.mp hy with ⟨h, hh, rfl⟩
    rw [heapDepth_div_two (hP h hh) (hall_even h hh)]
    exact Nat.sub_le_sub_right (minDepth_le_of_mem hh) 1

/-- Number of heaps $r(P) = \#\{h \in P : v_2(h) = k(P)\}$ attaining the minimum 2-adic depth. -/
def minDepthCount (P : Multiset ℕ) : ℕ :=
  (P.filter (fun h ↦ heapDepth h = minDepth P)).card

/-- Definitional unfolding of `minDepthCount`. -/
lemma minDepthCount_def (P : Multiset ℕ) :
    minDepthCount P = (P.filter (fun h ↦ heapDepth h = minDepth P)).card := (rfl)

/-- `minDepthCount 0 = 0`. -/
@[simp, grind =]
theorem minDepthCount_zero : minDepthCount 0 = 0 := (rfl)

/-- If `P ≠ 0`, `1 ≤ minDepthCount P`. -/
theorem one_le_minDepthCount {P : Multiset ℕ} (hne : P ≠ 0) : 1 ≤ minDepthCount P := by
  obtain ⟨h, hh, hdepth⟩ := exists_mem_heapDepth_eq_minDepth hne
  rw [minDepthCount_def, Nat.one_le_iff_ne_zero, ne_eq, Multiset.card_eq_zero]
  intro hemp
  have hmem : h ∈ P.filter (fun x ↦ heapDepth x = minDepth P) :=
    Multiset.mem_filter.mpr ⟨hh, hdepth⟩
  rw [hemp] at hmem
  exact Multiset.notMem_zero h hmem

/-- When `minDepth P = 0` on a valid board, `minDepthCount P = oddHeapCount P`. -/
theorem minDepthCount_eq_oddHeapCount_of_minDepth_zero {P : Multiset ℕ} (hP : IsValidBoard P)
    (hk : minDepth P = 0) : minDepthCount P = oddHeapCount P := by
  rw [minDepthCount_def, oddHeapCount_def, hk]
  congr 1
  exact Multiset.filter_congr fun h hh ↦ by
    simpa only [decide_eq_decide] using heapDepth_eq_zero_iff_odd (hP h hh)

/-- Composition formula for `minDepthCount (A + B)` on nonempty boards `A, B`. -/
theorem minDepthCount_add {A B : Multiset ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    minDepthCount (A + B) =
      if minDepth A < minDepth B then minDepthCount A
      else if minDepth B < minDepth A then minDepthCount B
      else minDepthCount A + minDepthCount B := by
  rw [minDepthCount_def, minDepth_add hA hB, Multiset.filter_add, Multiset.card_add]
  rcases lt_trichotomy (minDepth A) (minDepth B) with hlt | heq | hgt
  · have hmin : min (minDepth A) (minDepth B) = minDepth A := min_eq_left hlt.le
    have hB0 : (B.filter (fun h ↦ heapDepth h = minDepth A)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro h hh
      have := minDepth_le_of_mem hh
      omega
    simp [hlt, hmin, hB0, minDepthCount_def]
  · simp only [heq, lt_self_iff_false, ↓reduceIte, min_self, minDepthCount_def]
  · have hmin : min (minDepth A) (minDepth B) = minDepth B := min_eq_right hgt.le
    have hnlt : ¬ minDepth A < minDepth B := not_lt_of_gt hgt
    have hA0 : (A.filter (fun h ↦ heapDepth h = minDepth B)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro h hh
      have := minDepth_le_of_mem hh
      omega
    simp [hnlt, hgt, hmin, hA0, minDepthCount_def]

/-- Halving all heaps of an all-even valid nonempty board preserves `minDepthCount`. -/
theorem minDepthCount_map_div_two {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0)
    (hk : 1 ≤ minDepth P) : minDepthCount (P.map (· / 2)) = minDepthCount P := by
  have hall_even : ∀ h ∈ P, Even h := (one_le_minDepth_iff hP hne).mp hk
  rw [minDepthCount_def, minDepth_map_div_two hP hne hk, minDepthCount_def]
  have hfilt :
      (P.map (· / 2)).filter (fun y ↦ heapDepth y = minDepth P - 1) =
        (P.filter (fun h ↦ heapDepth h = minDepth P)).map (· / 2) := by
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun h hh ↦ ?_
    have hh0 : 0 < h := hP h hh
    have hmin_le : 1 ≤ heapDepth h := hk.trans (minDepth_le_of_mem hh)
    change heapDepth (h / 2) = minDepth P - 1 ↔ heapDepth h = minDepth P
    rw [heapDepth_div_two hh0 (hall_even h hh)]
    omega
  rw [hfilt, Multiset.card_map]

/-- Attaching a heap of size `n` to fixed board `A`, omitting the heap when `n = 0`. -/
def attachHeap (A : Multiset ℕ) (n : ℕ) : Multiset ℕ :=
  if n = 0 then A else A + {n}

/-- Definitional unfolding of `attachHeap`. -/
lemma attachHeap_def (A : Multiset ℕ) (n : ℕ) :
    attachHeap A n = if n = 0 then A else A + {n} := (rfl)

/-- `attachHeap A 0 = A`. -/
@[simp, grind =]
theorem attachHeap_zero (A : Multiset ℕ) : attachHeap A 0 = A := by simp [attachHeap_def]

/-- `attachHeap A n = A + {n}` when `n ≠ 0`. -/
@[simp]
theorem attachHeap_of_ne_zero (A : Multiset ℕ) {n : ℕ} (hn : n ≠ 0) :
    attachHeap A n = A + {n} := by simp [attachHeap_def, hn]

/-- `attachHeap A n` is valid whenever `A` is valid. -/
theorem IsValidBoard.attachHeap {A : Multiset ℕ} (hA : IsValidBoard A) (n : ℕ) :
    IsValidBoard (attachHeap A n) := by
  by_cases hn : n = 0
  · subst hn; simp [hA]
  · simp [hn, hA, Nat.pos_of_ne_zero hn]

/-! ### 4. Concrete example and Morisawa's baseline SG bound -/

private lemma adj_one_pair_iff {n : ℕ} (hn : 1 ≤ n) {Q : Multiset ℕ} :
    divisorNimDigraph.Adj ({1, n} : Multiset ℕ) Q ↔
      Q = {n} ∨ (n = 1 ∧ Q = {1}) ∨ (2 ≤ n ∧ Q = {1, n - 1}) := by
  constructor
  · rintro ⟨d, h, B, heq, hh, hd1, hdh, hdvd, rfl⟩
    have hmem : h ∈ ({1, n} : Multiset ℕ) :=
      heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | hhn
    · have hd1' : d = 1 := by omega
      subst hd1'
      have hB : B = {n} := by
        have h1 := congrArg (·.erase 1) heq
        rw [add_singleton_erase] at h1
        simpa using h1.symm
      subst hB
      simp
    · subst hhn
      have hB : B = {1} := by
        have h1 := congrArg (·.erase h) heq
        rw [add_singleton_erase] at h1
        by_cases hh1 : 1 = h
        · subst hh1; simpa using h1.symm
        · rw [Multiset.insert_eq_cons,
            Multiset.erase_cons_tail (s := {h}) hh1, Multiset.erase_singleton] at h1
          exact h1.symm
      subst hB
      have hd1' : d = 1 := Nat.dvd_one.mp (hdvd 1 (Multiset.mem_singleton_self 1))
      subst hd1'
      split_ifs with hh1
      · rw [← hh1]
        exact Or.inl rfl
      · right; right
        refine ⟨by omega, ?_⟩
        rw [add_comm, Multiset.singleton_add, ← Multiset.insert_eq_cons, Multiset.pair_comm]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨hn2, rfl⟩)
    · refine ⟨1, 1, {n}, ?_, by decide, le_rfl, le_rfl, fun _ _ ↦ one_dvd _, by simp⟩
      rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm]
    · refine ⟨1, 1, {1}, ?_, by decide, le_rfl, le_rfl, fun _ _ ↦ one_dvd _, by simp⟩
      rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    · refine ⟨1, n, {1}, ?_, by omega, le_rfl, by omega,
        fun y hy ↦ by rw [Multiset.mem_singleton.mp hy], ?_⟩
      · rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm]
      · have hne : (1 : ℕ) ≠ n := by omega
        simp only [hne, ↓reduceIte]
        rw [add_comm, Multiset.singleton_add, ← Multiset.insert_eq_cons, Multiset.pair_comm]

/-- Exact SG values for `{1, n}` (`1 ≤ n`): `1` when `n` is even and `0` when `n` is odd. -/
theorem grundy_one_pair :
    ∀ n : ℕ, 1 ≤ n → grundy ({1, n} : Multiset ℕ) = if Even n then 1 else 0
  | 0, h => by omega
  | 1, _ => by
    have hodd : ¬ Even (1 : ℕ) := by decide
    simp only [hodd, ↓reduceIte]
    refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
    rcases (adj_one_pair_iff le_rfl).mp hQ with rfl | ⟨_, rfl⟩ | ⟨h2, _⟩
    · simp [grundy_singleton]
    · simp [grundy_singleton]
    · omega
  | n + 2, _ => by
    have ih := grundy_one_pair (n + 1) (by omega)
    have hsub : n + 2 - 1 = n + 1 := by omega
    by_cases hev : Even (n + 2)
    · have hnot : ¬ Even (n + 1) := by
        obtain ⟨k, hk⟩ := hev
        intro ⟨m, hm⟩
        omega
      simp only [hev, ↓reduceIte]
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ ?_⟩
      · rcases (adj_one_pair_iff (by omega)).mp hQ with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩
        · rw [grundy_singleton (by omega)]; omega
        · omega
        · rw [hsub, ih]
          simp [hnot]
      · have hb0 : b = 0 := by omega
        subst hb0
        refine ⟨{1, n + 1}, ?_, ?_⟩
        · rw [← hsub]
          exact (adj_one_pair_iff (by omega)).mpr (Or.inr (Or.inr ⟨by omega, rfl⟩))
        · rw [ih]; simp [hnot]
    · have hev1 : Even (n + 1) := by
        rcases Nat.even_or_odd (n + 1) with h | ⟨k, hk⟩
        · exact h
        · exfalso; apply hev; exact ⟨k + 1, by omega⟩
      simp only [hev, ↓reduceIte]
      refine grundy_eq_iff.mpr ⟨fun Q hQ ↦ ?_, fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
      rcases (adj_one_pair_iff (by omega)).mp hQ with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩
      · rw [grundy_singleton (by omega)]; omega
      · omega
      · rw [hsub, ih]
        simp [hev1]

/-- Concrete evaluation from Section 1.1: `g(1, 100) = 1`. -/
theorem grundy_pair_one_hundred : grundy ({1, 100} : Multiset ℕ) = 1 := by
  rw [grundy_one_pair 100 (by decide)]
  decide

/-- Morisawa's divisor-counting SG bound (Lemma 5.2 of Morisawa 2026): for every heap `h ∈ P` in a
valid position `P`, `g(P) ≤ h + (P.card - 1) * (Nat.divisors h).card`. -/
theorem morisawa_sg_bound {P : Multiset ℕ} (hP : IsValidBoard P) {h : ℕ} (hh : h ∈ P) :
    grundy P ≤ h + (P.card - 1) * (Nat.divisors h).card := by
  classical
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  have hh0 : 0 < h := hP h (Multiset.mem_cons_self h B)
  let selfMoves : Finset (Multiset ℕ) :=
    (Finset.Icc 1 h).image fun d ↦ if d = h then B else B + {h - d}
  let otherMoves : Finset (Multiset ℕ) :=
    (B.toFinset ×ˢ Nat.divisors h).image fun p ↦
      if p.2 = p.1 then (B.erase p.1) + {h} else (B.erase p.1) + {p.1 - p.2} + {h}
  have hout :
      divisorNimDigraph.outNeighborSet (h ::ₘ B) ⊆ (selfMoves ∪ otherMoves : Finset _) := by
    intro Q hQ
    rcases hQ with ⟨d, h', C, heq, _, hd1, hdh', hdvd, rfl⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hheq : h' = h
    · subst hheq
      have hCB : C = B := by
        have h1 := congrArg (·.erase h') heq
        rw [add_singleton_erase] at h1
        simpa using h1.symm
      subst hCB
      left
      exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdh'⟩, rfl⟩
    · have hh'B : h' ∈ B := by
        have hmem : h' ∈ h ::ₘ B :=
          heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h'))
        exact (Multiset.mem_cons.mp hmem).resolve_left hheq
      have hC : C = B.erase h' + {h} := by
        have h1 : (h ::ₘ B).erase h' = (C + {h'}).erase h' := congrArg (·.erase h') heq
        have h2 : (h ::ₘ B).erase h' = h ::ₘ B.erase h' :=
          Multiset.erase_cons_tail (s := B) (Ne.symm hheq)
        rw [h2, add_singleton_erase] at h1
        rw [← h1, add_comm, ← Multiset.singleton_add]
      have hd_dvd_h : d ∣ h :=
        hdvd h (hC ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h)))
      right
      refine Finset.mem_image.mpr
        ⟨(h', d), Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hh'B,
          Nat.mem_divisors.mpr ⟨hd_dvd_h, hh0.ne'⟩⟩, ?_⟩
      subst hC
      split_ifs with hdeq
      · rfl
      · simp [add_assoc, add_comm, add_left_comm]
  rw [grundy_def, Digraph.grundy_def]
  have hle_mex :
      Nat.mex (divisorNimDigraph.grundy divisorNim_wellFounded_flip divisorNim_isOutLocallyFinite ''
        divisorNimDigraph.outNeighborSet (h ::ₘ B))
        ((divisorNim_isOutLocallyFinite (h ::ₘ B)).image _) ≤
        ((selfMoves ∪ otherMoves).image grundy).mex := by
    refine Nat.mex_le_of_notMem ?_
    intro hmem
    rcases hmem with ⟨Q, hQ, hQeq⟩
    have hQmem := hout hQ
    have hnot := ((selfMoves ∪ otherMoves).image grundy).mex_notMem
    exact hnot (Finset.mem_image.mpr ⟨Q, hQmem, hQeq⟩)
  refine hle_mex.trans ((Finset.mex_le_card _).trans ?_)
  calc ((selfMoves ∪ otherMoves).image grundy).card
      ≤ (selfMoves ∪ otherMoves).card := Finset.card_image_le
    _ ≤ selfMoves.card + otherMoves.card := Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 h).card + (B.toFinset ×ˢ Nat.divisors h).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = h + B.toFinset.card * (Nat.divisors h).card := by
        rw [Nat.card_Icc, Finset.card_product]
        omega
    _ ≤ h + ((h ::ₘ B).card - 1) * (Nat.divisors h).card := by
        simp only [Multiset.card_cons, Nat.add_sub_cancel]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Multiset.toFinset_card_le B)) h

/-- Simplified Morisawa SG bound `g(P) ≤ P.card * minHeap P`. -/
theorem morisawa_sg_bound_minHeap {P : Multiset ℕ} (hP : IsValidBoard P) (hne : P ≠ 0) :
    grundy P ≤ P.card * minHeap P := by
  have hm := minHeap_mem hne
  have hm0 := minHeap_pos hP hne
  have h1 := morisawa_sg_bound hP hm
  have hdiv : (Nat.divisors (minHeap P)).card ≤ minHeap P := by
    calc (Nat.divisors (minHeap P)).card
        ≤ (Finset.Ioc 0 (minHeap P)).card := Finset.card_le_card fun d hd ↦ by
          rcases Nat.mem_divisors.mp hd with ⟨hdvd, _⟩
          exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hm0, Nat.le_of_dvd hm0 hdvd⟩
      _ = minHeap P := by simp
  calc grundy P
      ≤ minHeap P + (P.card - 1) * (Nat.divisors (minHeap P)).card := h1
    _ ≤ minHeap P + (P.card - 1) * minHeap P :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hdiv) _
    _ = P.card * minHeap P := by
        have hcard_ne : P.card ≠ 0 := by rw [ne_eq, Multiset.card_eq_zero]; exact hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard_ne
        rw [hk, Nat.succ_sub_one, Nat.succ_mul, add_comm]

end Papers.arxiv_2610_06925
