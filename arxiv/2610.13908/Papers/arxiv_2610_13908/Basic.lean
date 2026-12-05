module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Nth

/-!
# Hiccup Sequences, Complements, and Closed Formulas

This module formalizes the foundational definitions and closed-form complement formulas for hiccup
sequences from Sections 1 and 2.0–2.1 of Benoît Cloitre, *Counting with Hiccup Sequences*
(`arXiv:2610.13908v1`).

For nonnegative integers $j, x$ and step sizes $y, z$, the $(j, x, y, z)$-hiccup sequence $a$ is
indexed from $1$ with $a(1) = x$ and, for $n \ge 2$, increases by $y$ (a *hit*) if $n - j$ belongs
to $\{a(1), \ldots, a(n - 1)\}$ and by $z$ (a *miss*) otherwise. Specializing to the standard
family $a_q = (0, q + 2, 1, 2)$ for $q \ge 1$, we establish the infinitude of the positive
complement $\mathbb{N}_{\ge 1} \setminus \mathrm{im}(a_q)$, the enumeration $c_q$ and counting
function $C_q$ of its missing positive integers, the identity $a_q(n) = n + q + C_q(n)$, the
complement shift recurrence $c_q(j + q) = c_q(j) + j + q - 1$, the ceiling gap formula
$c_q(j + 1) - c_q(j) = \lceil j / q \rceil$, the quadratic closed formula for $c_q(j)$, and the
explicit block-index closed formulas for $C_q(n)$ and $a_q(n)$.

## Main declarations

* `HiccupSequence.hiccupSeq`: the general $1$-indexed $(j, x, y, z)$-hiccup sequence (mapping $0$
  to $0$).
* `HiccupSequence.IsHiccupHit`, `HiccupSequence.IsHiccupMiss`: hit and miss predicates for step
  $n \ge 2$ of a general $(j, x, y, z)$-hiccup sequence.
* `HiccupSequence.hiccupRange`, `HiccupSequence.hiccupMissingSet`,
  `HiccupSequence.hiccupMissingCount`: the value set $\mathrm{im}(a)$, the missing positive integer
  set $\mathbb{N}_{\ge 1} \setminus \mathrm{im}(a)$, and its counting function up to $n$.
* `HiccupSequence.stdHiccupSeq`, `HiccupSequence.hiccupCompl`, `HiccupSequence.hiccupComplCount`:
  the standard $(0, q + 2, 1, 2)$-hiccup sequence $a_q$, its $1$-indexed complement enumeration
  $c_q$, and its complement counting function $C_q$.
* `HiccupSequence.infinite_stdHiccupMissingSet`: infinitude of the complement of $a_q$ for
  $q \ge 1$.
* `HiccupSequence.stdHiccupSeq_eq_add_hiccupComplCount`: the identity $a_q(n) = n + q + C_q(n)$.
* `HiccupSequence.hiccupComplCount_stdHiccupSeq`: the invariant identity
  $C_q(a_q(n)) = C_q(n) + q$.
* `HiccupSequence.hiccupCompl_add_eq`: the shift recurrence $c_q(j + q) = c_q(j) + j + q - 1$.
* `HiccupSequence.intCast_hiccupCompl_succ_sub`,
  `HiccupSequence.intCast_hiccupCompl_succ_sub_real`, `HiccupSequence.hiccupCompl_succ_eq`: the
  gap formula $c_q(j + 1) - c_q(j) = \lceil j / q \rceil$.
* `HiccupSequence.hiccupCompl_eq_closed`, `HiccupSequence.hiccupCompl_eq_div_mod`: the quadratic
  closed formula for $c_q(j)$.
* `HiccupSequence.hiccupBlockStart`, `HiccupSequence.hiccupBlockIndex`: the block start
  $B_q(m) = 1 + q m (m - 1) / 2$ and block index $M$ satisfying $B_q(M) \le n < B_q(M + 1)$.
* `HiccupSequence.hiccupComplCount_eq_closed`, `HiccupSequence.hiccupComplCount_eq_closed_nat`,
  `HiccupSequence.stdHiccupSeq_eq_closed`, `HiccupSequence.stdHiccupSeq_eq_closed_nat`: closed
  formulas for $C_q(n)$ and $a_q(n)$ in terms of $M$ and $B_q(M)$.

## Source correspondence

* Section 1, Definition (`(j, x, y, z)`-hiccup sequence and Equation `(1.1)`):
  `HiccupSequence.hiccupSeq`, `HiccupSequence.IsHiccupHit`, `HiccupSequence.IsHiccupMiss`,
  `HiccupSequence.hiccupSeq_of_ge_two`.
* Section 1, degenerate initial values $x = 1, 2$ and Equation `(1.2)`:
  `HiccupSequence.hiccupSeq_zero_one_one_two_eq`,
  `HiccupSequence.hiccupMissingSet_zero_one_one_two`,
  `HiccupSequence.hiccupSeq_zero_two_one_two_eq`,
  `HiccupSequence.hiccupMissingSet_zero_two_one_two`,
  `HiccupSequence.stdHiccupSeq`, `HiccupSequence.hiccupCompl`, `HiccupSequence.hiccupComplCount`.
* Section 2:
  `HiccupSequence.infinite_stdHiccupMissingSet`,
  `HiccupSequence.stdHiccupSeq_eq_add_hiccupComplCount`, `HiccupSequence.hiccupCompl_add_eq`,
  `HiccupSequence.intCast_hiccupCompl_succ_sub`,
  `HiccupSequence.intCast_hiccupCompl_succ_sub_real`, `HiccupSequence.hiccupCompl_succ_eq`.
* Section 2: `HiccupSequence.hiccupCompl_eq_closed`,
  `HiccupSequence.hiccupCompl_eq_div_mod`.
* Section 2.1: `HiccupSequence.hiccupBlockStart`,
  `HiccupSequence.hiccupBlockIndex`, `HiccupSequence.hiccupComplCount_eq_closed`,
  `HiccupSequence.hiccupComplCount_eq_closed_nat`, `HiccupSequence.stdHiccupSeq_eq_closed`,
  `HiccupSequence.stdHiccupSeq_eq_closed_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

/-! ### Section 1: General `(j, x, y, z)`-hiccup sequences -/

/-- The $1$-indexed $(j, x, y, z)$-hiccup sequence (extended by mapping $0 \mapsto 0$), starting at
$a(1) = x$ and increasing at step $n \ge 2$ by $y$ if $n - j$ (in $\mathbb{Z}$) has already
appeared among $a(1), \ldots, a(n - 1)$ and by $z$ otherwise. -/
def hiccupSeq (j x y z : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => x
  | m + 2 =>
    let prev := hiccupSeq j x y z (m + 1)
    let hit := (List.range' 1 (m + 1)).attach.any fun ⟨i, _⟩ ↦
      decide (((m + 2 : ℕ) : ℤ) - (j : ℤ) = (hiccupSeq j x y z i : ℤ))
    prev + if hit then y else z
termination_by n => n
decreasing_by
  all_goals simp_wf
  · have := List.mem_range'.mp ‹_›; omega

@[simp, grind =]
theorem hiccupSeq_zero (j x y z : ℕ) : hiccupSeq j x y z 0 = 0 := by rw [hiccupSeq]

@[simp, grind =]
theorem hiccupSeq_one (j x y z : ℕ) : hiccupSeq j x y z 1 = x := by rw [hiccupSeq]

/-- Step $n \ge 2$ of the $(j, x, y, z)$-hiccup sequence is a *hit* if $n - j$ (in $\mathbb{Z}$)
belongs to $\{a(1), \ldots, a(n - 1)\}$. -/
def IsHiccupHit (j x y z n : ℕ) : Prop :=
  2 ≤ n ∧ ∃ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ)

/-- Step $n \ge 2$ of the $(j, x, y, z)$-hiccup sequence is a *miss* if $n - j$ (in $\mathbb{Z}$)
does not belong to $\{a(1), \ldots, a(n - 1)\}$. -/
def IsHiccupMiss (j x y z n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) ≠ (hiccupSeq j x y z i : ℤ)

theorem isHiccupHit_def (j x y z n : ℕ) :
    IsHiccupHit j x y z n =
      (2 ≤ n ∧ ∃ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ)) := rfl

theorem isHiccupHit_iff {j x y z n : ℕ} :
    IsHiccupHit j x y z n ↔
      2 ≤ n ∧ ∃ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ) := Iff.rfl

theorem isHiccupMiss_def (j x y z n : ℕ) :
    IsHiccupMiss j x y z n =
      (2 ≤ n ∧ ∀ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) ≠ (hiccupSeq j x y z i : ℤ)) := rfl

theorem isHiccupMiss_iff {j x y z n : ℕ} :
    IsHiccupMiss j x y z n ↔
      2 ≤ n ∧ ∀ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) ≠ (hiccupSeq j x y z i : ℤ) := Iff.rfl

/-- Decidability of `IsHiccupHit` via bounded search over `1, ..., n - 1`. -/
instance instDecidableIsHiccupHit (j x y z n : ℕ) : Decidable (IsHiccupHit j x y z n) :=
  decidable_of_iff
    (2 ≤ n ∧ ((List.range' 1 (n - 1)).any fun i ↦
      decide (((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ))) = true)
    (by
      simp only [List.any_eq_true, List.mem_range'_1, decide_eq_true_eq, IsHiccupHit, Set.mem_Icc]
      exact ⟨fun ⟨hn, i, ⟨h1, h2⟩, heq⟩ ↦ ⟨hn, i, ⟨h1, by omega⟩, heq⟩,
        fun ⟨hn, i, ⟨h1, h2⟩, heq⟩ ↦ ⟨hn, i, ⟨h1, by omega⟩, heq⟩⟩)

/-- Decidability of `IsHiccupMiss` via bounded search over `1, ..., n - 1`. -/
instance instDecidableIsHiccupMiss (j x y z n : ℕ) : Decidable (IsHiccupMiss j x y z n) :=
  decidable_of_iff
    (2 ≤ n ∧ ((List.range' 1 (n - 1)).any fun i ↦
      decide (((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ))) = false)
    (by
      simp only [List.any_eq_false, List.mem_range'_1, decide_eq_true_eq, IsHiccupMiss,
        Set.mem_Icc]
      exact ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun i ⟨h1, h2⟩ ↦ h i ⟨h1, by omega⟩⟩,
        fun ⟨hn, h⟩ ↦ ⟨hn, fun i ⟨h1, h2⟩ ↦ h i ⟨h1, by omega⟩⟩⟩)

/-- For $n \ge 2$, step $n$ of a hiccup sequence is a miss if and only if it is not a hit. -/
theorem isHiccupMiss_iff_not_isHiccupHit {j x y z n : ℕ} (hn : 2 ≤ n) :
    IsHiccupMiss j x y z n ↔ ¬ IsHiccupHit j x y z n := by
  simp [IsHiccupMiss, IsHiccupHit, hn]

/-- For $n \ge 2$, step $n$ of a hiccup sequence is a hit if and only if it is not a miss. -/
theorem isHiccupHit_iff_not_isHiccupMiss {j x y z n : ℕ} (hn : 2 ≤ n) :
    IsHiccupHit j x y z n ↔ ¬ IsHiccupMiss j x y z n := by
  rw [isHiccupMiss_iff_not_isHiccupHit hn, not_not]

/-- At a hit step $n \ge 2$, the $(j, x, y, z)$-hiccup sequence increases by $y$. -/
theorem hiccupSeq_eq_add_of_isHiccupHit {j x y z n : ℕ} (h : IsHiccupHit j x y z n) :
    hiccupSeq j x y z n = hiccupSeq j x y z (n - 1) + y := by
  obtain ⟨hn, i, hi, heq⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [hiccupSeq]
  dsimp only
  have hany : ((List.range' 1 (m + 1)).attach.any fun ⟨k, _⟩ ↦
      decide (((m + 2 : ℕ) : ℤ) - (j : ℤ) = (hiccupSeq j x y z k : ℤ))) = true := by
    simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_range'_1,
      decide_eq_true_eq]
    exact ⟨i, ⟨hi.1, by have := hi.2; omega⟩, heq⟩
  rw [hany]
  simp

/-- At a miss step $n \ge 2$, the $(j, x, y, z)$-hiccup sequence increases by $z$. -/
theorem hiccupSeq_eq_add_of_isHiccupMiss {j x y z n : ℕ} (h : IsHiccupMiss j x y z n) :
    hiccupSeq j x y z n = hiccupSeq j x y z (n - 1) + z := by
  obtain ⟨hn, hmiss⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [hiccupSeq]
  dsimp only
  have hany : ((List.range' 1 (m + 1)).attach.any fun ⟨k, _⟩ ↦
      decide (((m + 2 : ℕ) : ℤ) - (j : ℤ) = (hiccupSeq j x y z k : ℤ))) = false := by
    simp only [List.any_eq_false, List.mem_attach, true_implies, Subtype.forall,
      List.mem_range'_1, decide_eq_true_eq]
    exact fun k hk ↦ hmiss k ⟨hk.1, by omega⟩
  rw [hany]
  simp

/-- Step recurrence for the $(j, x, y, z)$-hiccup sequence for $n \ge 2$ in terms of
`IsHiccupHit`. -/
theorem hiccupSeq_eq_ite_isHiccupHit {j x y z n : ℕ} (hn : 2 ≤ n) :
    hiccupSeq j x y z n = hiccupSeq j x y z (n - 1) + if IsHiccupHit j x y z n then y else z := by
  split_ifs with h
  · exact hiccupSeq_eq_add_of_isHiccupHit h
  · exact hiccupSeq_eq_add_of_isHiccupMiss ((isHiccupMiss_iff_not_isHiccupHit hn).mpr h)

/-- Step recurrence for the $(j, x, y, z)$-hiccup sequence for $n \ge 2$, matching the hit/miss
branching formula $a(n) = a(n - 1) + y$ or $a(n - 1) + z$. -/
theorem hiccupSeq_of_ge_two {j x y z n : ℕ}
    [Decidable (∃ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ))]
    (hn : 2 ≤ n) :
    hiccupSeq j x y z n =
      hiccupSeq j x y z (n - 1) +
        if ∃ i ∈ Set.Icc 1 (n - 1), ((n : ℤ) - (j : ℤ)) = (hiccupSeq j x y z i : ℤ)
        then y else z := by
  rw [hiccupSeq_eq_ite_isHiccupHit hn]
  congr 1
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨hn, h2⟩ h1
  · rfl

/-- Step lower bound for the $(j, x, y, z)$-hiccup sequence for $n \ge 1$. -/
theorem add_min_le_hiccupSeq_succ {j x y z n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq j x y z n + min y z ≤ hiccupSeq j x y z (n + 1) := by
  rw [hiccupSeq_eq_ite_isHiccupHit (by omega : 2 ≤ n + 1), Nat.add_sub_cancel]
  split_ifs <;> omega

/-- Step upper bound for the $(j, x, y, z)$-hiccup sequence for $n \ge 1$. -/
theorem hiccupSeq_succ_le_add_max {j x y z n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq j x y z (n + 1) ≤ hiccupSeq j x y z n + max y z := by
  rw [hiccupSeq_eq_ite_isHiccupHit (by omega : 2 ≤ n + 1), Nat.add_sub_cancel]
  split_ifs <;> omega

/-- Linear lower bound $a(n) \ge x + (n - 1) \min(y, z)$ for $n \ge 1$. -/
theorem le_hiccupSeq {j x y z n : ℕ} (hn : 1 ≤ n) :
    x + (n - 1) * min y z ≤ hiccupSeq j x y z n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := add_min_le_hiccupSeq_succ (j := j) (x := x) (y := y) (z := z) (n := k + 1)
      (by omega)
    calc
      x + (k + 1 + 1 - 1) * min y z = (x + (k + 1 - 1) * min y z) + min y z := by
        simp [Nat.add_mul]; omega
      _ ≤ hiccupSeq j x y z (k + 1) + min y z := Nat.add_le_add_right (ih (by omega)) _
      _ ≤ hiccupSeq j x y z (k + 2) := hstep

/-- Linear upper bound $a(n) \le x + (n - 1) \max(y, z)$ for $n \ge 1$. -/
theorem hiccupSeq_le {j x y z n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq j x y z n ≤ x + (n - 1) * max y z := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hiccupSeq_succ_le_add_max (j := j) (x := x) (y := y) (z := z) (n := k + 1)
      (by omega)
    calc
      hiccupSeq j x y z (k + 2) ≤ hiccupSeq j x y z (k + 1) + max y z := hstep
      _ ≤ (x + (k + 1 - 1) * max y z) + max y z := Nat.add_le_add_right (ih (by omega)) _
      _ = x + (k + 1 + 1 - 1) * max y z := by simp [Nat.add_mul]; omega

/-- When both increments $y$ and $z$ are positive, the $(j, x, y, z)$-hiccup sequence is strictly
increasing on $\{1, 2, \ldots\}$. -/
theorem strictMonoOn_hiccupSeq {j x y z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) :
    StrictMonoOn (hiccupSeq j x y z) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  induction d with
  | zero =>
    have hstep := add_min_le_hiccupSeq_succ (j := j) (x := x) (y := y) (z := z) ha
    rw [show a + (0 + 1) = a + 1 by omega]
    omega
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hstep := add_min_le_hiccupSeq_succ (j := j) (x := x) (y := y) (z := z)
      (n := a + (d + 1)) (by omega)
    rw [show a + (d + 1 + 1) = a + (d + 1) + 1 by omega]
    omega

/-- When both increments $y$ and $z$ are positive, the $(j, x, y, z)$-hiccup sequence is injective
on $\{1, 2, \ldots\}$. -/
theorem injOn_hiccupSeq {j x y z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Set.InjOn (hiccupSeq j x y z) (Set.Ici 1) :=
  (strictMonoOn_hiccupSeq hy hz).injOn

/-- The value set $\mathrm{im}(a) = \{a(n) : n \ge 1\}$ of the $(j, x, y, z)$-hiccup sequence. -/
def hiccupRange (j x y z : ℕ) : Set ℕ :=
  hiccupSeq j x y z '' Set.Ici 1

theorem hiccupRange_def (j x y z : ℕ) :
    hiccupRange j x y z = hiccupSeq j x y z '' Set.Ici 1 := rfl

@[simp, grind =]
theorem mem_hiccupRange_iff {j x y z m : ℕ} :
    m ∈ hiccupRange j x y z ↔ ∃ n, 1 ≤ n ∧ hiccupSeq j x y z n = m := by
  simp [hiccupRange]

/-- Every term $a(n)$ with $n \ge 1$ lies in `hiccupRange`. -/
theorem hiccupSeq_mem_hiccupRange {j x y z n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq j x y z n ∈ hiccupRange j x y z :=
  ⟨n, hn, rfl⟩

/-- The set $\mathbb{N}_{\ge 1} \setminus \mathrm{im}(a)$ of positive integers missing from the
$(j, x, y, z)$-hiccup sequence. -/
def hiccupMissingSet (j x y z : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ∉ hiccupRange j x y z}

theorem hiccupMissingSet_def (j x y z : ℕ) :
    hiccupMissingSet j x y z = {m : ℕ | 1 ≤ m ∧ m ∉ hiccupRange j x y z} := rfl

@[simp, grind =]
theorem mem_hiccupMissingSet_iff {j x y z m : ℕ} :
    m ∈ hiccupMissingSet j x y z ↔ 1 ≤ m ∧ m ∉ hiccupRange j x y z := Iff.rfl

/-- Every positive integer strictly below the initial value $x$ is missing from the
$(j, x, y, z)$-hiccup sequence. -/
theorem mem_hiccupMissingSet_of_lt {j x y z m : ℕ} (hm : 1 ≤ m) (hmx : m < x) :
    m ∈ hiccupMissingSet j x y z := by
  refine ⟨hm, ?_⟩
  rintro ⟨i, hi, rfl⟩
  have hle := le_hiccupSeq (j := j) (x := x) (y := y) (z := z) hi
  omega

/-- For $j = 0$, $x \ge 2$, and positive increments $y, z \ge 1$, step $n \ge 2$ is a hit if and
only if $n$ lies in the range of the sequence. -/
theorem isHiccupHit_zero_iff_mem_hiccupRange {x y z n : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 2 ≤ n) :
    IsHiccupHit 0 x y z n ↔ n ∈ hiccupRange 0 x y z := by
  rw [isHiccupHit_iff, mem_hiccupRange_iff]
  constructor
  · rintro ⟨_, i, hi, heq⟩
    exact ⟨i, hi.1, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    have hle := le_hiccupSeq (j := 0) (x := x) (y := y) (z := z) hi
    have hmul : i - 1 ≤ (i - 1) * min y z := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨hn, i, ⟨hi, by omega⟩, by simp⟩

/-- For $j = 0$, $x \ge 2$, and positive increments $y, z \ge 1$, step $n \ge 2$ is a miss if and
only if $n$ belongs to the missing set. -/
theorem isHiccupMiss_zero_iff_mem_hiccupMissingSet {x y z n : ℕ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 2 ≤ n) :
    IsHiccupMiss 0 x y z n ↔ n ∈ hiccupMissingSet 0 x y z := by
  rw [isHiccupMiss_iff_not_isHiccupHit hn, isHiccupHit_zero_iff_mem_hiccupRange hx hy hz hn,
    mem_hiccupMissingSet_iff]
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

/-- Counting function of positive integers at most $n$ missing from the $(j, x, y, z)$-hiccup
sequence, with value $0$ at $n = 0$. -/
noncomputable def hiccupMissingCount (j x y z n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {m : ℕ | m ∈ hiccupMissingSet j x y z ∧ m ≤ n}

theorem hiccupMissingCount_def (j x y z n : ℕ) :
    hiccupMissingCount j x y z n =
      if n = 0 then 0 else Nat.card {m : ℕ | m ∈ hiccupMissingSet j x y z ∧ m ≤ n} := rfl

@[simp, grind =]
theorem hiccupMissingCount_zero (j x y z : ℕ) : hiccupMissingCount j x y z 0 = 0 := rfl

/-- For every $n \in \mathbb{N}$ (including $n = 0$), `hiccupMissingCount` equals the cardinality of
missing positive integers at most $n$. -/
theorem hiccupMissingCount_eq_natCard (j x y z n : ℕ) :
    hiccupMissingCount j x y z n = Nat.card {m : ℕ | m ∈ hiccupMissingSet j x y z ∧ m ≤ n} := by
  by_cases hn : n = 0
  · subst hn
    have hempty : IsEmpty {m : ℕ | m ∈ hiccupMissingSet j x y z ∧ m ≤ 0} :=
      ⟨fun ⟨m, hm1, hm2⟩ ↦ by have := hm1.1; omega⟩
    exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm
  · simp [hiccupMissingCount, hn]

/-- Representation of `hiccupMissingCount` as the cardinality of the filtered interval
`Finset.Icc 1 n`. -/
theorem hiccupMissingCount_eq_card_filter (j x y z n : ℕ)
    [DecidablePred (· ∈ hiccupMissingSet j x y z)] :
    hiccupMissingCount j x y z n =
      ((Finset.Icc 1 n).filter (· ∈ hiccupMissingSet j x y z)).card := by
  rw [hiccupMissingCount_eq_natCard]
  let s := (Finset.Icc 1 n).filter (· ∈ hiccupMissingSet j x y z)
  have heq : {m : ℕ | m ∈ hiccupMissingSet j x y z ∧ m ≤ n} ≃ {m // m ∈ s} :=
    Equiv.subtypeEquivRight fun m ↦ by
      change (m ∈ hiccupMissingSet j x y z ∧ m ≤ n) ↔ m ∈ s
      simp only [s, Finset.mem_filter, Finset.mem_Icc, mem_hiccupMissingSet_iff]
      tauto
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Representation of `hiccupMissingCount` via `Nat.count`. -/
theorem hiccupMissingCount_eq_count (j x y z n : ℕ)
    [DecidablePred (· ∈ hiccupMissingSet j x y z)] :
    hiccupMissingCount j x y z n = Nat.count (· ∈ hiccupMissingSet j x y z) (n + 1) := by
  rw [hiccupMissingCount_eq_card_filter, Nat.count_eq_card_filter_range]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, mem_hiccupMissingSet_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, by omega⟩, h2, h3⟩⟩

/-- The number of missing positive integers up to $n$ is at most $n$. -/
theorem hiccupMissingCount_le (j x y z n : ℕ) : hiccupMissingCount j x y z n ≤ n := by
  classical
  rw [hiccupMissingCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `hiccupMissingCount` is monotone in $n$. -/
theorem monotone_hiccupMissingCount (j x y z : ℕ) : Monotone (hiccupMissingCount j x y z) := by
  classical
  intro a b hab
  simp only [hiccupMissingCount_eq_count]
  exact Nat.count_monotone _ (Nat.add_le_add_right hab 1)

/-- One-step recurrence for `hiccupMissingCount`. -/
theorem hiccupMissingCount_succ (j x y z n : ℕ)
    [Decidable ((n + 1) ∈ hiccupMissingSet j x y z)] :
    hiccupMissingCount j x y z (n + 1) =
      hiccupMissingCount j x y z n + if n + 1 ∈ hiccupMissingSet j x y z then 1 else 0 := by
  classical
  simp only [hiccupMissingCount_eq_count, Nat.count_succ]
  congr 1
  split_ifs <;> rfl

/-- When $n + 1$ is missing, `hiccupMissingCount` increases by $1$ from $n$ to $n + 1$. -/
theorem hiccupMissingCount_succ_of_mem {j x y z n : ℕ}
    (h : n + 1 ∈ hiccupMissingSet j x y z) :
    hiccupMissingCount j x y z (n + 1) = hiccupMissingCount j x y z n + 1 := by
  classical
  simp [hiccupMissingCount_succ, h]

/-- When $n + 1$ is not missing, `hiccupMissingCount` is unchanged from $n$ to $n + 1$. -/
theorem hiccupMissingCount_succ_of_notMem {j x y z n : ℕ}
    (h : n + 1 ∉ hiccupMissingSet j x y z) :
    hiccupMissingCount j x y z (n + 1) = hiccupMissingCount j x y z n := by
  classical
  simp [hiccupMissingCount_succ, h]

/-- For every $n < x$, all positive integers up to $n$ are missing, so `hiccupMissingCount` equals
$n$. -/
theorem hiccupMissingCount_of_lt {j x y z n : ℕ} (hn : n < x) :
    hiccupMissingCount j x y z n = n := by
  classical
  rw [hiccupMissingCount_eq_card_filter]
  have hfilt : (Finset.Icc 1 n).filter (· ∈ hiccupMissingSet j x y z) = Finset.Icc 1 n := by
    rw [Finset.filter_eq_self]
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact mem_hiccupMissingSet_of_lt hm.1 (by omega)
  rw [hfilt]
  simp

/-- When $x \ge 2$ and $n \ge 1$, the integer $1$ is missing, so `hiccupMissingCount` is at least
$1$. -/
theorem one_le_hiccupMissingCount {j x y z n : ℕ} (hx : 2 ≤ x) (hn : 1 ≤ n) :
    1 ≤ hiccupMissingCount j x y z n := by
  calc
    1 = hiccupMissingCount j x y z 1 := (hiccupMissingCount_of_lt hx).symm
    _ ≤ hiccupMissingCount j x y z n := monotone_hiccupMissingCount j x y z hn

/-- For any strictly increasing hiccup sequence starting at $x \ge 1$ ($y, z \ge 1$) and any
$n \ge 1$, the first $n$ positive values together with the missing positive integers up to $a(n)$
partition $\{1, \ldots, a(n)\}$. -/
theorem hiccupSeq_eq_add_hiccupMissingCount_hiccupSeq {j x y z n : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hn : 1 ≤ n) :
    hiccupSeq j x y z n = n + hiccupMissingCount j x y z (hiccupSeq j x y z n) := by
  classical
  set N := hiccupSeq j x y z n
  rw [hiccupMissingCount_eq_card_filter]
  let A := (Finset.Icc 1 n).image (hiccupSeq j x y z)
  let B := (Finset.Icc 1 N).filter (· ∈ hiccupMissingSet j x y z)
  have hcardA : A.card = n := by
    rw [Finset.card_image_of_injOn]
    · simp
    · exact (injOn_hiccupSeq hy hz).mono fun i hi ↦ by
        rw [Finset.coe_Icc, Set.mem_Icc] at hi; exact hi.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    rw [Finset.mem_image] at hmA
    rcases hmA with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_filter, mem_hiccupMissingSet_iff] at hmB
    exact hmB.2.2 (hiccupSeq_mem_hiccupRange hi.1)
  have hunion : A ∪ B = Finset.Icc 1 N := by
    ext m
    simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter,
      mem_hiccupMissingSet_iff, mem_hiccupRange_iff]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨⟨hm1, hm2⟩, _⟩)
      · refine ⟨?_, (strictMonoOn_hiccupSeq hy hz).monotoneOn hi1 hn hi2⟩
        have := le_hiccupSeq (j := j) (x := x) (y := y) (z := z) hi1
        omega
      · exact ⟨hm1, hm2⟩
    · rintro ⟨hm1, hm2⟩
      by_cases hmem : ∃ i, 1 ≤ i ∧ hiccupSeq j x y z i = m
      · rcases hmem with ⟨i, hi1, rfl⟩
        left
        refine ⟨i, ⟨hi1, ?_⟩, rfl⟩
        by_contra! hlt
        exact absurd (strictMonoOn_hiccupSeq (j := j) (x := x) hy hz hn hi1 hlt) (by omega)
      · exact Or.inr ⟨⟨hm1, hm2⟩, hm1, hmem⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Nat.card_Icc, hcardA] at hsum
  change N + 1 - 1 = n + ((Finset.Icc 1 N).filter (· ∈ hiccupMissingSet j x y z)).card at hsum
  omega

/-- Increment-summing formula for any $(0, x, 1, k + 1)$-hiccup sequence with $x \ge 2$,
$k \ge 1$, and $n \ge 1$. -/
theorem hiccupSeq_zero_one_succ_eq {x k n : ℕ} (hx : 2 ≤ x) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    hiccupSeq 0 x 1 (k + 1) n =
      n + x - 1 + k * (hiccupMissingCount 0 x 1 (k + 1) n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    rw [hiccupSeq_one, hiccupMissingCount_of_lt hx]
    omega
  | succ m ih =>
    have hih := ih (by omega)
    have hcnt1 := one_le_hiccupMissingCount (j := 0) (x := x) (y := 1) (z := k + 1) hx
      (n := m + 1) (by omega)
    by_cases hmem : m + 2 ∈ hiccupMissingSet 0 x 1 (k + 1)
    · have hmiss : IsHiccupMiss 0 x 1 (k + 1) (m + 2) :=
        (isHiccupMiss_zero_iff_mem_hiccupMissingSet hx le_rfl (by omega) (by omega)).mpr hmem
      have hstep := hiccupSeq_eq_add_of_isHiccupMiss hmiss
      change hiccupSeq 0 x 1 (k + 1) (m + 2) = hiccupSeq 0 x 1 (k + 1) (m + 1) + (k + 1) at hstep
      rw [hstep, hih, hiccupMissingCount_succ_of_mem hmem]
      have hmul : k * (hiccupMissingCount 0 x 1 (k + 1) (m + 1) + 1 - 1) =
          k * (hiccupMissingCount 0 x 1 (k + 1) (m + 1) - 1) + k := by
        rw [show hiccupMissingCount 0 x 1 (k + 1) (m + 1) + 1 - 1 =
          (hiccupMissingCount 0 x 1 (k + 1) (m + 1) - 1) + 1 by omega, Nat.mul_add, mul_one]
      omega
    · have hhit : IsHiccupHit 0 x 1 (k + 1) (m + 2) := by
        rw [isHiccupHit_iff_not_isHiccupMiss (by omega),
          isHiccupMiss_zero_iff_mem_hiccupMissingSet hx le_rfl (by omega) (by omega)]
        exact hmem
      have hstep := hiccupSeq_eq_add_of_isHiccupHit hhit
      change hiccupSeq 0 x 1 (k + 1) (m + 2) = hiccupSeq 0 x 1 (k + 1) (m + 1) + 1 at hstep
      rw [hstep, hih, hiccupMissingCount_succ_of_notMem hmem]
      omega

/-! #### Degenerate initial values `x = 1` and `x = 2` -/

/-- For $x = 1$, the $(0, 1, 1, 2)$-hiccup sequence satisfies $a(n) = n + 1$ for every $n \ge 2$. -/
theorem hiccupSeq_zero_one_one_two_eq {n : ℕ} (hn : 2 ≤ n) :
    hiccupSeq 0 1 1 2 n = n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => simp [hiccupSeq]
  | succ k ih =>
    have hhit : IsHiccupHit 0 1 1 2 (k + 3) :=
      ⟨by omega, k + 2, ⟨by omega, by omega⟩, by rw [ih (by omega)]; omega⟩
    have hstep := hiccupSeq_eq_add_of_isHiccupHit hhit
    change hiccupSeq 0 1 1 2 (k + 3) = hiccupSeq 0 1 1 2 (k + 2) + 1 at hstep
    rw [hstep, ih (by omega)]

/-- The only positive integer missing from the $(0, 1, 1, 2)$-hiccup sequence is $2$. -/
theorem hiccupMissingSet_zero_one_one_two : hiccupMissingSet 0 1 1 2 = {2} := by
  ext m
  simp only [mem_hiccupMissingSet_iff, mem_hiccupRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm1, hnot⟩
    by_cases hm2 : m = 1
    · exact absurd ⟨1, le_rfl, by simp [hm2]⟩ hnot
    · by_cases hm3 : m = 2
      · exact hm3
      · exact absurd ⟨m - 1, by omega, by rw [hiccupSeq_zero_one_one_two_eq (by omega)]; omega⟩ hnot
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rintro ⟨n, hn, heq⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp at heq
    · rw [hiccupSeq_zero_one_one_two_eq hn2] at heq; omega

/-- For $x = 2$, the $(0, 2, 1, 2)$-hiccup sequence satisfies $a(n) = n + 1$ for every $n \ge 1$. -/
theorem hiccupSeq_zero_two_one_two_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    hiccupSeq 0 2 1 2 n = n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hhit : IsHiccupHit 0 2 1 2 (k + 2) :=
      ⟨by omega, k + 1, ⟨by omega, by omega⟩, by rw [ih (by omega)]; omega⟩
    have hstep := hiccupSeq_eq_add_of_isHiccupHit hhit
    change hiccupSeq 0 2 1 2 (k + 2) = hiccupSeq 0 2 1 2 (k + 1) + 1 at hstep
    rw [hstep, ih (by omega)]

/-- For $x = 2$, the $(0, 2, 1, 2)$-hiccup sequence satisfies $a(n) = n + 1$ for every $n \ge 2$. -/
theorem hiccupSeq_zero_two_one_two_eq {n : ℕ} (hn : 2 ≤ n) :
    hiccupSeq 0 2 1 2 n = n + 1 :=
  hiccupSeq_zero_two_one_two_of_one_le (by omega)

/-- The only positive integer missing from the $(0, 2, 1, 2)$-hiccup sequence is $1$. -/
theorem hiccupMissingSet_zero_two_one_two : hiccupMissingSet 0 2 1 2 = {1} := by
  ext m
  simp only [mem_hiccupMissingSet_iff, mem_hiccupRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm1, hnot⟩
    by_contra hm2
    exact hnot ⟨m - 1, by omega, by rw [hiccupSeq_zero_two_one_two_of_one_le (by omega)]; omega⟩
  · rintro rfl
    refine ⟨le_rfl, fun ⟨n, hn, heq⟩ ↦ ?_⟩
    rw [hiccupSeq_zero_two_one_two_of_one_le hn] at heq
    omega

/-! #### Standard `(0, q + 2, 1, 2)`-hiccup family (`a_q`, `c_q`, `C_q`) -/

/-- The standard $(0, q + 2, 1, 2)$-hiccup sequence $a_q$. -/
def stdHiccupSeq (q n : ℕ) : ℕ :=
  hiccupSeq 0 (q + 2) 1 2 n

theorem stdHiccupSeq_def (q n : ℕ) : stdHiccupSeq q n = hiccupSeq 0 (q + 2) 1 2 n := rfl

@[simp, grind =]
theorem stdHiccupSeq_zero (q : ℕ) : stdHiccupSeq q 0 = 0 := hiccupSeq_zero 0 (q + 2) 1 2

@[simp, grind =]
theorem stdHiccupSeq_one (q : ℕ) : stdHiccupSeq q 1 = q + 2 := hiccupSeq_one 0 (q + 2) 1 2

/-- The standard hiccup sequence $a_q$ is strictly increasing on $\{1, 2, \ldots\}$. -/
theorem strictMonoOn_stdHiccupSeq (q : ℕ) : StrictMonoOn (stdHiccupSeq q) (Set.Ici 1) :=
  strictMonoOn_hiccupSeq le_rfl (by omega)

/-- The standard hiccup sequence $a_q$ is injective on $\{1, 2, \ldots\}$. -/
theorem injOn_stdHiccupSeq (q : ℕ) : Set.InjOn (stdHiccupSeq q) (Set.Ici 1) :=
  (strictMonoOn_stdHiccupSeq q).injOn

/-- For $n \ge 1$, $a_q(n) \ge n + q + 1$. -/
theorem le_stdHiccupSeq {q n : ℕ} (hn : 1 ≤ n) : n + q + 1 ≤ stdHiccupSeq q n := by
  have h := le_hiccupSeq (j := 0) (x := q + 2) (y := 1) (z := 2) hn
  rw [show min 1 2 = 1 by decide, mul_one] at h
  rw [stdHiccupSeq]
  omega

/-- For $n \ge 1$, $a_q(n) \ge 1$. -/
theorem one_le_stdHiccupSeq {q n : ℕ} (hn : 1 ≤ n) : 1 ≤ stdHiccupSeq q n := by
  have := le_stdHiccupSeq (q := q) hn
  omega

/-- For $n \ge 2$, step $n$ of $a_q$ is a hit if and only if $n$ lies in the range of $a_q$. -/
theorem isHiccupHit_stdHiccupSeq_iff {q n : ℕ} (hn : 2 ≤ n) :
    IsHiccupHit 0 (q + 2) 1 2 n ↔ n ∈ hiccupRange 0 (q + 2) 1 2 :=
  isHiccupHit_zero_iff_mem_hiccupRange (by omega) le_rfl (by omega) hn

/-- For $n \ge 2$, step $n$ of $a_q$ is a miss if and only if $n$ lies in the complement of
$a_q$. -/
theorem isHiccupMiss_stdHiccupSeq_iff {q n : ℕ} (hn : 2 ≤ n) :
    IsHiccupMiss 0 (q + 2) 1 2 n ↔ n ∈ hiccupMissingSet 0 (q + 2) 1 2 :=
  isHiccupMiss_zero_iff_mem_hiccupMissingSet (by omega) le_rfl (by omega) hn

/-- When $n + 1$ ($n \ge 1$) lies in the complement of $a_q$, the sequence jumps by $2$:
$a_q(n + 1) = a_q(n) + 2$. -/
theorem stdHiccupSeq_succ_eq_of_mem_missingSet {q n : ℕ} (hn : 1 ≤ n)
    (hm : n + 1 ∈ hiccupMissingSet 0 (q + 2) 1 2) :
    stdHiccupSeq q (n + 1) = stdHiccupSeq q n + 2 := by
  have hmiss : IsHiccupMiss 0 (q + 2) 1 2 (n + 1) :=
    (isHiccupMiss_stdHiccupSeq_iff (by omega)).mpr hm
  simpa [stdHiccupSeq] using hiccupSeq_eq_add_of_isHiccupMiss hmiss

/-- When $n + 1$ ($n \ge 1$) does not lie in the complement of $a_q$, the sequence increases by $1$:
$a_q(n + 1) = a_q(n) + 1$. -/
theorem stdHiccupSeq_succ_eq_of_notMem_missingSet {q n : ℕ} (hn : 1 ≤ n)
    (hm : n + 1 ∉ hiccupMissingSet 0 (q + 2) 1 2) :
    stdHiccupSeq q (n + 1) = stdHiccupSeq q n + 1 := by
  have hhit : IsHiccupHit 0 (q + 2) 1 2 (n + 1) := by
    rw [isHiccupHit_iff_not_isHiccupMiss (by omega), isHiccupMiss_stdHiccupSeq_iff (by omega)]
    exact hm
  simpa [stdHiccupSeq] using hiccupSeq_eq_add_of_isHiccupHit hhit

/-- Every step of $a_q$ from $n \ge 1$ to $n + 1$ adds at most $2$. -/
theorem stdHiccupSeq_succ_le {q n : ℕ} (hn : 1 ≤ n) :
    stdHiccupSeq q (n + 1) ≤ stdHiccupSeq q n + 2 := by
  simpa [stdHiccupSeq] using hiccupSeq_succ_le_add_max (j := 0) (x := q + 2) (y := 1) (z := 2) hn

/-- The $1$-indexed increasing enumeration $c_q$ of positive integers missing from $a_q$ (mapping
$0 \mapsto 0$). -/
noncomputable def hiccupCompl (q j : ℕ) : ℕ :=
  if j = 0 then 0 else Nat.nth (fun m ↦ m ∈ hiccupMissingSet 0 (q + 2) 1 2) (j - 1)

theorem hiccupCompl_def (q j : ℕ) :
    hiccupCompl q j =
      if j = 0 then 0 else Nat.nth (fun m ↦ m ∈ hiccupMissingSet 0 (q + 2) 1 2) (j - 1) := rfl

@[simp, grind =]
theorem hiccupCompl_zero (q : ℕ) : hiccupCompl q 0 = 0 := rfl

/-- The counting function $C_q(n) = \#\{j \ge 1 : c_q(j) \le n\}$, with $C_q(0) = 0$. -/
noncomputable def hiccupComplCount (q n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {j : ℕ | 1 ≤ j ∧ hiccupCompl q j ≤ n}

theorem hiccupComplCount_def (q n : ℕ) :
    hiccupComplCount q n =
      if n = 0 then 0 else Nat.card {j : ℕ | 1 ≤ j ∧ hiccupCompl q j ≤ n} := rfl

@[simp, grind =]
theorem hiccupComplCount_zero (q : ℕ) : hiccupComplCount q 0 = 0 := rfl

/-- Verification of the first ten terms of the $(0, 4, 1, 2)$-hiccup sequence $a_2$. -/
theorem map_stdHiccupSeq_two_ten :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (stdHiccupSeq 2) =
      [4, 6, 8, 9, 11, 12, 14, 15, 16, 18] := by
  simp [stdHiccupSeq, hiccupSeq, List.range']

/-- Verification of the first eight terms of $a_1$ ($x = 3$). -/
theorem map_stdHiccupSeq_one_eight :
    [1, 2, 3, 4, 5, 6, 7, 8].map (stdHiccupSeq 1) = [3, 5, 6, 8, 9, 10, 12, 13] := by
  simp [stdHiccupSeq, hiccupSeq, List.range']

/-- Verification of the first eight terms of $a_2$ ($x = 4$). -/
theorem map_stdHiccupSeq_two_eight :
    [1, 2, 3, 4, 5, 6, 7, 8].map (stdHiccupSeq 2) = [4, 6, 8, 9, 11, 12, 14, 15] := by
  simp [stdHiccupSeq, hiccupSeq, List.range']

/-- Verification of the first eight terms of $a_3$ ($x = 5$). -/
theorem map_stdHiccupSeq_three_eight :
    [1, 2, 3, 4, 5, 6, 7, 8].map (stdHiccupSeq 3) = [5, 7, 9, 11, 12, 14, 15, 17] := by
  simp [stdHiccupSeq, hiccupSeq, List.range']

/-- Verification of the first eight terms of $a_4$ ($x = 6$). -/
theorem map_stdHiccupSeq_four_eight :
    [1, 2, 3, 4, 5, 6, 7, 8].map (stdHiccupSeq 4) = [6, 8, 10, 12, 14, 15, 17, 18] := by
  simp [stdHiccupSeq, hiccupSeq, List.range']

/-! ### Section 2.0: Complements, Recurrences, and Gaps -/

/-- At any missing index $m \ge 2$ of $a_q$, the integer $a_q(m) - 1 = a_q(m - 1) + 1$ skipped by
the jump of size $2$ is also missing from $a_q$. -/
private lemma skipped_mem_stdHiccupMissingSet {q m : ℕ} (hm2 : 2 ≤ m)
    (hm : m ∈ hiccupMissingSet 0 (q + 2) 1 2) :
    stdHiccupSeq q m - 1 ∈ hiccupMissingSet 0 (q + 2) 1 2 := by
  have hstep : stdHiccupSeq q m = stdHiccupSeq q (m - 1) + 2 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using
      stdHiccupSeq_succ_eq_of_mem_missingSet (q := q) (n := m - 1) (by omega)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm)
  have hge : m + q + 1 ≤ stdHiccupSeq q m := le_stdHiccupSeq (by omega)
  refine ⟨by omega, ?_⟩
  rw [mem_hiccupRange_iff]
  rintro ⟨i, hi, heq⟩
  rw [← stdHiccupSeq_def] at heq
  rcases le_or_gt i (m - 1) with hle | hgt
  · have hmono : stdHiccupSeq q i ≤ stdHiccupSeq q (m - 1) :=
      (strictMonoOn_stdHiccupSeq q).monotoneOn hi (show 1 ≤ m - 1 by omega) hle
    rw [heq, hstep] at hmono
    omega
  · have hmono : stdHiccupSeq q m ≤ stdHiccupSeq q i :=
      (strictMonoOn_stdHiccupSeq q).monotoneOn (show 1 ≤ m by omega) hi (by omega : m ≤ i)
    rw [heq, hstep] at hmono
    omega

/-- For every integer $q \ge 1$, the $(0, q + 2, 1, 2)$-hiccup sequence $a_q$ has an infinite
complement in $\mathbb{N}_{\ge 1}$. -/
theorem infinite_stdHiccupMissingSet {q : ℕ} (hq : 1 ≤ q) :
    (hiccupMissingSet 0 (q + 2) 1 2).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  induction N with
  | zero => exact ⟨2, mem_hiccupMissingSet_of_lt (by omega) (by omega), by omega⟩
  | succ N ih =>
    rcases ih with ⟨m, hm, hmN⟩
    rcases le_or_gt 2 m with hm2 | hm2
    · refine ⟨stdHiccupSeq q m - 1, skipped_mem_stdHiccupMissingSet hm2 hm, ?_⟩
      have hge := le_stdHiccupSeq (q := q) (n := m) (by omega)
      omega
    · exact ⟨2, mem_hiccupMissingSet_of_lt (by omega) (by omega), by have := hm.1; omega⟩

/-- For $q \ge 1$ and $j \ge 1$, the $j$-th complement element $c_q(j)$ lies in the missing set of
$a_q$. -/
theorem hiccupCompl_mem_missingSet {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCompl q j ∈ hiccupMissingSet 0 (q + 2) 1 2 := by
  have hj0 : j ≠ 0 := by omega
  simp only [hiccupCompl, hj0, ↓reduceIte]
  exact Nat.nth_mem_of_infinite (infinite_stdHiccupMissingSet hq) (j - 1)

/-- For $q \ge 1$ and $j \ge 1$, $c_q(j) \ge 1$. -/
theorem one_le_hiccupCompl {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) : 1 ≤ hiccupCompl q j :=
  (hiccupCompl_mem_missingSet hq hj).1

/-- For $q \ge 1$, `hiccupCompl q` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_hiccupCompl {q : ℕ} (hq : 1 ≤ q) : StrictMono (hiccupCompl q) := by
  have hinf := infinite_stdHiccupMissingSet hq
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [hiccupCompl_zero]
    exact one_le_hiccupCompl hq (by omega)
  · have hb0 : b ≠ 0 := by omega
    simp only [hiccupCompl, ha0, hb0, ↓reduceIte]
    exact (Nat.nth_lt_nth hinf).mpr (by omega)

/-- For $q \ge 1$, `hiccupCompl q` is strictly increasing on $\{1, 2, \ldots\}$. -/
theorem strictMonoOn_hiccupCompl {q : ℕ} (hq : 1 ≤ q) :
    StrictMonoOn (hiccupCompl q) (Set.Ici 1) :=
  (strictMono_hiccupCompl hq).strictMonoOn _

/-- For $q \ge 1$, the image of $\{1, 2, \ldots\}$ under $c_q$ is the missing set of $a_q$. -/
theorem image_hiccupCompl_Ici_one {q : ℕ} (hq : 1 ≤ q) :
    hiccupCompl q '' Set.Ici 1 = hiccupMissingSet 0 (q + 2) 1 2 := by
  have hinf := infinite_stdHiccupMissingSet hq
  ext m
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hiccupCompl_mem_missingSet hq hj
  · intro hm
    have hrange := Nat.range_nth_of_infinite (p := fun k ↦ k ∈ hiccupMissingSet 0 (q + 2) 1 2) hinf
    have hm_range : m ∈ Set.range (Nat.nth (fun k ↦ k ∈ hiccupMissingSet 0 (q + 2) 1 2)) := by
      rwa [hrange]
    rcases hm_range with ⟨k, rfl⟩
    exact ⟨k + 1, by omega, by simp [hiccupCompl]⟩

/-- For $1 \le j \le q + 1$, the $j$-th missing positive integer of $a_q$ is $j$ itself. -/
theorem hiccupCompl_of_le {q j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q + 1) : hiccupCompl q j = j := by
  classical
  let p : ℕ → Prop := fun m ↦ m ∈ hiccupMissingSet 0 (q + 2) 1 2
  have hj0 : j ≠ 0 := by omega
  simp only [hiccupCompl, hj0, ↓reduceIte]
  have hpj : p j := mem_hiccupMissingSet_of_lt hj (by omega)
  have hcnt : Nat.count p j = j - 1 := by
    have h1 := hiccupMissingCount_of_lt (j := 0) (x := q + 2) (y := 1) (z := 2) (n := j - 1)
      (by omega)
    rw [hiccupMissingCount_eq_count, Nat.sub_add_cancel hj] at h1
    exact h1
  rw [← hcnt, Nat.nth_count hpj]

@[simp, grind =]
theorem hiccupCompl_one (q : ℕ) : hiccupCompl q 1 = 1 :=
  hiccupCompl_of_le le_rfl (by omega)

/-- For $q \ge 1$ and every $n \in \mathbb{N}$, `hiccupComplCount q n` equals the cardinality of
$\{j \ge 1 : c_q(j) \le n\}$. -/
theorem hiccupComplCount_eq_natCard {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    hiccupComplCount q n = Nat.card {j : ℕ | 1 ≤ j ∧ hiccupCompl q j ≤ n} := by
  by_cases hn : n = 0
  · subst hn
    have hempty : IsEmpty {j : ℕ | 1 ≤ j ∧ hiccupCompl q j ≤ 0} :=
      ⟨fun ⟨j, hj1, hj2⟩ ↦ by have := one_le_hiccupCompl hq hj1; omega⟩
    exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm
  · simp [hiccupComplCount, hn]

/-- For $q \ge 1$, the complement counting function $C_q(n)$ equals the general missing-integer
count `hiccupMissingCount 0 (q + 2) 1 2 n`. -/
theorem hiccupComplCount_eq_missingCount {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    hiccupComplCount q n = hiccupMissingCount 0 (q + 2) 1 2 n := by
  rw [hiccupComplCount_eq_natCard hq, hiccupMissingCount_eq_natCard]
  refine Nat.card_congr <| Equiv.ofBijective
    (fun x : {j : ℕ | 1 ≤ j ∧ hiccupCompl q j ≤ n} ↦
      (⟨hiccupCompl q x.1, hiccupCompl_mem_missingSet hq x.2.1, x.2.2⟩ :
        {m : ℕ | m ∈ hiccupMissingSet 0 (q + 2) 1 2 ∧ m ≤ n}))
    ⟨fun x y hxy ↦ Subtype.ext ((strictMono_hiccupCompl hq).injective (congrArg Subtype.val hxy)),
      fun ⟨m, hm, hmn⟩ ↦ ?_⟩
  have hm_img : m ∈ hiccupCompl q '' Set.Ici 1 := by rwa [image_hiccupCompl_Ici_one hq]
  rcases hm_img with ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj, hmn⟩, rfl⟩

/-- Galois connection bridge between $c_q$ and $C_q$: for $q \ge 1$ and $j \ge 1$,
$j \le C_q(n) \iff c_q(j) \le n$. -/
theorem le_hiccupComplCount_iff {q j n : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    j ≤ hiccupComplCount q n ↔ hiccupCompl q j ≤ n := by
  classical
  let p : ℕ → Prop := (· ∈ hiccupMissingSet 0 (q + 2) 1 2)
  have hinf : (Set.ofPred p).Infinite := infinite_stdHiccupMissingSet hq
  rw [hiccupComplCount_eq_missingCount hq, hiccupMissingCount_eq_count]
  have hj0 : j ≠ 0 := by omega
  simp only [hiccupCompl, hj0, ↓reduceIte]
  have hlt := Nat.lt_nth_iff_count_lt hinf (a := j - 1) (b := n + 1)
  change j ≤ Nat.count p (n + 1) ↔ Nat.nth p (j - 1) ≤ n
  omega

/-- Strict Galois bridge between $C_q$ and $c_q$: for $q \ge 1$ and $j \ge 1$,
$C_q(n) < j \iff n < c_q(j)$. -/
theorem hiccupComplCount_lt_iff {q j n : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupComplCount q n < j ↔ n < hiccupCompl q j := by
  rw [← not_le, le_hiccupComplCount_iff hq hj, not_le]

/-- Evaluating $C_q$ at the $j$-th missing integer $c_q(j)$ ($q, j \ge 1$) recovers its rank $j$. -/
theorem hiccupComplCount_hiccupCompl {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupComplCount q (hiccupCompl q j) = j := by
  apply le_antisymm
  · rw [← Nat.lt_add_one_iff, hiccupComplCount_lt_iff hq (by omega)]
    exact strictMono_hiccupCompl hq (by omega)
  · exact (le_hiccupComplCount_iff hq hj).mpr le_rfl

/-- For $q \ge 1$ and $n \le q + 1$, every positive integer up to $n$ is missing from $a_q$, so
$C_q(n) = n$. -/
theorem hiccupComplCount_of_le {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ q + 1) :
    hiccupComplCount q n = n := by
  rw [hiccupComplCount_eq_missingCount hq]
  exact hiccupMissingCount_of_lt (by omega)

/-- For $q \ge 1$ and $n \ge 1$, $C_q(n) \ge 1$. -/
theorem one_le_hiccupComplCount {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ hiccupComplCount q n := by
  rw [le_hiccupComplCount_iff hq le_rfl, hiccupCompl_one]
  exact hn

private lemma hiccupComplCount_zero_left (n : ℕ) : hiccupComplCount 0 n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hiccupComplCount, hn, ↓reduceIte]
    have hinf : ({j : ℕ | 1 ≤ j ∧ hiccupCompl 0 j ≤ n} : Set ℕ).Infinite := by
      refine Set.infinite_of_forall_exists_gt fun N ↦ ⟨N + 2, ⟨by omega, ?_⟩, by omega⟩
      let p : ℕ → Prop := fun m ↦ m ∈ hiccupMissingSet 0 2 1 2
      have hfin : (Set.ofPred p).Finite := by
        change (hiccupMissingSet 0 2 1 2).Finite
        rw [hiccupMissingSet_zero_two_one_two]
        exact Set.finite_singleton 1
      have hcard : hfin.toFinset.card = 1 := by
        have hto : hfin.toFinset = {1} := by
          ext x
          simp [p, hiccupMissingSet_zero_two_one_two]
        simp [hto]
      have hN2 : N + 2 ≠ 0 := by omega
      simp only [hiccupCompl, hN2, ↓reduceIte]
      change Nat.nth p (N + 1) ≤ n
      rw [Nat.nth_of_card_le hfin (by rw [hcard]; omega)]
      omega
    exact Nat.card_eq_zero.mpr (Or.inr hinf.to_subtype)

/-- For every $q$ and $n$, $C_q(n) \le n$. -/
theorem hiccupComplCount_le_self (q n : ℕ) : hiccupComplCount q n ≤ n := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hiccupComplCount_zero_left]
  · rw [hiccupComplCount_eq_missingCount (by omega)]
    exact hiccupMissingCount_le 0 (q + 2) 1 2 n

/-- For every $q$, `hiccupComplCount q` is monotone. -/
theorem monotone_hiccupComplCount (q : ℕ) : Monotone (hiccupComplCount q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · intro a b _; simp [hiccupComplCount_zero_left]
  · intro a b hab
    simp only [hiccupComplCount_eq_missingCount (by omega : 1 ≤ q)]
    exact monotone_hiccupMissingCount 0 (q + 2) 1 2 hab

/-- Fundamental relation between the $(0, q + 2, 1, 2)$-hiccup sequence and its complement counting
function: for $q, n \ge 1$, $a_q(n) = n + q + C_q(n)$. -/
theorem stdHiccupSeq_eq_add_hiccupComplCount {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    stdHiccupSeq q n = n + q + hiccupComplCount q n := by
  have hgen : hiccupSeq 0 (q + 2) 1 2 n =
      n + (q + 2) - 1 + 1 * (hiccupMissingCount 0 (q + 2) 1 2 n - 1) :=
    hiccupSeq_zero_one_succ_eq (x := q + 2) (k := 1) (n := n) (by omega) le_rfl hn
  have h1 := one_le_hiccupMissingCount (j := 0) (x := q + 2) (y := 1) (z := 2) (by omega) hn
  rw [stdHiccupSeq, hgen, hiccupComplCount_eq_missingCount hq]
  omega

/-- Complement-count invariant along $a_q$: for $q, n \ge 1$, $C_q(a_q(n)) = C_q(n) + q$. -/
theorem hiccupComplCount_stdHiccupSeq {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupComplCount q (stdHiccupSeq q n) = hiccupComplCount q n + q := by
  have hpart := hiccupSeq_eq_add_hiccupMissingCount_hiccupSeq (j := 0) (x := q + 2) (y := 1)
    (z := 2) (by omega) le_rfl (by omega) hn
  rw [← stdHiccupSeq_def, ← hiccupComplCount_eq_missingCount hq] at hpart
  have haC := stdHiccupSeq_eq_add_hiccupComplCount hq hn
  omega

/-- Shift recurrence for the complement enumeration $c_q$: for $q, j \ge 1$,
$c_q(j + q) = c_q(j) + j + q - 1$. -/
theorem hiccupCompl_add_eq {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCompl q (j + q) = hiccupCompl q j + j + q - 1 := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [hiccupCompl_one, hiccupCompl_of_le (by omega) (by omega)]; omega
  · set m := hiccupCompl q j
    have hm_mem : m ∈ hiccupMissingSet 0 (q + 2) 1 2 := hiccupCompl_mem_missingSet hq hj
    have hm2 : 2 ≤ m := by
      have hlt := strictMono_hiccupCompl hq hj2
      rw [hiccupCompl_one] at hlt; omega
    have hCm : hiccupComplCount q m = j := hiccupComplCount_hiccupCompl hq hj
    have ham : stdHiccupSeq q m = m + q + j := by
      rw [stdHiccupSeq_eq_add_hiccupComplCount hq (by omega), hCm]
    set k := stdHiccupSeq q m - 1
    have hk_eq : k = m + j + q - 1 := by omega
    have hk1 : k + 1 = stdHiccupSeq q m := by omega
    have hk_mem : k ∈ hiccupMissingSet 0 (q + 2) 1 2 := skipped_mem_stdHiccupMissingSet hm2 hm_mem
    have hk1_notMem : k + 1 ∉ hiccupMissingSet 0 (q + 2) 1 2 := by
      rw [hk1, mem_hiccupMissingSet_iff]
      exact fun h ↦ h.2 (hiccupSeq_mem_hiccupRange (by omega))
    have hCk : hiccupComplCount q k = j + q := by
      have hsucc : hiccupComplCount q (k + 1) = hiccupComplCount q k := by
        simp only [hiccupComplCount_eq_missingCount hq]
        exact hiccupMissingCount_succ_of_notMem hk1_notMem
      rw [← hsucc, hk1, hiccupComplCount_stdHiccupSeq hq (by omega), hCm]
    have hk_img : k ∈ hiccupCompl q '' Set.Ici 1 := by rwa [image_hiccupCompl_Ici_one hq]
    rcases hk_img with ⟨i, hi, hi_eq⟩
    have hi_val : i = j + q := by rw [← hCk, ← hi_eq, hiccupComplCount_hiccupCompl hq hi]
    rw [← hi_val, hi_eq, hk_eq]

/-- Natural-number gap formula for consecutive missing values of $a_q$: for $q, j \ge 1$,
$c_q(j + 1) = c_q(j) + (j + q - 1) / q$. -/
theorem hiccupCompl_succ_eq {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCompl q (j + 1) = hiccupCompl q j + (j + q - 1) / q := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt j q with hjq | hjq
    · rw [hiccupCompl_of_le hj (by omega), hiccupCompl_of_le (by omega) (by omega)]
      have hdiv : (j + q - 1) / q = 1 :=
        le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
          (Nat.div_pos (by omega) hq)
      omega
    · set j' := j - q
      have hj'1 : 1 ≤ j' := by omega
      have hj_eq : j = j' + q := by omega
      have hj1_eq : j + 1 = (j' + 1) + q := by omega
      have hrec1 := hiccupCompl_add_eq hq hj'1
      have hrec2 := hiccupCompl_add_eq hq (j := j' + 1) (by omega)
      have hih := ih j' (by omega) hj'1
      have hdiv : (j' + q + q - 1) / q = (j' + q - 1) / q + 1 := by
        rw [show j' + q + q - 1 = (j' + q - 1) + q by omega, Nat.add_div_right _ hq]
      have hc1 : 1 ≤ hiccupCompl q j' := one_le_hiccupCompl hq hj'1
      rw [hj1_eq, hj_eq, hrec2, hih, hrec1]
      rw [show j' + q + q - 1 = (j' + q) + q - 1 by omega] at hdiv
      rw [hdiv]
      omega

private lemma ceil_div_bounds {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    (((j + q - 1) / q : ℕ) : ℤ) * q - q < j ∧ (j : ℤ) ≤ ((j + q - 1) / q : ℕ) * q := by
  set k := (j + q - 1) / q
  have hk1 : k * q ≤ j + q - 1 := Nat.div_mul_le_self (j + q - 1) q
  have hk2 : j + q - 1 < k * q + q := by
    have h := Nat.lt_mul_div_succ (j + q - 1) hq
    rw [show q * (k + 1) = k * q + q by ring] at h
    exact h
  omega

/-- Rational ceiling gap formula for the complement of $a_q$: for $q, j \ge 1$,
$c_q(j + 1) - c_q(j) = \lceil j / q \rceil$. -/
theorem intCast_hiccupCompl_succ_sub {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    (hiccupCompl q (j + 1) : ℤ) - hiccupCompl q j = ⌈(j : ℚ) / q⌉ := by
  rw [hiccupCompl_succ_eq hq hj]
  push_cast
  rw [add_sub_cancel_left]
  symm
  rw [Int.ceil_eq_iff]
  have hq_pos : (0 : ℚ) < q := by positivity
  rw [lt_div_iff₀ hq_pos, div_le_iff₀ hq_pos]
  obtain ⟨h1, h2⟩ := ceil_div_bounds hq hj
  have h1' : (((j + q - 1) / q : ℕ) - 1 : ℚ) * q < j := by
    rw [sub_one_mul]
    exact_mod_cast h1
  exact ⟨h1', by exact_mod_cast h2⟩

/-- Real ceiling gap formula for the complement of $a_q$: for $q, j \ge 1$,
$c_q(j + 1) - c_q(j) = \lceil j / q \rceil$. -/
theorem intCast_hiccupCompl_succ_sub_real {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    (hiccupCompl q (j + 1) : ℤ) - hiccupCompl q j = ⌈(j : ℝ) / q⌉ := by
  rw [hiccupCompl_succ_eq hq hj]
  push_cast
  rw [add_sub_cancel_left]
  symm
  rw [Int.ceil_eq_iff]
  have hq_pos : (0 : ℝ) < q := by positivity
  rw [lt_div_iff₀ hq_pos, div_le_iff₀ hq_pos]
  obtain ⟨h1, h2⟩ := ceil_div_bounds hq hj
  have h1' : (((j + q - 1) / q : ℕ) - 1 : ℝ) * q < j := by
    rw [sub_one_mul]
    exact_mod_cast h1
  exact ⟨h1', by exact_mod_cast h2⟩

private lemma two_mul_choose_two_succ (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  · rw [show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
      Nat.mul_div_right _ (by decide)]

/-- Quadratic closed formula for the $j$-th missing integer $c_q(j)$: if $q, j \ge 1$ and
$j - 1 = q m + r$ with $0 \le r < q$, then $c_q(j) = 1 + q m (m + 1) / 2 + r (m + 1)$. -/
theorem hiccupCompl_eq_closed {q j m r : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hdiv : j - 1 = q * m + r) (hr : r < q) :
    hiccupCompl q j = 1 + q * (m * (m + 1) / 2) + r * (m + 1) := by
  have hj_eq : j = q * m + r + 1 := by omega
  subst hj_eq
  clear hj hdiv
  have hbase : ∀ k, hiccupCompl q (q * k + 1) = 1 + q * (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show q * (k + 1) + 1 = (q * k + 1) + q by ring, hiccupCompl_add_eq hq (by omega), ih]
      have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h1 := two_mul_choose_two_succ k
        have h2 := two_mul_choose_two_succ (k + 1)
        have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        omega
      rw [htri, Nat.mul_add q]
      have hqk : q * (k + 1) = q * k + q := by ring
      omega
  induction r with
  | zero => simpa using hbase m
  | succ r ih =>
    rw [show q * m + (r + 1) + 1 = (q * m + r + 1) + 1 by omega,
      hiccupCompl_succ_eq hq (by omega), ih (by omega)]
    have hquot : (q * m + r + 1 + q - 1) / q = m + 1 := by
      have heq : q * m + r + 1 + q - 1 = r + q * (m + 1) := by
        have : q * (m + 1) = q * m + q := by ring
        omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hquot]
    ring

/-- Explicit division-remainder closed formula for $c_q(j)$ ($q, j \ge 1$). -/
theorem hiccupCompl_eq_div_mod {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    hiccupCompl q j =
      1 + q * (((j - 1) / q) * ((j - 1) / q + 1) / 2) +
        ((j - 1) % q) * ((j - 1) / q + 1) :=
  hiccupCompl_eq_closed hq hj (Nat.div_add_mod (j - 1) q).symm (Nat.mod_lt _ hq)

/-! ### Section 2.1: Block Decomposition and Closed Formulas -/

/-- The starting value $B_q(m) = 1 + q m (m - 1) / 2$ of the $m$-th gap-$m$ block of missing
positive integers of $a_q$. -/
def hiccupBlockStart (q m : ℕ) : ℕ :=
  1 + q * (m * (m - 1) / 2)

theorem hiccupBlockStart_def (q m : ℕ) :
    hiccupBlockStart q m = 1 + q * (m * (m - 1) / 2) := rfl

@[simp, grind =]
theorem hiccupBlockStart_one (q : ℕ) : hiccupBlockStart q 1 = 1 := by simp [hiccupBlockStart]

private lemma two_mul_choose_two_pred (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases m with _ | k
  · simp
  · simpa [Nat.mul_comm] using two_mul_choose_two_succ k

/-- Step recurrence $B_q(m + 1) = B_q(m) + q m$ for $m \ge 1$. -/
theorem hiccupBlockStart_succ {q m : ℕ} (hm : 1 ≤ m) :
    hiccupBlockStart q (m + 1) = hiccupBlockStart q m + q * m := by
  simp only [hiccupBlockStart, Nat.add_sub_cancel]
  have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    have h1 := two_mul_choose_two_pred m
    have h2 := two_mul_choose_two_succ m
    have hm1 : (m + 1) * m = m * (m - 1) + 2 * m := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hm2 : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
    omega
  rw [htri, Nat.mul_add]
  ring

/-- For $q \ge 1$, the block start sequence $B_q(m)$ is strictly increasing on
$\{1, 2, \ldots\}$. -/
theorem strictMonoOn_hiccupBlockStart {q : ℕ} (hq : 1 ≤ q) :
    StrictMonoOn (hiccupBlockStart q) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  induction d with
  | zero =>
    rw [hiccupBlockStart_succ ha]
    have hpos : 0 < q * a := Nat.mul_pos hq ha
    omega
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega, hiccupBlockStart_succ (by omega)]
    have hpos : 0 < q * (a + (d + 1)) := Nat.mul_pos hq (by omega)
    omega

/-- Identification of $c_q(q (m - 1) + r + 1)$ ($q, m \ge 1$, $r < q$) with the $r$-th entry
$B_q(m) + r m$ of the $m$-th block. -/
theorem hiccupCompl_block {q m r : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hr : r < q) :
    hiccupCompl q (q * (m - 1) + r + 1) = hiccupBlockStart q m + r * m := by
  have heq := hiccupCompl_eq_closed hq (j := q * (m - 1) + r + 1) (m := m - 1) (r := r)
    (by omega) (by omega) hr
  rw [heq, hiccupBlockStart, Nat.sub_add_cancel hm, Nat.mul_comm (m - 1) m]

/-- The missing integers of $a_q$ in $[B_q(m), B_q(m + 1))$ ($q, m \ge 1$) are precisely the $q$
arithmetic-progression terms $B_q(m) + r m$ for $0 \le r < q$. -/
theorem hiccupMissingSet_inter_Ico_hiccupBlockStart {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    {k ∈ Set.Ico (hiccupBlockStart q m) (hiccupBlockStart q (m + 1)) |
      k ∈ hiccupMissingSet 0 (q + 2) 1 2} =
      (fun r ↦ hiccupBlockStart q m + r * m) '' Set.Iio q := by
  ext k
  change (k ∈ Set.Ico (hiccupBlockStart q m) (hiccupBlockStart q (m + 1)) ∧
    k ∈ hiccupMissingSet 0 (q + 2) 1 2) ↔ _
  simp only [Set.mem_Ico, Set.mem_image, Set.mem_Iio]
  have hqm : q * m = q * (m - 1) + q := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  constructor
  · rintro ⟨⟨hk_lo, hk_hi⟩, hk_mem⟩
    have hk_img : k ∈ hiccupCompl q '' Set.Ici 1 := by rwa [image_hiccupCompl_Ici_one hq]
    rcases hk_img with ⟨j, hj1, rfl⟩
    have hlo_eq : hiccupBlockStart q m = hiccupCompl q (q * (m - 1) + 1) := by
      simpa using (hiccupCompl_block hq hm hq).symm
    have hhi_eq : hiccupBlockStart q (m + 1) = hiccupCompl q (q * m + 1) := by
      simpa using (hiccupCompl_block hq (m := m + 1) (r := 0) (by omega) hq).symm
    rw [hlo_eq, (strictMono_hiccupCompl hq).le_iff_le] at hk_lo
    rw [hhi_eq, (strictMono_hiccupCompl hq).lt_iff_lt] at hk_hi
    refine ⟨j - (q * (m - 1) + 1), by omega, ?_⟩
    rw [← hiccupCompl_block hq hm (by omega : j - (q * (m - 1) + 1) < q),
      show q * (m - 1) + (j - (q * (m - 1) + 1)) + 1 = j by omega]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [hiccupBlockStart_succ hm]
      have hlt : r * m < q * m := Nat.mul_lt_mul_of_pos_right hr hm
      omega
    · rw [← hiccupCompl_block hq hm hr]
      exact hiccupCompl_mem_missingSet hq (by omega)

/-- The block index $M = \lfloor (q + \sqrt{q^2 + 8 q (n - 1)}) / (2 q) \rfloor$ locating $n$ in
the block decomposition $[B_q(M), B_q(M + 1))$. -/
noncomputable def hiccupBlockIndex (q n : ℕ) : ℕ :=
  ⌊((q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / (2 * (q : ℝ))⌋₊

theorem hiccupBlockIndex_def (q n : ℕ) :
    hiccupBlockIndex q n =
      ⌊((q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / (2 * (q : ℝ))⌋₊ := rfl

private lemma one_le_hiccupBlockIndex_real {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ ((q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hsqrt : (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)) := by
    calc
      (q : ℝ) = Real.sqrt ((q : ℝ) ^ 2) := (Real.sqrt_sq hq_pos.le).symm
      _ ≤ Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)) := Real.sqrt_le_sqrt hsq
  rw [le_div_iff₀ h2q_pos]
  linarith

/-- For $q, n \ge 1$, the block index $M = \mathrm{hiccupBlockIndex}(q, n)$ is at least $1$. -/
theorem one_le_hiccupBlockIndex {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ hiccupBlockIndex q n := by
  have h1 := one_le_hiccupBlockIndex_real hq hn
  rw [hiccupBlockIndex, Nat.le_floor_iff (le_trans zero_le_one h1)]
  simpa using h1

/-- For $q, n \ge 1$, casting `hiccupBlockIndex q n` to $\mathbb{Z}$ agrees with the integer floor
$\lfloor (q + \sqrt{q^2 + 8 q (n - 1)}) / (2 q) \rfloor$. -/
theorem intCast_hiccupBlockIndex {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (hiccupBlockIndex q n : ℤ) =
      ⌊((q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / (2 * (q : ℝ))⌋ := by
  rw [hiccupBlockIndex]
  exact Int.natCast_floor_eq_floor (le_trans zero_le_one (one_le_hiccupBlockIndex_real hq hn))

/-- Order characterization of `hiccupBlockIndex`: for $q, n, m \ge 1$,
$B_q(m) \le n \iff m \le \mathrm{hiccupBlockIndex}(q, n)$. -/
theorem hiccupBlockStart_le_iff_le_hiccupBlockIndex {q n m : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    hiccupBlockStart q m ≤ n ↔ m ≤ hiccupBlockIndex q n := by
  set D : ℝ := (q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)
  set X : ℝ := ((q : ℝ) + Real.sqrt D) / (2 * (q : ℝ))
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX_nonneg : 0 ≤ X := le_trans zero_le_one (one_le_hiccupBlockIndex_real hq hn)
  have hnat : hiccupBlockStart q m ≤ n ↔ q * (m * (m - 1)) ≤ 2 * (n - 1) := by
    rw [hiccupBlockStart]
    have hmul : 2 * (q * (m * (m - 1) / 2)) = q * (m * (m - 1)) := by
      rw [show 2 * (q * (m * (m - 1) / 2)) = q * (2 * (m * (m - 1) / 2)) by ring,
        two_mul_choose_two_pred]
    omega
  have hreal_cast : q * (m * (m - 1)) ≤ 2 * (n - 1) ↔
      (q : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * ((n : ℝ) - 1) := by
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hcast_lhs : ((q * (m * (m - 1)) : ℕ) : ℝ) = (q : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_mul, hm_sub]
    have hcast_rhs : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hn_sub]
    rw [← hcast_lhs, ← hcast_rhs]
    exact (Nat.cast_le (α := ℝ)).symm
  have hquad : (q : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * ((n : ℝ) - 1) ↔
      (2 * (q : ℝ) * (m : ℝ) - (q : ℝ)) ^ 2 ≤ D := by
    have hid : D - (2 * (q : ℝ) * (m : ℝ) - (q : ℝ)) ^ 2 =
        4 * (q : ℝ) * (2 * ((n : ℝ) - 1) - (q : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) := by
      dsimp [D]; ring
    constructor <;> intro h <;> nlinarith
  have hsqrt_iff : (2 * (q : ℝ) * (m : ℝ) - (q : ℝ)) ^ 2 ≤ D ↔
      2 * (q : ℝ) * (m : ℝ) - (q : ℝ) ≤ Real.sqrt D :=
    (Real.le_sqrt (by nlinarith) (by dsimp [D]; nlinarith)).symm
  have hlin : 2 * (q : ℝ) * (m : ℝ) - (q : ℝ) ≤ Real.sqrt D ↔ (m : ℝ) ≤ X := by
    dsimp [X]; rw [le_div_iff₀ h2q_pos]; constructor <;> intro h <;> linarith
  rw [hnat, hreal_cast, hquad, hsqrt_iff, hlin, hiccupBlockIndex]
  exact (Nat.le_floor_iff hX_nonneg).symm

/-- For $q, n \ge 1$, the block start $B_q(M)$ at $M = \mathrm{hiccupBlockIndex}(q, n)$ satisfies
$B_q(M) \le n$. -/
theorem hiccupBlockStart_hiccupBlockIndex_le {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupBlockStart q (hiccupBlockIndex q n) ≤ n :=
  (hiccupBlockStart_le_iff_le_hiccupBlockIndex hq hn (one_le_hiccupBlockIndex hq hn)).mpr le_rfl

/-- For $q, n \ge 1$, the next block start $B_q(M + 1)$ at $M = \mathrm{hiccupBlockIndex}(q, n)$
satisfies $n < B_q(M + 1)$. -/
theorem lt_hiccupBlockStart_hiccupBlockIndex_succ {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    n < hiccupBlockStart q (hiccupBlockIndex q n + 1) := by
  by_contra! hle
  have hbad := (hiccupBlockStart_le_iff_le_hiccupBlockIndex hq hn (by omega)).mp hle
  omega

/-- Natural-number closed formula for $C_q(n)$ ($q, n \ge 1$) in terms of
$M = \mathrm{hiccupBlockIndex}(q, n)$ and $B_q(M)$. -/
theorem hiccupComplCount_eq_closed_nat {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupComplCount q n =
      q * (hiccupBlockIndex q n - 1) + 1 +
        (n - hiccupBlockStart q (hiccupBlockIndex q n)) / hiccupBlockIndex q n := by
  let M := hiccupBlockIndex q n
  have hM1 : 1 ≤ M := one_le_hiccupBlockIndex hq hn
  have hBM_le : hiccupBlockStart q M ≤ n := hiccupBlockStart_hiccupBlockIndex_le hq hn
  have hn_lt : n < hiccupBlockStart q M + q * M := by
    rw [← hiccupBlockStart_succ hM1]
    exact lt_hiccupBlockStart_hiccupBlockIndex_succ hq hn
  let r := (n - hiccupBlockStart q M) / M
  have hr_lt : r < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  let j := q * (M - 1) + r + 1
  have hj1 : 1 ≤ j := Nat.le_add_left 1 _
  have hcj : hiccupCompl q j = hiccupBlockStart q M + r * M := hiccupCompl_block hq hM1 hr_lt
  have hcj_le : hiccupCompl q j ≤ n := by
    rw [hcj]
    have hrm : r * M ≤ n - hiccupBlockStart q M := Nat.div_mul_le_self _ _
    omega
  have hn_lt_cj1 : n < hiccupCompl q (j + 1) := by
    rw [hiccupCompl_succ_eq hq hj1, hcj]
    have hquot : (j + q - 1) / q = M := by
      have heq : j + q - 1 = r + q * M := by
        have hqM : q * (M - 1) + q = q * M := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hM1]
        dsimp only [j]
        omega
      rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr_lt, zero_add]
    rw [hquot]
    have hlt_div : n - hiccupBlockStart q M < M * (r + 1) := Nat.lt_mul_div_succ _ hM1
    rw [show M * (r + 1) = r * M + M by ring] at hlt_div
    omega
  have hle1 : j ≤ hiccupComplCount q n := (le_hiccupComplCount_iff hq hj1).mpr hcj_le
  have hlt2 : hiccupComplCount q n < j + 1 :=
    (hiccupComplCount_lt_iff hq (by omega)).mpr hn_lt_cj1
  have heq : hiccupComplCount q n = j := by omega
  rw [heq]
  dsimp [j, r, M]
  omega

private lemma natCast_div_eq_floor_real {a b : ℕ} (hb : 1 ≤ b) :
    ((a / b : ℕ) : ℤ) = ⌊(a : ℝ) / (b : ℝ)⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hb_pos : (0 : ℝ) < b := by positivity
  rw [le_div_iff₀ hb_pos, div_lt_iff₀ hb_pos]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (a / b + 1) * b := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ a hb
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Closed formula for $C_q(n)$ ($q, n \ge 1$) in $\mathbb{Z}$ using the real floor
$\lfloor (n - B_q(M)) / M \rfloor$. -/
theorem hiccupComplCount_eq_closed {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (hiccupComplCount q n : ℤ) =
      (q : ℤ) * ((hiccupBlockIndex q n : ℤ) - 1) + 1 +
        ⌊((n : ℝ) - hiccupBlockStart q (hiccupBlockIndex q n)) / hiccupBlockIndex q n⌋ := by
  have hM1 : 1 ≤ hiccupBlockIndex q n := one_le_hiccupBlockIndex hq hn
  have hBM_le : hiccupBlockStart q (hiccupBlockIndex q n) ≤ n :=
    hiccupBlockStart_hiccupBlockIndex_le hq hn
  rw [hiccupComplCount_eq_closed_nat hq hn]
  have hsub_real :
      ((n : ℝ) - hiccupBlockStart q (hiccupBlockIndex q n)) =
        ((n - hiccupBlockStart q (hiccupBlockIndex q n) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hBM_le]
  have hsub_int : ((hiccupBlockIndex q n - 1 : ℕ) : ℤ) = (hiccupBlockIndex q n : ℤ) - 1 := by
    rw [Int.ofNat_sub hM1, Nat.cast_one]
  rw [hsub_real, ← natCast_div_eq_floor_real hM1]
  push_cast
  rw [hsub_int]

/-- Natural-number closed formula for $a_q(n)$ ($q, n \ge 1$) in terms of
$M = \mathrm{hiccupBlockIndex}(q, n)$ and $B_q(M)$. -/
theorem stdHiccupSeq_eq_closed_nat {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    stdHiccupSeq q n =
      n + q * hiccupBlockIndex q n + 1 +
        (n - hiccupBlockStart q (hiccupBlockIndex q n)) / hiccupBlockIndex q n := by
  have hM1 : 1 ≤ hiccupBlockIndex q n := one_le_hiccupBlockIndex hq hn
  rw [stdHiccupSeq_eq_add_hiccupComplCount hq hn, hiccupComplCount_eq_closed_nat hq hn]
  have hqM : q + q * (hiccupBlockIndex q n - 1) = q * hiccupBlockIndex q n := by
    obtain ⟨t, ht⟩ : ∃ t, hiccupBlockIndex q n = t + 1 := ⟨hiccupBlockIndex q n - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel]
    ring
  omega

/-- Closed formula for $a_q(n)$ ($q, n \ge 1$) in $\mathbb{Z}$ using the real floor
$\lfloor (n - B_q(M)) / M \rfloor$. -/
theorem stdHiccupSeq_eq_closed {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (stdHiccupSeq q n : ℤ) =
      (n : ℤ) + (q : ℤ) * hiccupBlockIndex q n + 1 +
        ⌊((n : ℝ) - hiccupBlockStart q (hiccupBlockIndex q n)) / hiccupBlockIndex q n⌋ := by
  have haC : (stdHiccupSeq q n : ℤ) = (n : ℤ) + q + hiccupComplCount q n := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount hq hn
  rw [haC, hiccupComplCount_eq_closed hq hn]
  ring

end HiccupSequence
