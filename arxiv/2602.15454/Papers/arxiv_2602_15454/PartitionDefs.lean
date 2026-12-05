module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Partition Functions with Distinct Even Parts and Largest-Part Constraints

Canonical `Nat.Partition` and `Combinatorics.ColoredPartition` definitions for the partition
functions studied in Bardhan--Saikia (`arXiv:2602.15454`), together with `Finset` membership APIs
and basic decompositions.

## Main declarations

- `regPartitionCount`, `regGtOneCount`: $t$-regular partition counts $reg_t(n)$ and $reg_{t>1}(n)$,
  with recurrence `regGtOneCount_add_regPartitionCount_pred`.
- `pedCount`, `cubicPartitionCount`: partitions with distinct even parts $ped(n)$ and cubic
  partitions $a(n)$.
- `deGeCount`, `deEqCount`: partitions with distinct even parts and odd largest part appearing at
  least $k$ times (`DE_{\ge k}`) or exactly $k$ times (`DE_k`), plus `de1Count`, `de2Count`, and
  `de3Count`.
- `deEUnrestrictedCount`, `deECount`: literal prose vs generating-function-faithful `DE_e(n)`.
- `deEkCount`: partitions with distinct smaller even parts and even largest part appearing `k`
  times (`DE_{ek}`).
- `deEGeUnrestrictedCount`, `deEGeCount`: literal prose vs generating-function-faithful
  `DE_{e\ge k}(n)`.

## Source correspondence

Corresponds to Section 1 ((1.5), (1.6), (1.9), (1.10)--(1.12)) and Section 2 (Definitions 1--5) of
`arXiv:2602.15454`.

## Formalization notes

In Definitions 3 (`DE_e`) and 5 (`DE_{e\ge k}`), the prose allows unrestricted multiplicity (or
multiplicity $\ge k$) for the even largest part (giving $0$ at $n = 0$), whereas the paper's
generating functions (2.3) and (2.5) and all subsequent theorems use the shifted counts (`1` at
$n = 0$, largest even part multiplicity $\in \{1, 2\}$ or $\{k, k + 1\}$). Both variants are
defined here and separated explicitly in `PartitionBijections.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2602_15454

/-! ### Core Partition Finsets and Counting Functions -/

/-- The predicate characterizing a partition with distinct even parts (`ped`): every even part
appears with multiplicity at most `1`. -/
def HasDistinctEvenParts {n : ℕ} (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1

lemma hasDistinctEvenParts_def {n : ℕ} (p : n.Partition) :
    HasDistinctEvenParts p ↔ ∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1 :=
  Iff.rfl

/-- The predicate characterizing partitions whose even parts strictly smaller than the largest part
are all distinct. -/
def HasDistinctSmallEvenParts {n : ℕ} (p : n.Partition) : Prop :=
  ∀ a ∈ p.parts, Even a → a < p.largestPart → p.parts.count a ≤ 1

lemma hasDistinctSmallEvenParts_def {n : ℕ} (p : n.Partition) :
    HasDistinctSmallEvenParts p ↔
      ∀ a ∈ p.parts, Even a → a < p.largestPart → p.parts.count a ≤ 1 :=
  Iff.rfl

/-- The finset of $t$-regular partitions of `n` (no part divisible by `t`). -/
noncomputable def regPartitionFinset (t n : ℕ) : Finset n.Partition :=
  by classical exact Nat.Partition.restricted n (fun i ↦ ¬ t ∣ i)

theorem regPartitionFinset_def (t n : ℕ) :
    regPartitionFinset t n = by classical exact Nat.Partition.restricted n (fun i ↦ ¬ t ∣ i) :=
  rfl

/-- The number `reg_t(n)` of $t$-regular partitions of `n`. -/
noncomputable def regPartitionCount (t n : ℕ) : ℕ :=
  (regPartitionFinset t n).card

theorem regPartitionCount_def (t n : ℕ) :
    regPartitionCount t n = (regPartitionFinset t n).card :=
  rfl

@[simp, grind =]
theorem mem_regPartitionFinset {t n : ℕ} {p : n.Partition} :
    p ∈ regPartitionFinset t n ↔ ∀ a ∈ p.parts, ¬ t ∣ a := by
  classical
  simp [regPartitionFinset, Nat.Partition.restricted]

/-- The finset of $t$-regular partitions of `n` with all parts strictly greater than `1`. -/
noncomputable def regGtOneFinset (t n : ℕ) : Finset n.Partition :=
  by classical exact Nat.Partition.restricted n (fun i ↦ 1 < i ∧ ¬ t ∣ i)

/-- The number `reg_{t>1}(n)` of $t$-regular partitions of `n` into parts `> 1`. -/
noncomputable def regGtOneCount (t n : ℕ) : ℕ :=
  (regGtOneFinset t n).card

theorem regGtOneCount_def (t n : ℕ) :
    regGtOneCount t n = (regGtOneFinset t n).card :=
  rfl

@[simp, grind =]
theorem mem_regGtOneFinset {t n : ℕ} {p : n.Partition} :
    p ∈ regGtOneFinset t n ↔ ∀ a ∈ p.parts, 1 < a ∧ ¬ t ∣ a := by
  classical
  simp [regGtOneFinset, Nat.Partition.restricted]

/-- Combinatorial decomposition of `reg_t(n)` by whether `1` appears as a part: for `t ≠ 1` and
`1 ≤ n`, `reg_{t>1}(n) + reg_t(n - 1) = reg_t(n)`. -/
theorem regGtOneCount_add_regPartitionCount_pred {t : ℕ} (ht : t ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    regGtOneCount t n + regPartitionCount t (n - 1) = regPartitionCount t n := by
  classical
  let withOne : Finset n.Partition := (regPartitionFinset t n).filter fun p ↦ 1 ∈ p.parts
  have hdisj : Disjoint (regGtOneFinset t n) withOne := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_regGtOneFinset] at hp1
    simp only [withOne, Finset.mem_filter] at hp2
    exact absurd (hp1 1 hp2.2).1 (lt_irrefl 1)
  have hunion : regGtOneFinset t n ∪ withOne = regPartitionFinset t n := by
    ext p
    simp only [Finset.mem_union, mem_regGtOneFinset, withOne, Finset.mem_filter,
      mem_regPartitionFinset]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact fun a ha ↦ (h a ha).2
      · exact h
    · intro h
      by_cases h1 : 1 ∈ p.parts
      · exact Or.inr ⟨h, h1⟩
      · refine Or.inl fun a ha ↦ ⟨?_, h a ha⟩
        have hpos := p.parts_pos ha
        by_cases ha1 : a = 1
        · exact absurd (ha1 ▸ ha) h1
        · omega
  have hcard_one : withOne.card = regPartitionCount t (n - 1) := by
    rw [regPartitionCount_def]
    refine Finset.card_bij'
      (fun p hp ↦
        { parts := p.parts.erase 1
          parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)
          parts_sum := by
            have hmem := (Finset.mem_filter.mp hp).2
            have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
            rw [Multiset.sum_cons, p.parts_sum] at hsum
            omega })
      (fun q _ ↦
        { parts := 1 ::ₘ q.parts
          parts_pos := fun ha ↦
            (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ Nat.one_pos) q.parts_pos
          parts_sum := by
            rw [Multiset.sum_cons, q.parts_sum]
            omega })
      (fun p hp ↦ by
        rw [mem_regPartitionFinset]
        have hp' := mem_regPartitionFinset.mp (Finset.mem_filter.mp hp).1
        exact fun a ha ↦ hp' a (Multiset.mem_of_mem_erase ha))
      (fun q hq ↦ by
        rw [Finset.mem_filter, mem_regPartitionFinset]
        refine ⟨fun a ha ↦ ?_, Multiset.mem_cons_self 1 _⟩
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · exact mt Nat.dvd_one.mp ht
        · exact mem_regPartitionFinset.mp hq a ha')
      (fun p hp ↦ by ext1; exact Multiset.cons_erase (Finset.mem_filter.mp hp).2)
      (fun q _ ↦ by ext1; exact Multiset.erase_cons_head 1 q.parts)
  rw [regGtOneCount_def, regPartitionCount_def t n, ← hunion,
    Finset.card_union_of_disjoint hdisj, hcard_one]

/-- The finset of partitions of `n` with distinct even parts (`ped`). -/
noncomputable def pedFinset (n : ℕ) : Finset n.Partition :=
  by classical exact Finset.univ.filter HasDistinctEvenParts

/-- The number `ped(n)` of partitions of `n` with distinct even parts. -/
noncomputable def pedCount (n : ℕ) : ℕ :=
  (pedFinset n).card

theorem pedCount_def (n : ℕ) : pedCount n = (pedFinset n).card := rfl

@[simp, grind =]
theorem mem_pedFinset {n : ℕ} {p : n.Partition} :
    p ∈ pedFinset n ↔ HasDistinctEvenParts p := by
  classical
  simp [pedFinset]

/-- Color multiplicity weight for cubic partitions `a(n)`: odd parts have `1` color and even parts
have `2` colors. -/
def cubicWeight (m : ℕ) : ℕ :=
  if m % 2 = 0 then 2 else 1

theorem cubicWeight_def (m : ℕ) : cubicWeight m = if m % 2 = 0 then 2 else 1 := rfl

@[simp, grind =]
theorem cubicWeight_even {m : ℕ} (hm : Even m) : cubicWeight m = 2 := by
  rw [cubicWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.even_iff.mp hm) h]

@[simp, grind =]
theorem cubicWeight_odd {m : ℕ} (hm : Odd m) : cubicWeight m = 1 := by
  have hm2 : m % 2 ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  rw [cubicWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm2]

/-- The number `a(n)` of cubic partitions of `n`. -/
noncomputable def cubicPartitionCount (n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount cubicWeight n

theorem cubicPartitionCount_def (n : ℕ) :
    cubicPartitionCount n = Combinatorics.weightedPartitionCount cubicWeight n :=
  rfl

/-- `cubicPartitionCount n` equals the cardinality of the canonical `ColoredPartition` type
with `2` colors for even parts and `1` color for odd parts. -/
theorem cubicPartitionCount_eq_card_coloredPartition (n : ℕ) :
    cubicPartitionCount n = Fintype.card (Combinatorics.ColoredPartition cubicWeight n) := by
  rw [cubicPartitionCount_def, Combinatorics.card_coloredPartition]

/-! ### `DE_{\ge k}(n)` and `DE_k(n)` (Definitions 1 and 2) -/

/-- The finset of partitions of `n` with distinct even parts whose largest part is odd and appears
at least `k` times (`0 < n`). -/
noncomputable def deGeFinset (k n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctEvenParts p ∧ Odd p.largestPart ∧ k ≤ p.parts.count p.largestPart

/-- `DE_{\ge k}(n)`: number of partitions of `n` in which even parts are distinct and the largest
part is odd appearing at least `k` times. -/
noncomputable def deGeCount (k n : ℕ) : ℕ :=
  (deGeFinset k n).card

theorem deGeCount_def (k n : ℕ) : deGeCount k n = (deGeFinset k n).card := rfl

@[simp, grind =]
theorem mem_deGeFinset {k n : ℕ} {p : n.Partition} :
    p ∈ deGeFinset k n ↔
      0 < n ∧ HasDistinctEvenParts p ∧ Odd p.largestPart ∧ k ≤ p.parts.count p.largestPart := by
  classical
  simp [deGeFinset]

@[simp]
theorem deGeCount_zero_right (k : ℕ) : deGeCount k 0 = 0 := by
  rw [deGeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deGeFinset] at hp
  exact lt_irrefl 0 hp.1

/-- The finset of partitions of `n` with distinct even parts whose largest part is odd and appears
exactly `k` times (`0 < n`). -/
noncomputable def deEqFinset (k n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctEvenParts p ∧ Odd p.largestPart ∧ p.parts.count p.largestPart = k

/-- `DE_k(n)`: number of partitions of `n` in which even parts are distinct and the largest part
is odd appearing exactly `k` times. -/
noncomputable def deEqCount (k n : ℕ) : ℕ :=
  (deEqFinset k n).card

theorem deEqCount_def (k n : ℕ) : deEqCount k n = (deEqFinset k n).card := rfl

@[simp, grind =]
theorem mem_deEqFinset {k n : ℕ} {p : n.Partition} :
    p ∈ deEqFinset k n ↔
      0 < n ∧ HasDistinctEvenParts p ∧ Odd p.largestPart ∧ p.parts.count p.largestPart = k := by
  classical
  simp [deEqFinset]

@[simp]
theorem deEqCount_zero_right (k : ℕ) : deEqCount k 0 = 0 := by
  rw [deEqCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deEqFinset] at hp
  exact lt_irrefl 0 hp.1

/-- Andrews--Bachraoui's `DE1(n) = DE_{\ge 1}(n)`: partitions of `n` with distinct even parts and
odd largest part. -/
noncomputable abbrev de1Count (n : ℕ) : ℕ := deGeCount 1 n

/-- Andrews--Bachraoui's `DE2(n) = DE_{\ge 2}(n)`: partitions of `n` with distinct even parts and
odd largest part appearing at least twice. -/
noncomputable abbrev de2Count (n : ℕ) : ℕ := deGeCount 2 n

theorem de2Count_eq_deGeCount (n : ℕ) : de2Count n = deGeCount 2 n := rfl

/-- Andrews--Bachraoui's `DE3(n) = DE_1(n)`: partitions of `n` with distinct even parts and odd
largest part appearing once. -/
noncomputable abbrev de3Count (n : ℕ) : ℕ := deEqCount 1 n

/-- Decomposition `DE_{\ge k}(n) = DE_k(n) + DE_{\ge k+1}(n)` for all `k, n : ℕ`. -/
theorem deGeCount_eq_deEqCount_add_deGeCount_succ (k n : ℕ) :
    deGeCount k n = deEqCount k n + deGeCount (k + 1) n := by
  have hdisj : Disjoint (deEqFinset k n) (deGeFinset (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_deEqFinset] at hp1
    rw [mem_deGeFinset] at hp2
    omega
  have hunion : deEqFinset k n ∪ deGeFinset (k + 1) n = deGeFinset k n := by
    ext p
    simp only [Finset.mem_union, mem_deEqFinset, mem_deGeFinset]
    constructor
    · rintro (h | h) <;> exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    · intro h
      by_cases heq : p.parts.count p.largestPart = k
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, heq⟩
      · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩
  rw [deEqCount_def, deGeCount_def, deGeCount_def, ← Finset.card_union_of_disjoint hdisj, hunion]

/-! ### `DE_e(n)`, `DE_{ek}(n)`, and `DE_{e\ge k}(n)` (Definitions 3, 4, and 5) -/

/-- Literal prose variant of Definition 3: partitions of `n` with `0 < n`, even largest part
(unrestricted multiplicity), and distinct even parts strictly smaller than the largest part. -/
noncomputable def deEUnrestrictedFinset (n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart

/-- Literal prose count `DE_e^{unr}(n)` matching the text of Definition 3. -/
noncomputable def deEUnrestrictedCount (n : ℕ) : ℕ :=
  (deEUnrestrictedFinset n).card

theorem deEUnrestrictedCount_def (n : ℕ) :
    deEUnrestrictedCount n = (deEUnrestrictedFinset n).card :=
  rfl

@[simp, grind =]
theorem mem_deEUnrestrictedFinset {n : ℕ} {p : n.Partition} :
    p ∈ deEUnrestrictedFinset n ↔ 0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart := by
  classical
  simp [deEUnrestrictedFinset]

@[simp]
theorem deEUnrestrictedCount_zero : deEUnrestrictedCount 0 = 0 := by
  rw [deEUnrestrictedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deEUnrestrictedFinset] at hp
  exact lt_irrefl 0 hp.1

/-- Finset of positive-$n$ partitions counted by the generating-function-faithful `DE_e(n)`:
distinct smaller even parts and even largest part occurring `1` or `2` times. -/
noncomputable def deEFinset (n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
      (p.parts.count p.largestPart = 1 ∨ p.parts.count p.largestPart = 2)

/-- Generating-function-faithful `DE_e(n)` matching (2.3) (`1` at `n = 0`, and for `n ≥ 1`
partitions with distinct smaller even parts and largest part even appearing `1` or `2` times). -/
noncomputable def deECount (n : ℕ) : ℕ :=
  if n = 0 then 1 else (deEFinset n).card

theorem deECount_def (n : ℕ) :
    deECount n = if n = 0 then 1 else (deEFinset n).card :=
  rfl

@[simp, grind =]
theorem deECount_zero : deECount 0 = 1 := by simp [deECount_def]

@[simp, grind =]
theorem mem_deEFinset {n : ℕ} {p : n.Partition} :
    p ∈ deEFinset n ↔
      0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
        (p.parts.count p.largestPart = 1 ∨ p.parts.count p.largestPart = 2) := by
  classical
  simp [deEFinset]

theorem deECount_pos_eq {n : ℕ} (hn : 0 < n) : deECount n = (deEFinset n).card := by
  rw [deECount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']

/-- The finset of partitions of `n` (`0 < n`) with distinct smaller even parts and even largest part
appearing exactly `k` times. -/
noncomputable def deEkFinset (k n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧ p.parts.count p.largestPart = k

/-- `DE_{ek}(n)`: number of partitions of `n` in which even parts strictly smaller than the largest
part are distinct and the largest part is even appearing exactly `k` times. -/
noncomputable def deEkCount (k n : ℕ) : ℕ :=
  (deEkFinset k n).card

theorem deEkCount_def (k n : ℕ) : deEkCount k n = (deEkFinset k n).card := rfl

@[simp, grind =]
theorem mem_deEkFinset {k n : ℕ} {p : n.Partition} :
    p ∈ deEkFinset k n ↔
      0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
        p.parts.count p.largestPart = k := by
  classical
  simp [deEkFinset]

@[simp]
theorem deEkCount_zero_right (k : ℕ) : deEkCount k 0 = 0 := by
  rw [deEkCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deEkFinset] at hp
  exact lt_irrefl 0 hp.1

/-- Literal prose variant of Definition 5: partitions of `n` (`0 < n`) with distinct smaller even
parts and even largest part appearing at least `k` times. -/
noncomputable def deEGeUnrestrictedFinset (k n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧ k ≤ p.parts.count p.largestPart

/-- Literal prose count `DE_{e\ge k}^{unr}(n)` matching the text of Definition 5. -/
noncomputable def deEGeUnrestrictedCount (k n : ℕ) : ℕ :=
  (deEGeUnrestrictedFinset k n).card

theorem deEGeUnrestrictedCount_def (k n : ℕ) :
    deEGeUnrestrictedCount k n = (deEGeUnrestrictedFinset k n).card :=
  rfl

@[simp, grind =]
theorem mem_deEGeUnrestrictedFinset {k n : ℕ} {p : n.Partition} :
    p ∈ deEGeUnrestrictedFinset k n ↔
      0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
        k ≤ p.parts.count p.largestPart := by
  classical
  simp [deEGeUnrestrictedFinset]

@[simp]
theorem deEGeUnrestrictedCount_zero_right (k : ℕ) : deEGeUnrestrictedCount k 0 = 0 := by
  rw [deEGeUnrestrictedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deEGeUnrestrictedFinset] at hp
  exact lt_irrefl 0 hp.1

/-- Finset of positive-$n$ partitions counted by the generating-function-faithful `DE_{e\ge k}(n)`:
distinct smaller even parts and even largest part appearing `k` or `k + 1` times. -/
noncomputable def deEGeFinset (k n : ℕ) : Finset n.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
      (p.parts.count p.largestPart = k ∨ p.parts.count p.largestPart = k + 1)

/-- Generating-function-faithful `DE_{e\ge k}(n)` matching (2.5) (`1` at `n = 0`, and for `n ≥ 1`
partitions with distinct smaller even parts and largest part even appearing `k` or `k + 1`
times). -/
noncomputable def deEGeCount (k n : ℕ) : ℕ :=
  if n = 0 then 1 else (deEGeFinset k n).card

theorem deEGeCount_def (k n : ℕ) :
    deEGeCount k n = if n = 0 then 1 else (deEGeFinset k n).card :=
  rfl

@[simp, grind =]
theorem deEGeCount_zero_right (k : ℕ) : deEGeCount k 0 = 1 := by simp [deEGeCount_def]

@[simp, grind =]
theorem mem_deEGeFinset {k n : ℕ} {p : n.Partition} :
    p ∈ deEGeFinset k n ↔
      0 < n ∧ HasDistinctSmallEvenParts p ∧ Even p.largestPart ∧
        (p.parts.count p.largestPart = k ∨ p.parts.count p.largestPart = k + 1) := by
  classical
  simp [deEGeFinset]

theorem deEGeCount_pos_eq {k n : ℕ} (hn : 0 < n) :
    deEGeCount k n = (deEGeFinset k n).card := by
  rw [deEGeCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']

/-- For `k = 1`, `deECount n` coincides with `deEGeCount 1 n` ((2.3) = (2.5) at $k = 1$). -/
theorem deEGeCount_one_eq (n : ℕ) : deEGeCount 1 n = deECount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [deEGeCount_pos_eq hn, deECount_pos_eq hn]
    congr 1

end Papers.arxiv_2602_15454
