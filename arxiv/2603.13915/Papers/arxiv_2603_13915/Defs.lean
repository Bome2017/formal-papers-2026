module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Core Definitions for Parity of Parts and Excludant Statistics in Partitions

Defines the restricted integer partition families, parity-dependent minimal and maximal excludant
statistics, and $q$-series special functions studied in `arXiv:2603.13915v1`.

## Main declarations

- `oddDistinct`, `evenDistinct`, `pOd`, `pEd`: transparent aliases for the canonical `PaperLib`
  families and counts `Nat.Partition.oddDistinctParts`, `Nat.Partition.evenDistinctParts`,
  `Nat.Partition.podCount`, and `Nat.Partition.pedCount`
  ($\mathcal{P}_{od}(n)$, $\mathcal{P}_{ed}(n)$, $p_{od}(n)$, $p_{ed}(n)$).
- `moex`, `meex`: minimal odd and minimal even excludants of a partition (`\label{def3}`).
- `largestPart`, `maxEx`, `moax`, `meax`: largest part (transparent alias for
  `Nat.Partition.largestPart`), maximal excludant, and its odd/even variants (`\label{def6}`,
  `\label{def7}`), together with component-local variants `moaxOdd`, `meaxEven`.
- `aOddOd`, `aEvenOd`, `sigmaOdMoex`, `sigmaOdMeex`, `aBarOddOd`, `aBarEvenOd`, `sigmaOdMoax`,
  `sigmaOdMeax`, `aOddEd`, `aEvenEd`, `sigmaEdMoex`, `sigmaEdMeex`: enumerative and summatory
  partition statistics (`\label{def2}`, `\label{def3}`, `\label{def6}`, `\label{def7}`,
  `\label{evneq1}`, `\label{eveqn2}`).
- `pOdE`, `pOdEAll`, `pFourE`: bivariate partition counts for `\label{thm_meex-4e}`.
- `andrewsV2`, `cohenSigmaStar`, `ramanujanNu`, `ramanujanSigma`: special $q$-series functions
  ($v_2(q)$, $\sigma^*(q)$, $\nu(q)$, $\sigma(q)$).

## Source correspondence

Corresponds to Section 1 (`\label{intro}`) of `MexNew6.tex`
(`arXiv:2603.13915v1`). Reuses `Nat.Partition` from `Mathlib`, `Nat.Partition.oddDistinctParts`,
`Nat.Partition.evenDistinctParts`, `Nat.Partition.podCount`, `Nat.Partition.pedCount` from
`PaperLib.Combinatorics.Overpartition.Basic`, `Nat.Partition.largestPart` from
`PaperLib.Combinatorics.Enumerative.PartitionStats`, `Nat.Partition.mex` from
`PaperLib.Combinatorics.Young.FrobeniusSymbol`, and `TauCeti.qPochhammer` from
`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`.
-/

public section

open Finset Multiset

namespace Papers.arxiv_2603_13915

/-! ### 1. Restricted Partition Families -/

/-- The finset $\mathcal{P}_{od}(n)$ of partitions of $n$ into distinct odd parts
(even parts unrestricted, odd parts appearing with multiplicity at most $1$). -/
abbrev oddDistinct (n : ℕ) : Finset n.Partition :=
  Nat.Partition.oddDistinctParts n

lemma oddDistinct_def (n : ℕ) :
    oddDistinct n =
      Finset.univ.filter fun p ↦ ∀ i ∈ p.parts, Odd i → p.parts.count i ≤ 1 := by
  ext p
  simp [oddDistinct, Nat.Partition.mem_oddDistinctParts, Nat.Partition.isOddDistinctPart_iff]

lemma mem_oddDistinct {n : ℕ} {p : n.Partition} :
    p ∈ oddDistinct n ↔ ∀ i ∈ p.parts, Odd i → p.parts.count i ≤ 1 := by
  rw [Nat.Partition.mem_oddDistinctParts, Nat.Partition.isOddDistinctPart_iff]

/-- Equivalent characterization of `p ∈ oddDistinct n` quantified over all `i : ℕ`. -/
lemma mem_oddDistinct_iff_forall {n : ℕ} {p : n.Partition} :
    p ∈ oddDistinct n ↔ ∀ i : ℕ, Odd i → p.parts.count i ≤ 1 := by
  rw [mem_oddDistinct]
  refine ⟨fun h i hi ↦ ?_, fun h i _ hi ↦ h i hi⟩
  by_cases him : i ∈ p.parts
  · exact h i him hi
  · rw [Multiset.count_eq_zero_of_notMem him]; exact Nat.zero_le 1

/-- The finset $\mathcal{P}_{ed}(n)$ of partitions of $n$ into distinct even parts
(odd parts unrestricted, even parts appearing with multiplicity at most $1$). -/
abbrev evenDistinct (n : ℕ) : Finset n.Partition :=
  Nat.Partition.evenDistinctParts n

lemma evenDistinct_def (n : ℕ) :
    evenDistinct n =
      Finset.univ.filter fun p ↦ ∀ i ∈ p.parts, Even i → p.parts.count i ≤ 1 := by
  ext p
  simp [evenDistinct, Nat.Partition.mem_evenDistinctParts, Nat.Partition.isEvenDistinctPart_iff]

lemma mem_evenDistinct {n : ℕ} {p : n.Partition} :
    p ∈ evenDistinct n ↔ ∀ i ∈ p.parts, Even i → p.parts.count i ≤ 1 := by
  rw [Nat.Partition.mem_evenDistinctParts, Nat.Partition.isEvenDistinctPart_iff]

/-- Equivalent characterization of `p ∈ evenDistinct n` quantified over all `i : ℕ`. -/
lemma mem_evenDistinct_iff_forall {n : ℕ} {p : n.Partition} :
    p ∈ evenDistinct n ↔ ∀ i : ℕ, Even i → p.parts.count i ≤ 1 := by
  rw [mem_evenDistinct]
  refine ⟨fun h i hi ↦ ?_, fun h i _ hi ↦ h i hi⟩
  by_cases him : i ∈ p.parts
  · exact h i him hi
  · rw [Multiset.count_eq_zero_of_notMem him]; exact Nat.zero_le 1

/-- Number $p_{od}(n) = |\mathcal{P}_{od}(n)|$ of partitions of $n$ without repeated odd parts. -/
abbrev pOd (n : ℕ) : ℕ := Nat.Partition.podCount n

lemma pOd_def (n : ℕ) : pOd n = (oddDistinct n).card := Nat.Partition.podCount_def n

/-- Number $p_{ed}(n) = |\mathcal{P}_{ed}(n)|$ of partitions of $n$ without repeated even parts. -/
abbrev pEd (n : ℕ) : ℕ := Nat.Partition.pedCount n

lemma pEd_def (n : ℕ) : pEd n = (evenDistinct n).card := Nat.Partition.pedCount_def n

/-- The finset of partitions of $n$ into distinct odd parts strictly greater than $m$ and
unrestricted even parts. -/
def oddDistinctFrom (n m : ℕ) : Finset n.Partition :=
  (oddDistinct n).filter fun p ↦ ∀ i ∈ p.parts, Odd i → m < i

lemma oddDistinctFrom_def (n m : ℕ) :
    oddDistinctFrom n m =
      (oddDistinct n).filter fun p ↦ ∀ i ∈ p.parts, Odd i → m < i := by rfl

@[simp]
lemma mem_oddDistinctFrom {n m : ℕ} {p : n.Partition} :
    p ∈ oddDistinctFrom n m ↔ p ∈ oddDistinct n ∧ ∀ i ∈ p.parts, Odd i → m < i := by
  simp [oddDistinctFrom_def]

/-- Number $p_{od}(n, m)$ of partitions of $n$ into distinct odd parts $> m$ and arbitrary even
parts. -/
def pOdFrom (n m : ℕ) : ℕ := (oddDistinctFrom n m).card

lemma pOdFrom_def (n m : ℕ) : pOdFrom n m = (oddDistinctFrom n m).card := by rfl

@[simp]
lemma oddDistinctFrom_zero (n : ℕ) : oddDistinctFrom n 0 = oddDistinct n := by
  ext p
  simp only [mem_oddDistinctFrom, and_iff_left_iff_imp]
  intro _ i hi _
  exact p.parts_pos hi

@[simp]
lemma pOdFrom_zero (n : ℕ) : pOdFrom n 0 = pOd n := by
  rw [pOdFrom_def, pOd_def, oddDistinctFrom_zero]

/-! ### 2. Minimal Odd and Minimal Even Excludants -/

/-- Existence of a positive odd integer not occurring in a partition `p`. -/
lemma exists_odd_notMem {n : ℕ} (p : n.Partition) : ∃ k : ℕ, 2 * k + 1 ∉ p.parts := by
  refine ⟨n, fun h ↦ ?_⟩
  have hle := Nat.Partition.le_of_mem_parts h
  omega

/-- Minimal odd excludant $\mathrm{moex}(\lambda)$: the smallest positive odd integer not occurring
as a part of $\lambda$. -/
def moex {n : ℕ} (p : n.Partition) : ℕ :=
  2 * Nat.find (exists_odd_notMem p) + 1

lemma moex_def {n : ℕ} (p : n.Partition) :
    moex p = 2 * Nat.find (exists_odd_notMem p) + 1 := by rfl

/-- `moex p` is always odd. -/
lemma odd_moex {n : ℕ} (p : n.Partition) : Odd (moex p) :=
  ⟨Nat.find (exists_odd_notMem p), by rw [moex_def]⟩

/-- `moex p` is always positive. -/
lemma moex_pos {n : ℕ} (p : n.Partition) : 0 < moex p := by
  rw [moex_def]; omega

/-- `moex p` is not a part of `p`. -/
lemma moex_notMem {n : ℕ} (p : n.Partition) : moex p ∉ p.parts :=
  Nat.find_spec (exists_odd_notMem p)

/-- Every positive odd integer smaller than `moex p` occurs as a part of `p`. -/
lemma mem_of_odd_lt_moex {n : ℕ} {p : n.Partition} {k : ℕ} (hk : 2 * k + 1 < moex p) :
    2 * k + 1 ∈ p.parts := by
  by_contra h
  have hle : Nat.find (exists_odd_notMem p) ≤ k := Nat.find_min' (exists_odd_notMem p) h
  rw [moex_def] at hk
  omega

/-- Exact characterization of `moex p = 2 * k + 1`. -/
lemma moex_eq_iff {n k : ℕ} {p : n.Partition} :
    moex p = 2 * k + 1 ↔ 2 * k + 1 ∉ p.parts ∧ ∀ j < k, 2 * j + 1 ∈ p.parts := by
  constructor
  · intro heq
    refine ⟨heq ▸ moex_notMem p, fun j hj ↦ mem_of_odd_lt_moex (by omega)⟩
  · rintro ⟨hnot, hall⟩
    rw [moex_def]
    have hle : Nat.find (exists_odd_notMem p) ≤ k := Nat.find_min' (exists_odd_notMem p) hnot
    have hge : k ≤ Nat.find (exists_odd_notMem p) := by
      by_contra hlt
      exact Nat.find_spec (exists_odd_notMem p) (hall _ (by omega))
    omega

/-- Characterization of `2 * k < moex p` (equivalently `2 * k + 1 ≤ moex p`). -/
lemma two_mul_lt_moex_iff {n k : ℕ} {p : n.Partition} :
    2 * k < moex p ↔ ∀ j < k, 2 * j + 1 ∈ p.parts := by
  constructor
  · intro h j hj
    exact mem_of_odd_lt_moex (by omega)
  · intro hall
    by_contra hle
    have hspec := moex_notMem p
    rw [moex_def] at hle hspec
    exact hspec (hall (Nat.find (exists_odd_notMem p)) (by omega))

/-- Characterization of `2 * k - 1 < moex p` for `k ≥ 1`. -/
lemma two_mul_sub_one_lt_moex_iff {n k : ℕ} {p : n.Partition} (hk : 1 ≤ k) :
    2 * k - 1 < moex p ↔ ∀ j < k, 2 * j + 1 ∈ p.parts := by
  have hodd := odd_moex p
  rw [← two_mul_lt_moex_iff]
  rcases hodd with ⟨m, hm⟩
  omega

/-- Existence of a positive even integer not occurring in a partition `p`. -/
lemma exists_pos_even_notMem {n : ℕ} (p : n.Partition) : ∃ k : ℕ, 2 * (k + 1) ∉ p.parts := by
  refine ⟨n, fun h ↦ ?_⟩
  have hle := Nat.Partition.le_of_mem_parts h
  omega

/-- Minimal even excludant $\mathrm{meex}(\lambda)$: the smallest positive even integer not
occurring as a part of $\lambda$. -/
def meex {n : ℕ} (p : n.Partition) : ℕ :=
  2 * (Nat.find (exists_pos_even_notMem p) + 1)

lemma meex_def {n : ℕ} (p : n.Partition) :
    meex p = 2 * (Nat.find (exists_pos_even_notMem p) + 1) := by rfl

/-- `meex p` is always even. -/
lemma even_meex {n : ℕ} (p : n.Partition) : Even (meex p) :=
  ⟨Nat.find (exists_pos_even_notMem p) + 1, by rw [meex_def]; ring⟩

/-- `meex p` is always at least `2`. -/
lemma two_le_meex {n : ℕ} (p : n.Partition) : 2 ≤ meex p := by
  rw [meex_def]; omega

/-- `meex p` is not a part of `p`. -/
lemma meex_notMem {n : ℕ} (p : n.Partition) : meex p ∉ p.parts :=
  Nat.find_spec (exists_pos_even_notMem p)

/-- Every positive even integer smaller than `meex p` occurs as a part of `p`. -/
lemma mem_of_pos_even_lt_meex {n : ℕ} {p : n.Partition} {k : ℕ} (hk : 2 * (k + 1) < meex p) :
    2 * (k + 1) ∈ p.parts := by
  by_contra h
  have hle : Nat.find (exists_pos_even_notMem p) ≤ k :=
    Nat.find_min' (exists_pos_even_notMem p) h
  rw [meex_def] at hk
  omega

/-- Exact characterization of `meex p = 2 * (k + 1)`. -/
lemma meex_eq_iff {n k : ℕ} {p : n.Partition} :
    meex p = 2 * (k + 1) ↔ 2 * (k + 1) ∉ p.parts ∧ ∀ j < k, 2 * (j + 1) ∈ p.parts := by
  constructor
  · intro heq
    refine ⟨heq ▸ meex_notMem p, fun j hj ↦ mem_of_pos_even_lt_meex (by omega)⟩
  · rintro ⟨hnot, hall⟩
    rw [meex_def]
    have hle : Nat.find (exists_pos_even_notMem p) ≤ k :=
      Nat.find_min' (exists_pos_even_notMem p) hnot
    have hge : k ≤ Nat.find (exists_pos_even_notMem p) := by
      by_contra hlt
      exact Nat.find_spec (exists_pos_even_notMem p) (hall _ (by omega))
    omega

/-- Characterization of `2 * k < meex p`. -/
lemma two_mul_lt_meex_iff {n k : ℕ} {p : n.Partition} :
    2 * k < meex p ↔ ∀ j < k, 2 * (j + 1) ∈ p.parts := by
  constructor
  · intro h j hj
    exact mem_of_pos_even_lt_meex (by omega)
  · intro hall
    by_contra hle
    have hspec := meex_notMem p
    rw [meex_def] at hle hspec
    exact hspec (hall (Nat.find (exists_pos_even_notMem p)) (by omega))

/-- Characterization of `Nat.Partition.mex p = m` via membership in `p.parts`. -/
lemma mex_eq_iff_mem {n m : ℕ} {p : n.Partition} :
    p.mex = m ↔ 0 < m ∧ m ∉ p.parts ∧ ∀ t, 0 < t → t < m → t ∈ p.parts := by
  rw [Nat.Partition.mex_eq_iff]
  simp only [Multiset.count_eq_zero, Multiset.count_pos]

/-! ### 3. Largest Part and Maximal Excludants -/

/-- The largest part $a(\lambda)$ of a partition $\lambda$, or $0$ for the empty partition. -/
abbrev largestPart {n : ℕ} (p : n.Partition) : ℕ :=
  p.largestPart

lemma largestPart_def {n : ℕ} (p : n.Partition) :
    largestPart p = p.parts.toFinset.sup id := by
  by_cases hn : n = 0
  · subst hn
    simp [largestPart, Nat.Partition.largestPart_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    apply le_antisymm
    · exact Finset.le_sup (f := id)
        (Multiset.mem_toFinset.mpr (Nat.Partition.largestPart_mem_parts hpos p))
    · rw [Finset.sup_le_iff]
      intro x hx
      exact Nat.Partition.le_largestPart_of_mem (Multiset.mem_toFinset.mp hx)

lemma le_largestPart {n : ℕ} {p : n.Partition} {x : ℕ} (hx : x ∈ p.parts) :
    x ≤ largestPart p :=
  Nat.Partition.le_largestPart_of_mem hx

lemma largestPart_le_iff {n k : ℕ} {p : n.Partition} :
    largestPart p ≤ k ↔ ∀ x ∈ p.parts, x ≤ k := by
  rw [largestPart_def, Finset.sup_le_iff]
  simp only [Multiset.mem_toFinset, id_eq]

lemma largestPart_eq_zero_iff {n : ℕ} {p : n.Partition} :
    largestPart p = 0 ↔ p.parts = 0 := by
  constructor
  · intro h
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hpos := p.parts_pos hx
    have hle := le_largestPart hx
    omega
  · intro h
    simp [largestPart_def, h]

lemma largestPart_mem {n : ℕ} {p : n.Partition} (hp : p.parts ≠ 0) :
    largestPart p ∈ p.parts := by
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hp
    exact lt_of_lt_of_le (p.parts_pos hx) (Nat.Partition.le_of_mem_parts hx)
  exact Nat.Partition.largestPart_mem_parts hn p

/-- Maximal excludant $\mathrm{max}(\lambda)$: the largest non-negative integer strictly smaller
than the largest part $a(\lambda)$ that does not occur in $\lambda$ ($0$ if empty). -/
def maxEx {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (largestPart p)).filter fun k ↦ k ∉ p.parts).sup id

lemma maxEx_def {n : ℕ} (p : n.Partition) :
    maxEx p = ((Finset.range (largestPart p)).filter fun k ↦ k ∉ p.parts).sup id := by rfl

/-- Exact characterization of `maxEx p = m` for a nonempty partition `p`. -/
lemma maxEx_eq_iff {n m : ℕ} {p : n.Partition} (hp : p.parts ≠ 0) :
    maxEx p = m ↔
      m < largestPart p ∧ m ∉ p.parts ∧ ∀ t, m < t → t < largestPart p → t ∈ p.parts := by
  set S := (Finset.range (largestPart p)).filter fun k ↦ k ∉ p.parts
  have hpos : 0 < largestPart p := Nat.pos_of_ne_zero (mt largestPart_eq_zero_iff.mp hp)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, fun h ↦ by
    have := p.parts_pos h; omega⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hsup_mem : maxEx p ∈ S := by
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
    rw [maxEx_def, hsup]; exact ha
  constructor
  · rintro rfl
    have hmem := Finset.mem_filter.mp hsup_mem
    refine ⟨Finset.mem_range.mp hmem.1, hmem.2, fun t hmt htl ↦ ?_⟩
    by_contra htnot
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htl, htnot⟩
    have hle : t ≤ maxEx p := Finset.le_sup (f := id) htS
    omega
  · rintro ⟨hml, hmnot, hall⟩
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hml, hmnot⟩
    apply le_antisymm
    · rw [maxEx_def, Finset.sup_le_iff]
      intro t ht
      have htf := Finset.mem_filter.mp ht
      simp only [id_eq]
      by_contra hgt
      exact htf.2 (hall t (by omega) (Finset.mem_range.mp htf.1))
    · exact Finset.le_sup (f := id) hmS

/-- Maximal odd excludant $\mathrm{moax}(\lambda)$: the largest positive odd integer strictly
smaller than $a(\lambda)$ that is not a part of $\lambda$, or $0$ if none exists. -/
def moax {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (largestPart p)).filter fun k ↦ Odd k ∧ k ∉ p.parts).sup id

lemma moax_def {n : ℕ} (p : n.Partition) :
    moax p =
      ((Finset.range (largestPart p)).filter fun k ↦ Odd k ∧ k ∉ p.parts).sup id := by rfl

/-- Maximal even excludant $\mathrm{meax}(\lambda)$: the largest non-negative even integer
strictly smaller than $a(\lambda)$ that is not a part of $\lambda$. -/
def meax {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (largestPart p)).filter fun k ↦ Even k ∧ k ∉ p.parts).sup id

lemma meax_def {n : ℕ} (p : n.Partition) :
    meax p =
      ((Finset.range (largestPart p)).filter fun k ↦ Even k ∧ k ∉ p.parts).sup id := by rfl

/-- Largest odd part $a(\lambda_{od})$ of `p`, or `0` if `p` has no odd parts. -/
def largestOddPart {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.toFinset.filter Odd).sup id

lemma largestOddPart_def {n : ℕ} (p : n.Partition) :
    largestOddPart p = (p.parts.toFinset.filter Odd).sup id := by rfl

/-- Odd-component maximal odd excludant: the largest odd integer strictly smaller than the
largest odd part $a(\lambda_{od})$ not occurring in $\lambda$, or $0$ if none exists. -/
def moaxOdd {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (largestOddPart p)).filter fun k ↦ Odd k ∧ k ∉ p.parts).sup id

lemma moaxOdd_def {n : ℕ} (p : n.Partition) :
    moaxOdd p =
      ((Finset.range (largestOddPart p)).filter fun k ↦ Odd k ∧ k ∉ p.parts).sup id := by rfl

/-- Exact characterization of `moaxOdd p = 2 * k - 1` for `k ≥ 1`. -/
lemma moaxOdd_eq_iff {n k : ℕ} {p : n.Partition} (hk : 1 ≤ k) :
    moaxOdd p = 2 * k - 1 ↔
      2 * k - 1 < largestOddPart p ∧ 2 * k - 1 ∉ p.parts ∧
        ∀ t, Odd t → 2 * k - 1 < t → t < largestOddPart p → t ∈ p.parts := by
  let S := (Finset.range (largestOddPart p)).filter fun j ↦ Odd j ∧ j ∉ p.parts
  have hS : moaxOdd p = S.sup id := moaxOdd_def p
  constructor
  · intro heq
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hS, hempty, Finset.sup_empty, Nat.bot_eq_zero] at heq
      omega
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
    have haeq : a = 2 * k - 1 := by
      have : id a = moaxOdd p := by rw [hS, hsup]
      simpa [heq] using this
    subst haeq
    have hmem := Finset.mem_filter.mp ha
    refine ⟨Finset.mem_range.mp hmem.1, hmem.2.2, fun t htodd hgt hlt ↦ ?_⟩
    by_contra htnot
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, htodd, htnot⟩
    have hle : t ≤ moaxOdd p := by rw [hS]; exact Finset.le_sup (f := id) htS
    omega
  · rintro ⟨hlt, hnot, hall⟩
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    have hmS : 2 * k - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hodd, hnot⟩
    apply le_antisymm
    · rw [hS, Finset.sup_le_iff]
      intro t ht
      have htf := Finset.mem_filter.mp ht
      simp only [id_eq]
      by_contra hgt
      exact htf.2.2 (hall t htf.2.1 (by omega) (Finset.mem_range.mp htf.1))
    · rw [hS]; exact Finset.le_sup (f := id) hmS

/-- Largest even part $a(\lambda_{er})$ of `p`, or `0` if `p` has no even parts. -/
def largestEvenPart {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.toFinset.filter Even).sup id

lemma largestEvenPart_def {n : ℕ} (p : n.Partition) :
    largestEvenPart p = (p.parts.toFinset.filter Even).sup id := by rfl

/-- Even-component maximal even excludant: the largest non-negative even integer strictly smaller
than the largest even part $a(\lambda_{er})$ not occurring in $\lambda$. -/
def meaxEven {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.range (largestEvenPart p)).filter fun k ↦ Even k ∧ k ∉ p.parts).sup id

lemma meaxEven_def {n : ℕ} (p : n.Partition) :
    meaxEven p =
      ((Finset.range (largestEvenPart p)).filter fun k ↦ Even k ∧ k ∉ p.parts).sup id := by rfl

/-- Exact characterization of `meaxEven p = 2 * k` for `k ≥ 1`. -/
lemma meaxEven_eq_iff {n k : ℕ} {p : n.Partition} (hk : 1 ≤ k) :
    meaxEven p = 2 * k ↔
      2 * k < largestEvenPart p ∧ 2 * k ∉ p.parts ∧
        ∀ t, Even t → 2 * k < t → t < largestEvenPart p → t ∈ p.parts := by
  let S := (Finset.range (largestEvenPart p)).filter fun j ↦ Even j ∧ j ∉ p.parts
  have hS : meaxEven p = S.sup id := meaxEven_def p
  constructor
  · intro heq
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hS, hempty, Finset.sup_empty, Nat.bot_eq_zero] at heq
      omega
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hne id
    have haeq : a = 2 * k := by
      have : id a = meaxEven p := by rw [hS, hsup]
      simpa [heq] using this
    subst haeq
    have hmem := Finset.mem_filter.mp ha
    refine ⟨Finset.mem_range.mp hmem.1, hmem.2.2, fun t heven hgt hlt ↦ ?_⟩
    by_contra htnot
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heven, htnot⟩
    have hle : t ≤ meaxEven p := by rw [hS]; exact Finset.le_sup (f := id) htS
    omega
  · rintro ⟨hlt, hnot, hall⟩
    have heven : Even (2 * k) := ⟨k, by omega⟩
    have hmS : 2 * k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heven, hnot⟩
    apply le_antisymm
    · rw [hS, Finset.sup_le_iff]
      intro t ht
      have htf := Finset.mem_filter.mp ht
      simp only [id_eq]
      by_contra hgt
      exact htf.2.2 (hall t htf.2.1 (by omega) (Finset.mem_range.mp htf.1))
    · rw [hS]; exact Finset.le_sup (f := id) hmS

/-! ### 4. Partition Counting and Summatory Statistics -/

/-- Number $a^o_{od}(n)$ of partitions in $\mathcal{P}_{od}(n)$ with odd minimal excludant
(`\label{def2}`). -/
noncomputable def aOddOd (n : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ Odd p.mex).card

lemma aOddOd_def (n : ℕ) :
    aOddOd n = ((oddDistinct n).filter fun p ↦ Odd p.mex).card := by rfl

/-- Number $a^e_{od}(n)$ of partitions in $\mathcal{P}_{od}(n)$ with even minimal excludant
(`\label{def2}`). -/
noncomputable def aEvenOd (n : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ Even p.mex).card

lemma aEvenOd_def (n : ℕ) :
    aEvenOd n = ((oddDistinct n).filter fun p ↦ Even p.mex).card := by rfl

/-- Partition identity $a^o_{od}(n) + a^e_{od}(n) = p_{od}(n)$. -/
lemma aOddOd_add_aEvenOd (n : ℕ) : aOddOd n + aEvenOd n = pOd n := by
  classical
  rw [aOddOd_def, aEvenOd_def, pOd_def]
  have h : (oddDistinct n).filter (fun p ↦ Even p.mex) =
      (oddDistinct n).filter (fun p ↦ ¬ Odd p.mex) := by
    ext p; simp [Nat.not_odd_iff_even]
  rw [h, Finset.card_filter_add_card_filter_not]

/-- Sum $\sigma_{od}\mathrm{moex}(n)$ of $\mathrm{moex}(\lambda)$ over $\mathcal{P}_{od}(n)$
(`\label{def3}`). -/
def sigmaOdMoex (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, moex p

lemma sigmaOdMoex_def (n : ℕ) :
    sigmaOdMoex n = ∑ p ∈ oddDistinct n, moex p := by rfl

/-- Sum $\sigma_{od}\mathrm{meex}(n)$ of $\mathrm{meex}(\lambda)$ over $\mathcal{P}_{od}(n)$
(`\label{def3}`). -/
def sigmaOdMeex (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, meex p

lemma sigmaOdMeex_def (n : ℕ) :
    sigmaOdMeex n = ∑ p ∈ oddDistinct n, meex p := by rfl

/-- Bivariate count $p_{od,e}(n, j)$ of partitions in $\mathcal{P}_{od}(n)$ having exactly $j$
even parts strictly greater than their minimal even excludant (counted with multiplicity, matching
the generating function in Section 3 of `arXiv:2603.13915v1`). -/
def pOdE (n j : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ (p.parts.filter fun x ↦ Even x ∧ meex p < x).card = j).card

lemma pOdE_def (n j : ℕ) :
    pOdE n j = ((oddDistinct n).filter fun p ↦
      (p.parts.filter fun x ↦ Even x ∧ meex p < x).card = j).card := by rfl

/-- Literal reading of Theorem `\label{thm_meex-4e}` counting all parts (both odd and even)
strictly greater than `meex p` (used to record the wording omission in
`README.md#formalization-notes`). -/
def pOdEAll (n j : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ (p.parts.filter fun x ↦ meex p < x).card = j).card

lemma pOdEAll_def (n j : ℕ) :
    pOdEAll n j = ((oddDistinct n).filter fun p ↦
      (p.parts.filter fun x ↦ meex p < x).card = j).card := by rfl

/-- Bivariate count $p_{4,e}(n, j)$ of partitions of $n$ whose even parts are all multiples of $4$
and which contain exactly $j$ even parts (`\label{thm_meex-4e}`). -/
def pFourE (n j : ℕ) : ℕ :=
  (Finset.univ.filter fun p : n.Partition ↦
    (∀ x ∈ p.parts, Even x → 4 ∣ x) ∧ (p.parts.filter Even).card = j).card

lemma pFourE_def (n j : ℕ) :
    pFourE n j = (Finset.univ.filter fun p : n.Partition ↦
      (∀ x ∈ p.parts, Even x → 4 ∣ x) ∧ (p.parts.filter Even).card = j).card := by rfl

/-- Number $\overline{a}^o_{od}(n)$ of nonempty partitions in $\mathcal{P}_{od}(n)$ with odd
maximal excludant (`\label{def6}`). -/
def aBarOddOd (n : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ p.parts ≠ 0 ∧ Odd (maxEx p)).card

lemma aBarOddOd_def (n : ℕ) :
    aBarOddOd n = ((oddDistinct n).filter fun p ↦ p.parts ≠ 0 ∧ Odd (maxEx p)).card := by rfl

/-- Number $\overline{a}^e_{od}(n)$ of nonempty partitions in $\mathcal{P}_{od}(n)$ with even
maximal excludant (`\label{def6}`). -/
def aBarEvenOd (n : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ p.parts ≠ 0 ∧ Even (maxEx p)).card

lemma aBarEvenOd_def (n : ℕ) :
    aBarEvenOd n = ((oddDistinct n).filter fun p ↦ p.parts ≠ 0 ∧ Even (maxEx p)).card := by rfl

/-- Sum $\sigma_{od}\mathrm{moax}(n)$ of $\mathrm{moax}(\lambda)$ over $\mathcal{P}_{od}(n)$
(`\label{def7}`). -/
def sigmaOdMoax (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, moax p

lemma sigmaOdMoax_def (n : ℕ) :
    sigmaOdMoax n = ∑ p ∈ oddDistinct n, moax p := by rfl

/-- Sum $\sigma_{od}\mathrm{meax}(n)$ of $\mathrm{meax}(\lambda)$ over $\mathcal{P}_{od}(n)$
(`\label{def7}`). -/
def sigmaOdMeax (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, meax p

lemma sigmaOdMeax_def (n : ℕ) :
    sigmaOdMeax n = ∑ p ∈ oddDistinct n, meax p := by rfl

/-- Sum of the odd-component maximal odd excludant `moaxOdd` over $\mathcal{P}_{od}(n)$. -/
def sigmaOdMoaxOdd (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, moaxOdd p

lemma sigmaOdMoaxOdd_def (n : ℕ) :
    sigmaOdMoaxOdd n = ∑ p ∈ oddDistinct n, moaxOdd p := by rfl

/-- Sum of the even-component maximal even excludant `meaxEven` over $\mathcal{P}_{od}(n)$. -/
def sigmaOdMeaxEven (n : ℕ) : ℕ :=
  ∑ p ∈ oddDistinct n, meaxEven p

lemma sigmaOdMeaxEven_def (n : ℕ) :
    sigmaOdMeaxEven n = ∑ p ∈ oddDistinct n, meaxEven p := by rfl

/-- Number $a^o_{ed}(n)$ of partitions in $\mathcal{P}_{ed}(n)$ with odd minimal excludant
(`\label{evneq1}`). -/
noncomputable def aOddEd (n : ℕ) : ℕ :=
  ((evenDistinct n).filter fun p ↦ Odd p.mex).card

lemma aOddEd_def (n : ℕ) :
    aOddEd n = ((evenDistinct n).filter fun p ↦ Odd p.mex).card := by rfl

/-- Number $a^e_{ed}(n)$ of partitions in $\mathcal{P}_{ed}(n)$ with even minimal excludant
(`\label{evneq1}`). -/
noncomputable def aEvenEd (n : ℕ) : ℕ :=
  ((evenDistinct n).filter fun p ↦ Even p.mex).card

lemma aEvenEd_def (n : ℕ) :
    aEvenEd n = ((evenDistinct n).filter fun p ↦ Even p.mex).card := by rfl

/-- Sum $\sigma_{ed}\mathrm{moex}(n)$ of $\mathrm{moex}(\lambda)$ over $\mathcal{P}_{ed}(n)$
(`\label{eveqn2}`). -/
def sigmaEdMoex (n : ℕ) : ℕ :=
  ∑ p ∈ evenDistinct n, moex p

lemma sigmaEdMoex_def (n : ℕ) :
    sigmaEdMoex n = ∑ p ∈ evenDistinct n, moex p := by rfl

/-- Sum $\sigma_{ed}\mathrm{meex}(n)$ of $\mathrm{meex}(\lambda)$ over $\mathcal{P}_{ed}(n)$
(`\label{eveqn2}`). -/
def sigmaEdMeex (n : ℕ) : ℕ :=
  ∑ p ∈ evenDistinct n, meex p

lemma sigmaEdMeex_def (n : ℕ) :
    sigmaEdMeex n = ∑ p ∈ evenDistinct n, meex p := by rfl

/-! ### 5. Special $q$-Series Functions -/

/-- Andrews' Nahm-type sum $v_2(q) = \sum_{n=0}^{\infty} \frac{q^{2n^2 - n}}{(-q; q^2)_n}$. -/
noncomputable def andrewsV2 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 - n) / TauCeti.qPochhammer (-q) (q ^ 2) n

lemma andrewsV2_def (q : ℂ) :
    andrewsV2 q = ∑' n : ℕ, q ^ (2 * n ^ 2 - n) / TauCeti.qPochhammer (-q) (q ^ 2) n := by rfl

/-- Cohen's companion function
$\sigma^*(q) = 2 \sum_{n=1}^{\infty} \frac{(-1)^n q^{n^2}}{(q; q^2)_n}$ (`\label{cohensigma}`). -/
noncomputable def cohenSigmaStar (q : ℂ) : ℂ :=
  2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer q (q ^ 2) (n + 1)

lemma cohenSigmaStar_def (q : ℂ) :
    cohenSigmaStar q =
      2 * ∑' n : ℕ,
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by rfl

/-- At `-q`, the signs in `cohenSigmaStar (-q)` cancel since `(-1)^{n+1} * (-1)^{(n+1)^2} = 1`. -/
lemma cohenSigmaStar_neg (q : ℂ) :
    cohenSigmaStar (-q) =
      2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by
  rw [cohenSigmaStar_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hsq : (-q) ^ 2 = q ^ 2 := neg_sq q
  rw [hsq, neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add]
  have heven : Even ((n + 1) + (n + 1) ^ 2) := by
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k + 2 * k ^ 2, by rw [hk]; ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
  rw [heven.neg_one_pow, one_mul]

/-- Ramanujan's third-order mock theta function
$\nu(q) = \sum_{n=0}^{\infty} \frac{q^{n(n+1)}}{(-q; q^2)_{n+1}}$. -/
noncomputable def ramanujanNu (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1)

lemma ramanujanNu_def (q : ℂ) :
    ramanujanNu q =
      ∑' n : ℕ, q ^ (n * (n + 1)) / TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) := by rfl

/-- At `-q`, `ramanujanNu (-q) = ∑' n, q^{n(n+1)} / (q; q^2)_{n+1}`. -/
lemma ramanujanNu_neg (q : ℂ) :
    ramanujanNu (-q) = ∑' n : ℕ, q ^ (n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
  rw [ramanujanNu_def]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, neg_sq, neg_eq_neg_one_mul q, mul_pow]
  have heven : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  rw [heven.neg_one_pow, one_mul]

/-- Ramanujan's $\sigma(q)$ function
$\sigma(q) = \sum_{n=0}^{\infty} \frac{q^{n(n+1)/2}}{(-q; q)_n}$ (`\label{sigma}`). -/
noncomputable def ramanujanSigma (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n

lemma ramanujanSigma_def (q : ℂ) :
    ramanujanSigma q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (-q) q n := by rfl

/-! ### 6. Small-Value Sanity Checks -/

lemma pOd_zero : pOd 0 = 1 := by
  rw [pOd_def]
  have h : oddDistinct 0 = {default} := by
    ext p
    simp [Unique.eq_default p]
  rw [h, Finset.card_singleton]

lemma pEd_zero : pEd 0 = 1 := by
  rw [pEd_def]
  have h : evenDistinct 0 = {default} := by
    ext p
    simp [Unique.eq_default p]
  rw [h, Finset.card_singleton]

@[simp]
lemma aBarOddOd_zero : aBarOddOd 0 = 0 := by
  rw [aBarOddOd_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  simp

@[simp]
lemma aBarEvenOd_zero : aBarEvenOd 0 = 0 := by
  rw [aBarEvenOd_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  simp

end Papers.arxiv_2603_13915
