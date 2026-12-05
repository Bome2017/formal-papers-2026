module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orion Shtrezi, "The greedy 3-sumfree
   sequence $S_{1,g,g+1}$", arXiv:2606.17447, https://arxiv.org/abs/2606.17447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Preliminaries for the Greedy 3-Sumfree Sequence $S_{1,g,g+1}$

This module develops the foundational definitions, interval-sumset identities, greedy sequence
machinery, and periodic block decomposition used in the characterization of the greedy 3-sumfree
sequence $S_{1,g,g+1}$ under standard Lean axioms.

For subsets of `ℤ`, we define the restricted 2-sumset `twoSumSet` ($\widehat{2}X$) and restricted
3-sumset `threeSumSet` ($\widehat{3}X$) of pairwise distinct summands, establish the Minkowski
interval identities `Icc_add_Icc` and `singleton_add_Icc` together with the restricted interval
identities `twoSumSet_Icc` and `threeSumSet_Icc`, and construct the general greedy 3-sumfree
sequence `greedyThreeSumfreeSeq` ($S_{x,y,z}$) along with its inductive range membership
characterization `mem_range_greedyThreeSumfreeSeq_iff_of_gt`. For an integer parameter $g \ge 2$,
we then define the periodic interval blocks `blockI` ($I_k$) and `blockJ` ($J_k$), the target set
`admittedSet` ($A_g$), its pairwise disjoint partition and modulo-$(10g+3)$ characterization, and
the `IsForced` predicate for sums of three distinct elements of $A_g$.

## Main declarations

* `Papers.arxiv_2606_17447.twoSumSet`: the restricted 2-sumset
  $\widehat{2}X = \{x + y : x, y \in X,\; x < y\}$ of a set $X \subseteq \mathbb{Z}$.
* `Papers.arxiv_2606_17447.threeSumSet`: the restricted 3-sumset
  $\widehat{3}X = \{x + y + z : x, y, z \in X,\; x < y < z\}$ of a set $X \subseteq \mathbb{Z}$.
* `Papers.arxiv_2606_17447.Icc_add_Icc`, `Papers.arxiv_2606_17447.singleton_add_Icc`:
  Minkowski sum identities for closed integer intervals.
* `Papers.arxiv_2606_17447.twoSumSet_Icc`, `Papers.arxiv_2606_17447.threeSumSet_Icc`:
  exact closed-interval formulas for $\widehat{2}[u, v]$ and $\widehat{3}[u, v]$.
* `Papers.arxiv_2606_17447.greedyThreeSumfreeSeq`: the greedy 3-sumfree sequence $S_{x,y,z}$
  starting with $x, y, z$ and choosing at each step the least positive integer exceeding the
  preceding term that is not a sum of three distinct earlier terms.
* `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff_of_gt`: for $0 < x < y < z < w$,
  $w$ belongs to the range of $S_{x,y,z}$ if and only if
  $w \notin \widehat{3}(S_{x,y,z} \cap (-\infty, w))$.
* `Papers.arxiv_2606_17447.blockI`, `Papers.arxiv_2606_17447.blockJ`: the periodic blocks
  $I_k = k(10g+3) + [g, 2g]$ and $J_k = k(10g+3) + [6g+2, 7g+1]$ for $k \in \mathbb{N}$.
* `Papers.arxiv_2606_17447.admittedSet`: the candidate set
  $A_g = \{1, 2g+1, 6g+1\} \cup \bigcup_{k \ge 0} (I_k \cup J_k)$.
* `Papers.arxiv_2606_17447.mem_admittedSet_iff_mod`,
  `Papers.arxiv_2606_17447.mem_admittedSet_iff_mod_of_nonneg`: congruence characterization of
  $A_g$ modulo $10g + 3$.
* `Papers.arxiv_2606_17447.IsForced`: the predicate $n \in \widehat{3}A_g$ asserting that $n$ is
  a sum of three distinct elements of $A_g$, together with `isForced_iff_mem_threeSumSet_Iio`.

## Source correspondence

* `\label{sec:intro}` (Section 1): definition of the greedy 3-sumfree sequence $S_{x,y,z}$ for
  positive integers $x < y < z$ (`IsGreedyThreeSumfreeCand`, `greedyThreeSumfreeNext`,
  `greedyThreeSumfreeSeq`, `strictMono_greedyThreeSumfreeSeq`, `greedyThreeSumfreeSeq_pos`,
  `mem_range_greedyThreeSumfreeSeq_iff_of_gt`) and closed integer intervals `[u, v]` (`Set.Icc`).
* `\label{sec:prelim}` (Section 2) and `\label{eq:hat-identities}`: Minkowski sumsets on
  $\mathcal{P}(\mathbb{Z})$, restricted sumsets $\widehat{2}X$ (`twoSumSet`) and $\widehat{3}X$
  (`threeSumSet`), interval identities $\widehat{2}[u, v] = [2u+1, 2v-1]$ (`twoSumSet_Icc`) and
  $\widehat{3}[u, v] = [3u+3, 3v-3]$ (`threeSumSet_Icc`), blocks $I_k$ (`blockI`) and $J_k$
  (`blockJ`), set $A_g$ (`admittedSet`), pairwise disjointness of $\{1\}$, $\{2g+1\}$, $\{6g+1\}$,
  $I_k$, and $J_k$, congruence reformulation (`mem_admittedSet_iff_mod`), and forced integers
  (`IsForced`, `isForced_iff_mem_threeSumSet_Iio`).

## Formalization Notes

In `arXiv:2606.17447`, equation `\eqref{eq:main}` states the modulo-$(10g+3)$ characterization
of $S_{1,g,g+1}$ for an unqualified variable $z$ while $S_{1,g,g+1}$ consists solely of positive
integers; negative integers such as $z = -(8g+3)$ satisfy
$z \bmod (10g+3) = 2g \in [g, 2g]$ under Euclidean residue in $[0, 10g+2]$ without belonging to
$A_g$ or $S_{1,g,g+1}$. Here `mem_admittedSet_iff_mod` includes the explicit nonnegativity guard
`0 ≤ z` on the periodic branch, and `mem_admittedSet_iff_mod_of_nonneg` recovers the literal
formula for `0 ≤ z`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_17447

/-! ### Restricted 2-sumsets and 3-sumsets on `ℤ` -/

/-- The restricted 2-sumset $\widehat{2}X = \{x + y : x, y \in X,\; x < y\}$ of a set of integers
$X \subseteq \mathbb{Z}$, consisting of all sums of two distinct elements of $X$. -/
def twoSumSet (X : Set ℤ) : Set ℤ :=
  {s : ℤ | ∃ x ∈ X, ∃ y ∈ X, x < y ∧ x + y = s}

/-- Unfolding identity for `twoSumSet`. -/
theorem twoSumSet_def (X : Set ℤ) :
    twoSumSet X = {s : ℤ | ∃ x ∈ X, ∃ y ∈ X, x < y ∧ x + y = s} := by
  rfl

@[simp, grind =]
theorem mem_twoSumSet {X : Set ℤ} {s : ℤ} :
    s ∈ twoSumSet X ↔ ∃ x ∈ X, ∃ y ∈ X, x < y ∧ x + y = s := by
  rfl

/-- An integer belongs to `twoSumSet X` if and only if it is the sum of two distinct elements of
`X`. -/
theorem mem_twoSumSet_iff_ne {X : Set ℤ} {s : ℤ} :
    s ∈ twoSumSet X ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x + y = s := by
  rw [mem_twoSumSet]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, ne_of_lt hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, hx, y, hy, hxy, rfl⟩
    · exact ⟨y, hy, x, hx, hyx, add_comm y x⟩

/-- Monotonicity of `twoSumSet` with respect to subset inclusion. -/
theorem twoSumSet_mono {X Y : Set ℤ} (hXY : X ⊆ Y) : twoSumSet X ⊆ twoSumSet Y := by
  rintro s ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, hXY hx, y, hXY hy, hxy, rfl⟩

@[simp]
theorem twoSumSet_empty : twoSumSet ∅ = ∅ := by
  ext s
  simp

@[simp]
theorem twoSumSet_singleton (a : ℤ) : twoSumSet {a} = ∅ := by
  ext s
  simp

/-- If `X ⊆ ℤ` is finite, then its restricted 2-sumset `twoSumSet X` is finite. -/
theorem Set.Finite.twoSumSet {X : Set ℤ} (hX : X.Finite) : (twoSumSet X).Finite := by
  refine (hX.add hX).subset ?_
  rintro s ⟨x, hx, y, hy, _, rfl⟩
  exact Set.add_mem_add hx hy

/-- The restricted 3-sumset $\widehat{3}X = \{x + y + z : x, y, z \in X,\; x < y < z\}$ of a set
of integers $X \subseteq \mathbb{Z}$, consisting of all sums of three pairwise distinct elements
of $X$. -/
def threeSumSet (X : Set ℤ) : Set ℤ :=
  {s : ℤ | ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧ x + y + z = s}

/-- Unfolding identity for `threeSumSet`. -/
theorem threeSumSet_def (X : Set ℤ) :
    threeSumSet X = {s : ℤ | ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧ x + y + z = s} := by
  rfl

@[simp, grind =]
theorem mem_threeSumSet {X : Set ℤ} {s : ℤ} :
    s ∈ threeSumSet X ↔ ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧ x + y + z = s := by
  rfl

private lemma mem_threeSumSet_of_lt_of_ne {X : Set ℤ} {a b c : ℤ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
    a + b + c ∈ threeSumSet X := by
  rcases lt_or_gt_of_ne hac with hac' | hca
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb
    · exact ⟨a, ha, b, hb, c, hc, hab, hbc', rfl⟩
    · refine ⟨a, ha, c, hc, b, hb, hac', hcb, ?_⟩
      omega
  · refine ⟨c, hc, a, ha, b, hb, hca, hab, ?_⟩
    omega

/-- An integer belongs to `threeSumSet X` if and only if it is the sum of three pairwise distinct
elements of `X`. -/
theorem mem_threeSumSet_iff_pairwise_ne {X : Set ℤ} {s : ℤ} :
    s ∈ threeSumSet X ↔
      ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = s := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, by omega, by omega, by omega, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl⟩
    rcases lt_or_gt_of_ne hab with hab' | hba
    · exact mem_threeSumSet_of_lt_of_ne ha hb hc hab' hac hbc
    · convert mem_threeSumSet_of_lt_of_ne hb ha hc hba hbc hac using 1
      omega

/-- Monotonicity of `threeSumSet` with respect to subset inclusion. -/
theorem threeSumSet_mono {X Y : Set ℤ} (hXY : X ⊆ Y) : threeSumSet X ⊆ threeSumSet Y := by
  rintro s ⟨x, hx, y, hy, z, hz, hxy, hyz, rfl⟩
  exact ⟨x, hXY hx, y, hXY hy, z, hXY hz, hxy, hyz, rfl⟩

@[simp]
theorem threeSumSet_empty : threeSumSet ∅ = ∅ := by
  ext s
  simp

@[simp]
theorem threeSumSet_singleton (a : ℤ) : threeSumSet {a} = ∅ := by
  ext s
  simp

/-- If `X ⊆ ℤ` is finite, then its restricted 3-sumset `threeSumSet X` is finite. -/
theorem Set.Finite.threeSumSet {X : Set ℤ} (hX : X.Finite) : (threeSumSet X).Finite := by
  refine ((hX.add hX).add hX).subset ?_
  rintro s ⟨x, hx, y, hy, z, hz, _, _, rfl⟩
  exact Set.add_mem_add (Set.add_mem_add hx hy) hz

/-! ### Interval sumset identities and disjointness bridges -/

/-- Minkowski sum of two nonempty closed integer intervals `[a, b]` and `[c, d]`. -/
theorem Icc_add_Icc {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) := by
  ext s
  simp only [Set.mem_add, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    by_cases hs : s ≤ b + c
    · exact ⟨s - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, s - b, ⟨by omega, by omega⟩, by omega⟩

/-- Translating a closed integer interval `[a, b]` by a singleton `{c}` yields `[c + a, c + b]`
unconditionally (including when `a > b`, in which case both sides are empty). -/
theorem singleton_add_Icc (c a b : ℤ) :
    ({c} : Set ℤ) + Set.Icc a b = Set.Icc (c + a) (c + b) := by
  ext s
  simp only [Set.singleton_add, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨s - c, ⟨by omega, by omega⟩, by omega⟩

/-- Exact closed-interval formula $\widehat{2}[u, v] = [2u + 1, 2v - 1]$ for the restricted
2-sumset of any integer interval $[u, v]$ (both sides are empty when $u \ge v$). -/
theorem twoSumSet_Icc (u v : ℤ) :
    twoSumSet (Set.Icc u v) = Set.Icc (2 * u + 1) (2 * v - 1) := by
  ext s
  simp only [mem_twoSumSet, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, y, ⟨huy, hyv⟩, hxy, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    by_cases hs : s ≤ u + v
    · exact ⟨u, ⟨le_rfl, by omega⟩, s - u, ⟨by omega, by omega⟩, by omega, by omega⟩
    · exact ⟨s - v, ⟨by omega, by omega⟩, v, ⟨by omega, le_rfl⟩, by omega, by omega⟩

/-- Exact closed-interval formula $\widehat{3}[u, v] = [3u + 3, 3v - 3]$ for the restricted
3-sumset of any integer interval $[u, v]$ (both sides are empty when $v - u \le 1$). -/
theorem threeSumSet_Icc (u v : ℤ) :
    threeSumSet (Set.Icc u v) = Set.Icc (3 * u + 3) (3 * v - 3) := by
  ext s
  simp only [mem_threeSumSet, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, y, ⟨huy, hyv⟩, z, ⟨huz, hzv⟩, hxy, hyz, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    by_cases hs1 : s ≤ 2 * u + 1 + v
    · exact ⟨u, ⟨le_rfl, by omega⟩, u + 1, ⟨by omega, by omega⟩, s - 2 * u - 1,
        ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · by_cases hs2 : s ≤ u + 2 * v - 1
      · exact ⟨u, ⟨le_rfl, by omega⟩, s - u - v, ⟨by omega, by omega⟩, v,
          ⟨by omega, le_rfl⟩, by omega, by omega, by omega⟩
      · exact ⟨s - 2 * v + 1, ⟨by omega, by omega⟩, v - 1, ⟨by omega, by omega⟩, v,
          ⟨by omega, le_rfl⟩, by omega, by omega, by omega⟩

/-- Adding a singled-out element `c ∈ A \ X` to the restricted 2-sumset of `X ⊆ A` produces sums
of three pairwise distinct elements of `A`. -/
theorem singleton_add_twoSumSet_subset_threeSumSet {A X : Set ℤ} {c : ℤ}
    (hc : c ∈ A) (hX : X ⊆ A) (hcX : c ∉ X) :
    ({c} : Set ℤ) + twoSumSet X ⊆ threeSumSet A := by
  intro s hs
  obtain ⟨a, ha, t, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩ := Set.mem_add.mp hs
  rw [Set.mem_singleton_iff] at ha
  rcases ha with rfl
  rw [mem_threeSumSet_iff_pairwise_ne]
  exact ⟨a, hc, x, hX hx, y, hX hy, fun h ↦ hcX (h ▸ hx), fun h ↦ hcX (h ▸ hy), ne_of_lt hxy,
    by omega⟩

/-- Minkowski sums of three pairwise disjoint subsets of `A` lie inside the restricted 3-sumset
`threeSumSet A`. -/
theorem add_add_subset_threeSumSet_of_disjoint {A X Y Z : Set ℤ}
    (hX : X ⊆ A) (hY : Y ⊆ A) (hZ : Z ⊆ A)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    X + Y + Z ⊆ threeSumSet A := by
  rintro s ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  rw [mem_threeSumSet_iff_pairwise_ne]
  exact ⟨x, hX hx, y, hY hy, z, hZ hz,
    hXY.ne_of_mem hx hy, hXZ.ne_of_mem hx hz, hYZ.ne_of_mem hy hz, rfl⟩

/-! ### The greedy 3-sumfree sequence $S_{x,y,z}$ -/

/-- Candidate predicate for the next term of a greedy 3-sumfree sequence after prefix set `prev`
and preceding term `last`: a positive integer strictly greater than `last` that does not belong to
`threeSumSet prev`. -/
def IsGreedyThreeSumfreeCand (prev : Set ℤ) (last w : ℤ) : Prop :=
  0 < w ∧ last < w ∧ w ∉ threeSumSet prev

/-- Unfolding identity for `IsGreedyThreeSumfreeCand`. -/
theorem isGreedyThreeSumfreeCand_def (prev : Set ℤ) (last w : ℤ) :
    IsGreedyThreeSumfreeCand prev last w ↔ 0 < w ∧ last < w ∧ w ∉ threeSumSet prev := by
  rfl

@[simp, grind =]
theorem isGreedyThreeSumfreeCand_iff {prev : Set ℤ} {last w : ℤ} :
    IsGreedyThreeSumfreeCand prev last w ↔ 0 < w ∧ last < w ∧ w ∉ threeSumSet prev := by
  rfl

/-- The set of greedy 3-sumfree candidates above `last` is bounded below. -/
theorem bddBelow_isGreedyThreeSumfreeCand (prev : Set ℤ) (last : ℤ) :
    BddBelow {w : ℤ | IsGreedyThreeSumfreeCand prev last w} :=
  ⟨1, fun _ hw ↦ hw.1⟩

/-- For any finite set `prev ⊆ ℤ` and any `last : ℤ`, there exists a valid greedy 3-sumfree
candidate exceeding `last`. -/
theorem exists_isGreedyThreeSumfreeCand {prev : Set ℤ} (hprev : prev.Finite) (last : ℤ) :
    ∃ w : ℤ, IsGreedyThreeSumfreeCand prev last w := by
  obtain ⟨B, hB⟩ := (Set.Finite.threeSumSet hprev).bddAbove
  refine ⟨max 1 (max (last + 1) (B + 1)), by omega, by omega, fun hmem ↦ ?_⟩
  have hle : max 1 (max (last + 1) (B + 1)) ≤ B := hB hmem
  omega

/-- The greedy next term after finite prefix set `prev` and preceding term `last`, defined as the
infimum of `{w : ℤ | IsGreedyThreeSumfreeCand prev last w}`. -/
noncomputable def greedyThreeSumfreeNext (prev : Set ℤ) (last : ℤ) : ℤ :=
  sInf {w : ℤ | IsGreedyThreeSumfreeCand prev last w}

/-- Unfolding identity for `greedyThreeSumfreeNext`. -/
theorem greedyThreeSumfreeNext_def (prev : Set ℤ) (last : ℤ) :
    greedyThreeSumfreeNext prev last = sInf {w : ℤ | IsGreedyThreeSumfreeCand prev last w} := by
  rfl

/-- When `prev` is finite, `greedyThreeSumfreeNext prev last` satisfies
`IsGreedyThreeSumfreeCand prev last`. -/
theorem isGreedyThreeSumfreeCand_greedyThreeSumfreeNext {prev : Set ℤ} (hprev : prev.Finite)
    (last : ℤ) : IsGreedyThreeSumfreeCand prev last (greedyThreeSumfreeNext prev last) := by
  obtain ⟨w, hw⟩ := exists_isGreedyThreeSumfreeCand hprev last
  exact Int.csInf_mem ⟨w, hw⟩ (bddBelow_isGreedyThreeSumfreeCand prev last)

/-- Minimality of `greedyThreeSumfreeNext`: it is bounded above by every valid candidate `w`. -/
theorem greedyThreeSumfreeNext_le {prev : Set ℤ} {last w : ℤ}
    (hw : IsGreedyThreeSumfreeCand prev last w) :
    greedyThreeSumfreeNext prev last ≤ w :=
  csInf_le (bddBelow_isGreedyThreeSumfreeCand prev last) hw

/-- Unique characterization of `greedyThreeSumfreeNext prev last` for finite `prev` as the least
integer satisfying `IsGreedyThreeSumfreeCand prev last`. -/
theorem eq_greedyThreeSumfreeNext_iff {prev : Set ℤ} (hprev : prev.Finite) {last w : ℤ} :
    w = greedyThreeSumfreeNext prev last ↔
      IsGreedyThreeSumfreeCand prev last w ∧
        ∀ w', IsGreedyThreeSumfreeCand prev last w' → w ≤ w' := by
  constructor
  · rintro rfl
    exact ⟨isGreedyThreeSumfreeCand_greedyThreeSumfreeNext hprev last,
      fun _ hw' ↦ greedyThreeSumfreeNext_le hw'⟩
  · rintro ⟨hw, hmin⟩
    exact le_antisymm (hmin _ (isGreedyThreeSumfreeCand_greedyThreeSumfreeNext hprev last))
      (greedyThreeSumfreeNext_le hw)

private noncomputable def greedyThreeSumfreeAux (x y z : ℤ) : ℕ → Set ℤ × ℤ
  | 0 => ({x, y, z}, z)
  | n + 1 =>
    let st := greedyThreeSumfreeAux x y z n
    let next := greedyThreeSumfreeNext st.1 st.2
    (insert next st.1, next)

/-- The greedy 3-sumfree sequence $S_{x,y,z} : \mathbb{N} \to \mathbb{Z}$ starting with $x, y, z$,
where for $n \ge 0$ the $(n+3)$-rd term is the least positive integer exceeding the $(n+2)$-nd term
that is not a sum of three distinct earlier terms. -/
noncomputable def greedyThreeSumfreeSeq (x y z : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | 2 => z
  | n + 3 => (greedyThreeSumfreeAux x y z (n + 1)).2

@[simp, grind =]
theorem greedyThreeSumfreeSeq_zero (x y z : ℤ) : greedyThreeSumfreeSeq x y z 0 = x := by
  rfl

@[simp, grind =]
theorem greedyThreeSumfreeSeq_one (x y z : ℤ) : greedyThreeSumfreeSeq x y z 1 = y := by
  rfl

@[simp, grind =]
theorem greedyThreeSumfreeSeq_two (x y z : ℤ) : greedyThreeSumfreeSeq x y z 2 = z := by
  rfl

private lemma greedyThreeSumfreeAux_snd (x y z : ℤ) :
    ∀ n : ℕ, (greedyThreeSumfreeAux x y z n).2 = greedyThreeSumfreeSeq x y z (n + 2)
  | 0 => rfl
  | _ + 1 => rfl

private lemma greedyThreeSumfreeAux_fst (x y z : ℤ) :
    ∀ n : ℕ,
      (greedyThreeSumfreeAux x y z n).1 =
        greedyThreeSumfreeSeq x y z '' {i : ℕ | i < n + 3}
  | 0 => by
    ext w
    simp only [greedyThreeSumfreeAux, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | _ + 3 => omega
  | n + 1 => by
    have ih := greedyThreeSumfreeAux_fst x y z n
    have hsnd := greedyThreeSumfreeAux_snd x y z (n + 1)
    ext w
    change w ∈ insert (greedyThreeSumfreeAux x y z (n + 1)).2
      (greedyThreeSumfreeAux x y z n).1 ↔ _
    rw [hsnd, ih, Set.mem_insert_iff, Set.mem_image, Set.mem_image]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n + 3, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hlt, rfl⟩

private lemma finite_nat_lt : ∀ m : ℕ, {i : ℕ | i < m}.Finite
  | 0 => by simp
  | m + 1 => by
    refine (finite_nat_lt m).insert m |>.subset ?_
    intro i hi
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hi ⊢
    omega

/-- Recursive step equation for `greedyThreeSumfreeSeq`: the term at index `n + 3` is the greedy
next candidate after the prefix `{greedyThreeSumfreeSeq x y z i | i < n + 3}` and preceding term
`greedyThreeSumfreeSeq x y z (n + 2)`. -/
theorem greedyThreeSumfreeSeq_add_three (x y z : ℤ) (n : ℕ) :
    greedyThreeSumfreeSeq x y z (n + 3) =
      greedyThreeSumfreeNext (greedyThreeSumfreeSeq x y z '' {i : ℕ | i < n + 3})
        (greedyThreeSumfreeSeq x y z (n + 2)) := by
  change greedyThreeSumfreeNext (greedyThreeSumfreeAux x y z n).1
    (greedyThreeSumfreeAux x y z n).2 = _
  rw [greedyThreeSumfreeAux_fst, greedyThreeSumfreeAux_snd]

/-- Every term of `greedyThreeSumfreeSeq x y z` from index `3` onward is a valid greedy 3-sumfree
candidate with respect to the strictly earlier terms. -/
theorem greedyThreeSumfreeSeq_add_three_mem (x y z : ℤ) (n : ℕ) :
    IsGreedyThreeSumfreeCand (greedyThreeSumfreeSeq x y z '' {i : ℕ | i < n + 3})
      (greedyThreeSumfreeSeq x y z (n + 2)) (greedyThreeSumfreeSeq x y z (n + 3)) := by
  rw [greedyThreeSumfreeSeq_add_three]
  exact isGreedyThreeSumfreeCand_greedyThreeSumfreeNext
    ((finite_nat_lt (n + 3)).image _) (greedyThreeSumfreeSeq x y z (n + 2))

/-- For $0 < x < y < z$, every term of `greedyThreeSumfreeSeq x y z` is positive. -/
theorem greedyThreeSumfreeSeq_pos {x y z : ℤ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (n : ℕ) :
    0 < greedyThreeSumfreeSeq x y z n := by
  match n with
  | 0 => exact hx
  | 1 => exact lt_trans hx hxy
  | 2 => exact lt_trans (lt_trans hx hxy) hyz
  | m + 3 => exact (greedyThreeSumfreeSeq_add_three_mem x y z m).1

/-- Minimality of `greedyThreeSumfreeSeq x y z (n + 3)`: when $0 < x < y < z$, any integer `w`
exceeding `greedyThreeSumfreeSeq x y z (n + 2)` and avoiding the restricted 3-sumset of the first
`n + 3` terms satisfies `greedyThreeSumfreeSeq x y z (n + 3) ≤ w`. -/
theorem greedyThreeSumfreeSeq_add_three_le {x y z w : ℤ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) {n : ℕ}
    (hl : greedyThreeSumfreeSeq x y z (n + 2) < w)
    (hw : w ∉ threeSumSet (greedyThreeSumfreeSeq x y z '' {i : ℕ | i < n + 3})) :
    greedyThreeSumfreeSeq x y z (n + 3) ≤ w := by
  have hpos := greedyThreeSumfreeSeq_pos hx hxy hyz (n + 2)
  rw [greedyThreeSumfreeSeq_add_three]
  exact greedyThreeSumfreeNext_le ⟨by omega, hl, hw⟩

/-- Whenever $x < y < z$, the greedy 3-sumfree sequence `greedyThreeSumfreeSeq x y z` is strictly
increasing. -/
theorem strictMono_greedyThreeSumfreeSeq {x y z : ℤ} (hxy : x < y) (hyz : y < z) :
    StrictMono (greedyThreeSumfreeSeq x y z) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  match n with
  | 0 => exact hxy
  | 1 => exact hyz
  | m + 2 => exact (greedyThreeSumfreeSeq_add_three_mem x y z m).2.1

/-- Linear growth lower bound `x + n ≤ greedyThreeSumfreeSeq x y z n` whenever $x < y < z$. -/
theorem add_natCast_le_greedyThreeSumfreeSeq {x y z : ℤ} (hxy : x < y) (hyz : y < z) (n : ℕ) :
    x + (n : ℤ) ≤ greedyThreeSumfreeSeq x y z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : greedyThreeSumfreeSeq x y z n < greedyThreeSumfreeSeq x y z (n + 1) :=
      strictMono_greedyThreeSumfreeSeq hxy hyz (Nat.lt_succ_self n)
    push_cast
    omega

/-- For $x < y < z$, the elements of the range of `greedyThreeSumfreeSeq x y z` that are at most
`z` are precisely `x`, `y`, and `z`. -/
theorem range_greedyThreeSumfreeSeq_inter_Iic {x y z : ℤ} (hxy : x < y) (hyz : y < z) :
    Set.range (greedyThreeSumfreeSeq x y z) ∩ Set.Iic z = {x, y, z} := by
  have hsm := strictMono_greedyThreeSumfreeSeq hxy hyz
  ext w
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, hle⟩
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
    | m + 3 =>
      have hgt : z < greedyThreeSumfreeSeq x y z (m + 3) := hsm (by omega : 2 < m + 3)
      omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, rfl⟩, by omega⟩
    · exact ⟨⟨1, rfl⟩, by omega⟩
    · exact ⟨⟨2, rfl⟩, le_rfl⟩

private lemma image_lt_eq_range_inter_Iio {s : ℕ → ℤ} (hsm : StrictMono s) (k : ℕ) :
    s '' {i : ℕ | i < k} = Set.range s ∩ Set.Iio (s k) := by
  ext u
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range, Set.mem_Iio]
  constructor
  · rintro ⟨i, hik, rfl⟩
    exact ⟨⟨i, rfl⟩, hsm hik⟩
  · rintro ⟨⟨i, rfl⟩, hlt⟩
    exact ⟨i, hsm.lt_iff_lt.mp hlt, rfl⟩

/-- Inductive membership criterion for `greedyThreeSumfreeSeq`: when $0 < x < y < z < w$, the
integer `w` occurs in $S_{x,y,z}$ if and only if `w` is not a sum of three distinct elements of
$S_{x,y,z}$ strictly smaller than `w`. -/
theorem mem_range_greedyThreeSumfreeSeq_iff_of_gt {x y z w : ℤ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hw : z < w) :
    w ∈ Set.range (greedyThreeSumfreeSeq x y z) ↔
      w ∉ threeSumSet (Set.range (greedyThreeSumfreeSeq x y z) ∩ Set.Iio w) := by
  set s := greedyThreeSumfreeSeq x y z
  have hsm : StrictMono s := strictMono_greedyThreeSumfreeSeq hxy hyz
  constructor
  · rintro ⟨k, rfl⟩
    match k with
    | 0 =>
      simp only [s, greedyThreeSumfreeSeq_zero] at hw
      omega
    | 1 =>
      simp only [s, greedyThreeSumfreeSeq_one] at hw
      omega
    | 2 =>
      simp only [s, greedyThreeSumfreeSeq_two] at hw
      omega
    | n + 3 =>
      rw [← image_lt_eq_range_inter_Iio hsm (n + 3)]
      exact (greedyThreeSumfreeSeq_add_three_mem x y z n).2.2
  · intro hnot
    classical
    have hex : ∃ k : ℕ, w ≤ s k := by
      refine ⟨w.toNat, ?_⟩
      have hgrow : x + (w.toNat : ℤ) ≤ s w.toNat :=
        add_natCast_le_greedyThreeSumfreeSeq hxy hyz w.toNat
      have htoNat : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
      omega
    let k := Nat.find hex
    have hk_le : w ≤ s k := Nat.find_spec hex
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt3
      have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk012 with h0 | h1 | h2
      · rw [h0] at hk_le
        simp only [s, greedyThreeSumfreeSeq_zero] at hk_le
        omega
      · rw [h1] at hk_le
        simp only [s, greedyThreeSumfreeSeq_one] at hk_le
        omega
      · rw [h2] at hk_le
        simp only [s, greedyThreeSumfreeSeq_two] at hk_le
        omega
    obtain ⟨n, hk_eq⟩ : ∃ n : ℕ, k = n + 3 := ⟨k - 3, by omega⟩
    have hn2_lt : s (n + 2) < w := by
      have hmin := Nat.find_min hex (by omega : n + 2 < k)
      omega
    have hsub : s '' {i : ℕ | i < n + 3} ⊆ Set.range s ∩ Set.Iio w := by
      rintro u ⟨i, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      have hi_le : s i ≤ s (n + 2) := hsm.monotone (by omega)
      exact ⟨⟨i, rfl⟩, lt_of_le_of_lt hi_le hn2_lt⟩
    have hw_not_pref : w ∉ threeSumSet (s '' {i : ℕ | i < n + 3}) :=
      fun hmem ↦ hnot (threeSumSet_mono hsub hmem)
    have hle_w : s (n + 3) ≤ w :=
      greedyThreeSumfreeSeq_add_three_le hx hxy hyz hn2_lt hw_not_pref
    rw [hk_eq] at hk_le
    exact ⟨n + 3, le_antisymm hle_w hk_le⟩

/-! ### Periodic blocks $I_k, J_k$, admitted set $A_g$, partition, and `IsForced` -/

/-- The first periodic interval block $I_k = k(10g + 3) + [g, 2g]$ for $k \in \mathbb{N}$. -/
def blockI (g : ℤ) (k : ℕ) : Set ℤ :=
  ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc g (2 * g)

/-- Unfolding identity for `blockI`. -/
theorem blockI_def (g : ℤ) (k : ℕ) :
    blockI g k = ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc g (2 * g) := by
  rfl

/-- Closed-interval form of `blockI g k`. -/
theorem blockI_eq_Icc (g : ℤ) (k : ℕ) :
    blockI g k = Set.Icc ((k : ℤ) * (10 * g + 3) + g) ((k : ℤ) * (10 * g + 3) + 2 * g) :=
  singleton_add_Icc ((k : ℤ) * (10 * g + 3)) g (2 * g)

@[simp, grind =]
theorem mem_blockI {g : ℤ} {k : ℕ} {z : ℤ} :
    z ∈ blockI g k ↔
      (k : ℤ) * (10 * g + 3) + g ≤ z ∧ z ≤ (k : ℤ) * (10 * g + 3) + 2 * g := by
  rw [blockI_eq_Icc, Set.mem_Icc]

/-- The second periodic interval block $J_k = k(10g + 3) + [6g + 2, 7g + 1]$ for
$k \in \mathbb{N}$. -/
def blockJ (g : ℤ) (k : ℕ) : Set ℤ :=
  ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (6 * g + 2) (7 * g + 1)

/-- Unfolding identity for `blockJ`. -/
theorem blockJ_def (g : ℤ) (k : ℕ) :
    blockJ g k = ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (6 * g + 2) (7 * g + 1) := by
  rfl

/-- Closed-interval form of `blockJ g k`. -/
theorem blockJ_eq_Icc (g : ℤ) (k : ℕ) :
    blockJ g k =
      Set.Icc ((k : ℤ) * (10 * g + 3) + (6 * g + 2)) ((k : ℤ) * (10 * g + 3) + (7 * g + 1)) :=
  singleton_add_Icc ((k : ℤ) * (10 * g + 3)) (6 * g + 2) (7 * g + 1)

@[simp, grind =]
theorem mem_blockJ {g : ℤ} {k : ℕ} {z : ℤ} :
    z ∈ blockJ g k ↔
      (k : ℤ) * (10 * g + 3) + (6 * g + 2) ≤ z ∧
        z ≤ (k : ℤ) * (10 * g + 3) + (7 * g + 1) := by
  rw [blockJ_eq_Icc, Set.mem_Icc]

/-- The admitted integer set $A_g = \{1, 2g + 1, 6g + 1\} \cup \bigcup_{k \ge 0} (I_k \cup J_k)$
characterizing the range of $S_{1,g,g+1}$ for $g \ge 2$. -/
def admittedSet (g : ℤ) : Set ℤ :=
  {1, 2 * g + 1, 6 * g + 1} ∪ ⋃ k : ℕ, (blockI g k ∪ blockJ g k)

/-- Unfolding identity for `admittedSet`. -/
theorem admittedSet_def (g : ℤ) :
    admittedSet g = {1, 2 * g + 1, 6 * g + 1} ∪ ⋃ k : ℕ, (blockI g k ∪ blockJ g k) := by
  rfl

/-- Expanded membership characterization for `admittedSet g`. -/
theorem mem_admittedSet {g z : ℤ} :
    z ∈ admittedSet g ↔
      z = 1 ∨ z = 2 * g + 1 ∨ z = 6 * g + 1 ∨ ∃ k : ℕ, z ∈ blockI g k ∨ z ∈ blockJ g k := by
  simp only [admittedSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
    or_assoc]

/-- The exceptional element `1` belongs to `admittedSet g`. -/
@[simp]
theorem one_mem_admittedSet (g : ℤ) : (1 : ℤ) ∈ admittedSet g :=
  mem_admittedSet.mpr (Or.inl rfl)

/-- The exceptional element `2 * g + 1` belongs to `admittedSet g`. -/
@[simp]
theorem two_mul_add_one_mem_admittedSet (g : ℤ) : 2 * g + 1 ∈ admittedSet g :=
  mem_admittedSet.mpr (Or.inr (Or.inl rfl))

/-- The exceptional element `6 * g + 1` belongs to `admittedSet g`. -/
@[simp]
theorem six_mul_add_one_mem_admittedSet (g : ℤ) : 6 * g + 1 ∈ admittedSet g :=
  mem_admittedSet.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- Every periodic block `blockI g k` is contained in `admittedSet g`. -/
theorem blockI_subset_admittedSet (g : ℤ) (k : ℕ) : blockI g k ⊆ admittedSet g :=
  fun _ hz ↦ mem_admittedSet.mpr (Or.inr (Or.inr (Or.inr ⟨k, Or.inl hz⟩)))

/-- Every periodic block `blockJ g k` is contained in `admittedSet g`. -/
theorem blockJ_subset_admittedSet (g : ℤ) (k : ℕ) : blockJ g k ⊆ admittedSet g :=
  fun _ hz ↦ mem_admittedSet.mpr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr hz⟩)))

private lemma mul_period_nonneg {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    0 ≤ (k : ℤ) * (10 * g + 3) :=
  Int.mul_nonneg (Int.natCast_nonneg k) (by omega)

private lemma period_le_mul_period_of_ne_zero {g : ℤ} (hg : 2 ≤ g) {k : ℕ} (hk : k ≠ 0) :
    10 * g + 3 ≤ (k : ℤ) * (10 * g + 3) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hmul := Int.mul_le_mul_of_nonneg_right hk1 (by omega : 0 ≤ 10 * g + 3)
  rwa [one_mul] at hmul

/-- For $g \ge 2$, every element of `admittedSet g` is strictly positive. -/
theorem pos_of_mem_admittedSet {g z : ℤ} (hg : 2 ≤ g) (hz : z ∈ admittedSet g) : 0 < z := by
  rw [mem_admittedSet] at hz
  rcases hz with rfl | rfl | rfl | ⟨k, hkI | hkJ⟩
  · omega
  · omega
  · omega
  · have h0 := mul_period_nonneg hg k
    rw [mem_blockI] at hkI
    omega
  · have h0 := mul_period_nonneg hg k
    rw [mem_blockJ] at hkJ
    omega

/-- For $g \ge 2$, the elements of `admittedSet g` that are at most `g + 1` are precisely `1`,
`g`, and `g + 1`. -/
theorem admittedSet_inter_Iic_add_one {g : ℤ} (hg : 2 ≤ g) :
    admittedSet g ∩ Set.Iic (g + 1) = {1, g, g + 1} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hle⟩
    rw [mem_admittedSet] at hz
    rcases hz with rfl | rfl | rfl | ⟨k, hkI | hkJ⟩
    · exact Or.inl rfl
    · omega
    · omega
    · have h0 := mul_period_nonneg hg k
      rw [mem_blockI] at hkI
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Nat.cast_zero, zero_mul, zero_add] at hkI
        have hzg : z = g ∨ z = g + 1 := by omega
        rcases hzg with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have h1 := period_le_mul_period_of_ne_zero hg hk
        omega
    · have h0 := mul_period_nonneg hg k
      rw [mem_blockJ] at hkJ
      omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨one_mem_admittedSet g, by omega⟩
    · refine ⟨blockI_subset_admittedSet z 0 ?_, by omega⟩
      rw [mem_blockI]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      omega
    · refine ⟨blockI_subset_admittedSet g 0 ?_, le_rfl⟩
      rw [mem_blockI]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      omega

/-- For $g \ge 2$, the elements of `admittedSet g` strictly below `6 * g + 1` are precisely
`{1} ∪ [g, 2 * g + 1]`. -/
theorem admittedSet_inter_Iio_six_mul_add_one {g : ℤ} (hg : 2 ≤ g) :
    admittedSet g ∩ Set.Iio (6 * g + 1) = {1} ∪ Set.Icc g (2 * g + 1) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hz, hlt⟩
    rw [mem_admittedSet] at hz
    rcases hz with rfl | rfl | rfl | ⟨k, hkI | hkJ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, le_rfl⟩
    · omega
    · rcases eq_or_ne k 0 with rfl | hk
      · rw [mem_blockI] at hkI
        simp only [Nat.cast_zero, zero_mul, zero_add] at hkI
        exact Or.inr ⟨hkI.1, by omega⟩
      · have h1 := period_le_mul_period_of_ne_zero hg hk
        rw [mem_blockI] at hkI
        omega
    · have h0 := mul_period_nonneg hg k
      rw [mem_blockJ] at hkJ
      omega
  · rintro (rfl | ⟨hlo, hhi⟩)
    · exact ⟨one_mem_admittedSet g, by omega⟩
    · refine ⟨?_, by omega⟩
      rcases eq_or_lt_of_le hhi with rfl | hlt
      · exact two_mul_add_one_mem_admittedSet g
      · refine blockI_subset_admittedSet g 0 ?_
        rw [mem_blockI]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        omega

/-! ### Pairwise disjointness of the parts of $A_g$ and congruence characterization -/

private lemma exists_mem_blockI_iff_mod {g z : ℤ} (hg : 2 ≤ g) :
    (∃ k : ℕ, z ∈ blockI g k) ↔ 0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc g (2 * g) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_blockI] at hk
    have hk0 : 0 ≤ (k : ℤ) * (10 * g + 3) := mul_period_nonneg hg k
    refine ⟨by omega, ?_⟩
    have hz_eq : z = (z - (k : ℤ) * (10 * g + 3)) + (10 * g + 3) * (k : ℤ) := by
      have hcomm : (k : ℤ) * (10 * g + 3) = (10 * g + 3) * (k : ℤ) := mul_comm _ _
      omega
    rw [hz_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hz0, hlo, hhi⟩
    have hdiv_nonneg : 0 ≤ z / (10 * g + 3) := Int.ediv_nonneg hz0 (by omega)
    refine ⟨(z / (10 * g + 3)).toNat, ?_⟩
    rw [mem_blockI, Int.toNat_of_nonneg hdiv_nonneg]
    have hdivmod := Int.mul_ediv_add_emod z (10 * g + 3)
    have hcomm : z / (10 * g + 3) * (10 * g + 3) = (10 * g + 3) * (z / (10 * g + 3)) :=
      mul_comm _ _
    omega

private lemma exists_mem_blockJ_iff_mod {g z : ℤ} (hg : 2 ≤ g) :
    (∃ k : ℕ, z ∈ blockJ g k) ↔ 0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc (6 * g + 2) (7 * g + 1) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_blockJ] at hk
    have hk0 : 0 ≤ (k : ℤ) * (10 * g + 3) := mul_period_nonneg hg k
    refine ⟨by omega, ?_⟩
    have hz_eq : z = (z - (k : ℤ) * (10 * g + 3)) + (10 * g + 3) * (k : ℤ) := by
      have hcomm : (k : ℤ) * (10 * g + 3) = (10 * g + 3) * (k : ℤ) := mul_comm _ _
      omega
    rw [hz_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hz0, hlo, hhi⟩
    have hdiv_nonneg : 0 ≤ z / (10 * g + 3) := Int.ediv_nonneg hz0 (by omega)
    refine ⟨(z / (10 * g + 3)).toNat, ?_⟩
    rw [mem_blockJ, Int.toNat_of_nonneg hdiv_nonneg]
    have hdivmod := Int.mul_ediv_add_emod z (10 * g + 3)
    have hcomm : z / (10 * g + 3) * (10 * g + 3) = (10 * g + 3) * (z / (10 * g + 3)) :=
      mul_comm _ _
    omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `1` does not belong to `blockI g k`. -/
theorem one_notMem_blockI {g : ℤ} (hg : 2 ≤ g) (k : ℕ) : (1 : ℤ) ∉ blockI g k := by
  intro h
  have hmod := (exists_mem_blockI_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `1` does not belong to `blockJ g k`. -/
theorem one_notMem_blockJ {g : ℤ} (hg : 2 ≤ g) (k : ℕ) : (1 : ℤ) ∉ blockJ g k := by
  intro h
  have hmod := (exists_mem_blockJ_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `2 * g + 1` does not belong to `blockI g k`. -/
theorem two_mul_add_one_notMem_blockI {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    2 * g + 1 ∉ blockI g k := by
  intro h
  have hmod := (exists_mem_blockI_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `2 * g + 1` does not belong to `blockJ g k`. -/
theorem two_mul_add_one_notMem_blockJ {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    2 * g + 1 ∉ blockJ g k := by
  intro h
  have hmod := (exists_mem_blockJ_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `6 * g + 1` does not belong to `blockI g k`. -/
theorem six_mul_add_one_notMem_blockI {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    6 * g + 1 ∉ blockI g k := by
  intro h
  have hmod := (exists_mem_blockI_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k \in \mathbb{N}$, `6 * g + 1` does not belong to `blockJ g k`. -/
theorem six_mul_add_one_notMem_blockJ {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    6 * g + 1 ∉ blockJ g k := by
  intro h
  have hmod := (exists_mem_blockJ_iff_mod hg).mp ⟨k, h⟩
  rw [Int.emod_eq_of_lt (by omega) (by omega), Set.mem_Icc] at hmod
  omega

/-- For $g \ge 2$ and any $k, l \in \mathbb{N}$, the blocks `blockI g k` and `blockJ g l` have
disjoint residue intervals modulo `10 * g + 3` and are therefore disjoint. -/
theorem disjoint_blockI_blockJ {g : ℤ} (hg : 2 ≤ g) (k l : ℕ) :
    Disjoint (blockI g k) (blockJ g l) := by
  rw [Set.disjoint_left]
  intro z hk hl
  have hI := ((exists_mem_blockI_iff_mod hg).mp ⟨k, hk⟩).2
  have hJ := ((exists_mem_blockJ_iff_mod hg).mp ⟨l, hl⟩).2
  rw [Set.mem_Icc] at hI hJ
  omega

private lemma blockI_lt_of_lt {g : ℤ} (hg : 2 ≤ g) {k l : ℕ} (hkl : k < l)
    {x y : ℤ} (hx : x ∈ blockI g k) (hy : y ∈ blockI g l) : x < y := by
  rw [mem_blockI] at hx hy
  have hstep : (k : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hkl
  have hmul : ((k : ℤ) + 1) * (10 * g + 3) ≤ (l : ℤ) * (10 * g + 3) :=
    Int.mul_le_mul_of_nonneg_right hstep (by omega)
  have hexpand : ((k : ℤ) + 1) * (10 * g + 3) = (k : ℤ) * (10 * g + 3) + (10 * g + 3) := by
    rw [add_mul, one_mul]
  omega

/-- For $g \ge 2$, the family of periodic blocks `k ↦ blockI g k` is pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_blockI {g : ℤ} (hg : 2 ≤ g) :
    (Set.univ : Set ℕ).PairwiseDisjoint (blockI g) := by
  intro k _ l _ hne
  exact Set.disjoint_left.mpr fun z hk hl ↦ by
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · exact lt_irrefl z (blockI_lt_of_lt hg hkl hk hl)
    · exact lt_irrefl z (blockI_lt_of_lt hg hlk hl hk)

private lemma blockJ_lt_of_lt {g : ℤ} (hg : 2 ≤ g) {k l : ℕ} (hkl : k < l)
    {x y : ℤ} (hx : x ∈ blockJ g k) (hy : y ∈ blockJ g l) : x < y := by
  rw [mem_blockJ] at hx hy
  have hstep : (k : ℤ) + 1 ≤ (l : ℤ) := by exact_mod_cast Nat.succ_le_of_lt hkl
  have hmul : ((k : ℤ) + 1) * (10 * g + 3) ≤ (l : ℤ) * (10 * g + 3) :=
    Int.mul_le_mul_of_nonneg_right hstep (by omega)
  have hexpand : ((k : ℤ) + 1) * (10 * g + 3) = (k : ℤ) * (10 * g + 3) + (10 * g + 3) := by
    rw [add_mul, one_mul]
  omega

/-- For $g \ge 2$, the family of periodic blocks `k ↦ blockJ g k` is pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_blockJ {g : ℤ} (hg : 2 ≤ g) :
    (Set.univ : Set ℕ).PairwiseDisjoint (blockJ g) := by
  intro k _ l _ hne
  exact Set.disjoint_left.mpr fun z hk hl ↦ by
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · exact lt_irrefl z (blockJ_lt_of_lt hg hkl hk hl)
    · exact lt_irrefl z (blockJ_lt_of_lt hg hlk hl hk)

/-- Congruence characterization of `admittedSet g` over all integers `z : ℤ` for $g \ge 2$:
`z ∈ admittedSet g` if and only if `z ∈ {1, 2g + 1, 6g + 1}` or `0 ≤ z` and the Euclidean residue
`z % (10 * g + 3)` lies in `[g, 2g] ∪ [6g + 2, 7g + 1]`. -/
theorem mem_admittedSet_iff_mod {g z : ℤ} (hg : 2 ≤ g) :
    z ∈ admittedSet g ↔
      z ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) ∨
        (0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1)) := by
  rw [admittedSet_def, Set.mem_union]
  refine or_congr_right ?_
  rw [Set.mem_iUnion]
  simp only [Set.mem_union, exists_or, exists_mem_blockI_iff_mod hg,
    exists_mem_blockJ_iff_mod hg, ← and_or_left]

/-- Congruence characterization of `admittedSet g` for nonnegative integers `0 ≤ z` when
$g \ge 2$. -/
theorem mem_admittedSet_iff_mod_of_nonneg {g z : ℤ} (hg : 2 ≤ g) (hz : 0 ≤ z) :
    z ∈ admittedSet g ↔
      z ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) ∨
        z % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1) := by
  rw [mem_admittedSet_iff_mod hg, and_iff_right hz]

/-! ### Forced integers -/

/-- An integer `n` is forced (with respect to parameter `g`) if it is a sum of three pairwise
distinct elements of `admittedSet g`. -/
def IsForced (g n : ℤ) : Prop :=
  n ∈ threeSumSet (admittedSet g)

/-- Unfolding identity for `IsForced`. -/
theorem isForced_def (g n : ℤ) : IsForced g n ↔ n ∈ threeSumSet (admittedSet g) := by
  rfl

@[simp, grind =]
theorem isForced_iff {g n : ℤ} : IsForced g n ↔ n ∈ threeSumSet (admittedSet g) := by
  rfl

/-- Characterization of `IsForced g n` via three pairwise distinct summands in `admittedSet g`. -/
theorem isForced_iff_exists_distinct {g n : ℤ} :
    IsForced g n ↔
      ∃ a ∈ admittedSet g, ∃ b ∈ admittedSet g, ∃ c ∈ admittedSet g,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = n := by
  rw [isForced_iff, mem_threeSumSet_iff_pairwise_ne]

/-- Because every element of `admittedSet g` is positive for $g \ge 2$, any representation of `n`
as a sum of three distinct elements of `admittedSet g` automatically uses summands strictly smaller
than `n`. -/
theorem isForced_iff_mem_threeSumSet_Iio {g n : ℤ} (hg : 2 ≤ g) :
    IsForced g n ↔ n ∈ threeSumSet (admittedSet g ∩ Set.Iio n) := by
  rw [isForced_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩
    have ha0 := pos_of_mem_admittedSet hg ha
    have hb0 := pos_of_mem_admittedSet hg hb
    have hc0 := pos_of_mem_admittedSet hg hc
    have hal : a < a + b + c := by omega
    have hbl : b < a + b + c := by omega
    have hcl : c < a + b + c := by omega
    exact ⟨a, ⟨ha, hal⟩, b, ⟨hb, hbl⟩, c, ⟨hc, hcl⟩, hab, hbc, rfl⟩
  · exact fun h ↦ threeSumSet_mono Set.inter_subset_left h

end Papers.arxiv_2606_17447
