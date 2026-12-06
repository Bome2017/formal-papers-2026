module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.UpperWeightDecoding
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym

/-!
# Section 6: Universal Cycles and Decoding for $t$-Subsets and $t$-Multisets

Formalizes Section 6 (`subset.tex:650–739`) together with the difference representative definitions
from Section 1 (`subset.tex:116–134`):
- Canonical carriers `tSubsets n t` ($\mathbf{Subset}(n, t) = \binom{\{1,\ldots,n\}}{t}$) and
  `tMultisets n t` ($\mathbf{Multiset}(n, t)$ of $t$-multisets over $\{0, \ldots, n - 1\}$).
- Difference representatives `diffRepList`, `diffRepSubset`, `diffRepMultiset`, and
  `diffRepMultisetAdj`, together with explicit two-sided inverses and `Set.BijOn` bijections onto
  $\mathbf{S}_{n-t+1}(t, n_\downarrow)$ and $\mathbf{S}_n(t, (n + t - 1)_\downarrow)$.
- Pre-sorted list entry points `rankSubsetSorted` / `rankSubsetSortedSteps` and
  `rankMultisetSorted` / `rankMultisetSortedSteps` matching the $\mathcal{O}(t)$ preprocessing of
  pre-sorted inputs (`subset.tex:119–120, 128–129`), alongside `Finset`/`Multiset` wrappers
  `rankSubset` and `rankMultiset`.
- The two main application theorems (`subset.tex:661` and `subset.tex:705`), establishing
  universal cycle properties, exact ranking/unranking correctness, $\mathcal{O}(n t^3)$ space,
  $\mathcal{O}(n^2 t^3)$ ranking time, and $\mathcal{O}(n^2 t^4 \log n)$ unranking time.
- See `Papers/arxiv_2603_11934/SubsetMultisetExamples.lean` for full verification of the two
  worked 10-row decoding tables for $\mathbf{Subset}(5, 3)$ (`subset.tex:670–687`) and
  $\mathbf{Multiset}(3, 3)$ (`subset.tex:717–735`).

## Main declarations

- `Papers.arxiv_2603_11934.diffRepList`, `Papers.arxiv_2603_11934.diffRepListSteps`,
  `Papers.arxiv_2603_11934.prefixSums`.
- `Papers.arxiv_2603_11934.tSubsets`, `Papers.arxiv_2603_11934.diffRepSubset`,
  `Papers.arxiv_2603_11934.subsetFromDiffRep`,
  `Papers.arxiv_2603_11934.diffRepSubset_bijOn`,
  `Papers.arxiv_2603_11934.isUniversalCycleFor_tSubsets`,
  `Papers.arxiv_2603_11934.rankSubset`, `Papers.arxiv_2603_11934.rankSubsetSorted`,
  `Papers.arxiv_2603_11934.unrankSubset`,
  `Papers.arxiv_2603_11934.rankSubsetSteps`, `Papers.arxiv_2603_11934.rankSubsetSortedSteps`,
  `Papers.arxiv_2603_11934.unrankSubsetSteps`,
  `Papers.arxiv_2603_11934.subset_decoding_thm`,
  `Papers.arxiv_2603_11934.subset_decoding_thm_all`.
- `Papers.arxiv_2603_11934.tMultisets`, `Papers.arxiv_2603_11934.diffRepMultiset`,
  `Papers.arxiv_2603_11934.diffRepMultisetAdj`,
  `Papers.arxiv_2603_11934.multisetFromDiffRepAdj`,
  `Papers.arxiv_2603_11934.diffRepMultisetAdj_bijOn`,
  `Papers.arxiv_2603_11934.isUniversalCycleFor_tMultisets`,
  `Papers.arxiv_2603_11934.isUniversalCycleFor_tMultisets_unshifted`,
  `Papers.arxiv_2603_11934.rankMultiset`, `Papers.arxiv_2603_11934.rankMultisetSorted`,
  `Papers.arxiv_2603_11934.unrankMultiset`,
  `Papers.arxiv_2603_11934.rankMultisetSteps`, `Papers.arxiv_2603_11934.rankMultisetSortedSteps`,
  `Papers.arxiv_2603_11934.unrankMultisetSteps`,
  `Papers.arxiv_2603_11934.multiset_decoding_thm`,
  `Papers.arxiv_2603_11934.multiset_decoding_thm_all`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Section 1 (lines 116–134): difference representatives for $\mathbf{Subset}(n, t)$ and
    $\mathbf{Multiset}(n, t)$.
  - Section 6 (lines 650–710): Theorems 6.1 and 6.2 at lines 661 and 705.

## Formalization Notes

- Minor typographical slips in Section 1 (`subset.tex:131`, writing `\mathbf{Subset}(3,3)` for
  `\mathbf{Multiset}(3,3)`) and Section 6 (`subset.tex:698`, `{0,2,...,n-1}` for
  `{0,1,...,n-1}`; `subset.tex:717`, `\mathbf{Multieset}(3,3)`) do not affect the mathematical
  content formalized here.
-/

public section

namespace Papers.arxiv_2603_11934

/-! ### Adjacent differences and prefix sums on sorted lists -/

private def diffRepAux (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => (a - prev) :: diffRepAux a t

/-- Difference representative of a non-decreasing list $[x_1, x_2, \ldots, x_t]$:
$[x_1, x_2 - x_1, \ldots, x_t - x_{t-1}]$. -/
def diffRepList : List ℕ → List ℕ
  | [] => []
  | a :: t => a :: diffRepAux a t

/-- Definitional unfolding of `diffRepList` on empty and cons lists. -/
@[simp] theorem diffRepList_nil : diffRepList [] = [] := by rfl

/-- Definitional unfolding of `diffRepList` on a singleton list. -/
@[simp] theorem diffRepList_singleton (a : ℕ) : diffRepList [a] = [a] := by rfl

private def diffRepAuxSteps : List ℕ → ℕ
  | [] => 0
  | _ :: t => 1 + diffRepAuxSteps t

/-- Exact instrumented operation count executed by `diffRepList l`. -/
def diffRepListSteps : List ℕ → ℕ
  | [] => 0
  | _ :: t => 1 + diffRepAuxSteps t

private theorem diffRepAuxSteps_eq_length (l : List ℕ) : diffRepAuxSteps l = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [diffRepAuxSteps, ih, Nat.add_comm]

/-- `diffRepListSteps l` equals `l.length`. -/
@[simp] theorem diffRepListSteps_eq_length (l : List ℕ) : diffRepListSteps l = l.length := by
  cases l with
  | nil => rfl
  | cons _ t => simp [diffRepListSteps, diffRepAuxSteps_eq_length, Nat.add_comm]

/-- Auxiliary accumulator for cumulative prefix sums: `[acc + d₁, acc + d₁ + d₂, ...]`. -/
@[expose] def prefixSumsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: t => (acc + d) :: prefixSumsAux (acc + d) t

/-- Cumulative prefix sums of $[d_1, d_2, \ldots, d_t]$:
$[d_1, d_1 + d_2, \ldots, d_1 + \cdots + d_t]$. -/
@[expose] def prefixSums (s : List ℕ) : List ℕ := prefixSumsAux 0 s

theorem prefixSums_def (s : List ℕ) : prefixSums s = prefixSumsAux 0 s := by rfl

/-- Empty list has empty prefix sums. -/
@[simp] theorem prefixSums_nil : prefixSums [] = [] := by rfl

private theorem length_diffRepAux (prev : ℕ) (l : List ℕ) :
    (diffRepAux prev l).length = l.length := by
  induction l generalizing prev with
  | nil => rfl
  | cons a t ih => simp [diffRepAux, ih]

/-- `diffRepList` preserves list length. -/
@[simp, grind =] theorem length_diffRepList (l : List ℕ) : (diffRepList l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [diffRepList, length_diffRepAux]

private theorem length_prefixSumsAux (acc : ℕ) (s : List ℕ) :
    (prefixSumsAux acc s).length = s.length := by
  induction s generalizing acc with
  | nil => rfl
  | cons d t ih => simp [prefixSumsAux, ih]

/-- `prefixSums` preserves list length. -/
@[simp, grind =] theorem length_prefixSums (s : List ℕ) : (prefixSums s).length = s.length :=
  length_prefixSumsAux 0 s

private theorem prefixSumsAux_diffRepAux (prev : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hge : ∀ x ∈ l, prev ≤ x) : prefixSumsAux prev (diffRepAux prev l) = l := by
  induction l generalizing prev with
  | nil => rfl
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    have ha : prev ≤ a := hge a List.mem_cons_self
    have hadd : prev + (a - prev) = a := Nat.add_sub_of_le ha
    simp only [diffRepAux, prefixSumsAux, hadd]
    congr 1
    exact ih a htp hat

/-- `prefixSums` is a left inverse to `diffRepList` on non-decreasing lists. -/
theorem prefixSums_diffRepList {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    prefixSums (diffRepList l) = l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    simp only [diffRepList, prefixSums, prefixSumsAux, Nat.zero_add]
    congr 1
    exact prefixSumsAux_diffRepAux a htp hat

private theorem diffRepAux_prefixSumsAux (acc : ℕ) (s : List ℕ) :
    diffRepAux acc (prefixSumsAux acc s) = s := by
  induction s generalizing acc with
  | nil => rfl
  | cons d t ih =>
    simp only [prefixSumsAux, diffRepAux, Nat.add_sub_cancel_left]
    congr 1
    exact ih (acc + d)

/-- `diffRepList` is a left inverse to `prefixSums` on arbitrary lists of natural numbers. -/
theorem diffRepList_prefixSums (s : List ℕ) : diffRepList (prefixSums s) = s := by
  cases s with
  | nil => rfl
  | cons d t =>
    simp only [prefixSums, prefixSumsAux, diffRepList, Nat.zero_add]
    congr 1
    exact diffRepAux_prefixSumsAux d t

private theorem mem_prefixSumsAux_bounds (acc : ℕ) (s : List ℕ) :
    ∀ x ∈ prefixSumsAux acc s, acc ≤ x ∧ x ≤ acc + weight s := by
  induction s generalizing acc with
  | nil => intro x hx; simp [prefixSumsAux] at hx
  | cons d t ih =>
    intro x hx
    simp only [prefixSumsAux, List.mem_cons] at hx
    rcases hx with rfl | hxt
    · rw [weight_cons]; omega
    · have ⟨h1, h2⟩ := ih (acc + d) x hxt
      rw [weight_cons]; omega

private theorem pairwise_le_prefixSumsAux (acc : ℕ) (s : List ℕ) :
    (prefixSumsAux acc s).Pairwise (· ≤ ·) := by
  induction s generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons d t ih =>
    simp only [prefixSumsAux, List.pairwise_cons]
    exact ⟨fun x hx ↦ (mem_prefixSumsAux_bounds (acc + d) t x hx).1, ih (acc + d)⟩

private theorem mem_prefixSumsAux_gt (acc : ℕ) {s : List ℕ} (hpos : ∀ d ∈ s, 1 ≤ d) :
    ∀ x ∈ prefixSumsAux acc s, acc < x := by
  induction s generalizing acc with
  | nil => intro x hx; simp [prefixSumsAux] at hx
  | cons d t ih =>
    intro x hx
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem d hy)
    simp only [prefixSumsAux, List.mem_cons] at hx
    rcases hx with rfl | hxt
    · omega
    · have := ih (acc + d) ht x hxt
      omega

private theorem pairwise_lt_prefixSumsAux (acc : ℕ) {s : List ℕ} (hpos : ∀ d ∈ s, 1 ≤ d) :
    (prefixSumsAux acc s).Pairwise (· < ·) := by
  induction s generalizing acc with
  | nil => simp [prefixSumsAux]
  | cons d t ih =>
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem d hy)
    simp only [prefixSumsAux, List.pairwise_cons]
    exact ⟨fun x hx ↦ mem_prefixSumsAux_gt (acc + d) ht x hx, ih (acc + d) ht⟩

private theorem weight_diffRepAux (prev : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hge : ∀ x ∈ l, prev ≤ x) (hne : l ≠ []) :
    prev + weight (diffRepAux prev l) = l.getLast hne := by
  induction l generalizing prev with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    have ha : prev ≤ a := hge a List.mem_cons_self
    cases t with
    | nil =>
      simp only [diffRepAux, weight_cons, weight_nil, Nat.add_zero, List.getLast_singleton]
      omega
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil b u
      have hih := ih a htp hat hne'
      rw [diffRepAux, weight_cons, List.getLast_cons hne']
      omega

/-- On a nonempty non-decreasing list $l$, the weight of `diffRepList l` equals its last
element. -/
theorem weight_diffRepList {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hne : l ≠ []) :
    weight (diffRepList l) = l.getLast hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    cases t with
    | nil => simp [diffRepList, diffRepAux]
    | cons b u =>
      have hne' : b :: u ≠ [] := List.cons_ne_nil b u
      have haux := weight_diffRepAux a htp hat hne'
      simp only [diffRepList, weight_cons, List.getLast_cons hne']
      exact haux

private theorem diffRepAux_pos (prev : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hgt : ∀ x ∈ l, prev < x) : ∀ d ∈ diffRepAux prev l, 1 ≤ d := by
  induction l generalizing prev with
  | nil => intro d hd; simp [diffRepAux] at hd
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hat, htp⟩
    have ha : prev < a := hgt a List.mem_cons_self
    intro d hd
    simp only [diffRepAux, List.mem_cons] at hd
    rcases hd with rfl | hdt
    · omega
    · exact ih a htp hat d hdt

private theorem le_weight_sub_length_add_one {s : List ℕ} (hpos : ∀ y ∈ s, 1 ≤ y)
    {x : ℕ} (hx : x ∈ s) : x + s.length - 1 ≤ weight s := by
  induction s with
  | nil => simp at hx
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem a hy)
    have hwt_t : t.length ≤ weight t := by
      have hle := weight_le_of_getElem (s := List.replicate t.length 1) (φ := t) (by simp)
        fun i hi ↦ by
          rw [List.getElem_replicate]
          exact ht _ (List.getElem_mem (by simpa using hi))
      simpa only [weight_replicate, Nat.mul_one] using hle
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · rw [List.length_cons, weight_cons]; omega
    · have hih := ih ht hxt
      have ht_pos : 1 ≤ t.length := List.length_pos_iff_exists_mem.mpr ⟨x, hxt⟩
      rw [List.length_cons, weight_cons]; omega

private theorem list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b ys =>
      rcases List.pairwise_cons.mp h₁ with ⟨haxs, hxs_pw⟩
      rcases List.pairwise_cons.mp h₂ with ⟨hbys, hys_pw⟩
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hays
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbxs
          · rfl
          · exact absurd ((hbys a hays).trans (haxs b hbxs)) (lt_irrefl b)
      refine List.cons_eq_cons.mpr ⟨hab, ih hxs_pw hys_pw fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with heq | hxy
        · exact absurd (haxs a (hab ▸ heq ▸ hx)) (lt_irrefl a)
        · exact hxy
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem b hx)) with heq | hxx
        · exact absurd (hbys b (hab.symm ▸ heq ▸ hx)) (lt_irrefl b)
        · exact hxx

private theorem finset_sort_toFinset_of_pairwise_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l :=
  list_eq_of_pairwise_lt_of_mem_iff
    (((Finset.pairwise_sort l.toFinset (· ≤ ·)).and (Finset.sort_nodup l.toFinset (· ≤ ·))).imp
      fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne)
    hl (fun x ↦ by simp [Finset.mem_sort])

private theorem list_eq_of_perm_of_pairwise_le {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) h₁ h₂

/-! ### Section 6.1: Universal cycles and decoding for $t$-subsets -/

/-- The finite set $\mathbf{Subset}(n, t)$ of all $t$-subsets of $\{1, 2, \ldots, n\}$. -/
def tSubsets (n t : ℕ) : Finset (Finset ℕ) := (Finset.Icc 1 n).powersetCard t

/-- Definitional unfolding of `tSubsets`. -/
theorem tSubsets_def (n t : ℕ) : tSubsets n t = (Finset.Icc 1 n).powersetCard t := by rfl

/-- Membership characterization for `tSubsets n t`. -/
@[simp, grind =] theorem mem_tSubsets_iff {n t : ℕ} {A : Finset ℕ} :
    A ∈ tSubsets n t ↔ A.card = t ∧ ∀ x ∈ A, 1 ≤ x ∧ x ≤ n := by
  rw [tSubsets_def, Finset.mem_powersetCard, Finset.subset_iff]
  simp only [Finset.mem_Icc]
  exact and_comm

/-- Cardinality of $\mathbf{Subset}(n, t)$ is $\binom{n}{t}$. -/
@[simp] theorem card_tSubsets (n t : ℕ) : (tSubsets n t).card = n.choose t := by
  rw [tSubsets_def, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Difference representative of a finite subset $A \subseteq \mathbb{N}$, obtained by sorting
$A$ in increasing order and taking adjacent differences. -/
def diffRepSubset (A : Finset ℕ) : List ℕ := diffRepList (A.sort (· ≤ ·))

/-- Definitional unfolding of `diffRepSubset`. -/
theorem diffRepSubset_def (A : Finset ℕ) : diffRepSubset A = diffRepList (A.sort (· ≤ ·)) := by rfl

/-- Inverse map recovering a subset from its difference representative via prefix sums. -/
def subsetFromDiffRep (s : List ℕ) : Finset ℕ := (prefixSums s).toFinset

/-- Definitional unfolding of `subsetFromDiffRep`. -/
theorem subsetFromDiffRep_def (s : List ℕ) : subsetFromDiffRep s = (prefixSums s).toFinset := by rfl

/-- `subsetFromDiffRep` is a left inverse to `diffRepSubset` on all finite subsets. -/
theorem subsetFromDiffRep_diffRepSubset (A : Finset ℕ) :
    subsetFromDiffRep (diffRepSubset A) = A := by
  rw [subsetFromDiffRep_def, diffRepSubset_def,
    prefixSums_diffRepList (Finset.pairwise_sort A (· ≤ ·))]
  ext x
  simp

/-- `diffRepSubset` is a left inverse to `subsetFromDiffRep` on positive-symbol strings. -/
theorem diffRepSubset_subsetFromDiffRep {s : List ℕ} (hpos : ∀ d ∈ s, 1 ≤ d) :
    diffRepSubset (subsetFromDiffRep s) = s := by
  rw [diffRepSubset_def, subsetFromDiffRep_def]
  have hlt : (prefixSums s).Pairwise (· < ·) := pairwise_lt_prefixSumsAux 0 hpos
  rw [finset_sort_toFinset_of_pairwise_lt hlt, diffRepList_prefixSums]

/-- Every $t$-subset of $\{1, \ldots, n\}$ ($1 \le t \le n$) has its difference representative in
$\mathbf{S}_{n-t+1}(t, n_\downarrow)$. -/
theorem diffRepSubset_mem_upperWeightStrings {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {A : Finset ℕ} (hA : A ∈ tSubsets n t) :
    diffRepSubset A ∈ upperWeightStrings (n - t + 1) t n := by
  rcases mem_tSubsets_iff.mp hA with ⟨hcard, hmem⟩
  set l := A.sort (· ≤ ·) with hl_def
  have hlen_l : l.length = t := by simp [l, Finset.length_sort, hcard]
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hle_pw : l.Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hlt_pw : l.Pairwise (· < ·) :=
    (hle_pw.and (Finset.sort_nodup A (· ≤ ·))).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hpos_d : ∀ d ∈ diffRepSubset A, 1 ≤ d := by
    rw [diffRepSubset_def, ← hl_def]
    cases hl : l with
    | nil => exact absurd hl hne
    | cons a u =>
      have ha_l : a ∈ A.sort (· ≤ ·) := by rw [← hl_def, hl]; exact List.mem_cons_self
      have ha_mem : a ∈ A := (Finset.mem_sort (· ≤ ·)).mp ha_l
      have ha1 : 1 ≤ a := (hmem a ha_mem).1
      rcases List.pairwise_cons.mp (hl ▸ hlt_pw) with ⟨hau, hup⟩
      intro d hd
      simp only [diffRepList, List.mem_cons] at hd
      rcases hd with rfl | hdu
      · exact ha1
      · exact diffRepAux_pos a hup hau d hdu
  have hlen_d : (diffRepSubset A).length = t := by
    rw [diffRepSubset_def, length_diffRepList, hlen_l]
  have hwt_d : weight (diffRepSubset A) ≤ n := by
    rw [diffRepSubset_def, weight_diffRepList hle_pw hne]
    exact (hmem _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne))).2
  rw [mem_upperWeightStrings_iff]
  refine ⟨⟨hlen_d, fun d hd ↦ ⟨hpos_d d hd, ?_⟩⟩, hwt_d⟩
  have hbound := le_weight_sub_length_add_one hpos_d hd
  rw [hlen_d] at hbound
  omega

/-- Every string in $\mathbf{S}_{n-t+1}(t, n_\downarrow)$ maps via `subsetFromDiffRep` into
$\mathbf{Subset}(n, t)$. -/
theorem subsetFromDiffRep_mem_tSubsets {n t : ℕ}
    {s : List ℕ} (hs : s ∈ upperWeightStrings (n - t + 1) t n) :
    subsetFromDiffRep s ∈ tSubsets n t := by
  rcases mem_upperWeightStrings_iff.mp hs with ⟨⟨hlen, hsym⟩, hwt⟩
  have hpos : ∀ d ∈ s, 1 ≤ d := fun d hd ↦ (hsym d hd).1
  have hlt : (prefixSums s).Pairwise (· < ·) := pairwise_lt_prefixSumsAux 0 hpos
  have hnd : (prefixSums s).Nodup := hlt.imp fun h ↦ ne_of_lt h
  rw [mem_tSubsets_iff, subsetFromDiffRep_def]
  refine ⟨?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnd, length_prefixSums, hlen]
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hgt := mem_prefixSumsAux_gt 0 hpos x hx
    have hbd := mem_prefixSumsAux_bounds 0 s x hx
    omega

/-- Bijection between $\mathbf{Subset}(n, t)$ and $\mathbf{S}_{n-t+1}(t, n_\downarrow)$ for
$1 \le t \le n$. -/
theorem diffRepSubset_bijOn {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    Set.BijOn diffRepSubset (tSubsets n t : Set (Finset ℕ))
      (upperWeightStrings (n - t + 1) t n : Set (List ℕ)) := by
  refine ⟨fun A hA ↦ diffRepSubset_mem_upperWeightStrings ht htn hA, ?_, ?_⟩
  · intro A₁ _ A₂ _ heq
    have := congrArg subsetFromDiffRep heq
    rwa [subsetFromDiffRep_diffRepSubset, subsetFromDiffRep_diffRepSubset] at this
  · intro s hs
    have hpos : ∀ d ∈ s, 1 ≤ d := fun d hd ↦ ((mem_upperWeightStrings_iff.mp hs).1.2 d hd).1
    exact ⟨subsetFromDiffRep s, subsetFromDiffRep_mem_tSubsets hs,
      diffRepSubset_subsetFromDiffRep hpos⟩

/-- Cardinality equality $|\mathbf{S}_{n-t+1}(t, n_\downarrow)| = \binom{n}{t}$ for
$1 \le t \le n$. -/
theorem cardUpperWeightStrings_subset {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    cardUpperWeightStrings (n - t + 1) t n = n.choose t := by
  rw [cardUpperWeightStrings_def, ← card_tSubsets n t]
  exact ((diffRepSubset_bijOn ht htn).finsetCard_eq).symm

/-- For $1 \le t \le n$, $\mathcal{G}_{n-t+1}(t, n_\downarrow)$ is a universal cycle for
$\mathbf{Subset}(n, t)$ under difference representatives `diffRepSubset`. -/
theorem isUniversalCycleFor_tSubsets {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    IsUniversalCycleFor (upperGranddaddy (n - t + 1) t n) t (tSubsets n t) diffRepSubset := by
  have hk : 1 ≤ n - t + 1 := by omega
  have huc := isUniversalCycle_upperGranddaddy hk ht n
  rw [isUniversalCycle_iff] at huc
  rw [isUniversalCycleFor_iff]
  refine ⟨?_, ?_⟩
  · rw [huc.1, ← cardUpperWeightStrings_def, cardUpperWeightStrings_subset ht htn, card_tSubsets]
  · intro A hA
    exact huc.2 (diffRepSubset A) (diffRepSubset_mem_upperWeightStrings ht htn hA)

/-- Ranking function for $\mathbf{Subset}(n, t)$ in $\mathcal{G}_{n-t+1}(t, n_\downarrow)$. -/
def rankSubset (n t : ℕ) (A : Finset ℕ) : ℕ :=
  upperRank (n - t + 1) t n (diffRepSubset A)

/-- Definitional unfolding of `rankSubset`. -/
theorem rankSubset_def (n t : ℕ) (A : Finset ℕ) :
    rankSubset n t A = upperRank (n - t + 1) t n (diffRepSubset A) := by rfl

/-- Unranking function for $\mathbf{Subset}(n, t)$ in $\mathcal{G}_{n-t+1}(t, n_\downarrow)$. -/
def unrankSubset (n t r : ℕ) : Finset ℕ :=
  subsetFromDiffRep (upperUnrank (n - t + 1) t n r)

/-- Definitional unfolding of `unrankSubset`. -/
theorem unrankSubset_def (n t r : ℕ) :
    unrankSubset n t r = subsetFromDiffRep (upperUnrank (n - t + 1) t n r) := by rfl

/-- Correctness of `rankSubset` on $\mathbf{Subset}(n, t)$. -/
theorem rankSubset_spec {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {A : Finset ℕ}
    (hA : A ∈ tSubsets n t) :
    1 ≤ rankSubset n t A ∧
      rankSubset n t A ≤ n.choose t ∧
      cyclicSubstring (upperGranddaddy (n - t + 1) t n) t (rankSubset n t A) =
        diffRepSubset A := by
  have hmem := diffRepSubset_mem_upperWeightStrings ht htn hA
  rcases upperRank_spec (by omega) ht hmem with ⟨h1, h2, h3⟩
  rw [cardUpperWeightStrings_subset ht htn] at h2
  exact ⟨h1, h2, h3⟩

/-- Uniqueness of `rankSubset`: any valid occurrence of `diffRepSubset A` in
$\mathcal{G}_{n-t+1}(t, n_\downarrow)$ has index `rankSubset n t A`. -/
theorem rankSubset_unique {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {A : Finset ℕ}
    (hA : A ∈ tSubsets n t) (hr1 : 1 ≤ r) (hr2 : r ≤ n.choose t)
    (hcs : cyclicSubstring (upperGranddaddy (n - t + 1) t n) t r = diffRepSubset A) :
    r = rankSubset n t A := by
  rw [rankSubset_def]
  exact upperRank_unique (by omega) ht (diffRepSubset_mem_upperWeightStrings ht htn hA) hr1
    (by rwa [cardUpperWeightStrings_subset ht htn]) hcs

/-- Correctness of `unrankSubset` on valid ranks $1 \le r \le \binom{n}{t}$. -/
theorem unrankSubset_spec {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hr1 : 1 ≤ r)
    (hr2 : r ≤ n.choose t) :
    unrankSubset n t r ∈ tSubsets n t ∧
      cyclicSubstring (upperGranddaddy (n - t + 1) t n) t r =
        diffRepSubset (unrankSubset n t r) := by
  have hr2' : r ≤ cardUpperWeightStrings (n - t + 1) t n := by
    rwa [cardUpperWeightStrings_subset ht htn]
  rcases upperUnrank_spec (by omega) ht htn hr1 hr2' with ⟨hmem, hcs⟩
  have hpos : ∀ d ∈ upperUnrank (n - t + 1) t n r, 1 ≤ d := fun d hd ↦
    ((mem_upperWeightStrings_iff.mp hmem).1.2 d hd).1
  refine ⟨subsetFromDiffRep_mem_tSubsets hmem, ?_⟩
  rw [unrankSubset_def, diffRepSubset_subsetFromDiffRep hpos, hcs]

/-- Left-inverse property for subset decoding: `rankSubset n t (unrankSubset n t r) = r`. -/
theorem rankSubset_unrankSubset {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hr1 : 1 ≤ r)
    (hr2 : r ≤ n.choose t) : rankSubset n t (unrankSubset n t r) = r := by
  rcases unrankSubset_spec ht htn hr1 hr2 with ⟨hmem, hcs⟩
  exact (rankSubset_unique ht htn hmem hr1 hr2 hcs).symm

/-- Right-inverse property for subset decoding: `unrankSubset n t (rankSubset n t A) = A`. -/
theorem unrankSubset_rankSubset {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {A : Finset ℕ}
    (hA : A ∈ tSubsets n t) : unrankSubset n t (rankSubset n t A) = A := by
  rcases rankSubset_spec ht htn hA with ⟨h1, h2, h3⟩
  have hr2' : rankSubset n t A ≤ cardUpperWeightStrings (n - t + 1) t n := by
    rwa [cardUpperWeightStrings_subset ht htn]
  rw [unrankSubset_def, rankSubset_def,
    upperUnrank_upperRank (by omega) ht htn (diffRepSubset_mem_upperWeightStrings ht htn hA),
    subsetFromDiffRep_diffRepSubset]

/-- Space bound (machine words) for `rankSubset n t`: `dpSpaceUpperRank (n - t + 1) t` plus $t$
words for the difference representative. -/
def dpSpaceSubsetRank (n t : ℕ) : ℕ := dpSpaceUpperRank (n - t + 1) t + t

/-- Definitional unfolding of `dpSpaceSubsetRank`. -/
theorem dpSpaceSubsetRank_def (n t : ℕ) :
    dpSpaceSubsetRank n t = dpSpaceUpperRank (n - t + 1) t + t := by rfl

/-- Time bound (elementary operations) for `rankSubset n t`: `dpStepsUpperRank (n - t + 1) t`
plus $t$ operations to compute adjacent differences from the sorted $t$-subset. -/
def dpStepsSubsetRank (n t : ℕ) : ℕ := dpStepsUpperRank (n - t + 1) t + t

/-- Definitional unfolding of `dpStepsSubsetRank`. -/
theorem dpStepsSubsetRank_def (n t : ℕ) :
    dpStepsSubsetRank n t = dpStepsUpperRank (n - t + 1) t + t := by rfl

/-- Exact instrumented operation count executed by `rankSubset n t A` assuming a pre-sorted
$t$-subset representation (`rankSubsetSortedSteps`). -/
def rankSubsetSteps (n t : ℕ) (A : Finset ℕ) : ℕ :=
  upperRankSteps (n - t + 1) t n (diffRepSubset A) + (diffRepSubset A).length

/-- Ranking function directly on a strictly increasing list `l = [s₁, …, sₜ]` matching the
pre-sorted subset convention of `subset.tex:119-120` without calling `Finset.sort`. -/
def rankSubsetSorted (n t : ℕ) (l : List ℕ) : ℕ :=
  upperRank (n - t + 1) t n (diffRepList l)

theorem rankSubsetSorted_def (n t : ℕ) (l : List ℕ) :
    rankSubsetSorted n t l = upperRank (n - t + 1) t n (diffRepList l) := by rfl

/-- Exact instrumented operation count executed by `rankSubsetSorted n t l`. -/
def rankSubsetSortedSteps (n t : ℕ) (l : List ℕ) : ℕ :=
  upperRankSteps (n - t + 1) t n (diffRepList l) + diffRepListSteps l

/-- `rankSubsetSorted` agrees with `rankSubset` on any strictly increasing representation of `A`. -/
theorem rankSubsetSorted_eq_rankSubset {n t : ℕ} {l : List ℕ} {A : Finset ℕ}
    (hl : l.Pairwise (· < ·)) (hA : l.toFinset = A) :
    rankSubsetSorted n t l = rankSubset n t A := by
  rw [rankSubsetSorted_def, rankSubset_def, diffRepSubset_def, ← hA,
    finset_sort_toFinset_of_pairwise_lt hl]

/-- `rankSubsetSortedSteps` agrees with `rankSubsetSteps` on any strictly increasing
representation of `A`. -/
theorem rankSubsetSortedSteps_eq_rankSubsetSteps {n t : ℕ} {l : List ℕ} {A : Finset ℕ}
    (hl : l.Pairwise (· < ·)) (hA : l.toFinset = A) :
    rankSubsetSortedSteps n t l = rankSubsetSteps n t A := by
  rw [rankSubsetSortedSteps, rankSubsetSteps, diffRepSubset_def, ← hA,
    finset_sort_toFinset_of_pairwise_lt hl, diffRepListSteps_eq_length, length_diffRepList]

/-- Space bound (machine words) for `unrankSubset n t`: `dpSpaceUpperUnrank (n - t + 1) t` plus
$t$ words for prefix sums. -/
def dpSpaceSubsetUnrank (n t : ℕ) : ℕ := dpSpaceUpperUnrank (n - t + 1) t + t

/-- Definitional unfolding of `dpSpaceSubsetUnrank`. -/
theorem dpSpaceSubsetUnrank_def (n t : ℕ) :
    dpSpaceSubsetUnrank n t = dpSpaceUpperUnrank (n - t + 1) t + t := by rfl

/-- Time bound (elementary operations) for `unrankSubset n t`: `dpStepsUpperUnrank (n - t + 1) t`
plus $t$ operations to accumulate prefix sums. -/
def dpStepsSubsetUnrank (n t : ℕ) : ℕ := dpStepsUpperUnrank (n - t + 1) t + t

/-- Definitional unfolding of `dpStepsSubsetUnrank`. -/
theorem dpStepsSubsetUnrank_def (n t : ℕ) :
    dpStepsSubsetUnrank n t = dpStepsUpperUnrank (n - t + 1) t + t := by rfl

/-- Exact instrumented operation count executed by `unrankSubset n t r`. -/
def unrankSubsetSteps (n t r : ℕ) : ℕ :=
  upperUnrankSteps (n - t + 1) t n r + (upperUnrank (n - t + 1) t n r).length

private theorem t_le_n_t3 {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) : t ≤ n * t ^ 3 := by
  calc t = 1 * (t * 1 * 1) := by ring
    _ ≤ n * (t * t * t) := by gcongr
    _ = n * t ^ 3 := by ring

private theorem t_le_n2_t3 {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) : t ≤ n ^ 2 * t ^ 3 := by
  calc t = (1 * 1) * (t * 1 * 1) := by ring
    _ ≤ (n * n) * (t * t * t) := by gcongr
    _ = n ^ 2 * t ^ 3 := by ring

private theorem t_le_n2_t4_clog {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    t ≤ n ^ 2 * t ^ 4 * Nat.clog 2 n := by
  have hlog : 1 ≤ Nat.clog 2 n := by
    rw [Nat.clog_of_two_le (by omega) (by omega)]
    omega
  calc t = (1 * 1) * (t * 1 * 1 * 1) * 1 := by ring
    _ ≤ (n * n) * (t * t * t * t) * Nat.clog 2 n := by gcongr <;> omega
    _ = n ^ 2 * t ^ 4 * Nat.clog 2 n := by ring

private theorem t_le_n2_t4_max_clog {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    t ≤ n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by
  calc t = (1 * 1) * (t * 1 * 1 * 1) * 1 := by ring
    _ ≤ (n * n) * (t * t * t * t) * max 1 (Nat.clog 2 n) := by
        gcongr
        exact le_max_left 1 _
    _ = n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by ring

/-- Space bound for `rankSubset`: $\mathcal{O}(n t^3)$. -/
theorem dpSpaceSubsetRank_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    dpSpaceSubsetRank n t ≤ 22 * n * t ^ 3 := by
  have hk1 : 1 ≤ n - t + 1 := by omega
  have hkn : n - t + 1 ≤ n := by omega
  have h1 : dpSpaceUpperRank (n - t + 1) t ≤ 21 * n * t ^ 3 := by
    calc dpSpaceUpperRank (n - t + 1) t
        ≤ 21 * t ^ 3 * (n - t + 1) := dpSpaceUpperRank_le hk1 ht
      _ ≤ 21 * t ^ 3 * n := Nat.mul_le_mul_left _ hkn
      _ = 21 * n * t ^ 3 := by ring
  calc dpSpaceSubsetRank n t = dpSpaceUpperRank (n - t + 1) t + t := dpSpaceSubsetRank_def n t
    _ ≤ 21 * n * t ^ 3 + n * t ^ 3 := Nat.add_le_add h1 (t_le_n_t3 (by omega) ht)
    _ = 22 * n * t ^ 3 := by ring

/-- Time bound for `rankSubset`: $\mathcal{O}(n^2 t^3)$. -/
theorem dpStepsSubsetRank_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    dpStepsSubsetRank n t ≤ 67 * n ^ 2 * t ^ 3 := by
  have hk1 : 1 ≤ n - t + 1 := by omega
  have hkn : n - t + 1 ≤ n := by omega
  have h1 : dpStepsUpperRank (n - t + 1) t ≤ 66 * n ^ 2 * t ^ 3 := by
    calc dpStepsUpperRank (n - t + 1) t
        ≤ 66 * t ^ 3 * (n - t + 1) ^ 2 := dpStepsUpperRank_le hk1 ht
      _ ≤ 66 * t ^ 3 * n ^ 2 := by gcongr
      _ = 66 * n ^ 2 * t ^ 3 := by ring
  calc dpStepsSubsetRank n t = dpStepsUpperRank (n - t + 1) t + t := dpStepsSubsetRank_def n t
    _ ≤ 66 * n ^ 2 * t ^ 3 + n ^ 2 * t ^ 3 := Nat.add_le_add h1 (t_le_n2_t3 (by omega) ht)
    _ = 67 * n ^ 2 * t ^ 3 := by ring

/-- Coupled $\mathcal{O}(n^2 t^3)$ running-time bound on `rankSubsetSteps`. -/
theorem rankSubsetSteps_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {A : Finset ℕ}
    (hA : A ∈ tSubsets n t) :
    rankSubsetSteps n t A ≤ 67 * n ^ 2 * t ^ 3 := by
  have hmem := diffRepSubset_mem_upperWeightStrings ht htn hA
  have hlen : (diffRepSubset A).length = t := (mem_upperWeightStrings_iff.mp hmem).1.1
  have h1 := upperRankSteps_le_dpStepsUpperRank (by omega) ht hmem
  have h2 : rankSubsetSteps n t A ≤ dpStepsSubsetRank n t := by
    rw [rankSubsetSteps, dpStepsSubsetRank_def, hlen]
    exact Nat.add_le_add_right h1 t
  exact h2.trans (dpStepsSubsetRank_le ht htn)

/-- Coupled $\mathcal{O}(n^2 t^3)$ running-time bound on `rankSubsetSortedSteps` for strictly
increasing lists representing elements of `tSubsets n t`. -/
theorem rankSubsetSortedSteps_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hA : l.toFinset ∈ tSubsets n t) :
    rankSubsetSortedSteps n t l ≤ 67 * n ^ 2 * t ^ 3 := by
  rw [rankSubsetSortedSteps_eq_rankSubsetSteps hl rfl]
  exact rankSubsetSteps_le ht htn hA

/-- Space bound for `unrankSubset`: $\mathcal{O}(n t^3)$. -/
theorem dpSpaceSubsetUnrank_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    dpSpaceSubsetUnrank n t ≤ 27 * n * t ^ 3 := by
  have hk1 : 1 ≤ n - t + 1 := by omega
  have hkn : n - t + 1 ≤ n := by omega
  have h1 : dpSpaceUpperUnrank (n - t + 1) t ≤ 26 * n * t ^ 3 := by
    calc dpSpaceUpperUnrank (n - t + 1) t
        ≤ 26 * t ^ 3 * (n - t + 1) := dpSpaceUpperUnrank_le hk1 ht
      _ ≤ 26 * t ^ 3 * n := Nat.mul_le_mul_left _ hkn
      _ = 26 * n * t ^ 3 := by ring
  calc dpSpaceSubsetUnrank n t
      = dpSpaceUpperUnrank (n - t + 1) t + t := dpSpaceSubsetUnrank_def n t
    _ ≤ 26 * n * t ^ 3 + n * t ^ 3 := Nat.add_le_add h1 (t_le_n_t3 (by omega) ht)
    _ = 27 * n * t ^ 3 := by ring

/-- Time bound for `unrankSubset` ($1 \le t \le n$, $2 \le n$): $\mathcal{O}(n^2 t^4 \log n)$. -/
theorem dpStepsSubsetUnrank_le {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    dpStepsSubsetUnrank n t ≤ 252 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by
  have hk1 : 1 ≤ n - t + 1 := by omega
  have hkn : n - t + 1 ≤ n := by omega
  have hlog : 1 ≤ Nat.clog 2 n := by
    rw [Nat.clog_of_two_le (by omega) (by omega)]
    omega
  have hmax : max 1 (Nat.clog 2 (n - t + 1)) ≤ Nat.clog 2 n :=
    max_le hlog (Nat.clog_mono_right 2 hkn)
  have h1 : dpStepsUpperUnrank (n - t + 1) t ≤ 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by
    calc dpStepsUpperUnrank (n - t + 1) t
        ≤ 251 * t ^ 4 * (n - t + 1) ^ 2 * max 1 (Nat.clog 2 (n - t + 1)) :=
          dpStepsUpperUnrank_le_max hk1 ht
      _ ≤ 251 * t ^ 4 * n ^ 2 * Nat.clog 2 n := by gcongr
      _ = 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by ring
  calc dpStepsSubsetUnrank n t
      = dpStepsUpperUnrank (n - t + 1) t + t := dpStepsSubsetUnrank_def n t
    _ ≤ 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n + n ^ 2 * t ^ 4 * Nat.clog 2 n :=
        Nat.add_le_add h1 (t_le_n2_t4_clog hn ht)
    _ = 252 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by ring

/-- Uniform time bound for `unrankSubset` covering all $1 \le t \le n$ (including $n = 1$). -/
theorem dpStepsSubsetUnrank_le_max {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    dpStepsSubsetUnrank n t ≤ 252 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by
  have hk1 : 1 ≤ n - t + 1 := by omega
  have hkn : n - t + 1 ≤ n := by omega
  have hmax : max 1 (Nat.clog 2 (n - t + 1)) ≤ max 1 (Nat.clog 2 n) :=
    max_le (le_max_left 1 _) ((Nat.clog_mono_right 2 hkn).trans (le_max_right 1 _))
  have h1 : dpStepsUpperUnrank (n - t + 1) t ≤ 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by
    calc dpStepsUpperUnrank (n - t + 1) t
        ≤ 251 * t ^ 4 * (n - t + 1) ^ 2 * max 1 (Nat.clog 2 (n - t + 1)) :=
          dpStepsUpperUnrank_le_max hk1 ht
      _ ≤ 251 * t ^ 4 * n ^ 2 * max 1 (Nat.clog 2 n) := by gcongr
      _ = 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by ring
  calc dpStepsSubsetUnrank n t
      = dpStepsUpperUnrank (n - t + 1) t + t := dpStepsSubsetUnrank_def n t
    _ ≤ 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) +
          n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) :=
        Nat.add_le_add h1 (t_le_n2_t4_max_clog (by omega) ht)
    _ = 252 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by ring

private theorem unrankSubsetSteps_le_dpStepsSubsetUnrank {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n.choose t) :
    unrankSubsetSteps n t r ≤ dpStepsSubsetUnrank n t := by
  have hr2' : r ≤ cardUpperWeightStrings (n - t + 1) t n := by
    rwa [cardUpperWeightStrings_subset ht htn]
  have hmem := (upperUnrank_spec (by omega) ht htn hr1 hr2').1
  have hlen : (upperUnrank (n - t + 1) t n r).length = t :=
    (mem_upperWeightStrings_iff.mp hmem).1.1
  have h1 := upperUnrankSteps_le_dpStepsUpperUnrank (by omega) ht htn hr1 hr2'
  rw [unrankSubsetSteps, dpStepsSubsetUnrank_def, hlen]
  exact Nat.add_le_add_right h1 t

/-- Coupled $\mathcal{O}(n^2 t^4 \log n)$ running-time bound on `unrankSubsetSteps` ($2 \le n$). -/
theorem unrankSubsetSteps_le {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n.choose t) :
    unrankSubsetSteps n t r ≤ 252 * n ^ 2 * t ^ 4 * Nat.clog 2 n :=
  (unrankSubsetSteps_le_dpStepsSubsetUnrank ht htn hr1 hr2).trans
    (dpStepsSubsetUnrank_le ht htn hn)

/-- Uniform coupled running-time bound on `unrankSubsetSteps` ($1 \le t \le n$). -/
theorem unrankSubsetSteps_le_max {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n.choose t) :
    unrankSubsetSteps n t r ≤ 252 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) :=
  (unrankSubsetSteps_le_dpStepsSubsetUnrank ht htn hr1 hr2).trans
    (dpStepsSubsetUnrank_le_max ht htn)

/-- Section 6 Theorem (`subset.tex:661`): for $1 \le t \le n$ and $2 \le n$,
$\mathcal{G}_{n-t+1}(t, n_\downarrow)$ is a universal cycle for $\mathbf{Subset}(n, t)$ under
difference representatives, and can be ranked in $\mathcal{O}(n^2 t^3)$ time and unranked in
$\mathcal{O}(n^2 t^4 \log n)$ time using $\mathcal{O}(n t^3)$ space (including the actual
execution step counters `rankSubsetSteps` and `unrankSubsetSteps`). -/
theorem subset_decoding_thm {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    IsUniversalCycleFor (upperGranddaddy (n - t + 1) t n) t (tSubsets n t) diffRepSubset ∧
      dpSpaceSubsetRank n t ≤ 22 * n * t ^ 3 ∧
      dpStepsSubsetRank n t ≤ 67 * n ^ 2 * t ^ 3 ∧
      dpSpaceSubsetUnrank n t ≤ 27 * n * t ^ 3 ∧
      dpStepsSubsetUnrank n t ≤ 252 * n ^ 2 * t ^ 4 * Nat.clog 2 n ∧
      (∀ A ∈ tSubsets n t,
        rankSubsetSteps n t A ≤ 67 * n ^ 2 * t ^ 3 ∧
          1 ≤ rankSubset n t A ∧
          rankSubset n t A ≤ n.choose t ∧
          cyclicSubstring (upperGranddaddy (n - t + 1) t n) t (rankSubset n t A) =
            diffRepSubset A ∧
          unrankSubset n t (rankSubset n t A) = A) ∧
      (∀ r, 1 ≤ r → r ≤ n.choose t →
        unrankSubsetSteps n t r ≤ 252 * n ^ 2 * t ^ 4 * Nat.clog 2 n ∧
          unrankSubset n t r ∈ tSubsets n t ∧
          cyclicSubstring (upperGranddaddy (n - t + 1) t n) t r =
            diffRepSubset (unrankSubset n t r) ∧
          rankSubset n t (unrankSubset n t r) = r) := by
  refine ⟨isUniversalCycleFor_tSubsets ht htn, dpSpaceSubsetRank_le ht htn,
    dpStepsSubsetRank_le ht htn, dpSpaceSubsetUnrank_le ht htn,
    dpStepsSubsetUnrank_le ht htn hn, fun A hA ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
  · rcases rankSubset_spec ht htn hA with ⟨h1, h2, h3⟩
    exact ⟨rankSubsetSteps_le ht htn hA, h1, h2, h3, unrankSubset_rankSubset ht htn hA⟩
  · rcases unrankSubset_spec ht htn hr1 hr2 with ⟨h1, h2⟩
    exact ⟨unrankSubsetSteps_le ht htn hn hr1 hr2, h1, h2,
      rankSubset_unrankSubset ht htn hr1 hr2⟩

/-- Uniform version of the Section 6 subset decoding theorem covering all $1 \le t \le n$
(including $n = 1$) via `max 1 (Nat.clog 2 n)`. -/
theorem subset_decoding_thm_all {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    IsUniversalCycleFor (upperGranddaddy (n - t + 1) t n) t (tSubsets n t) diffRepSubset ∧
      dpSpaceSubsetRank n t ≤ 22 * n * t ^ 3 ∧
      dpStepsSubsetRank n t ≤ 67 * n ^ 2 * t ^ 3 ∧
      dpSpaceSubsetUnrank n t ≤ 27 * n * t ^ 3 ∧
      dpStepsSubsetUnrank n t ≤ 252 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) ∧
      (∀ A ∈ tSubsets n t,
        rankSubsetSteps n t A ≤ 67 * n ^ 2 * t ^ 3 ∧
          1 ≤ rankSubset n t A ∧
          rankSubset n t A ≤ n.choose t ∧
          cyclicSubstring (upperGranddaddy (n - t + 1) t n) t (rankSubset n t A) =
            diffRepSubset A ∧
          unrankSubset n t (rankSubset n t A) = A) ∧
      (∀ r, 1 ≤ r → r ≤ n.choose t →
        unrankSubsetSteps n t r ≤ 252 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) ∧
          unrankSubset n t r ∈ tSubsets n t ∧
          cyclicSubstring (upperGranddaddy (n - t + 1) t n) t r =
            diffRepSubset (unrankSubset n t r) ∧
          rankSubset n t (unrankSubset n t r) = r) := by
  refine ⟨isUniversalCycleFor_tSubsets ht htn, dpSpaceSubsetRank_le ht htn,
    dpStepsSubsetRank_le ht htn, dpSpaceSubsetUnrank_le ht htn,
    dpStepsSubsetUnrank_le_max ht htn, fun A hA ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
  · rcases rankSubset_spec ht htn hA with ⟨h1, h2, h3⟩
    exact ⟨rankSubsetSteps_le ht htn hA, h1, h2, h3, unrankSubset_rankSubset ht htn hA⟩
  · rcases unrankSubset_spec ht htn hr1 hr2 with ⟨h1, h2⟩
    exact ⟨unrankSubsetSteps_le_max ht htn hr1 hr2, h1, h2,
      rankSubset_unrankSubset ht htn hr1 hr2⟩

/-! ### Section 6.2: Universal cycles and decoding for $t$-multisets -/

/-- The finite set $\mathbf{Multiset}(n, t)$ of all $t$-multisets over $\{0, 1, \ldots, n - 1\}$,
constructed canonically from `Finset.sym (Finset.range n) t`. -/
def tMultisets (n t : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.range n).sym t).map ⟨(fun s : Sym ℕ t ↦ s.1), Subtype.val_injective⟩

/-- Definitional unfolding of `tMultisets`. -/
theorem tMultisets_def (n t : ℕ) :
    tMultisets n t =
      ((Finset.range n).sym t).map ⟨(fun s : Sym ℕ t ↦ s.1), Subtype.val_injective⟩ := by rfl

/-- Membership characterization for `tMultisets n t`: cardinality $t$ with all elements $< n$. -/
@[simp, grind =] theorem mem_tMultisets_iff {n t : ℕ} {m : Multiset ℕ} :
    m ∈ tMultisets n t ↔ m.card = t ∧ ∀ x ∈ m, x < n := by
  rw [tMultisets_def, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_sym_iff] at hs
    refine ⟨s.2, fun x hx ↦ Finset.mem_range.mp (hs x hx)⟩
  · rintro ⟨hcard, hmem⟩
    let s : Sym ℕ t := ⟨m, hcard⟩
    refine ⟨s, ?_, rfl⟩
    rw [Finset.mem_sym_iff]
    exact fun x hx ↦ Finset.mem_range.mpr (hmem x hx)

/-- Unshifted difference representative of a multiset $m$ over $\mathbb{N}$. -/
def diffRepMultiset (m : Multiset ℕ) : List ℕ := diffRepList (m.sort (· ≤ ·))

/-- Definitional unfolding of `diffRepMultiset`. -/
theorem diffRepMultiset_def (m : Multiset ℕ) :
    diffRepMultiset m = diffRepList (m.sort (· ≤ ·)) := by rfl

/-- Adjusted difference representative of a multiset $m$, obtained by incrementing each symbol
of `diffRepMultiset m` by $1$. -/
def diffRepMultisetAdj (m : Multiset ℕ) : List ℕ := (diffRepMultiset m).map (· + 1)

/-- Definitional unfolding of `diffRepMultisetAdj`. -/
theorem diffRepMultisetAdj_def (m : Multiset ℕ) :
    diffRepMultisetAdj m = (diffRepMultiset m).map (· + 1) := by rfl

/-- Inverse map recovering a multiset from an adjusted difference representative. -/
def multisetFromDiffRepAdj (s : List ℕ) : Multiset ℕ :=
  ↑(prefixSums (s.map (· - 1)))

/-- Definitional unfolding of `multisetFromDiffRepAdj`. -/
theorem multisetFromDiffRepAdj_def (s : List ℕ) :
    multisetFromDiffRepAdj s = ↑(prefixSums (s.map (· - 1))) := by rfl

private theorem multiset_sort_coe_of_pairwise_le {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (l : Multiset ℕ).sort (· ≤ ·) = l := by
  have hperm : ((l : Multiset ℕ).sort (· ≤ ·)).Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≤ ·))
  exact list_eq_of_perm_of_pairwise_le hperm (Multiset.pairwise_sort (l : Multiset ℕ) (· ≤ ·)) hl

/-- `multisetFromDiffRepAdj` is a left inverse to `diffRepMultisetAdj` on all multisets. -/
theorem multisetFromDiffRepAdj_diffRepMultisetAdj (m : Multiset ℕ) :
    multisetFromDiffRepAdj (diffRepMultisetAdj m) = m := by
  rw [multisetFromDiffRepAdj_def, diffRepMultisetAdj_def, diffRepMultiset_def, List.map_map]
  have hid : (fun x : ℕ ↦ x - 1) ∘ (fun x : ℕ ↦ x + 1) = id := by
    funext x; simp
  rw [hid, List.map_id, prefixSums_diffRepList (Multiset.pairwise_sort m (· ≤ ·)),
    Multiset.sort_eq]

/-- `diffRepMultisetAdj` is a left inverse to `multisetFromDiffRepAdj` on positive-symbol
strings. -/
theorem diffRepMultisetAdj_multisetFromDiffRepAdj {s : List ℕ} (hpos : ∀ d ∈ s, 1 ≤ d) :
    diffRepMultisetAdj (multisetFromDiffRepAdj s) = s := by
  rw [diffRepMultisetAdj_def, diffRepMultiset_def, multisetFromDiffRepAdj_def]
  have hle : (prefixSums (s.map (· - 1))).Pairwise (· ≤ ·) :=
    pairwise_le_prefixSumsAux 0 (s.map (· - 1))
  rw [multiset_sort_coe_of_pairwise_le hle, diffRepList_prefixSums, List.map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun x hx ↦ by
    have := hpos x hx
    simp only [Function.comp_apply, id_eq]
    omega

private theorem weight_map_succ (d : List ℕ) : weight (d.map (· + 1)) = weight d + d.length := by
  induction d with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, weight_cons, weight_cons, List.length_cons, ih]
    omega

private theorem weight_map_pred {s : List ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) :
    weight (s.map (· - 1)) + s.length = weight s := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, weight_cons, weight_cons, List.length_cons, ← ih ht]
    omega

/-- Every $t$-multiset over $\{0, \ldots, n - 1\}$ ($1 \le n$, $1 \le t$) maps via
`diffRepMultisetAdj` into $\mathbf{S}_n(t, (n + t - 1)_\downarrow)$. -/
theorem diffRepMultisetAdj_mem_upperWeightStrings {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {m : Multiset ℕ} (hm : m ∈ tMultisets n t) :
    diffRepMultisetAdj m ∈ upperWeightStrings n t (n + t - 1) := by
  rcases mem_tMultisets_iff.mp hm with ⟨hcard, hmem⟩
  set l := m.sort (· ≤ ·)
  have hlen_l : l.length = t := by simp [l, Multiset.length_sort, hcard]
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hle_pw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
  have hwt_d : weight (diffRepMultiset m) ≤ n - 1 := by
    rw [diffRepMultiset_def, weight_diffRepList hle_pw hne]
    have hlt : l.getLast hne < n := hmem _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getLast_mem hne))
    omega
  have hlen_d : (diffRepMultiset m).length = t := by
    rw [diffRepMultiset_def, length_diffRepList, hlen_l]
  have hlen_adj : (diffRepMultisetAdj m).length = t := by
    rw [diffRepMultisetAdj_def, List.length_map, hlen_d]
  have hwt_adj : weight (diffRepMultisetAdj m) ≤ n + t - 1 := by
    rw [diffRepMultisetAdj_def, weight_map_succ, hlen_d]
    omega
  have hpos_adj : ∀ y ∈ diffRepMultisetAdj m, 1 ≤ y := by
    intro y hy
    rw [diffRepMultisetAdj_def] at hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    omega
  rw [mem_upperWeightStrings_iff]
  refine ⟨⟨hlen_adj, fun y hy ↦ ⟨hpos_adj y hy, ?_⟩⟩, hwt_adj⟩
  have hbd := le_weight_sub_length_add_one hpos_adj hy
  rw [hlen_adj] at hbd
  omega

/-- Every string in $\mathbf{S}_n(t, (n + t - 1)_\downarrow)$ ($1 \le t$) maps via
`multisetFromDiffRepAdj` into $\mathbf{Multiset}(n, t)$. -/
theorem multisetFromDiffRepAdj_mem_tMultisets {n t : ℕ} (ht : 1 ≤ t)
    {s : List ℕ} (hs : s ∈ upperWeightStrings n t (n + t - 1)) :
    multisetFromDiffRepAdj s ∈ tMultisets n t := by
  rcases mem_upperWeightStrings_iff.mp hs with ⟨⟨hlen, hsym⟩, hwt⟩
  have hpos : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ (hsym x hx).1
  have hwt_pred : weight (s.map (· - 1)) + t = weight s := by
    simpa only [hlen] using weight_map_pred hpos
  have hn : 1 ≤ n := by
    cases s with
    | nil => simp at hlen; omega
    | cons a _ => have := hsym a List.mem_cons_self; omega
  rw [mem_tMultisets_iff, multisetFromDiffRepAdj_def]
  refine ⟨?_, ?_⟩
  · simp [length_prefixSums, hlen]
  · intro x hx
    rw [Multiset.mem_coe] at hx
    have hbd := mem_prefixSumsAux_bounds 0 (s.map (· - 1)) x hx
    omega

/-- Bijection between $\mathbf{Multiset}(n, t)$ and $\mathbf{S}_n(t, (n + t - 1)_\downarrow)$
for $1 \le n$ and $1 \le t$. -/
theorem diffRepMultisetAdj_bijOn {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    Set.BijOn diffRepMultisetAdj (tMultisets n t : Set (Multiset ℕ))
      (upperWeightStrings n t (n + t - 1) : Set (List ℕ)) := by
  refine ⟨fun m hm ↦ diffRepMultisetAdj_mem_upperWeightStrings hn ht hm, ?_, ?_⟩
  · intro m₁ _ m₂ _ heq
    have := congrArg multisetFromDiffRepAdj heq
    rwa [multisetFromDiffRepAdj_diffRepMultisetAdj,
      multisetFromDiffRepAdj_diffRepMultisetAdj] at this
  · intro s hs
    have hpos : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ ((mem_upperWeightStrings_iff.mp hs).1.2 x hx).1
    exact ⟨multisetFromDiffRepAdj s, multisetFromDiffRepAdj_mem_tMultisets ht hs,
      diffRepMultisetAdj_multisetFromDiffRepAdj hpos⟩

/-- Cardinality of $\mathbf{Multiset}(n, t)$ is $\binom{n + t - 1}{t}$ for $1 \le n$ and
$1 \le t$. -/
theorem card_tMultisets {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (tMultisets n t).card = (n + t - 1).choose t := by
  have h1 : (tMultisets n t).card = cardUpperWeightStrings n t (n + t - 1) := by
    rw [cardUpperWeightStrings_def]
    exact (diffRepMultisetAdj_bijOn hn ht).finsetCard_eq
  have h2 : cardUpperWeightStrings ((n + t - 1) - t + 1) t (n + t - 1) = (n + t - 1).choose t :=
    cardUpperWeightStrings_subset ht (by omega)
  have hsub : (n + t - 1) - t + 1 = n := by omega
  rw [hsub] at h2
  exact h1.trans h2

/-- Cardinality equality $|\mathbf{S}_n(t, (n + t - 1)_\downarrow)| = \binom{n + t - 1}{t}$ for
$1 \le n$ and $1 \le t$. -/
theorem cardUpperWeightStrings_multiset {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    cardUpperWeightStrings n t (n + t - 1) = (n + t - 1).choose t := by
  rw [← card_tMultisets hn ht, cardUpperWeightStrings_def]
  exact ((diffRepMultisetAdj_bijOn hn ht).finsetCard_eq).symm

/-- For $1 \le n$ and $1 \le t$, $\mathcal{G}_n(t, (n + t - 1)_\downarrow)$ is a universal cycle
for $\mathbf{Multiset}(n, t)$ under adjusted difference representatives `diffRepMultisetAdj`. -/
theorem isUniversalCycleFor_tMultisets {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    IsUniversalCycleFor (upperGranddaddy n t (n + t - 1)) t (tMultisets n t)
      diffRepMultisetAdj := by
  have huc := isUniversalCycle_upperGranddaddy hn ht (n + t - 1)
  rw [isUniversalCycle_iff] at huc
  rw [isUniversalCycleFor_iff]
  refine ⟨?_, ?_⟩
  · rw [huc.1, ← cardUpperWeightStrings_def, cardUpperWeightStrings_multiset hn ht,
      card_tMultisets hn ht]
  · intro m hm
    exact huc.2 (diffRepMultisetAdj m) (diffRepMultisetAdj_mem_upperWeightStrings hn ht hm)

private theorem cyclicSubstring_map_pred {U : List ℕ} (hU : 1 ≤ U.length) (t r : ℕ) :
    cyclicSubstring (U.map (· - 1)) t r = (cyclicSubstring U t r).map (· - 1) := by
  rw [cyclicSubstring_def, cyclicSubstring_def]
  conv_rhs => rw [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  have hlt : (r - 1 + i) % U.length < U.length := Nat.mod_lt _ hU
  have hlen : (U.map (· - 1)).length = U.length := List.length_map _
  simp only [Function.comp_apply]
  rw [hlen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hlen]; exact hlt),
    List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some]
  simp only [List.getElem_map]

/-- Unshifted universal cycle for $\mathbf{Multiset}(n, t)$: subtracting $1$ from every symbol of
$\mathcal{G}_n(t, (n + t - 1)_\downarrow)$ yields a universal cycle for $\mathbf{Multiset}(n, t)$
under unshifted difference representatives `diffRepMultiset`. -/
theorem isUniversalCycleFor_tMultisets_unshifted {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    IsUniversalCycleFor ((upperGranddaddy n t (n + t - 1)).map (· - 1)) t (tMultisets n t)
      diffRepMultiset := by
  have huc := isUniversalCycleFor_tMultisets hn ht
  rw [isUniversalCycleFor_iff] at huc ⊢
  have hpos_card : 0 < (tMultisets n t).card := by
    rw [card_tMultisets hn ht]
    exact Nat.choose_pos (by omega)
  have hU_pos : 1 ≤ (upperGranddaddy n t (n + t - 1)).length := by
    rw [huc.1]; exact hpos_card
  have hsym_U : ∀ x ∈ upperGranddaddy n t (n + t - 1), 1 ≤ x := by
    intro x hx
    rw [upperGranddaddy_def, compWord_def] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [boundedGranddaddy_def, List.mem_flatten] at hy
    rcases hy with ⟨b, hb, hyb⟩
    rcases List.mem_map.mp hb with ⟨α, hα, rfl⟩
    have hα_s := (mem_lowerWeightNecklaces_iff.mp hα).1
    have hyα : y ∈ α := List.mem_of_mem_take (ap_eq_take_length_ap α ▸ hyb)
    have hbounds := (mem_lowerWeightStrings_iff.mp hα_s).1.2 y hyα
    exact (compSym_bounds_iff.mpr hbounds).1
  refine ⟨by rw [List.length_map, huc.1], fun m hm ↦ ?_⟩
  rcases huc.2 m hm with ⟨r, ⟨hr, hcs⟩, huniq⟩
  have hpred_adj : (diffRepMultisetAdj m).map (· - 1) = diffRepMultiset m := by
    rw [diffRepMultisetAdj_def, List.map_map]
    have hid : (fun x : ℕ ↦ x - 1) ∘ (fun x : ℕ ↦ x + 1) = id := by funext x; simp
    rw [hid, List.map_id]
  refine ⟨r, ⟨by rwa [List.length_map], ?_⟩, ?_⟩
  · rw [cyclicSubstring_map_pred hU_pos, hcs, hpred_adj]
  · intro r' ⟨hr', hcs'⟩
    refine huniq r' ⟨by rwa [List.length_map] at hr', ?_⟩
    rw [cyclicSubstring_map_pred hU_pos] at hcs'
    have hcs_pos : ∀ x ∈ cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r', 1 ≤ x := by
      intro x hx
      rw [cyclicSubstring_def] at hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have hlt : (r' - 1 + i) % (upperGranddaddy n t (n + t - 1)).length <
          (upperGranddaddy n t (n + t - 1)).length := Nat.mod_lt _ hU_pos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hsym_U _ (List.getElem_mem hlt)
    have hsucc := congrArg (List.map (· + 1)) hcs'
    rw [List.map_map] at hsucc
    have hleft :
        (cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r').map
          ((fun x ↦ x + 1) ∘ (fun x ↦ x - 1)) =
        cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r' := by
      conv_rhs => rw [← List.map_id (cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r')]
      exact List.map_congr_left fun x hx ↦ by
        have := hcs_pos x hx
        simp only [Function.comp_apply, id_eq]
        omega
    rwa [hleft, ← diffRepMultisetAdj_def] at hsucc

/-- Ranking function for $\mathbf{Multiset}(n, t)$ in
$\mathcal{G}_n(t, (n + t - 1)_\downarrow)$. -/
def rankMultiset (n t : ℕ) (m : Multiset ℕ) : ℕ :=
  upperRank n t (n + t - 1) (diffRepMultisetAdj m)

/-- Definitional unfolding of `rankMultiset`. -/
theorem rankMultiset_def (n t : ℕ) (m : Multiset ℕ) :
    rankMultiset n t m = upperRank n t (n + t - 1) (diffRepMultisetAdj m) := by rfl

/-- Unranking function for $\mathbf{Multiset}(n, t)$ in
$\mathcal{G}_n(t, (n + t - 1)_\downarrow)$. -/
def unrankMultiset (n t r : ℕ) : Multiset ℕ :=
  multisetFromDiffRepAdj (upperUnrank n t (n + t - 1) r)

/-- Definitional unfolding of `unrankMultiset`. -/
theorem unrankMultiset_def (n t r : ℕ) :
    unrankMultiset n t r = multisetFromDiffRepAdj (upperUnrank n t (n + t - 1) r) := by rfl

/-- Correctness of `rankMultiset` on $\mathbf{Multiset}(n, t)$. -/
theorem rankMultiset_spec {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {m : Multiset ℕ}
    (hm : m ∈ tMultisets n t) :
    1 ≤ rankMultiset n t m ∧
      rankMultiset n t m ≤ (n + t - 1).choose t ∧
      cyclicSubstring (upperGranddaddy n t (n + t - 1)) t (rankMultiset n t m) =
        diffRepMultisetAdj m := by
  have hmem := diffRepMultisetAdj_mem_upperWeightStrings hn ht hm
  rcases upperRank_spec hn ht hmem with ⟨h1, h2, h3⟩
  rw [cardUpperWeightStrings_multiset hn ht] at h2
  exact ⟨h1, h2, h3⟩

/-- Uniqueness of `rankMultiset`. -/
theorem rankMultiset_unique {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {m : Multiset ℕ}
    (hm : m ∈ tMultisets n t) (hr1 : 1 ≤ r) (hr2 : r ≤ (n + t - 1).choose t)
    (hcs : cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r = diffRepMultisetAdj m) :
    r = rankMultiset n t m := by
  rw [rankMultiset_def]
  exact upperRank_unique hn ht (diffRepMultisetAdj_mem_upperWeightStrings hn ht hm) hr1
    (by rwa [cardUpperWeightStrings_multiset hn ht]) hcs

/-- Correctness of `unrankMultiset` on valid ranks $1 \le r \le \binom{n + t - 1}{t}$. -/
theorem unrankMultiset_spec {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hr1 : 1 ≤ r)
    (hr2 : r ≤ (n + t - 1).choose t) :
    unrankMultiset n t r ∈ tMultisets n t ∧
      cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r =
        diffRepMultisetAdj (unrankMultiset n t r) := by
  have hr2' : r ≤ cardUpperWeightStrings n t (n + t - 1) := by
    rwa [cardUpperWeightStrings_multiset hn ht]
  rcases upperUnrank_spec hn ht (by omega) hr1 hr2' with ⟨hmem, hcs⟩
  have hpos : ∀ d ∈ upperUnrank n t (n + t - 1) r, 1 ≤ d := fun d hd ↦
    ((mem_upperWeightStrings_iff.mp hmem).1.2 d hd).1
  refine ⟨multisetFromDiffRepAdj_mem_tMultisets ht hmem, ?_⟩
  rw [unrankMultiset_def, diffRepMultisetAdj_multisetFromDiffRepAdj hpos, hcs]

/-- Left-inverse property for multiset decoding: `rankMultiset n t (unrankMultiset n t r) = r`. -/
theorem rankMultiset_unrankMultiset {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hr1 : 1 ≤ r)
    (hr2 : r ≤ (n + t - 1).choose t) : rankMultiset n t (unrankMultiset n t r) = r := by
  rcases unrankMultiset_spec hn ht hr1 hr2 with ⟨hmem, hcs⟩
  exact (rankMultiset_unique hn ht hmem hr1 hr2 hcs).symm

/-- Right-inverse property for multiset decoding: `unrankMultiset n t (rankMultiset n t m) = m`. -/
theorem unrankMultiset_rankMultiset {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {m : Multiset ℕ}
    (hm : m ∈ tMultisets n t) : unrankMultiset n t (rankMultiset n t m) = m := by
  rw [unrankMultiset_def, rankMultiset_def,
    upperUnrank_upperRank hn ht (by omega) (diffRepMultisetAdj_mem_upperWeightStrings hn ht hm),
    multisetFromDiffRepAdj_diffRepMultisetAdj]

/-- Space bound (machine words) for `rankMultiset n t`. -/
def dpSpaceMultisetRank (n t : ℕ) : ℕ := dpSpaceUpperRank n t + 2 * t

/-- Definitional unfolding of `dpSpaceMultisetRank`. -/
theorem dpSpaceMultisetRank_def (n t : ℕ) :
    dpSpaceMultisetRank n t = dpSpaceUpperRank n t + 2 * t := by rfl

/-- Time bound (elementary operations) for `rankMultiset n t`. -/
def dpStepsMultisetRank (n t : ℕ) : ℕ := dpStepsUpperRank n t + 2 * t

/-- Definitional unfolding of `dpStepsMultisetRank`. -/
theorem dpStepsMultisetRank_def (n t : ℕ) :
    dpStepsMultisetRank n t = dpStepsUpperRank n t + 2 * t := by rfl

/-- Exact instrumented operation count executed by `rankMultiset n t m` assuming a pre-sorted
$t$-multiset representation (`rankMultisetSortedSteps`). -/
def rankMultisetSteps (n t : ℕ) (m : Multiset ℕ) : ℕ :=
  upperRankSteps n t (n + t - 1) (diffRepMultisetAdj m) +
    ((diffRepMultiset m).length + (diffRepMultisetAdj m).length)

/-- Adjusted difference representative computed directly from a non-decreasing list
`l = [m₁, …, mₜ]` (`subset.tex:128-129`) without calling `Multiset.sort`. -/
def diffRepListAdj (l : List ℕ) : List ℕ := (diffRepList l).map (· + 1)

theorem diffRepListAdj_def (l : List ℕ) : diffRepListAdj l = (diffRepList l).map (· + 1) := by rfl

/-- Ranking function directly on a non-decreasing list `l = [m₁, …, mₜ]` matching the
pre-sorted multiset convention of `subset.tex:128-129` without calling `Multiset.sort`. -/
def rankMultisetSorted (n t : ℕ) (l : List ℕ) : ℕ :=
  upperRank n t (n + t - 1) (diffRepListAdj l)

theorem rankMultisetSorted_def (n t : ℕ) (l : List ℕ) :
    rankMultisetSorted n t l = upperRank n t (n + t - 1) (diffRepListAdj l) := by rfl

/-- Exact instrumented operation count executed by `rankMultisetSorted n t l`. -/
def rankMultisetSortedSteps (n t : ℕ) (l : List ℕ) : ℕ :=
  upperRankSteps n t (n + t - 1) (diffRepListAdj l) +
    (diffRepListSteps l + (diffRepList l).length)

/-- `rankMultisetSorted` agrees with `rankMultiset` on any non-decreasing representation of `m`. -/
theorem rankMultisetSorted_eq_rankMultiset {n t : ℕ} {l : List ℕ} {m : Multiset ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hm : (l : Multiset ℕ) = m) :
    rankMultisetSorted n t l = rankMultiset n t m := by
  rw [rankMultisetSorted_def, rankMultiset_def, diffRepMultisetAdj_def, diffRepMultiset_def,
    diffRepListAdj_def, ← hm, multiset_sort_coe_of_pairwise_le hl]

/-- `rankMultisetSortedSteps` agrees with `rankMultisetSteps` on any non-decreasing representation
of `m`. -/
theorem rankMultisetSortedSteps_eq_rankMultisetSteps {n t : ℕ} {l : List ℕ} {m : Multiset ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hm : (l : Multiset ℕ) = m) :
    rankMultisetSortedSteps n t l = rankMultisetSteps n t m := by
  rw [rankMultisetSortedSteps, rankMultisetSteps, diffRepMultisetAdj_def, diffRepMultiset_def,
    diffRepListAdj_def, ← hm, multiset_sort_coe_of_pairwise_le hl, diffRepListSteps_eq_length,
    List.length_map, length_diffRepList]

/-- Space bound (machine words) for `unrankMultiset n t`. -/
def dpSpaceMultisetUnrank (n t : ℕ) : ℕ := dpSpaceUpperUnrank n t + 2 * t

/-- Definitional unfolding of `dpSpaceMultisetUnrank`. -/
theorem dpSpaceMultisetUnrank_def (n t : ℕ) :
    dpSpaceMultisetUnrank n t = dpSpaceUpperUnrank n t + 2 * t := by rfl

/-- Time bound (elementary operations) for `unrankMultiset n t`. -/
def dpStepsMultisetUnrank (n t : ℕ) : ℕ := dpStepsUpperUnrank n t + 2 * t

/-- Definitional unfolding of `dpStepsMultisetUnrank`. -/
theorem dpStepsMultisetUnrank_def (n t : ℕ) :
    dpStepsMultisetUnrank n t = dpStepsUpperUnrank n t + 2 * t := by rfl

/-- Exact instrumented operation count executed by `unrankMultiset n t r`. -/
def unrankMultisetSteps (n t r : ℕ) : ℕ :=
  upperUnrankSteps n t (n + t - 1) r + 2 * (upperUnrank n t (n + t - 1) r).length

/-- Space bound for `rankMultiset`: $\mathcal{O}(n t^3)$. -/
theorem dpSpaceMultisetRank_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    dpSpaceMultisetRank n t ≤ 23 * n * t ^ 3 := by
  have h1 : dpSpaceUpperRank n t ≤ 21 * n * t ^ 3 := by
    calc dpSpaceUpperRank n t ≤ 21 * t ^ 3 * n := dpSpaceUpperRank_le hn ht
      _ = 21 * n * t ^ 3 := by ring
  have h2 : 2 * t ≤ 2 * (n * t ^ 3) := Nat.mul_le_mul_left 2 (t_le_n_t3 hn ht)
  calc dpSpaceMultisetRank n t = dpSpaceUpperRank n t + 2 * t := dpSpaceMultisetRank_def n t
    _ ≤ 21 * n * t ^ 3 + 2 * (n * t ^ 3) := Nat.add_le_add h1 h2
    _ = 23 * n * t ^ 3 := by ring

/-- Time bound for `rankMultiset`: $\mathcal{O}(n^2 t^3)$. -/
theorem dpStepsMultisetRank_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    dpStepsMultisetRank n t ≤ 68 * n ^ 2 * t ^ 3 := by
  have h1 : dpStepsUpperRank n t ≤ 66 * n ^ 2 * t ^ 3 := by
    calc dpStepsUpperRank n t ≤ 66 * t ^ 3 * n ^ 2 := dpStepsUpperRank_le hn ht
      _ = 66 * n ^ 2 * t ^ 3 := by ring
  have h2 : 2 * t ≤ 2 * (n ^ 2 * t ^ 3) := Nat.mul_le_mul_left 2 (t_le_n2_t3 hn ht)
  calc dpStepsMultisetRank n t = dpStepsUpperRank n t + 2 * t := dpStepsMultisetRank_def n t
    _ ≤ 66 * n ^ 2 * t ^ 3 + 2 * (n ^ 2 * t ^ 3) := Nat.add_le_add h1 h2
    _ = 68 * n ^ 2 * t ^ 3 := by ring

/-- Coupled $\mathcal{O}(n^2 t^3)$ running-time bound on `rankMultisetSteps`. -/
theorem rankMultisetSteps_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {m : Multiset ℕ}
    (hm : m ∈ tMultisets n t) :
    rankMultisetSteps n t m ≤ 68 * n ^ 2 * t ^ 3 := by
  have hcard : m.card = t := (mem_tMultisets_iff.mp hm).1
  have hmem := diffRepMultisetAdj_mem_upperWeightStrings hn ht hm
  have hlen1 : (diffRepMultiset m).length = t := by
    rw [diffRepMultiset_def, length_diffRepList, Multiset.length_sort, hcard]
  have hlen2 : (diffRepMultisetAdj m).length = t := (mem_upperWeightStrings_iff.mp hmem).1.1
  have h1 := upperRankSteps_le_dpStepsUpperRank hn ht hmem
  have h2 : rankMultisetSteps n t m ≤ dpStepsMultisetRank n t := by
    rw [rankMultisetSteps, dpStepsMultisetRank_def, hlen1, hlen2, show t + t = 2 * t by ring]
    exact Nat.add_le_add_right h1 (2 * t)
  exact h2.trans (dpStepsMultisetRank_le hn ht)

/-- Coupled $\mathcal{O}(n^2 t^3)$ running-time bound on `rankMultisetSortedSteps` for
non-decreasing lists representing elements of `tMultisets n t`. -/
theorem rankMultisetSortedSteps_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {l : List ℕ}
    (hl : l.Pairwise (· ≤ ·)) (hm : (l : Multiset ℕ) ∈ tMultisets n t) :
    rankMultisetSortedSteps n t l ≤ 68 * n ^ 2 * t ^ 3 := by
  rw [rankMultisetSortedSteps_eq_rankMultisetSteps hl rfl]
  exact rankMultisetSteps_le hn ht hm

/-- Space bound for `unrankMultiset`: $\mathcal{O}(n t^3)$. -/
theorem dpSpaceMultisetUnrank_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    dpSpaceMultisetUnrank n t ≤ 28 * n * t ^ 3 := by
  have h1 : dpSpaceUpperUnrank n t ≤ 26 * n * t ^ 3 := by
    calc dpSpaceUpperUnrank n t ≤ 26 * t ^ 3 * n := dpSpaceUpperUnrank_le hn ht
      _ = 26 * n * t ^ 3 := by ring
  have h2 : 2 * t ≤ 2 * (n * t ^ 3) := Nat.mul_le_mul_left 2 (t_le_n_t3 hn ht)
  calc dpSpaceMultisetUnrank n t = dpSpaceUpperUnrank n t + 2 * t := dpSpaceMultisetUnrank_def n t
    _ ≤ 26 * n * t ^ 3 + 2 * (n * t ^ 3) := Nat.add_le_add h1 h2
    _ = 28 * n * t ^ 3 := by ring

/-- Time bound for `unrankMultiset` ($2 \le n$, $1 \le t$): $\mathcal{O}(n^2 t^4 \log n)$. -/
theorem dpStepsMultisetUnrank_le {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    dpStepsMultisetUnrank n t ≤ 253 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by
  have h1 : dpStepsUpperUnrank n t ≤ 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by
    calc dpStepsUpperUnrank n t
        ≤ 251 * t ^ 4 * n ^ 2 * Nat.clog 2 n := dpStepsUpperUnrank_le (by omega) ht
      _ = 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by ring
  have h2 : 2 * t ≤ 2 * (n ^ 2 * t ^ 4 * Nat.clog 2 n) :=
    Nat.mul_le_mul_left 2 (t_le_n2_t4_clog hn ht)
  calc dpStepsMultisetUnrank n t = dpStepsUpperUnrank n t + 2 * t := dpStepsMultisetUnrank_def n t
    _ ≤ 251 * n ^ 2 * t ^ 4 * Nat.clog 2 n + 2 * (n ^ 2 * t ^ 4 * Nat.clog 2 n) :=
        Nat.add_le_add h1 h2
    _ = 253 * n ^ 2 * t ^ 4 * Nat.clog 2 n := by ring

/-- Uniform time bound for `unrankMultiset` covering all $1 \le n$ and $1 \le t$
(including $n = 1$). -/
theorem dpStepsMultisetUnrank_le_max {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    dpStepsMultisetUnrank n t ≤ 253 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by
  have h1 : dpStepsUpperUnrank n t ≤ 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by
    calc dpStepsUpperUnrank n t
        ≤ 251 * t ^ 4 * n ^ 2 * max 1 (Nat.clog 2 n) := dpStepsUpperUnrank_le_max hn ht
      _ = 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by ring
  have h2 : 2 * t ≤ 2 * (n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n)) :=
    Nat.mul_le_mul_left 2 (t_le_n2_t4_max_clog hn ht)
  calc dpStepsMultisetUnrank n t = dpStepsUpperUnrank n t + 2 * t := dpStepsMultisetUnrank_def n t
    _ ≤ 251 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) +
          2 * (n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n)) :=
        Nat.add_le_add h1 h2
    _ = 253 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) := by ring

private theorem unrankMultisetSteps_le_dpStepsMultisetUnrank {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ (n + t - 1).choose t) :
    unrankMultisetSteps n t r ≤ dpStepsMultisetUnrank n t := by
  have hr2' : r ≤ cardUpperWeightStrings n t (n + t - 1) := by
    rwa [cardUpperWeightStrings_multiset hn ht]
  have hmem := (upperUnrank_spec hn ht (by omega) hr1 hr2').1
  have hlen : (upperUnrank n t (n + t - 1) r).length = t :=
    (mem_upperWeightStrings_iff.mp hmem).1.1
  have h1 := upperUnrankSteps_le_dpStepsUpperUnrank hn ht (by omega) hr1 hr2'
  rw [unrankMultisetSteps, dpStepsMultisetUnrank_def, hlen]
  exact Nat.add_le_add_right h1 (2 * t)

/-- Coupled $\mathcal{O}(n^2 t^4 \log n)$ running-time bound on `unrankMultisetSteps`
($2 \le n$). -/
theorem unrankMultisetSteps_le {n t r : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ (n + t - 1).choose t) :
    unrankMultisetSteps n t r ≤ 253 * n ^ 2 * t ^ 4 * Nat.clog 2 n :=
  (unrankMultisetSteps_le_dpStepsMultisetUnrank (by omega) ht hr1 hr2).trans
    (dpStepsMultisetUnrank_le hn ht)

/-- Uniform coupled running-time bound on `unrankMultisetSteps` ($1 \le n$, $1 \le t$). -/
theorem unrankMultisetSteps_le_max {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ (n + t - 1).choose t) :
    unrankMultisetSteps n t r ≤ 253 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) :=
  (unrankMultisetSteps_le_dpStepsMultisetUnrank hn ht hr1 hr2).trans
    (dpStepsMultisetUnrank_le_max hn ht)

/-- Section 6 Theorem (`subset.tex:705`): for $2 \le n$ and $1 \le t$,
$\mathcal{G}_n(t, (n + t - 1)_\downarrow)$ is a universal cycle for $\mathbf{Multiset}(n, t)$
under adjusted difference representatives, and can be ranked in $\mathcal{O}(n^2 t^3)$ time and
unranked in $\mathcal{O}(n^2 t^4 \log n)$ time using $\mathcal{O}(n t^3)$ space (including the
actual execution step counters `rankMultisetSteps` and `unrankMultisetSteps`). -/
theorem multiset_decoding_thm {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    IsUniversalCycleFor (upperGranddaddy n t (n + t - 1)) t (tMultisets n t)
        diffRepMultisetAdj ∧
      IsUniversalCycleFor ((upperGranddaddy n t (n + t - 1)).map (· - 1)) t (tMultisets n t)
        diffRepMultiset ∧
      dpSpaceMultisetRank n t ≤ 23 * n * t ^ 3 ∧
      dpStepsMultisetRank n t ≤ 68 * n ^ 2 * t ^ 3 ∧
      dpSpaceMultisetUnrank n t ≤ 28 * n * t ^ 3 ∧
      dpStepsMultisetUnrank n t ≤ 253 * n ^ 2 * t ^ 4 * Nat.clog 2 n ∧
      (∀ m ∈ tMultisets n t,
        rankMultisetSteps n t m ≤ 68 * n ^ 2 * t ^ 3 ∧
          1 ≤ rankMultiset n t m ∧
          rankMultiset n t m ≤ (n + t - 1).choose t ∧
          cyclicSubstring (upperGranddaddy n t (n + t - 1)) t (rankMultiset n t m) =
            diffRepMultisetAdj m ∧
          unrankMultiset n t (rankMultiset n t m) = m) ∧
      (∀ r, 1 ≤ r → r ≤ (n + t - 1).choose t →
        unrankMultisetSteps n t r ≤ 253 * n ^ 2 * t ^ 4 * Nat.clog 2 n ∧
          unrankMultiset n t r ∈ tMultisets n t ∧
          cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r =
            diffRepMultisetAdj (unrankMultiset n t r) ∧
          rankMultiset n t (unrankMultiset n t r) = r) := by
  refine ⟨isUniversalCycleFor_tMultisets (by omega) ht,
    isUniversalCycleFor_tMultisets_unshifted (by omega) ht,
    dpSpaceMultisetRank_le (by omega) ht, dpStepsMultisetRank_le (by omega) ht,
    dpSpaceMultisetUnrank_le (by omega) ht, dpStepsMultisetUnrank_le hn ht,
    fun m hm ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
  · rcases rankMultiset_spec (by omega) ht hm with ⟨h1, h2, h3⟩
    exact ⟨rankMultisetSteps_le (by omega) ht hm, h1, h2, h3,
      unrankMultiset_rankMultiset (by omega) ht hm⟩
  · rcases unrankMultiset_spec (by omega) ht hr1 hr2 with ⟨h1, h2⟩
    exact ⟨unrankMultisetSteps_le hn ht hr1 hr2, h1, h2,
      rankMultiset_unrankMultiset (by omega) ht hr1 hr2⟩

/-- Uniform version of the Section 6 multiset decoding theorem covering all $1 \le n$ and $1 \le t$
(including $n = 1$) via `max 1 (Nat.clog 2 n)`. -/
theorem multiset_decoding_thm_all {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    IsUniversalCycleFor (upperGranddaddy n t (n + t - 1)) t (tMultisets n t)
        diffRepMultisetAdj ∧
      IsUniversalCycleFor ((upperGranddaddy n t (n + t - 1)).map (· - 1)) t (tMultisets n t)
        diffRepMultiset ∧
      dpSpaceMultisetRank n t ≤ 23 * n * t ^ 3 ∧
      dpStepsMultisetRank n t ≤ 68 * n ^ 2 * t ^ 3 ∧
      dpSpaceMultisetUnrank n t ≤ 28 * n * t ^ 3 ∧
      dpStepsMultisetUnrank n t ≤ 253 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) ∧
      (∀ m ∈ tMultisets n t,
        rankMultisetSteps n t m ≤ 68 * n ^ 2 * t ^ 3 ∧
          1 ≤ rankMultiset n t m ∧
          rankMultiset n t m ≤ (n + t - 1).choose t ∧
          cyclicSubstring (upperGranddaddy n t (n + t - 1)) t (rankMultiset n t m) =
            diffRepMultisetAdj m ∧
          unrankMultiset n t (rankMultiset n t m) = m) ∧
      (∀ r, 1 ≤ r → r ≤ (n + t - 1).choose t →
        unrankMultisetSteps n t r ≤ 253 * n ^ 2 * t ^ 4 * max 1 (Nat.clog 2 n) ∧
          unrankMultiset n t r ∈ tMultisets n t ∧
          cyclicSubstring (upperGranddaddy n t (n + t - 1)) t r =
            diffRepMultisetAdj (unrankMultiset n t r) ∧
          rankMultiset n t (unrankMultiset n t r) = r) := by
  refine ⟨isUniversalCycleFor_tMultisets hn ht,
    isUniversalCycleFor_tMultisets_unshifted hn ht,
    dpSpaceMultisetRank_le hn ht, dpStepsMultisetRank_le hn ht,
    dpSpaceMultisetUnrank_le hn ht, dpStepsMultisetUnrank_le_max hn ht,
    fun m hm ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
  · rcases rankMultiset_spec hn ht hm with ⟨h1, h2, h3⟩
    exact ⟨rankMultisetSteps_le hn ht hm, h1, h2, h3,
      unrankMultiset_rankMultiset hn ht hm⟩
  · rcases unrankMultiset_spec hn ht hr1 hr2 with ⟨h1, h2⟩
    exact ⟨unrankMultisetSteps_le_max hn ht hr1 hr2, h1, h2,
      rankMultiset_unrankMultiset hn ht hr1 hr2⟩

end Papers.arxiv_2603_11934
