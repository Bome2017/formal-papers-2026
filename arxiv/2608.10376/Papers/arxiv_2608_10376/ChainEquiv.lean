module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2608_10376.Defs

import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Simple Chain Equivalence and Permutation Invariance (`arXiv:2608.10376`)

Establishes the graph-theoretic equivalence between left-to-right unit-length simple chains and
`SimpleGraph.pathGraph n`, uniqueness of the maximum independent set on odd-length paths,
algorithmic correspondence between interval and combinatorial greedy / `RevtoL` algorithms,
unordered unit-interval path-graph characterization (`arxivmain.tex:62, 84`), and permutation
invariance of `expectedChainCard` under index relabelings.

## Main declarations

- `IsSimpleChain.overlaps_iff`, `IsSimpleChain.isLeftOverlap_iff`,
  `IsSimpleChain.intervalConflictGraph_eq_pathGraph`,
  `IsSimpleChain.unitIntervalGraph_eq_pathGraph`: conflict-graph and closed unit-interval graph
  isomorphism with `SimpleGraph.pathGraph n`.
- `pathGraph_isIndepSet_card_le`, `pathGraph_odd_unique_maxIndepSet`: independent set upper bound
  `⌈n/2⌉` and uniqueness of the even-indexed maximum independent set on `pathGraph (2 * m + 1)`.
- `basicGreedyStep_isIndepSet`, `basicGreedyList_isIndepSet`,
  `IsSimpleChain.basicGreedyList_eq_pathGreedy`, `IsSimpleChain.basicGreedyFinset_eq_pathGreedy`:
  validity of basic greedy and correspondence with `pathGreedyFinset` on any `IsSimpleChain`.
- `revToLeftStep_isIndepSet`, `revToLeftList_isIndepSet`,
  `IsSimpleChain.revToLeftList_eq_pathRevToLeft`, `IsSimpleChain.revToLeftFinset_eq_pathRevToLeft`:
  validity of `RevtoL` and correspondence with `pathRevToLeftFinset` on any `IsSimpleChain`.
- `intervalConflictGraph_unitIntervalAt_eq_unitIntervalGraph`,
  `exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph`,
  `exists_perm_isSimpleChain_of_intervalConflictGraph_iso_pathGraph`: unordered unit-interval
  realizations of `pathGraph n` admit a permutation ordering into an `IsSimpleChain`.
- `expectedChainCard_basicGreedy_comp_perm`, `expectedChainCard_revToLeft_comp_perm`:
  invariance of `expectedChainCard` under arbitrary permutations of the interval family.

## Source correspondence

- `arxivmain.tex:62, 84` (`fig:chain`): `IsSimpleChain.intervalConflictGraph_eq_pathGraph`,
  `IsSimpleChain.unitIntervalGraph_eq_pathGraph`,
  `exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph`,
  `exists_perm_isSimpleChain_of_intervalConflictGraph_iso_pathGraph`,
  `expectedChainCard_basicGreedy_comp_perm`, `expectedChainCard_revToLeft_comp_perm`.
- `arxivmain.tex:115, 157` (`fig:revtol`): `IsSimpleChain.basicGreedyFinset_eq_pathGreedy`,
  `IsSimpleChain.revToLeftFinset_eq_pathRevToLeft`.
- `arxivmain.tex:123, 409`: `pathGraph_isIndepSet_card_le`, `pathGraph_odd_unique_maxIndepSet`.
-/

public section

namespace Papers.arxiv_2608_10376

open SimpleGraph PaperLib.Combinatorics.IntervalGraph

/-! ### Simple Chain Graph Equivalences -/

namespace IsSimpleChain

/-- On a simple chain, two unit intervals overlap iff their indices are equal or adjacent. -/
theorem overlaps_iff {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) {i j : Fin n} :
    (unitIntervalAt (l i)).Overlaps (unitIntervalAt (l j)) ↔
      i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [RealInterval.overlaps_iff, unitIntervalAt_startPt, unitIntervalAt_finishPt]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hlt : l i < l j := hl.strictMono hij
    rcases Nat.lt_or_ge (i.val + 1) j.val with h2 | h2
    · have hnd : l i + 1 < l j := hl.nonadj_disjoint i j h2
      constructor
      · rintro ⟨_, hbad⟩; linarith
      · rintro (rfl | h | h)
        · exact False.elim (hij.ne rfl)
        · omega
        · omega
    · have hadj : i.val + 1 = j.val := by have := Fin.lt_def.mp hij; omega
      have hov : l j < l i + 1 := by
        have h0 := hl.adj_overlap i.val (by omega)
        have hj' : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext hadj
        have hi' : (⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < n)⟩ : Fin n) = i :=
          Fin.ext rfl
        rwa [hj', hi'] at h0
      exact ⟨fun _ ↦ Or.inr (Or.inl hadj), fun _ ↦ ⟨by linarith, hov⟩⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · have hlt : l j < l i := hl.strictMono hij
    rcases Nat.lt_or_ge (j.val + 1) i.val with h2 | h2
    · have hnd : l j + 1 < l i := hl.nonadj_disjoint j i h2
      constructor
      · rintro ⟨hbad, _⟩; linarith
      · rintro (rfl | h | h)
        · exact False.elim (hij.ne rfl)
        · omega
        · omega
    · have hadj : j.val + 1 = i.val := by have := Fin.lt_def.mp hij; omega
      have hov : l i < l j + 1 := by
        have h0 := hl.adj_overlap j.val (by omega)
        have hi' : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext hadj
        have hj' : (⟨j.val, Nat.lt_of_succ_lt (by omega : j.val + 1 < n)⟩ : Fin n) = j :=
          Fin.ext rfl
        rwa [hi', hj'] at h0
      exact ⟨fun _ ↦ Or.inr (Or.inr hadj), fun _ ↦ ⟨hov, by linarith⟩⟩

/-- On a simple chain, `I_j` overlaps `I_i` on the left iff `j + 1 = i`. -/
theorem isLeftOverlap_iff {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) {j i : Fin n} :
    (unitIntervalAt (l j)).IsLeftOverlap (unitIntervalAt (l i)) ↔ j.val + 1 = i.val := by
  rw [RealInterval.isLeftOverlap_iff]
  simp only [unitIntervalAt_startPt, unitIntervalAt_finishPt]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : j < i := by
      by_contra hge
      have : l i ≤ l j := hl.strictMono.monotone (le_of_not_gt hge)
      linarith
    have hge : i.val ≤ j.val + 1 := by
      by_contra hgt
      have hnd := hl.nonadj_disjoint j i (by omega)
      linarith
    have := Fin.lt_def.mp hlt
    omega
  · intro h
    have hlt : l j < l i := hl.strictMono (Fin.lt_def.mpr (by omega))
    have hov : l i < l j + 1 := by
      have h0 := hl.adj_overlap j.val (by omega)
      have hi' : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext h
      have hj' : (⟨j.val, Nat.lt_of_succ_lt (by omega : j.val + 1 < n)⟩ : Fin n) = j :=
        Fin.ext rfl
      rwa [hi', hj'] at h0
    exact ⟨hov, by linarith⟩

/-- The interval conflict graph of any simple chain `l` equals `SimpleGraph.pathGraph n`. -/
theorem intervalConflictGraph_eq_pathGraph {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) :
    intervalConflictGraph (fun i ↦ unitIntervalAt (l i)) = pathGraph n := by
  ext i j
  rw [intervalConflictGraph_adj, pathGraph_adj, hl.overlaps_iff]
  constructor
  · rintro ⟨hne, rfl | h | h⟩
    · exact False.elim (hne rfl)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl h)⟩
    · exact ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inr h)⟩

/-- The canonical closed unit-interval graph `SimpleGraph.unitIntervalGraph l` of any simple
chain `l` also equals `SimpleGraph.pathGraph n`. -/
theorem unitIntervalGraph_eq_pathGraph {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) :
    unitIntervalGraph l = pathGraph n := by
  ext i j
  rw [unitIntervalGraph_adj_iff_le, pathGraph_adj]
  constructor
  · rintro ⟨hne, h1, h2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · by_contra hno; have hnd := hl.nonadj_disjoint i j (by omega); linarith
    · by_contra hno; have hnd := hl.nonadj_disjoint j i (by omega); linarith
  · rintro (h | h)
    · have hlt : l i < l j := hl.strictMono (Fin.lt_def.mpr (by omega))
      have hov : l j < l i + 1 := by
        have h0 := hl.adj_overlap i.val (by omega)
        have hj' : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext h
        have hi' : (⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < n)⟩ : Fin n) = i :=
          Fin.ext rfl
        rwa [hj', hi'] at h0
      exact ⟨fun heq ↦ by subst heq; omega, by linarith, by linarith⟩
    · have hlt : l j < l i := hl.strictMono (Fin.lt_def.mpr (by omega))
      have hov : l i < l j + 1 := by
        have h0 := hl.adj_overlap j.val (by omega)
        have hi' : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext h
        have hj' : (⟨j.val, Nat.lt_of_succ_lt (by omega : j.val + 1 < n)⟩ : Fin n) = j :=
          Fin.ext rfl
        rwa [hi', hj'] at h0
      exact ⟨fun heq ↦ by subst heq; omega, by linarith, by linarith⟩

end IsSimpleChain

/-! ### Path Graph Independent Set Bounds -/

private lemma pairMap_injOn_isIndepSet {n : ℕ} {S : Finset (Fin n)}
    (hS : (pathGraph n).IsIndepSet (S : Set (Fin n))) :
    Set.InjOn (fun i : Fin n ↦ (⟨i.val / 2, by omega⟩ : Fin ((n + 1) / 2))) (S : Set (Fin n)) := by
  intro i hi j hj hij
  by_contra hne
  have hval : i.val / 2 = j.val / 2 := congrArg Fin.val hij
  have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
  have hadj : (pathGraph n).Adj i j := by rw [pathGraph_adj]; omega
  exact hS hi hj hne hadj

/-- Every independent set of `pathGraph n` has cardinality at most `(n + 1) / 2` (`⌈n/2⌉`). -/
theorem pathGraph_isIndepSet_card_le {n : ℕ} {S : Finset (Fin n)}
    (hS : (pathGraph n).IsIndepSet (S : Set (Fin n))) : S.card ≤ (n + 1) / 2 := by
  have hinj := pairMap_injOn_isIndepSet hS
  have hle := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa using hle

/-- On a path of odd length `2 * m + 1`, the unique maximum independent set of size `m + 1`
consists of the even `0`-indexed vertices (odd-numbered `1`-indexed intervals). -/
theorem pathGraph_odd_unique_maxIndepSet (m : ℕ) {S : Finset (Fin (2 * m + 1))}
    (hS : (pathGraph (2 * m + 1)).IsIndepSet (S : Set (Fin (2 * m + 1))))
    (hcard : S.card = m + 1) : ∀ i : Fin (2 * m + 1), i ∈ S ↔ i.val % 2 = 0 := by
  let f : Fin (2 * m + 1) → Fin (m + 1) := fun i ↦ ⟨i.val / 2, by omega⟩
  have hinj : Set.InjOn f (S : Set (Fin (2 * m + 1))) := by
    intro i hi j hj hij
    exact pairMap_injOn_isIndepSet hS hi hj (Fin.ext (by
      have := congrArg Fin.val hij
      simpa [f] using this))
  have himg : S.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have heven : ∀ d : ℕ, d ≤ m → (⟨2 * (m - d), by omega⟩ : Fin (2 * m + 1)) ∈ S := by
    intro d
    induction d with
    | zero =>
      intro _
      have hm : (⟨m, by omega⟩ : Fin (m + 1)) ∈ S.image f := by
        rw [himg]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hm with ⟨x, hxS, hfx⟩
      have hdiv : x.val / 2 = m := congrArg Fin.val hfx
      have hxlt : x.val < 2 * m + 1 := x.isLt
      have hxval : x.val = 2 * (m - 0) := by omega
      have hx : x = ⟨2 * (m - 0), by omega⟩ := Fin.ext hxval
      rwa [← hx]
    | succ d ih =>
      intro hd
      have hprev : (⟨2 * (m - d), by omega⟩ : Fin (2 * m + 1)) ∈ S := ih (by omega)
      have hk : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)) ∈ S.image f := by
        rw [himg]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hk with ⟨x, hxS, hfx⟩
      have hdiv : x.val / 2 = m - (d + 1) := congrArg Fin.val hfx
      have hxlt : x.val < 2 * m + 1 := x.isLt
      have hnot : x.val ≠ 2 * (m - d) - 1 := by
        intro heq
        have hadj : (pathGraph (2 * m + 1)).Adj x ⟨2 * (m - d), by omega⟩ := by
          rw [pathGraph_adj]; simp only [heq]; left; omega
        have hne : x ≠ ⟨2 * (m - d), by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp only at this; omega
        exact hS hxS hprev hne hadj
      have hxval : x.val = 2 * (m - (d + 1)) := by omega
      have hx : x = ⟨2 * (m - (d + 1)), by omega⟩ := Fin.ext hxval
      rwa [← hx]
  intro i
  constructor
  · intro hiS
    by_contra hodd
    have hmem := heven (m - (i.val + 1) / 2) (Nat.sub_le _ _)
    have hilt : i.val < 2 * m + 1 := i.isLt
    have hval : 2 * (m - (m - (i.val + 1) / 2)) = i.val + 1 := by omega
    have heq : (⟨2 * (m - (m - (i.val + 1) / 2)), by omega⟩ : Fin (2 * m + 1)) =
        ⟨i.val + 1, by omega⟩ := Fin.ext hval
    rw [heq] at hmem
    have hne : i ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp only at this; omega
    have hadj : (pathGraph (2 * m + 1)).Adj i ⟨i.val + 1, by omega⟩ := by
      rw [pathGraph_adj]; exact Or.inl rfl
    exact hS hiS hmem hne hadj
  · intro hi0
    have hmem := heven (m - i.val / 2) (Nat.sub_le _ _)
    have hilt : i.val < 2 * m + 1 := i.isLt
    have hval : 2 * (m - (m - i.val / 2)) = i.val := by omega
    have heq : (⟨2 * (m - (m - i.val / 2)), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext hval
    rwa [heq] at hmem

/-! ### Greedy and Revoke-to-the-Left Equivalence on Simple Chains -/

noncomputable section AlgorithmEquiv

private lemma isIndepSet_finset_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {x : V} (hx : ∀ j ∈ S, ¬ G.Adj j x) :
    G.IsIndepSet (↑(insert x S) : Set V) := by
  rw [Finset.coe_insert, IsIndepSet, Set.pairwise_insert]
  refine ⟨hS, fun j hj _ ↦ ?_⟩
  exact ⟨fun h ↦ hx j hj h.symm, fun h ↦ hx j hj h⟩

/-- One step of `basicGreedyStep` preserves independence in `intervalConflictGraph I`. -/
theorem basicGreedyStep_isIndepSet {n : ℕ} {I : Fin n → RealInterval} {S : Finset (Fin n)}
    (hS : (intervalConflictGraph I).IsIndepSet (S : Set (Fin n))) (i : Fin n) :
    (intervalConflictGraph I).IsIndepSet (basicGreedyStep I S i : Set (Fin n)) := by
  rw [basicGreedyStep_def]
  split_ifs with h
  · exact hS
  · refine isIndepSet_finset_insert hS fun j hj ↦ ?_
    rw [intervalConflictGraph_adj]
    rintro ⟨_, hov⟩
    exact h ⟨j, hj, hov⟩

/-- `basicGreedyList` produces an independent set in `intervalConflictGraph I`. -/
theorem basicGreedyList_isIndepSet {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) :
    (intervalConflictGraph I).IsIndepSet (basicGreedyList I π : Set (Fin n)) := by
  rw [basicGreedyList_def]
  suffices h : ∀ (init : Finset (Fin n)),
      (intervalConflictGraph I).IsIndepSet (init : Set (Fin n)) →
      (intervalConflictGraph I).IsIndepSet (↑(π.foldl (basicGreedyStep I) init) : Set (Fin n)) by
    exact h ∅ (by simp)
  induction π with
  | nil => intro init hinit; exact hinit
  | cons x xs ih =>
    intro init hinit
    rw [List.foldl_cons]
    exact ih _ (basicGreedyStep_isIndepSet hinit x)

/-- On any simple chain `l`, `basicGreedyList` coincides with `pathGreedyList`. -/
theorem IsSimpleChain.basicGreedyList_eq_pathGreedy {n : ℕ} {l : Fin n → ℝ}
    (hl : IsSimpleChain l) (π : List (Fin n)) :
    basicGreedyList (fun i ↦ unitIntervalAt (l i)) π = pathGreedyList n π := by
  rw [basicGreedyList_def, pathGreedyList_def]
  suffices h : ∀ init : Finset (Fin n),
      π.foldl (basicGreedyStep (fun i ↦ unitIntervalAt (l i))) init =
      π.foldl (pathGreedyStep n) init from h ∅
  induction π with
  | nil => intro init; rfl
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    have hstep : basicGreedyStep (fun i ↦ unitIntervalAt (l i)) init x =
        pathGreedyStep n init x := by
      rw [basicGreedyStep_def, pathGreedyStep_def]
      by_cases h : ∃ j ∈ init, (unitIntervalAt (l j)).Overlaps (unitIntervalAt (l x))
      · have h' : ∃ j ∈ init, j = x ∨ j.val + 1 = x.val ∨ x.val + 1 = j.val := by
          rcases h with ⟨j, hj, hov⟩; exact ⟨j, hj, hl.overlaps_iff.mp hov⟩
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ ∃ j ∈ init, j = x ∨ j.val + 1 = x.val ∨ x.val + 1 = j.val := by
          rintro ⟨j, hj, hov⟩; exact h ⟨j, hj, hl.overlaps_iff.mpr hov⟩
        simp only [h, h', ↓reduceIte]
    rw [hstep, ih]

/-- On any simple chain `l`, `basicGreedyFinset` coincides with `pathGreedyFinset`. -/
theorem IsSimpleChain.basicGreedyFinset_eq_pathGreedy {n : ℕ} {l : Fin n → ℝ}
    (hl : IsSimpleChain l) (σ : Equiv.Perm (Fin n)) :
    basicGreedyFinset (fun i ↦ unitIntervalAt (l i)) σ = pathGreedyFinset σ := by
  rw [basicGreedyFinset_def, pathGreedyFinset_def]
  exact hl.basicGreedyList_eq_pathGreedy (List.ofFn σ)

/-- One step of `revToLeftStep` preserves independence in `intervalConflictGraph I`. -/
theorem revToLeftStep_isIndepSet {n : ℕ} {I : Fin n → RealInterval} {S : Finset (Fin n)}
    (hS : (intervalConflictGraph I).IsIndepSet (S : Set (Fin n))) (i : Fin n) :
    (intervalConflictGraph I).IsIndepSet (revToLeftStep I S i : Set (Fin n)) := by
  rw [revToLeftStep_def]
  split_ifs with h
  · exact hS
  · refine isIndepSet_finset_insert ?_ ?_
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      exact hS hx.1 hy.1 hxy
    · intro j hj
      simp only [Finset.mem_filter] at hj
      rw [intervalConflictGraph_adj]
      rintro ⟨_, hov⟩
      exact hj.2 hov

/-- `revToLeftList` produces an independent set in `intervalConflictGraph I`. -/
theorem revToLeftList_isIndepSet {n : ℕ} (I : Fin n → RealInterval) (π : List (Fin n)) :
    (intervalConflictGraph I).IsIndepSet (revToLeftList I π : Set (Fin n)) := by
  rw [revToLeftList_def]
  suffices h : ∀ (init : Finset (Fin n)),
      (intervalConflictGraph I).IsIndepSet (init : Set (Fin n)) →
      (intervalConflictGraph I).IsIndepSet (↑(π.foldl (revToLeftStep I) init) : Set (Fin n)) by
    exact h ∅ (by simp)
  induction π with
  | nil => intro init hinit; exact hinit
  | cons x xs ih =>
    intro init hinit
    rw [List.foldl_cons]
    exact ih _ (revToLeftStep_isIndepSet hinit x)

/-- On any simple chain `l`, `revToLeftList` coincides with `pathRevToLeftList`. -/
theorem IsSimpleChain.revToLeftList_eq_pathRevToLeft {n : ℕ} {l : Fin n → ℝ}
    (hl : IsSimpleChain l) (π : List (Fin n)) :
    revToLeftList (fun i ↦ unitIntervalAt (l i)) π = pathRevToLeftList n π := by
  rw [revToLeftList_def, pathRevToLeftList_def]
  suffices h : ∀ init : Finset (Fin n),
      π.foldl (revToLeftStep (fun i ↦ unitIntervalAt (l i))) init =
      π.foldl (pathRevToLeftStep n) init from h ∅
  induction π with
  | nil => intro init; rfl
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    have hstep : revToLeftStep (fun i ↦ unitIntervalAt (l i)) init x =
        pathRevToLeftStep n init x := by
      rw [revToLeftStep_def, pathRevToLeftStep_def]
      by_cases h : ∃ j ∈ init, (unitIntervalAt (l j)).IsLeftOverlap (unitIntervalAt (l x))
      · have h' : ∃ j ∈ init, j.val + 1 = x.val := by
          rcases h with ⟨j, hj, hlo⟩; exact ⟨j, hj, hl.isLeftOverlap_iff.mp hlo⟩
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ ∃ j ∈ init, j.val + 1 = x.val := by
          rintro ⟨j, hj, hlo⟩; exact h ⟨j, hj, hl.isLeftOverlap_iff.mpr hlo⟩
        simp only [h, h', ↓reduceIte]
        congr 1
        ext j
        simp only [Finset.mem_filter, hl.overlaps_iff]
        constructor
        · rintro ⟨hj, hno⟩
          refine ⟨hj, ?_, ?_⟩
          · intro heq; exact hno (Or.inl heq)
          · intro heq; exact hno (Or.inr (Or.inr heq))
        · rintro ⟨hj, hne, hno2⟩
          refine ⟨hj, ?_⟩
          rintro (rfl | hno1 | hno2')
          · exact hne rfl
          · exact h' ⟨j, hj, hno1⟩
          · exact hno2 hno2'
    rw [hstep, ih]

/-- On any simple chain `l`, `revToLeftFinset` coincides with `pathRevToLeftFinset`. -/
theorem IsSimpleChain.revToLeftFinset_eq_pathRevToLeft {n : ℕ} {l : Fin n → ℝ}
    (hl : IsSimpleChain l) (σ : Equiv.Perm (Fin n)) :
    revToLeftFinset (fun i ↦ unitIntervalAt (l i)) σ = pathRevToLeftFinset σ := by
  rw [revToLeftFinset_def, pathRevToLeftFinset_def]
  exact hl.revToLeftList_eq_pathRevToLeft (List.ofFn σ)

end AlgorithmEquiv

/-! ### Unordered Unit-Interval Path Characterization -/

/-- When no two unit intervals touch at endpoints (`|l i - l j| ≠ 1`), the open-interior conflict
graph `intervalConflictGraph (fun i ↦ unitIntervalAt (l i))` coincides with
`SimpleGraph.unitIntervalGraph l`. -/
theorem intervalConflictGraph_unitIntervalAt_eq_unitIntervalGraph {n : ℕ} {l : Fin n → ℝ}
    (hnotouch : ∀ i j : Fin n, |l i - l j| ≠ 1) :
    intervalConflictGraph (fun i ↦ unitIntervalAt (l i)) = unitIntervalGraph l := by
  ext i j
  rw [intervalConflictGraph_adj, unitIntervalGraph_adj_iff_abs_sub_le_one,
    RealInterval.overlaps_iff]
  simp only [unitIntervalAt_startPt, unitIntervalAt_finishPt]
  refine and_congr_right fun _ ↦ ?_
  have hne := hnotouch i j
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hneq1 : l i - l j ≠ 1 := fun heq ↦ hne (by rw [heq, abs_one])
    have hneq2 : l j - l i ≠ 1 := fun heq ↦ hne (by rw [abs_sub_comm, heq, abs_one])
    exact ⟨lt_of_le_of_ne (by linarith) (fun heq ↦ hneq1 (by linarith)),
      lt_of_le_of_ne (by linarith) (fun heq ↦ hneq2 (by linarith))⟩

private lemma isSimpleChain_of_path_adj_inc {n : ℕ} {g : Fin n → ℝ}
    (hadj : ∀ i : ℕ, (hi : i + 1 < n) →
      |g ⟨i, Nat.lt_of_succ_lt hi⟩ - g ⟨i + 1, hi⟩| < 1)
    (hnonadj : ∀ i j : Fin n, i.val + 2 ≤ j.val → 1 < |g i - g j|)
    (hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      g ⟨i, Nat.lt_of_succ_lt hi⟩ < g ⟨i + 1, hi⟩) :
    IsSimpleChain g := by
  have hmono : StrictMono g := by
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact hstep i.val (by omega)
  refine ⟨hmono, fun i hi ↦ ?_, fun i j hij ↦ ?_⟩
  · have h2 := (abs_sub_lt_iff.mp (hadj i hi)).2
    linarith
  · have hlt : g i < g j := hmono (Fin.lt_def.mpr (by omega))
    have hgt := hnonadj i j hij
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgt
    linarith

private lemma path_ordered_steps_of_iso {n : ℕ} {l : Fin n → ℝ}
    (hinj : Function.Injective l)
    (f : pathGraph n ≃g unitIntervalGraph l) :
    (∀ i : ℕ, (hi : i + 1 < n) →
      l (f ⟨i, Nat.lt_of_succ_lt hi⟩) < l (f ⟨i + 1, hi⟩)) ∨
    (∀ i : ℕ, (hi : i + 1 < n) →
      l (f ⟨i + 1, hi⟩) < l (f ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
  set g : Fin n → ℝ := fun i ↦ l (f i)
  have g_inj : Function.Injective g := hinj.comp f.injective
  have hadj : ∀ i : ℕ, (hi : i + 1 < n) →
      |g ⟨i, Nat.lt_of_succ_lt hi⟩ - g ⟨i + 1, hi⟩| ≤ 1 := by
    intro i hi
    have hp : (pathGraph n).Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    exact ((unitIntervalGraph_adj_iff_abs_sub_le_one).mp (f.map_rel_iff.mpr hp)).2
  have hnonadj : ∀ i j : Fin n, i.val + 2 ≤ j.val → 1 < |g i - g j| := by
    intro i j hij
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have hne_f : f i ≠ f j := f.injective.ne hne
    have hnot : ¬ (pathGraph n).Adj i j := by rw [pathGraph_adj]; omega
    have hnot' : ¬ (unitIntervalGraph l).Adj (f i) (f j) := by
      rwa [f.map_rel_iff]
    rw [unitIntervalGraph_adj_iff_abs_sub_le_one, not_and, not_le] at hnot'
    exact hnot' hne_f
  rcases le_or_gt n 2 with hn2 | hn3
  · rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2'
    · have hn0' : n = 0 := by omega
      subst hn0'
      left; intro i hi; omega
    · left; intro i hi; omega
    · have hn2'' : n = 2 := by omega
      subst hn2''
      have h01_ne : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ :=
        g_inj.ne (Fin.ne_of_val_ne (by simp))
      rcases lt_or_gt_of_ne h01_ne with h01 | h10
      · left; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; exact h01
      · right; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; exact h10
  · have h01_ne : g ⟨0, by omega⟩ ≠ g ⟨1, by omega⟩ :=
      g_inj.ne (Fin.ne_of_val_ne (by simp))
    rcases lt_or_gt_of_ne h01_ne with h01 | h10
    · left
      intro i
      induction i with
      | zero => intro hi; exact h01
      | succ k ih =>
        intro hk
        have hk1 : k + 1 < n := by omega
        have hk0 : k < n := by omega
        have ihk : g ⟨k, hk0⟩ < g ⟨k + 1, hk1⟩ := ih hk1
        have hne : g ⟨k + 1, hk1⟩ ≠ g ⟨k + 2, hk⟩ :=
          g_inj.ne (Fin.ne_of_val_ne (by simp))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · have hnon := hnonadj ⟨k, hk0⟩ ⟨k + 2, hk⟩ (by simp)
          have ha1 := hadj k hk1
          have ha2 := hadj (k + 1) hk
          rw [abs_sub_le_iff] at ha1 ha2
          rw [lt_abs] at hnon
          rcases hnon with hlt2 | hgt2 <;> linarith
    · right
      intro i
      induction i with
      | zero => intro hi; exact h10
      | succ k ih =>
        intro hk
        have hk1 : k + 1 < n := by omega
        have hk0 : k < n := by omega
        have ihk : g ⟨k + 1, hk1⟩ < g ⟨k, hk0⟩ := ih hk1
        have hne : g ⟨k + 1, hk1⟩ ≠ g ⟨k + 2, hk⟩ :=
          g_inj.ne (Fin.ne_of_val_ne (by simp))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnon := hnonadj ⟨k, hk0⟩ ⟨k + 2, hk⟩ (by simp)
          have ha1 := hadj k hk1
          have ha2 := hadj (k + 1) hk
          rw [abs_sub_le_iff] at ha1 ha2
          rw [lt_abs] at hnon
          rcases hnon with hlt2 | hgt2 <;> linarith
        · exact hgt

/-- Every unit-interval representation `unitIntervalGraph l` isomorphic to `pathGraph n` with
distinct left endpoints and non-touching endpoints (`|l i - l j| ≠ 1`) can be ordered by a
permutation `π : Equiv.Perm (Fin n)` into a left-to-right `IsSimpleChain (l ∘ π)`. -/
theorem exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph {n : ℕ} {l : Fin n → ℝ}
    (hinj : Function.Injective l) (hnotouch : ∀ i j : Fin n, |l i - l j| ≠ 1)
    (hiso : Nonempty (unitIntervalGraph l ≃g pathGraph n)) :
    ∃ π : Equiv.Perm (Fin n), IsSimpleChain (l ∘ π) := by
  rcases hiso with ⟨e⟩
  set f : pathGraph n ≃g unitIntervalGraph l := e.symm
  have hadj : ∀ u v : Fin n, (pathGraph n).Adj u v → |l (f u) - l (f v)| < 1 := by
    intro u v huv
    have hle := ((unitIntervalGraph_adj_iff_abs_sub_le_one).mp (f.map_rel_iff.mpr huv)).2
    exact lt_of_le_of_ne hle (hnotouch (f u) (f v))
  have hnonadj : ∀ u v : Fin n, u.val + 2 ≤ v.val → 1 < |l (f u) - l (f v)| := by
    intro u v huv
    have hne : f u ≠ f v := f.injective.ne (Fin.ne_of_val_ne (by omega))
    have hnot : ¬ (unitIntervalGraph l).Adj (f u) (f v) := by
      rw [f.map_rel_iff, pathGraph_adj]; omega
    rw [unitIntervalGraph_adj_iff_abs_sub_le_one, not_and, not_le] at hnot
    exact hnot hne
  rcases path_ordered_steps_of_iso hinj f with hinc | hdec
  · refine ⟨f.toEquiv, isSimpleChain_of_path_adj_inc
      (fun i hi ↦ hadj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (pathGraph_adj.mpr (Or.inl rfl)))
      hnonadj hinc⟩
  · refine ⟨Fin.revPerm.trans f.toEquiv, isSimpleChain_of_path_adj_inc ?_ ?_ ?_⟩
    · intro i hi
      have hpadj : (pathGraph n).Adj (Fin.revPerm ⟨i, Nat.lt_of_succ_lt hi⟩)
          (Fin.revPerm ⟨i + 1, hi⟩) := by
        rw [pathGraph_adj, Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
        right
        dsimp only
        omega
      exact hadj _ _ hpadj
    · intro i j hij
      have hrev : (Fin.revPerm j).val + 2 ≤ (Fin.revPerm i).val := by
        rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
        omega
      rw [Function.comp_apply, Equiv.trans_apply, Function.comp_apply, Equiv.trans_apply,
        abs_sub_comm]
      exact hnonadj (Fin.revPerm j) (Fin.revPerm i) hrev
    · intro i hi
      have hk1 : n - (i + 2) + 1 < n := by omega
      have hk0 : n - (i + 2) < n := by omega
      have hsub := hdec (n - (i + 2)) hk1
      have hfi : (⟨n - (i + 2) + 1, hk1⟩ : Fin n) =
          Fin.revPerm ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        ext
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      have hfi1 : (⟨n - (i + 2), hk0⟩ : Fin n) = Fin.revPerm ⟨i + 1, hi⟩ := by
        ext
        simp only [Fin.revPerm_apply, Fin.val_rev]
      dsimp only [Function.comp_apply, Equiv.trans_apply]
      rw [← hfi, ← hfi1]
      exact hsub

/-- Every open-interior conflict graph `intervalConflictGraph (fun i ↦ unitIntervalAt (l i))`
isomorphic to `pathGraph n` with distinct left endpoints and non-touching endpoints can be
ordered by a permutation `π : Equiv.Perm (Fin n)` into a left-to-right `IsSimpleChain (l ∘ π)`. -/
theorem exists_perm_isSimpleChain_of_intervalConflictGraph_iso_pathGraph {n : ℕ} {l : Fin n → ℝ}
    (hinj : Function.Injective l) (hnotouch : ∀ i j : Fin n, |l i - l j| ≠ 1)
    (hiso : Nonempty (intervalConflictGraph (fun i ↦ unitIntervalAt (l i)) ≃g pathGraph n)) :
    ∃ π : Equiv.Perm (Fin n), IsSimpleChain (l ∘ π) := by
  rw [intervalConflictGraph_unitIntervalAt_eq_unitIntervalGraph hnotouch] at hiso
  exact exists_perm_isSimpleChain_of_unitIntervalGraph_iso_pathGraph hinj hnotouch hiso

/-! ### Permutation Invariance of Expected Chain Cardinality -/

private lemma foldl_map_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (step1 step2 : Finset (Fin n) → Fin n → Finset (Fin n))
    (hstep : ∀ (S : Finset (Fin n)) (i : Fin n),
      step1 (S.map π.toEmbedding) (π i) = (step2 S i).map π.toEmbedding)
    (L : List (Fin n)) (init : Finset (Fin n)) :
    (L.map π).foldl step1 (init.map π.toEmbedding) =
      (L.foldl step2 init).map π.toEmbedding := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldl_cons, hstep, ih]

private lemma basicGreedyFinset_comp_perm {n : ℕ} (I : Fin n → RealInterval)
    (π σ : Equiv.Perm (Fin n)) :
    basicGreedyFinset (I ∘ π) σ = (basicGreedyFinset I (π * σ)).map π.symm.toEmbedding := by
  rw [basicGreedyFinset_def, basicGreedyFinset_def, basicGreedyList_def, basicGreedyList_def]
  have hlist : List.ofFn (π * σ) = (List.ofFn σ).map π := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  have hstep : ∀ (S : Finset (Fin n)) (i : Fin n),
      basicGreedyStep I (S.map π.toEmbedding) (π i) =
        (basicGreedyStep (I ∘ π) S i).map π.toEmbedding := by
    intro S i
    rw [basicGreedyStep_def, basicGreedyStep_def]
    have hcond : (∃ j ∈ S.map π.toEmbedding, (I j).Overlaps (I (π i))) ↔
        (∃ k ∈ S, ((I ∘ π) k).Overlaps ((I ∘ π) i)) := by
      constructor
      · rintro ⟨j, hj, hov⟩
        rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
        exact ⟨k, hk, hov⟩
      · rintro ⟨k, hk, hov⟩
        exact ⟨π k, Finset.mem_map_of_mem _ hk, hov⟩
    by_cases h1 : ∃ j ∈ S.map π.toEmbedding, (I j).Overlaps (I (π i))
    · have h2 := hcond.mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ∃ k ∈ S, ((I ∘ π) k).Overlaps ((I ∘ π) i) := fun h ↦ h1 (hcond.mpr h)
      simp only [h1, h2, ↓reduceIte, Finset.map_insert]
      rfl
  have hfold := foldl_map_perm π (basicGreedyStep I) (basicGreedyStep (I ∘ π)) hstep
    (List.ofFn σ) ∅
  rw [Finset.map_empty, ← hlist] at hfold
  rw [hfold, Finset.map_map]
  have hemb : π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl (Fin n) := by
    ext x; simp
  rw [hemb, Finset.map_refl]

private lemma mem_revStepFilter {n : ℕ} (I : Fin n → RealInterval) (i : Fin n)
    (S : Finset (Fin n)) (j : Fin n) :
    j ∈ @Finset.filter _ (fun j ↦ ¬ (I j).Overlaps (I i))
      (fun _ ↦ Classical.propDecidable _) S ↔
      j ∈ S ∧ ¬ (I j).Overlaps (I i) :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) S j

private lemma revToLeftFinset_comp_perm {n : ℕ} (I : Fin n → RealInterval)
    (π σ : Equiv.Perm (Fin n)) :
    revToLeftFinset (I ∘ π) σ = (revToLeftFinset I (π * σ)).map π.symm.toEmbedding := by
  rw [revToLeftFinset_def, revToLeftFinset_def, revToLeftList_def, revToLeftList_def]
  have hlist : List.ofFn (π * σ) = (List.ofFn σ).map π := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  have hstep : ∀ (S : Finset (Fin n)) (i : Fin n),
      revToLeftStep I (S.map π.toEmbedding) (π i) =
        (revToLeftStep (I ∘ π) S i).map π.toEmbedding := by
    intro S i
    rw [revToLeftStep_def, revToLeftStep_def]
    have hcond : (∃ j ∈ S.map π.toEmbedding, (I j).IsLeftOverlap (I (π i))) ↔
        (∃ k ∈ S, ((I ∘ π) k).IsLeftOverlap ((I ∘ π) i)) := by
      constructor
      · rintro ⟨j, hj, hlo⟩
        rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
        exact ⟨k, hk, hlo⟩
      · rintro ⟨k, hk, hlo⟩
        exact ⟨π k, Finset.mem_map_of_mem _ hk, hlo⟩
    by_cases h1 : ∃ j ∈ S.map π.toEmbedding, (I j).IsLeftOverlap (I (π i))
    · have h2 := hcond.mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ∃ k ∈ S, ((I ∘ π) k).IsLeftOverlap ((I ∘ π) i) := fun h ↦ h1 (hcond.mpr h)
      simp only [h1, h2, ↓reduceIte, Finset.map_insert]
      congr 1
      ext j
      simp only [Finset.mem_map_equiv, mem_revStepFilter, Equiv.apply_symm_apply,
        Function.comp_apply]
  have hfold := foldl_map_perm π (revToLeftStep I) (revToLeftStep (I ∘ π)) hstep
    (List.ofFn σ) ∅
  rw [Finset.map_empty, ← hlist] at hfold
  rw [hfold, Finset.map_map]
  have hemb : π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl (Fin n) := by
    ext x; simp
  rw [hemb, Finset.map_refl]

/-- Expected selection size of basic greedy is invariant under permuting the interval family `l`. -/
theorem expectedChainCard_basicGreedy_comp_perm {n : ℕ} (l : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    expectedChainCard basicGreedyFinset (l ∘ π) = expectedChainCard basicGreedyFinset l := by
  rw [expectedChainCard_def, expectedChainCard_def]
  have hfn : (fun i : Fin n ↦ unitIntervalAt ((l ∘ π) i)) =
      (fun i : Fin n ↦ unitIntervalAt (l i)) ∘ π := rfl
  rw [hfn]
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (basicGreedyFinset ((fun i ↦ unitIntervalAt (l i)) ∘ π) σ).card =
        (basicGreedyFinset (fun i ↦ unitIntervalAt (l i)) (π * σ)).card := by
    intro σ
    rw [basicGreedyFinset_comp_perm, Finset.card_map]
  simp_rw [hcard]
  have hsum : (∑ x : Equiv.Perm (Fin n),
      ((basicGreedyFinset (fun i ↦ unitIntervalAt (l i)) (π * x)).card : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n),
        ((basicGreedyFinset (fun i ↦ unitIntervalAt (l i)) σ).card : ℝ) :=
    Equiv.sum_comp (Equiv.mulLeft π)
      (fun τ ↦ ((basicGreedyFinset (fun i ↦ unitIntervalAt (l i)) τ).card : ℝ))
  rw [hsum]

/-- Expected selection size of `RevtoL` is invariant under permuting the interval family `l`. -/
theorem expectedChainCard_revToLeft_comp_perm {n : ℕ} (l : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    expectedChainCard revToLeftFinset (l ∘ π) = expectedChainCard revToLeftFinset l := by
  rw [expectedChainCard_def, expectedChainCard_def]
  have hfn : (fun i : Fin n ↦ unitIntervalAt ((l ∘ π) i)) =
      (fun i : Fin n ↦ unitIntervalAt (l i)) ∘ π := rfl
  rw [hfn]
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (revToLeftFinset ((fun i ↦ unitIntervalAt (l i)) ∘ π) σ).card =
        (revToLeftFinset (fun i ↦ unitIntervalAt (l i)) (π * σ)).card := by
    intro σ
    rw [revToLeftFinset_comp_perm, Finset.card_map]
  simp_rw [hcard]
  have hsum : (∑ x : Equiv.Perm (Fin n),
      ((revToLeftFinset (fun i ↦ unitIntervalAt (l i)) (π * x)).card : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n),
        ((revToLeftFinset (fun i ↦ unitIntervalAt (l i)) σ).card : ℝ) :=
    Equiv.sum_comp (Equiv.mulLeft π)
      (fun τ ↦ ((revToLeftFinset (fun i ↦ unitIntervalAt (l i)) τ).card : ℝ))
  rw [hsum]

end Papers.arxiv_2608_10376


