module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2602_01755.HallCharacterization
public import Papers.arxiv_2602_01755.LowerBounds

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 Correctness, Complexity Bounds, and Concrete Witnesses (`arXiv:2602.01755`)

Formalizes the functional specification and exactness of Algorithm 1 (`algorithm:1`,
`main.tex:397-466`), the combinatorial counts and asymptotic complexity inequalities from
Sections 3 and 4.1 (`main.tex:287-297, 360-370, 468-483`), and concrete non-degenerate graph
witnesses for Luis M. B. Varona, *"A polynomial-time algorithm for recognizing high-bandwidth
graphs"* (`arXiv:2602.01755`):

* **Binary-search `blockedMap` counting**: `blockedVal`, `sortedBlockedArr`,
  `isBlockedArr_sortedBlockedArr`, `blockedCountByBinarySearch`,
  `blockedCountByBinarySearch_eq_card`, and `blockedCountByBinarySearch_queries_le` (reusing
  `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ`).
* **Algorithm 1 (`algorithm:1`, `main.tex:397-466`)**: `highBandwidthRecognition`,
  `highBandwidthRecognition_sound`, `highBandwidthRecognition_complete`,
  `highBandwidthRecognition_isSome_iff`, and `highBandwidthRecognition_eq_none_iff`.
* **Combinatorial & asymptotic bounds (Sections 3 and 4.1)**: `card_leftPartialLayout`,
  `card_leftPartialLayout_le_pow`, `card_compatible_rightPartialLayout`, `naive_check_pairs_sum`,
  `per_left_layout_cost_le`, `total_loop_cost_le`, and `alpha_gamma_cost_le_total_loop`.
* **Non-degenerate intended-domain witnesses**: affirmative (`pathGraph 5`, `k = 2`) and
  negative (`⊤ : SimpleGraph (Fin 5)`, `k = 3`) joint-hypothesis witnesses.

Uniform machine-checked Word-RAM implementations and `ExecBounded` time/auxiliary-space bounds
appear in `WordRAMAlphaGamma.lean` and `WordRAMAlgorithm.lean`.
-/

public section

namespace Papers.arxiv_2602_01755

open SimpleGraph
open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Query (ProbeQuery lowerBoundQ countQueries_lowerBoundQ_le eval_lowerBoundQ)

/-! ### Finite-Sentinel `blockedVal`, Sorting `blockedArr`, and Binary Search -/

/-- Natural-number encoding of `blockedMap G k L v`: the least index `i < n - k - 1` with
`G.Adj (L i) v`, or the sentinel `n - k - 1` (representing `∞`) if no such `i` exists. -/
def blockedVal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (L : LeftPartialLayout V k) (v : V) : ℕ :=
  match (List.finRange (Fintype.card V - k - 1)).find? (fun i ↦ decide (G.Adj (L i) v)) with
  | some i => i.val
  | none => Fintype.card V - k - 1

/-- `blockedVal G k L v ≤ n - k - 1` always. -/
theorem blockedVal_le_domainSize {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (L : LeftPartialLayout V k) (v : V) :
    blockedVal G k L v ≤ Fintype.card V - k - 1 := by
  unfold blockedVal
  cases h : (List.finRange (Fintype.card V - k - 1)).find? (fun i ↦ decide (G.Adj (L i) v)) with
  | none => exact le_rfl
  | some i => exact Nat.le_of_lt i.isLt

/-- For `j < n - k - 1`, `blockedVal G k L v ≤ j` iff `blockedMap G k L v ≤ j`. -/
theorem blockedVal_le_iff_blockedMap_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {L : LeftPartialLayout V k}
    {v : V} {j : ℕ} (hj : j < Fintype.card V - k - 1) :
    blockedVal G k L v ≤ j ↔ blockedMap G k L v ≤ (j : ℕ∞) := by
  rw [blockedMap_le_iff]
  unfold blockedVal
  cases h : (List.finRange (Fintype.card V - k - 1)).find? (fun i ↦ decide (G.Adj (L i) v)) with
  | none =>
    have hno : ∀ i : Fin (Fintype.card V - k - 1), ¬ G.Adj (L i) v := by
      intro i hadj
      have hmem := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp [hadj] at hmem
    constructor
    · intro hle; dsimp only at hle; omega
    · rintro ⟨i, _, hadj⟩; exact absurd hadj (hno i)
  | some i₀ =>
    have hadj₀ : G.Adj (L i₀) v := by
      have := List.find?_some h
      simpa using this
    have hmin : ∀ i : Fin (Fintype.card V - k - 1), i.val < i₀.val → ¬ G.Adj (L i) v := by
      intro i hlt hadj
      have hbef := List.find?_eq_some_iff_append.mp h
      rcases hbef with ⟨_, xs, ys, happ, hxs⟩
      have hlen_xs : xs.length = i₀.val := by
        have hget : (List.finRange (Fintype.card V - k - 1))[xs.length]'(by
            rw [happ]; simp) = i₀ := by
          simp [happ]
        have hval := congrArg Fin.val hget
        simpa using hval
      have himem : i ∈ xs := by
        have hget : (List.finRange (Fintype.card V - k - 1))[i.val]'(by simp) = i := by simp
        rw [← hget]
        have hi_xs : i.val < xs.length := by omega
        have hget2 : (List.finRange (Fintype.card V - k - 1))[i.val]'(by simp) = xs[i.val] := by
          simp [happ, List.getElem_append_left hi_xs]
        rw [hget2]
        exact List.getElem_mem hi_xs
      have hfalse := hxs i himem
      simp [hadj] at hfalse
    constructor
    · intro hle
      exact ⟨i₀, hle, hadj₀⟩
    · rintro ⟨i, hij, hadj⟩
      by_contra hgt
      dsimp only at hgt
      exact hmin i (by omega) hadj

/-- `blockedVal` induces the exact same preorder on `V` as `blockedMap`. -/
theorem blockedVal_le_blockedVal_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {L : LeftPartialLayout V k}
    {u v : V} :
    blockedVal G k L u ≤ blockedVal G k L v ↔ blockedMap G k L u ≤ blockedMap G k L v := by
  have hu_le := blockedVal_le_domainSize G k L u
  have hv_le := blockedVal_le_domainSize G k L v
  have hcast : ∀ w : V,
      blockedMap G k L w =
        if blockedVal G k L w < Fintype.card V - k - 1 then
          ((blockedVal G k L w : ℕ) : ℕ∞)
        else ⊤ := by
    intro w
    split_ifs with hlt
    · refine le_antisymm ?_ ?_
      · exact (blockedVal_le_iff_blockedMap_le hlt).mp le_rfl
      · by_contra hnot
        have hlt' : blockedMap G k L w < (blockedVal G k L w : ℕ∞) := lt_of_not_ge hnot
        cases hbw : blockedMap G k L w with
        | top => rw [hbw] at hlt'; simp at hlt'
        | coe d =>
          rw [hbw] at hlt'
          have hd : d < blockedVal G k L w := Nat.cast_lt.mp hlt'
          have hle := (blockedVal_le_iff_blockedMap_le (by omega : d < Fintype.card V - k - 1)).mpr
            (by rw [hbw])
          omega
    · have heq : blockedVal G k L w = Fintype.card V - k - 1 := by
        have := blockedVal_le_domainSize G k L w; omega
      by_contra hne
      cases hbw : blockedMap G k L w with
      | top => exact hne hbw
      | coe d =>
        have hle_d : blockedMap G k L w ≤ (d : ℕ∞) := by rw [hbw]
        obtain ⟨i, _, hadj⟩ := blockedMap_le_iff.mp hle_d
        have hi := (blockedVal_le_iff_blockedMap_le i.isLt).mpr
          (blockedMap_le_iff.mpr ⟨i, le_rfl, hadj⟩)
        have := i.isLt
        omega
  rw [hcast u, hcast v]
  split_ifs with hu hv hv
  · exact Nat.cast_le.symm
  · simp only [le_top, iff_true]
    omega
  · simp only [top_le_iff, ENat.natCast_ne_top, iff_false]
    omega
  · simp only [le_top, iff_true]
    omega

/-- Constructive sorted `blockedArr` from any complete vertex list `verts`, sorting `V \ im(L)`
with `List.mergeSort` by `blockedVal`. -/
def sortedBlockedArr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (L : LeftPartialLayout V k) (verts : List V) : List V :=
  let unplaced := verts.filter fun v ↦
    !(List.finRange (Fintype.card V - k - 1)).any fun i ↦ decide (L i = v)
  unplaced.mergeSort fun u v ↦ decide (blockedVal G k L u ≤ blockedVal G k L v)

/-- `sortedBlockedArr` satisfies `IsBlockedArr G k L` whenever `verts` is a duplicate-free
complete enumeration of `V`. -/
theorem isBlockedArr_sortedBlockedArr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (L : LeftPartialLayout V k)
    {verts : List V} (hnodup : verts.Nodup) (hcomp : ∀ v : V, v ∈ verts) :
    IsBlockedArr G k L (sortedBlockedArr G k L verts) := by
  let unplaced := verts.filter fun v ↦
    !(List.finRange (Fintype.card V - k - 1)).any fun i ↦ decide (L i = v)
  have hperm : (sortedBlockedArr G k L verts).Perm unplaced :=
    List.mergeSort_perm unplaced _
  refine ⟨?_, ?_, ?_⟩
  · exact hperm.nodup_iff.mpr (hnodup.filter _)
  · intro v
    rw [hperm.mem_iff]
    simp [unplaced, hcomp v, Set.mem_range]
  · have hpw := List.pairwise_mergeSort (le := fun u v ↦
        decide (blockedVal G k L u ≤ blockedVal G k L v))
      (fun a b c h1 h2 ↦ by
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        exact le_trans h1 h2)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _)
      unplaced
    refine hpw.imp fun {a b} h ↦ ?_
    simp only [decide_eq_true_eq] at h
    exact blockedVal_le_blockedVal_iff.mp h

/-- Binary-search count `|{t < arr.length : blockedVal[arr[t]] ≤ j}|` via
`Cslib.Algorithms.Lean.lowerBound` (`Algorithm 1`, line 17, `main.tex:437-438`). -/
def blockedCountByBinarySearch {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (L : LeftPartialLayout V k) (arr : List V) (j : ℕ) : ℕ :=
  lowerBound
    (fun t ↦ match arr[t]? with
      | some v => decide (blockedVal G k L v ≤ j)
      | none => false)
    0 arr.length

theorem blockedCountByBinarySearch_eq_lowerBound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (L : LeftPartialLayout V k) (arr : List V) (j : ℕ) :
    blockedCountByBinarySearch G k L arr j =
      lowerBound
        (fun t ↦ match arr[t]? with
          | some v => decide (blockedVal G k L v ≤ j)
          | none => false)
        0 arr.length := by
  rfl

/-- **Binary-search exactness (`main.tex:365, 437`)**: On any valid `blockedArr`,
`blockedCountByBinarySearch` equals `|{v ∈ V \ im(L) : blockedMap[v] ≤ j}|` for all
`j < n - k - 1`. -/
theorem blockedCountByBinarySearch_eq_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {L : LeftPartialLayout V k} {arr : List V} (harr : IsBlockedArr G k L arr)
    {j : ℕ} (hj : j < Fintype.card V - k - 1) :
    blockedCountByBinarySearch G k L arr j = (blockedLeFinset G k L j).card := by
  classical
  let pred : ℕ → Bool := fun t ↦
    match arr[t]? with
    | some v => decide (blockedVal G k L v ≤ j)
    | none => false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.length → pred m' = true → pred m = true := by
    intro m m' _ hmm' hm' htrue
    have hm : m < arr.length := lt_of_le_of_lt hmm' hm'
    simp only [pred, List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hm,
      decide_eq_true_eq] at htrue ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact htrue
    · have hpw := (List.pairwise_iff_getElem.mp harr.pairwise) m m' hm hm' hlt
      exact (blockedVal_le_blockedVal_iff.mpr hpw).trans htrue
  obtain ⟨_, hle_len, htrue_lt, hfalse_ge⟩ := lowerBound_spec pred hmono
  simp only [Nat.max_eq_right (Nat.zero_le _)] at hle_len
  set c := lowerBound pred 0 arr.length
  change c = (blockedLeFinset G k L j).card
  rw [card_blockedLeFinset_eq_count_indices harr j inferInstance]
  have hset : (Finset.univ.filter fun t : Fin arr.length ↦ blockedMap G k L arr[t.val] ≤ (j : ℕ∞)) =
      Finset.univ.filter fun t : Fin arr.length ↦ t.val < c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← blockedVal_le_iff_blockedMap_le hj]
    constructor
    · intro hle
      by_contra hge
      have hf := hfalse_ge t.val (not_lt.mp hge) t.isLt
      simp only [pred, List.getElem?_eq_getElem t.isLt, decide_eq_false_iff_not] at hf
      exact hf hle
    · intro hlt
      have ht := htrue_lt t.val (Nat.zero_le _) hlt
      simp only [pred, List.getElem?_eq_getElem t.isLt, decide_eq_true_eq] at ht
      exact ht
  rw [hset]
  have hbij : (Finset.univ.filter fun t : Fin arr.length ↦ t.val < c).card =
      Fintype.card (Fin c) := by
    refine Finset.card_bij (fun t ht ↦ ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by have h1 := congrArg Fin.val h; exact Fin.ext h1)
      (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hle_len⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Fintype.card_fin]

/-- **Binary-search query complexity (`main.tex:365, 437`)**: Evaluating
`blockedCountByBinarySearch` via `Cslib.Query.lowerBoundQ` on a `blockedArr` of length `k + 1`
makes at most `Nat.log 2 (k + 1) + 1` probes. -/
theorem blockedCountByBinarySearch_queries_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk_hi : k + 1 ≤ Fintype.card V)
    {L : LeftPartialLayout V k} {arr : List V} (harr : IsBlockedArr G k L arr) (j : ℕ) :
    let oracle : {ι : Type} → ProbeQuery ι → ι := ProbeQuery.oracleOf fun t ↦
      match arr[t]? with
      | some v => decide (blockedVal G k L v ≤ j)
      | none => false
    (lowerBoundQ 0 arr.length).eval oracle = blockedCountByBinarySearch G k L arr j ∧
    (lowerBoundQ 0 arr.length).countQueries oracle ≤ Nat.log 2 (k + 1) + 1 := by
  dsimp only
  refine ⟨by rw [eval_lowerBoundQ]; rfl, ?_⟩
  have hq := countQueries_lowerBoundQ_le (oracle := ProbeQuery.oracleOf fun t ↦
    match arr[t]? with
    | some v => decide (blockedVal G k L v ≤ j)
    | none => false) 0 arr.length
  calc (lowerBoundQ 0 arr.length).countQueries _
      ≤ Nat.log 2 (arr.length - 0) + 1 := hq
    _ = Nat.log 2 (k + 1) + 1 := by rw [Nat.sub_zero, harr.length_eq hk_hi]

/-! ### Algorithm 1: High-Bandwidth Recognition Functional Specification & Correctness -/

private def hallCheckFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (verts : List V)
    (L : LeftPartialLayout V k) : Bool :=
  let arr := sortedBlockedArr G k L verts
  (List.finRange (Fintype.card V - k - 1)).all fun j ↦
    decide (Fintype.card V - k - j.val - 1 ≤
      (k + 1) - blockedCountByBinarySearch G k L arr j.val)

/-- **Algorithm 1 (`algorithm:1`, `main.tex:397-466`)**: Given a graph `G` on `n` vertices and
`k` with `⌊(n - 1)/2⌋ ≤ k < n - 1`, checks the early lower-bound termination condition
`k < max(α(G), γ(G))`, and otherwise searches over all left partial layouts `L`, sorts
`blockedArr`, verifies the Hall conditions `|A_j| ≥ n - k - j - 1` via binary search on
`blockedArr`, and constructs a valid layout `π` with `β_π(G) ≤ k` when one exists. -/
noncomputable def highBandwidthRecognition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk_hi : k + 1 < Fintype.card V) : Option (Layout V) :=
  if k < max (alphaBound G) (gammaBound G) then
    none
  else
    let verts : List V := (Finset.univ : Finset V).toList
    match (Finset.univ : Finset (LeftPartialLayout V k)).toList.find?
        (hallCheckFn G k verts) with
    | none => none
    | some L =>
      some (layoutOfLeftAndBlockedArr (by omega) L
        (isBlockedArr_sortedBlockedArr G k L (Finset.nodup_toList _)
          (fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v))))

/-- **Algorithm 1 soundness (`algorithm:1`, `main.tex:397-466`)**: Whenever
`highBandwidthRecognition` returns `some π`, `π` is a valid layout of `G` with `β_π(G) ≤ k`. -/
theorem highBandwidthRecognition_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 < Fintype.card V)
    {π : Layout V} (h : highBandwidthRecognition G k hk_hi = some π) :
    layoutBandwidth G π ≤ k := by
  unfold highBandwidthRecognition at h
  by_cases hlt : k < max (alphaBound G) (gammaBound G)
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    set verts : List V := (Finset.univ : Finset V).toList
    have hnodup : verts.Nodup := Finset.nodup_toList _
    have hcomp : ∀ v : V, v ∈ verts := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
    cases hfind : (Finset.univ : Finset (LeftPartialLayout V k)).toList.find?
        (hallCheckFn G k verts) with
    | none => rw [hfind] at h; simp at h
    | some L =>
      rw [hfind] at h
      have hπ : layoutOfLeftAndBlockedArr (by omega) L
          (isBlockedArr_sortedBlockedArr G k L hnodup hcomp) = π := Option.some.inj h
      subst hπ
      have hcheck : hallCheckFn G k verts L = true := List.find?_some hfind
      have harr := isBlockedArr_sortedBlockedArr G k L hnodup hcomp
      have hHall : ∀ j : Fin (Fintype.card V - k - 1),
          Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L j).card := by
        intro j
        have hall := (List.all_eq_true.mp hcheck) j (List.mem_finRange j)
        simp only [decide_eq_true_eq] at hall
        rw [card_candidateSet_eq_sub_blockedMap (G := G) (by omega) L j,
          ← blockedCountByBinarySearch_eq_card harr j.isLt]
        exact hall
      exact layoutOfLeftAndBlockedArr_bandwidth_le hk_lo (by omega) L harr hHall

/-- **Algorithm 1 completeness (`algorithm:1`, `main.tex:397-466`)**: Whenever `β(G) ≤ k`
(for `⌊(n - 1)/2⌋ ≤ k < n - 1`), `highBandwidthRecognition` returns `some π` with `β_π(G) ≤ k`. -/
theorem highBandwidthRecognition_complete {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 < Fintype.card V)
    (hbw : graphBandwidth G ≤ k) :
    ∃ π : Layout V, highBandwidthRecognition G k hk_hi = some π ∧ layoutBandwidth G π ≤ k := by
  have hno_early : ¬ k < max (alphaBound G) (gammaBound G) := by
    have ha := alphaBound_le_graphBandwidth G
    have hg := gammaBound_le_graphBandwidth G
    omega
  obtain ⟨π₀, hπ₀⟩ := graphBandwidth_le_iff_exists_layout.mp hbw
  let L₀ : LeftPartialLayout V k :=
    ⟨fun i ↦ π₀.symm ⟨i.val, by have := i.isLt; omega⟩, fun i₁ i₂ heq ↦ by
      have h1 := congrArg Fin.val (π₀.symm.injective heq)
      exact Fin.ext h1⟩
  let R₀ : RightPartialLayout V k :=
    ⟨fun p ↦ π₀.symm p.1, fun p₁ p₂ heq ↦ Subtype.ext (π₀.symm.injective heq)⟩
  have hind : Induces π₀ L₀ R₀ := induces_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfeas : IsFeasiblePair G k L₀ R₀ :=
    isFeasiblePair_iff_exists_layout.mpr ⟨π₀, hind, hπ₀⟩
  have hHall₀ : ∀ j : Fin (Fintype.card V - k - 1),
      Fintype.card V - k - j.val - 1 ≤ (candidateSet G k L₀ j).card :=
    (exists_feasible_rightPartialLayout_iff_hall hk_lo L₀).mp ⟨R₀, hfeas⟩
  set verts : List V := (Finset.univ : Finset V).toList
  have hnodup : verts.Nodup := Finset.nodup_toList _
  have hcomp : ∀ v : V, v ∈ verts := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  have hcheck₀ : hallCheckFn G k verts L₀ = true := by
    unfold hallCheckFn
    rw [List.all_eq_true]
    intro j _
    simp only [decide_eq_true_eq]
    have harr₀ := isBlockedArr_sortedBlockedArr G k L₀ hnodup hcomp
    rw [blockedCountByBinarySearch_eq_card harr₀ j.isLt,
      ← card_candidateSet_eq_sub_blockedMap (G := G) (by omega) L₀ j]
    exact hHall₀ j
  have hfind_ne :
      (Finset.univ : Finset (LeftPartialLayout V k)).toList.find?
        (hallCheckFn G k verts) ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.mp hnone L₀ (Finset.mem_toList.mpr (Finset.mem_univ L₀))
    simp [hcheck₀] at hfalse
  cases hres : highBandwidthRecognition G k hk_hi with
  | none =>
    unfold highBandwidthRecognition at hres
    simp only [hno_early, ↓reduceIte] at hres
    cases hfind : (Finset.univ : Finset (LeftPartialLayout V k)).toList.find?
        (hallCheckFn G k verts) with
    | none => exact absurd hfind hfind_ne
    | some L => rw [hfind] at hres; simp at hres
  | some π =>
    exact ⟨π, rfl, highBandwidthRecognition_sound hk_lo hk_hi hres⟩

/-- **Algorithm 1 exact decision equivalence (`algorithm:1`, `main.tex:397-466`)**:
`highBandwidthRecognition` succeeds if and only if `β(G) ≤ k`. -/
theorem highBandwidthRecognition_isSome_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 < Fintype.card V) :
    (highBandwidthRecognition G k hk_hi).isSome ↔ graphBandwidth G ≤ k := by
  constructor
  · intro hs
    rcases Option.isSome_iff_exists.mp hs with ⟨π, hπ⟩
    exact graphBandwidth_le_iff_exists_layout.mpr
      ⟨π, highBandwidthRecognition_sound hk_lo hk_hi hπ⟩
  · intro hbw
    obtain ⟨π, hπ, _⟩ := highBandwidthRecognition_complete hk_lo hk_hi hbw
    simp [hπ]

/-- `highBandwidthRecognition` returns `none` if and only if `β(G) > k`. -/
theorem highBandwidthRecognition_eq_none_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 < Fintype.card V) :
    highBandwidthRecognition G k hk_hi = none ↔ k < graphBandwidth G := by
  rw [← not_le, ← highBandwidthRecognition_isSome_iff hk_lo hk_hi]
  cases highBandwidthRecognition G k hk_hi <;> simp

/-! ### Combinatorial Counts and Complexity Bounds (Sections 3 and 4.1) -/

/-- Exact number of left partial layouts (`main.tex:288, 473`):
`n! / (k + 1)! = n.descFactorial (n - k - 1)`. -/
theorem card_leftPartialLayout {V : Type*} [Fintype V] (k : ℕ) :
    Fintype.card (LeftPartialLayout V k) =
      (Fintype.card V).descFactorial (Fintype.card V - k - 1) := by
  classical
  simpa only [Fintype.card_fin] using
    (Fintype.card_embedding_eq (α := Fin (Fintype.card V - k - 1)) (β := V))

/-- Upper bound `n.descFactorial (n - k - 1) ≤ n ^ (n - k - 1)` (`main.tex:288, 473`). -/
theorem card_leftPartialLayout_le_pow {V : Type*} [Fintype V] (k : ℕ) :
    Fintype.card (LeftPartialLayout V k) ≤
      (Fintype.card V) ^ (Fintype.card V - k - 1) := by
  rw [card_leftPartialLayout]
  exact Nat.descFactorial_le_pow _ _

/-- Exact number of right partial layouts compatible with a fixed left partial layout `L`
(`main.tex:291`): `(k + 1).descFactorial (n - k - 1)`. -/
theorem card_compatible_rightPartialLayout {V : Type*} [Fintype V] {k : ℕ}
    (hk_lo : (Fintype.card V - 1) / 2 ≤ k) (hk_hi : k + 1 ≤ Fintype.card V)
    (L : LeftPartialLayout V k) [DecidablePred (Compatible L)] :
    Fintype.card {R : RightPartialLayout V k // Compatible L R} =
      (k + 1).descFactorial (Fintype.card V - k - 1) := by
  classical
  let e : {R : RightPartialLayout V k // Compatible L R} ≃
      (Fin (Fintype.card V - k - 1) ↪ unplacedFinset L) :=
    { toFun := fun R ↦
        { toFun := fun j ↦
            ⟨R.1 (rightPos j), by
              rw [mem_unplacedFinset]
              have hdisj := (compatible_iff_disjoint_range hk_lo L R.1).mp R.2
              exact fun hmem ↦ Set.disjoint_left.mp hdisj hmem ⟨rightPos j, rfl⟩⟩
          inj' := fun j₁ j₂ heq ↦
            (rightPosEquiv (Fintype.card V) k).injective
              (R.1.injective (congrArg Subtype.val heq)) }
      invFun := fun f ↦
        ⟨{ toFun := fun p ↦ (f ((rightPosEquiv (Fintype.card V) k).symm p)).1
           inj' := fun p₁ p₂ heq ↦
             (rightPosEquiv (Fintype.card V) k).symm.injective
               (f.injective (Subtype.ext heq)) },
         (compatible_iff_disjoint_range hk_lo L _).mpr (Set.disjoint_left.mpr fun v hvL hvR ↦ by
           rcases hvR with ⟨p, rfl⟩
           exact (mem_unplacedFinset.mp (f ((rightPosEquiv (Fintype.card V) k).symm p)).2) hvL)⟩
      left_inv := fun ⟨R, _⟩ ↦ by
        apply Subtype.ext
        ext p
        change R (rightPosEquiv (Fintype.card V) k
          ((rightPosEquiv (Fintype.card V) k).symm p)) = R p
        rw [Equiv.apply_symm_apply]
      right_inv := fun f ↦ by
        ext j
        change (f ((rightPosEquiv (Fintype.card V) k).symm
          (rightPosEquiv (Fintype.card V) k j))).1 = (f j).1
        rw [Equiv.symm_apply_apply] }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    card_unplacedFinset_eq hk_hi L]

/-- Naive feasibility check pair count (`main.tex:294`):
`∑_{i = 0}^{d - 1} (d - i) = d * (d + 1) / 2`. -/
theorem naive_check_pairs_sum (d : ℕ) :
    ∑ i ∈ Finset.range d, (d - i) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ i ∈ Finset.range d, (d + 1 - i) = (∑ i ∈ Finset.range d, (d - i)) + d := by
      have h1 : ∀ i ∈ Finset.range d, d + 1 - i = (d - i) + 1 := fun i hi ↦ by
        have := Finset.mem_range.mp hi; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [hshift, ih]
    have heven : ∃ q, d * (d + 1) = 2 * q := by
      rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have hq2 : (d + 1) * (d + 1 + 1) = 2 * (q + d + 1) := by linarith
    rw [hq, hq2]
    omega

/-- Per-left-partial-layout complexity bound (`main.tex:369, 478`):
`k(n - k) + k log₂(k + 1) + (n - k) log₂(k + 1) ≤ 3 n k`. -/
theorem per_left_layout_cost_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < n) :
    k * (n - k) + k * Nat.log 2 (k + 1) + (n - k) * Nat.log 2 (k + 1) ≤ 3 * n * k := by
  have hlog : Nat.log 2 (k + 1) ≤ k := by
    have h1 := Nat.lt_pow_self (a := 2) (n := k + 1) (by decide : 1 < 2)
    have h2 : Nat.log 2 (k + 1) < k + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1
    omega
  have h1 : k * (n - k) ≤ n * k :=
    (Nat.mul_le_mul_left k (Nat.sub_le n k)).trans_eq (Nat.mul_comm k n)
  have h2 : k * Nat.log 2 (k + 1) ≤ n * k :=
    (Nat.mul_le_mul_left k (hlog.trans (by omega : k ≤ n))).trans_eq (Nat.mul_comm k n)
  have h3 : (n - k) * Nat.log 2 (k + 1) ≤ n * k :=
    Nat.mul_le_mul (Nat.sub_le n k) hlog
  calc k * (n - k) + k * Nat.log 2 (k + 1) + (n - k) * Nat.log 2 (k + 1)
      ≤ n * k + n * k + n * k := by omega
    _ = 3 * n * k := by ring

/-- Overall loop complexity bound (`main.tex:478`):
`n.descFactorial (n - k - 1) * (n * k) ≤ n ^ (n - k + 1)` whenever `k + 1 < n`. -/
theorem total_loop_cost_le {n k : ℕ} (hkn : k + 1 < n) :
    n.descFactorial (n - k - 1) * (n * k) ≤ n ^ (n - k + 1) := by
  have h1 : n.descFactorial (n - k - 1) ≤ n ^ (n - k - 1) := Nat.descFactorial_le_pow _ _
  have h2 : n * k ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have h3 : n ^ (n - k - 1) * (n * n) = n ^ (n - k + 1) := by
    have hexp : n - k - 1 + 2 = n - k + 1 := by omega
    rw [← hexp, pow_add, pow_two]
  calc n.descFactorial (n - k - 1) * (n * k)
      ≤ n ^ (n - k - 1) * (n * n) := Nat.mul_le_mul h1 h2
    _ = n ^ (n - k + 1) := h3

/-- Dominance of `O(n^{n - k + 1})` over the `O(mn)` preprocessing cost (`main.tex:478`):
whenever `k + 1 < n` and `m ≤ n^2`, `m * n ≤ n ^ (n - k + 1)`. -/
theorem alpha_gamma_cost_le_total_loop {n m k : ℕ} (hkn : k + 1 < n) (hm : m ≤ n * n) :
    m * n ≤ n ^ (n - k + 1) := by
  have hn1 : 1 ≤ n := by omega
  have h3 : 3 ≤ n - k + 1 := by omega
  calc m * n ≤ (n * n) * n := Nat.mul_le_mul_right n hm
    _ = n ^ 3 := by ring
    _ ≤ n ^ (n - k + 1) := Nat.pow_le_pow_right hn1 h3

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Affirmative joint-hypothesis witness on `pathGraph 5` with `k = 2` (`⌊(5 - 1)/2⌋ = 2 < 4`):
all hypotheses of Lemma 3.1, Theorem 3.2, Corollary 3.3, Proposition 4.1, and Algorithm 1 hold
simultaneously, and `highBandwidthRecognition` returns a layout of bandwidth at most `2`. -/
theorem witness_pathGraph_five_affirmative :
    (Fintype.card (Fin 5) - 1) / 2 ≤ 2 ∧
    2 + 1 < Fintype.card (Fin 5) ∧
    graphBandwidth (pathGraph 5) ≤ 2 ∧
    ∃ π : Layout (Fin 5),
      highBandwidthRecognition (pathGraph 5) 2 (by simp) = some π ∧
      layoutBandwidth (pathGraph 5) π ≤ 2 := by
  have hbw : graphBandwidth (pathGraph 5) ≤ 2 := by
    rw [graphBandwidth_le_iff_exists_layout]
    refine ⟨Equiv.refl (Fin 5), layoutBandwidth_le_iff.mpr fun u v huv ↦ ?_⟩
    rw [pathGraph_adj] at huv
    change Nat.dist u.val v.val ≤ 2
    simp only [Nat.dist]
    omega
  refine ⟨by decide, by decide, hbw,
    highBandwidthRecognition_complete (G := pathGraph 5) (k := 2) (by decide) (by decide) hbw⟩

/-- Negative joint-hypothesis witness on the complete graph `K_5` (`⊤ : SimpleGraph (Fin 5)`)
with `k = 3` (`⌊(5 - 1)/2⌋ = 2 ≤ 3 < 4`): `β(K_5) = 4 > 3`, and `highBandwidthRecognition`
returns `none`. -/
theorem witness_completeGraph_five_negative :
    (Fintype.card (Fin 5) - 1) / 2 ≤ 3 ∧
    3 + 1 < Fintype.card (Fin 5) ∧
    3 < graphBandwidth (⊤ : SimpleGraph (Fin 5)) ∧
    highBandwidthRecognition (⊤ : SimpleGraph (Fin 5)) 3 (by simp) = none := by
  have hgt : 3 < graphBandwidth (⊤ : SimpleGraph (Fin 5)) := by
    by_contra hle
    have hbw : graphBandwidth (⊤ : SimpleGraph (Fin 5)) ≤ 3 := not_lt.mp hle
    obtain ⟨π, hπ⟩ := graphBandwidth_le_iff_exists_layout.mp hbw
    let p0 : Fin (Fintype.card (Fin 5)) := ⟨0, by decide⟩
    let p4 : Fin (Fintype.card (Fin 5)) := ⟨4, by decide⟩
    have h04 : (⊤ : SimpleGraph (Fin 5)).Adj (π.symm p0) (π.symm p4) := by
      rw [SimpleGraph.top_adj]
      intro heq
      have hval := congrArg Fin.val (π.symm.injective heq)
      simp [p0, p4] at hval
    have hd := layoutBandwidth_le_iff.mp hπ _ _ h04
    simp only [Equiv.apply_symm_apply, Nat.dist, p0, p4] at hd
    omega
  refine ⟨by decide, by decide, hgt,
    (highBandwidthRecognition_eq_none_iff (G := (⊤ : SimpleGraph (Fin 5))) (k := 3)
      (by decide) (by decide)).mpr hgt⟩

end Papers.arxiv_2602_01755
