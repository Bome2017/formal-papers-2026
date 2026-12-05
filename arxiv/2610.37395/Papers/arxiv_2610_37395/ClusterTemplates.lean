module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37395.Defs

/-!
# Canonical 4-Cell Connected Cluster Templates on `Fin 6`

Defines the seed cell, minimal-transition cell, five neighbor groups `G11`, `G21`, `G22`, `G3`,
and the 60 canonical 4-cell connected (4-cc) cluster templates on `Fin 6`, together with the
proof that every template is a 4-cc cluster and the exhaustive verification that any location
permutation matching the cluster chromatic code of one template to another yields a non-disjoint
pair, following Weining Zhu, *"Code uniqueness of 4-cell connected disjoint clusters in spatial
chromatic model"* (`arXiv:2610.37395v1`).

## Main declarations

- `seedCell6`, `minTransCell6`, `g11Cell`, `g21Cell`, `g22Cell`, `g3Cell`:
  the seed cell, minimal-transition cell, and neighbor groups of Fig. 3(a) on `Fin 6`.
- `canonicalCluster60`, `canonicalCluster60_isMCCCluster`:
  the 60 canonical 4-cc cluster templates of Fig. 3(b) and proof that each is a 4-cc cluster.
- `canonicalCluster60_code_eq_not_disjoint`:
  exhaustive verification that any location permutation matching the cluster chromatic code of
  one canonical 4-cc template to another produces a non-disjoint pair.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Neighbor groups `G0`--`G3` and the 60 generated 4-cc cluster templates (Section 3.1,
    lines 269--335, Fig. 3):
    `seedCell6`, `minTransCell6`, `g11Cell`, `g21Cell`, `g22Cell`, `g3Cell`,
    `canonicalCluster60`, `canonicalCluster60_isMCCCluster`.
  - Equal base and location-permuted cluster codes imply non-disjointness (Section 3.2, Case (3),
    lines 406--436): `canonicalCluster60_code_eq_not_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section CanonicalCluster60

/-- The seed (original) cell `012345` on `Fin 6`. -/
def seedCell6 : Equiv.Perm (Fin 6) := 1

/-- Unfolding lemma for `seedCell6`. -/
lemma seedCell6_def : seedCell6 = (1 : Equiv.Perm (Fin 6)) := rfl

/-- The minimal-transition cell `102345` obtained from `seedCell6` via `TE(0, 1)` (group `G10`). -/
def minTransCell6 : Equiv.Perm (Fin 6) := valueTransition seedCell6 0 1

/-- Unfolding lemma for `minTransCell6`. -/
lemma minTransCell6_def : minTransCell6 = valueTransition seedCell6 0 1 := rfl

/-- The four cells in neighbor group `G11`, adjacent to `seedCell6` via `TE(k + 1, k + 2)`. -/
def g11Cell (k : Fin 4) : Equiv.Perm (Fin 6) :=
  valueTransition seedCell6 ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩

/-- Unfolding lemma for `g11Cell`. -/
lemma g11Cell_def (k : Fin 4) :
    g11Cell k = valueTransition seedCell6 ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ :=
  rfl

/-- The four cells in neighbor group `G21`, adjacent to `minTransCell6` via `TE(k + 1, k + 2)`. -/
def g21Cell (k : Fin 4) : Equiv.Perm (Fin 6) :=
  valueTransition minTransCell6 ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩

/-- Unfolding lemma for `g21Cell`. -/
lemma g21Cell_def (k : Fin 4) :
    g21Cell k = valueTransition minTransCell6 ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ :=
  rfl

/-- Index in `Fin 5` of the `j`-th adjacent value swap distinct from `TE(k + 1, k + 2)` in `G22`. -/
def g22SwapIdx (k j : Fin 4) : Fin 5 :=
  ((List.finRange 5).erase ⟨k.val + 1, by omega⟩)[j.val]'(by
    have hmem : (⟨k.val + 1, by omega⟩ : Fin 5) ∈ List.finRange 5 := List.mem_finRange _
    rw [List.length_erase_of_mem hmem, List.length_finRange]
    exact j.isLt)

/-- Index in `Fin 5` of the `j`-th adjacent value swap distinct from `TE(k + 1, k + 2)` in `G3`. -/
def g3SwapIdx (k j : Fin 4) : Fin 5 :=
  if k = 0 then
    match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 2
  else
    g22SwapIdx k j

/-- The 16 cells in neighbor group `G22`, adjacent to `g11Cell k` via a swap distinct from
`TE(k + 1, k + 2)`. -/
def g22Cell (k j : Fin 4) : Equiv.Perm (Fin 6) :=
  let r := g22SwapIdx k j
  valueTransition (g11Cell k) r.castSucc r.succ

/-- Unfolding lemma for `g22Cell`. -/
lemma g22Cell_def (k j : Fin 4) :
    g22Cell k j =
      let r := g22SwapIdx k j
      valueTransition (g11Cell k) r.castSucc r.succ :=
  rfl

/-- The 16 cells in neighbor group `G3`, adjacent to `g21Cell k` via a swap distinct from
`TE(k + 1, k + 2)`. -/
def g3Cell (k j : Fin 4) : Equiv.Perm (Fin 6) :=
  let r := g3SwapIdx k j
  valueTransition (g21Cell k) r.castSucc r.succ

/-- Unfolding lemma for `g3Cell`. -/
lemma g3Cell_def (k j : Fin 4) :
    g3Cell k j =
      let r := g3SwapIdx k j
      valueTransition (g21Cell k) r.castSucc r.succ :=
  rfl

/-- Enumeration of the six strictly ordered pairs `(k₁, k₂)` with `k₁ < k₂` in `Fin 4`. -/
def pair6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- The 60 canonical 4-cc cluster templates generated from `seedCell6` on `Fin 6`:
- `0..15`: `(G21, G3)`
- `16..31`: `(G11, G22)`
- `32..37`: `(G11, G11)`
- `38..43`: `(G21, G21)`
- `44..59`: `(G11, G21)`. -/
def canonicalCluster60 (idx : Fin 60) : Finset (Equiv.Perm (Fin 6)) :=
  if h1 : idx.val < 16 then
    let k : Fin 4 := ⟨idx.val / 4, by omega⟩
    let j : Fin 4 := ⟨idx.val % 4, by omega⟩
    {seedCell6, minTransCell6, g21Cell k, g3Cell k j}
  else if h2 : idx.val < 32 then
    let m := idx.val - 16
    let k : Fin 4 := ⟨m / 4, by omega⟩
    let j : Fin 4 := ⟨m % 4, by omega⟩
    {seedCell6, minTransCell6, g11Cell k, g22Cell k j}
  else if h3 : idx.val < 38 then
    let p : Fin 6 := ⟨idx.val - 32, by omega⟩
    let q := pair6 p
    {seedCell6, minTransCell6, g11Cell q.1, g11Cell q.2}
  else if h4 : idx.val < 44 then
    let p : Fin 6 := ⟨idx.val - 38, by omega⟩
    let q := pair6 p
    {seedCell6, minTransCell6, g21Cell q.1, g21Cell q.2}
  else
    let m := idx.val - 44
    let k₁ : Fin 4 := ⟨m / 4, by omega⟩
    let k₂ : Fin 4 := ⟨m % 4, by omega⟩
    {seedCell6, minTransCell6, g11Cell k₁, g21Cell k₂}

/-- Unfolding lemma for `canonicalCluster60`. -/
lemma canonicalCluster60_def (idx : Fin 60) :
    canonicalCluster60 idx =
      if h1 : idx.val < 16 then
        let k : Fin 4 := ⟨idx.val / 4, by omega⟩
        let j : Fin 4 := ⟨idx.val % 4, by omega⟩
        {seedCell6, minTransCell6, g21Cell k, g3Cell k j}
      else if h2 : idx.val < 32 then
        let m := idx.val - 16
        let k : Fin 4 := ⟨m / 4, by omega⟩
        let j : Fin 4 := ⟨m % 4, by omega⟩
        {seedCell6, minTransCell6, g11Cell k, g22Cell k j}
      else if h3 : idx.val < 38 then
        let p : Fin 6 := ⟨idx.val - 32, by omega⟩
        let q := pair6 p
        {seedCell6, minTransCell6, g11Cell q.1, g11Cell q.2}
      else if h4 : idx.val < 44 then
        let p : Fin 6 := ⟨idx.val - 38, by omega⟩
        let q := pair6 p
        {seedCell6, minTransCell6, g21Cell q.1, g21Cell q.2}
      else
        let m := idx.val - 44
        let k₁ : Fin 4 := ⟨m / 4, by omega⟩
        let k₂ : Fin 4 := ⟨m % 4, by omega⟩
        {seedCell6, minTransCell6, g11Cell k₁, g21Cell k₂} :=
  rfl

/-- List representation of `canonicalCluster60 idx` for fast kernel decidability. -/
def canonicalCluster60List (idx : Fin 60) : List (Equiv.Perm (Fin 6)) :=
  if h1 : idx.val < 16 then
    let k : Fin 4 := ⟨idx.val / 4, by omega⟩
    let j : Fin 4 := ⟨idx.val % 4, by omega⟩
    [seedCell6, minTransCell6, g21Cell k, g3Cell k j]
  else if h2 : idx.val < 32 then
    let m := idx.val - 16
    let k : Fin 4 := ⟨m / 4, by omega⟩
    let j : Fin 4 := ⟨m % 4, by omega⟩
    [seedCell6, minTransCell6, g11Cell k, g22Cell k j]
  else if h3 : idx.val < 38 then
    let p : Fin 6 := ⟨idx.val - 32, by omega⟩
    let q := pair6 p
    [seedCell6, minTransCell6, g11Cell q.1, g11Cell q.2]
  else if h4 : idx.val < 44 then
    let p : Fin 6 := ⟨idx.val - 38, by omega⟩
    let q := pair6 p
    [seedCell6, minTransCell6, g21Cell q.1, g21Cell q.2]
  else
    let m := idx.val - 44
    let k₁ : Fin 4 := ⟨m / 4, by omega⟩
    let k₂ : Fin 4 := ⟨m % 4, by omega⟩
    [seedCell6, minTransCell6, g11Cell k₁, g21Cell k₂]

/-- Unfolding lemma for `canonicalCluster60List`. -/
lemma canonicalCluster60List_def (idx : Fin 60) :
    canonicalCluster60List idx =
      if h1 : idx.val < 16 then
        let k : Fin 4 := ⟨idx.val / 4, by omega⟩
        let j : Fin 4 := ⟨idx.val % 4, by omega⟩
        [seedCell6, minTransCell6, g21Cell k, g3Cell k j]
      else if h2 : idx.val < 32 then
        let m := idx.val - 16
        let k : Fin 4 := ⟨m / 4, by omega⟩
        let j : Fin 4 := ⟨m % 4, by omega⟩
        [seedCell6, minTransCell6, g11Cell k, g22Cell k j]
      else if h3 : idx.val < 38 then
        let p : Fin 6 := ⟨idx.val - 32, by omega⟩
        let q := pair6 p
        [seedCell6, minTransCell6, g11Cell q.1, g11Cell q.2]
      else if h4 : idx.val < 44 then
        let p : Fin 6 := ⟨idx.val - 38, by omega⟩
        let q := pair6 p
        [seedCell6, minTransCell6, g21Cell q.1, g21Cell q.2]
      else
        let m := idx.val - 44
        let k₁ : Fin 4 := ⟨m / 4, by omega⟩
        let k₂ : Fin 4 := ⟨m % 4, by omega⟩
        [seedCell6, minTransCell6, g11Cell k₁, g21Cell k₂] :=
  rfl

/-- Flat list of values of a permutation on `Fin 6` for fast kernel equality checks. -/
def permToList6 (c : Equiv.Perm (Fin 6)) : List (Fin 6) :=
  (List.finRange 6).map c

/-- `permToList6` is injective. -/
lemma permToList6_injective : Function.Injective permToList6 := by
  intro c₁ c₂ h
  ext k
  have hk := congrArg (fun l : List (Fin 6) ↦ l[k.val]!) h
  simp only [permToList6, getElem!_pos, List.length_map, List.length_finRange, k.isLt,
    List.getElem_map, List.getElem_finRange] at hk
  exact congrArg Fin.val hk

private lemma card_four_of_nodup_permToList6 {c₀ c₁ c₂ c₃ : Equiv.Perm (Fin 6)}
    (h : ([c₀, c₁, c₂, c₃].map permToList6).Nodup) :
    ({c₀, c₁, c₂, c₃} : Finset (Equiv.Perm (Fin 6))).card = 4 := by
  have hnodup : [c₀, c₁, c₂, c₃].Nodup := h.of_map permToList6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private def scmAdj6B (c₁ c₂ : Equiv.Perm (Fin 6)) : Bool :=
  (List.finRange 5).any fun r : Fin 5 ↦
    decide (permToList6 c₂ = permToList6 (valueTransition c₁ r.castSucc r.succ))

private lemma scmAdj_of_scmAdj6B {c₁ c₂ : Equiv.Perm (Fin 6)} (h : scmAdj6B c₁ c₂ = true) :
    scmAdj c₁ c₂ := by
  simp only [scmAdj6B, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at h
  rcases h with ⟨r, hr⟩
  exact ⟨r.val, by omega, permToList6_injective hr⟩

private def isCanonical4CCCheck (idx : Fin 60) : Bool :=
  decide ((canonicalCluster60List idx).map permToList6).Nodup &&
    if h1 : idx.val < 16 then
      let k : Fin 4 := ⟨idx.val / 4, by omega⟩
      let j : Fin 4 := ⟨idx.val % 4, by omega⟩
      scmAdj6B seedCell6 minTransCell6 &&
        scmAdj6B minTransCell6 (g21Cell k) &&
        scmAdj6B (g21Cell k) (g3Cell k j)
    else if h2 : idx.val < 32 then
      let m := idx.val - 16
      let k : Fin 4 := ⟨m / 4, by omega⟩
      let j : Fin 4 := ⟨m % 4, by omega⟩
      scmAdj6B minTransCell6 seedCell6 &&
        scmAdj6B seedCell6 (g11Cell k) &&
        scmAdj6B (g11Cell k) (g22Cell k j)
    else if h3 : idx.val < 38 then
      let p : Fin 6 := ⟨idx.val - 32, by omega⟩
      let q := pair6 p
      scmAdj6B minTransCell6 seedCell6 &&
        scmAdj6B seedCell6 (g11Cell q.1) &&
        scmAdj6B seedCell6 (g11Cell q.2)
    else if h4 : idx.val < 44 then
      let p : Fin 6 := ⟨idx.val - 38, by omega⟩
      let q := pair6 p
      scmAdj6B (g21Cell q.1) minTransCell6 &&
        scmAdj6B minTransCell6 seedCell6 &&
        scmAdj6B minTransCell6 (g21Cell q.2)
    else
      let m := idx.val - 44
      let k₁ : Fin 4 := ⟨m / 4, by omega⟩
      let k₂ : Fin 4 := ⟨m % 4, by omega⟩
      scmAdj6B (g11Cell k₁) seedCell6 &&
        scmAdj6B seedCell6 minTransCell6 &&
        scmAdj6B minTransCell6 (g21Cell k₂)

private lemma all_isCanonical4CCCheck :
    (List.finRange 60).all isCanonical4CCCheck = true := by
  decide

private lemma isMCCCluster_of_star4 {n : ℕ} {c₀ c₁ c₂ c₃ : Equiv.Perm (Fin n)}
    (hcard : ({c₀, c₁, c₂, c₃} : Finset (Equiv.Perm (Fin n))).card = 4)
    (h10 : scmAdj c₁ c₀) (h02 : scmAdj c₀ c₂) (h03 : scmAdj c₀ c₃) :
    IsMCCCluster 4 ({c₀, c₁, c₂, c₃} : Finset (Equiv.Perm (Fin n))) := by
  refine ⟨hcard, ?_⟩
  let z : Finset (Equiv.Perm (Fin n)) := {c₀, c₁, c₂, c₃}
  let G := (scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))
  let v₀ : (z : Set (Equiv.Perm (Fin n))) := ⟨c₀, by simp [z]⟩
  have hr0 : ∀ x : (z : Set (Equiv.Perm (Fin n))), G.Reachable v₀ x := by
    rintro ⟨x, hx⟩
    simp only [z, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl v₀
    · exact (SimpleGraph.Adj.reachable h10).symm
    · exact SimpleGraph.Adj.reachable h02
    · exact SimpleGraph.Adj.reachable h03
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- Every one of the 60 canonical templates in `canonicalCluster60` is a 4-cc cluster on `Fin 6`. -/
theorem canonicalCluster60_isMCCCluster (idx : Fin 60) :
    IsMCCCluster 4 (canonicalCluster60 idx) := by
  have hall := List.all_eq_true.mp all_isCanonical4CCCheck idx (List.mem_finRange idx)
  simp only [isCanonical4CCCheck, Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨hnodup, hadj⟩
  rw [canonicalCluster60_def]
  simp only [canonicalCluster60List] at hnodup
  split_ifs at hnodup hadj ⊢ with h1 h2 h3 h4
  · simp only [Bool.and_eq_true] at hadj
    exact isMCCCluster_of_chain4 (card_four_of_nodup_permToList6 hnodup)
      (scmAdj_of_scmAdj6B hadj.1.1) (scmAdj_of_scmAdj6B hadj.1.2) (scmAdj_of_scmAdj6B hadj.2)
  · simp only [Bool.and_eq_true] at hadj
    have hcard := card_four_of_nodup_permToList6 hnodup
    have hset :
        ({seedCell6, minTransCell6, g11Cell ⟨(idx.val - 16) / 4, by omega⟩,
          g22Cell ⟨(idx.val - 16) / 4, by omega⟩ ⟨(idx.val - 16) % 4, by omega⟩} :
          Finset (Equiv.Perm (Fin 6))) =
        {minTransCell6, seedCell6, g11Cell ⟨(idx.val - 16) / 4, by omega⟩,
          g22Cell ⟨(idx.val - 16) / 4, by omega⟩ ⟨(idx.val - 16) % 4, by omega⟩} := by
      ext c; simp [or_left_comm]
    rw [hset] at hcard ⊢
    exact isMCCCluster_of_chain4 hcard (scmAdj_of_scmAdj6B hadj.1.1)
      (scmAdj_of_scmAdj6B hadj.1.2) (scmAdj_of_scmAdj6B hadj.2)
  · simp only [Bool.and_eq_true] at hadj
    exact isMCCCluster_of_star4 (card_four_of_nodup_permToList6 hnodup)
      (scmAdj_of_scmAdj6B hadj.1.1) (scmAdj_of_scmAdj6B hadj.1.2) (scmAdj_of_scmAdj6B hadj.2)
  · simp only [Bool.and_eq_true] at hadj
    have hcard := card_four_of_nodup_permToList6 hnodup
    have hset :
        ({seedCell6, minTransCell6,
          g21Cell (pair6 ⟨idx.val - 38, by omega⟩).1,
          g21Cell (pair6 ⟨idx.val - 38, by omega⟩).2} : Finset (Equiv.Perm (Fin 6))) =
        {minTransCell6,
          g21Cell (pair6 ⟨idx.val - 38, by omega⟩).1,
          seedCell6,
          g21Cell (pair6 ⟨idx.val - 38, by omega⟩).2} := by
      ext c; simp [or_left_comm]
    rw [hset] at hcard ⊢
    exact isMCCCluster_of_star4 hcard (scmAdj_of_scmAdj6B hadj.1.1)
      (scmAdj_of_scmAdj6B hadj.1.2) (scmAdj_of_scmAdj6B hadj.2)
  · simp only [Bool.and_eq_true] at hadj
    have hcard := card_four_of_nodup_permToList6 hnodup
    have hset :
        ({seedCell6, minTransCell6, g11Cell ⟨(idx.val - 44) / 4, by omega⟩,
          g21Cell ⟨(idx.val - 44) % 4, by omega⟩} : Finset (Equiv.Perm (Fin 6))) =
        {g11Cell ⟨(idx.val - 44) / 4, by omega⟩, seedCell6, minTransCell6,
          g21Cell ⟨(idx.val - 44) % 4, by omega⟩} := by
      ext c; simp [or_left_comm]
    rw [hset] at hcard ⊢
    exact isMCCCluster_of_chain4 hcard (scmAdj_of_scmAdj6B hadj.1.1)
      (scmAdj_of_scmAdj6B hadj.1.2) (scmAdj_of_scmAdj6B hadj.2)

/-- Every strictly ordered pair `k₁ < k₂` in `Fin 4` is enumerated by `pair6`. -/
lemma exists_pair6_of_lt {k₁ k₂ : Fin 4} (hlt : k₁ < k₂) :
    ∃ p : Fin 6, pair6 p = (k₁, k₂) := by
  have h : ∀ a b : Fin 4, a < b → ∃ p : Fin 6, pair6 p = (a, b) := by decide
  exact h k₁ k₂ hlt

/-- Every swap index `r ≠ k + 1` in `Fin 5` appears as `g22SwapIdx k j` for some `j : Fin 4`. -/
lemma exists_g22SwapIdx (k : Fin 4) (r : Fin 5) (hne : r ≠ ⟨k.val + 1, by omega⟩) :
    ∃ j : Fin 4, g22SwapIdx k j = r := by
  have h : ∀ (k : Fin 4) (r : Fin 5),
      r ≠ ⟨k.val + 1, by omega⟩ → ∃ j : Fin 4, g22SwapIdx k j = r := by
    decide
  exact h k r hne

/-- Every swap index `r ≠ k + 1` in `Fin 5` appears as `g3SwapIdx k j` for some `j : Fin 4`. -/
lemma exists_g3SwapIdx (k : Fin 4) (r : Fin 5) (hne : r ≠ ⟨k.val + 1, by omega⟩) :
    ∃ j : Fin 4, g3SwapIdx k j = r := by
  have h : ∀ (k : Fin 4) (r : Fin 5),
      r ≠ ⟨k.val + 1, by omega⟩ → ∃ j : Fin 4, g3SwapIdx k j = r := by
    decide
  exact h k r hne

end CanonicalCluster60

section Case3Disjointness

private def codeList6 (idx : Fin 60) : List ℕ :=
  (List.finRange 6).map fun k : Fin 6 ↦
    ((canonicalCluster60List idx).map fun c ↦ (c k : ℕ)).sum

private lemma codeList6_getElem (idx : Fin 60) (k : Fin 6) :
    (codeList6 idx)[k.val]'(by simp [codeList6]) = clusterCode (canonicalCluster60 idx) k := by
  have hall := List.all_eq_true.mp all_isCanonical4CCCheck idx (List.mem_finRange idx)
  simp only [isCanonical4CCCheck, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hnodup : (canonicalCluster60List idx).Nodup := hall.1.of_map permToList6
  have htoFinset : (canonicalCluster60List idx).toFinset = canonicalCluster60 idx := by
    rw [canonicalCluster60_def]
    simp only [canonicalCluster60List]
    split_ifs <;> ext c <;> simp [or_left_comm]
  rw [← htoFinset, clusterCode_def, List.sum_toFinset _ hnodup]
  simp [codeList6]

private def searchPermLists (ci cj : List ℕ) :
    List (Fin 6) → List (Fin 6) → List (List (Fin 6))
  | [], acc => [acc.reverse]
  | k :: ks, acc =>
      ((List.finRange 6).filter fun x ↦
        x ∉ acc && decide (ci[x.val]! = cj[k.val]!)).flatMap fun x ↦
        searchPermLists ci cj ks (x :: acc)

private lemma map_mem_searchPermLists {ci cj : List ℕ}
    (hci : ci.length = 6) (hcj : cj.length = 6) {σ : Equiv.Perm (Fin 6)}
    (h : ∀ k : Fin 6, ci[(σ k).val]'(by omega) = cj[k.val]'(by omega)) :
    ∀ (ks acc : List (Fin 6)), ks.Nodup → (∀ k ∈ ks, σ k ∉ acc) →
      acc.reverse ++ ks.map σ ∈ searchPermLists ci cj ks acc
  | [], acc, _, _ => by simp [searchPermLists]
  | k :: ks, acc, hnodup, hdisj => by
      simp only [searchPermLists, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      have hget : ci[(σ k).val]! = cj[k.val]! := by
        rw [getElem!_pos ci (σ k).val (by omega), getElem!_pos cj k.val (by omega)]
        exact h k
      refine ⟨σ k, ⟨hdisj k (by simp), hget⟩, ?_⟩
      have hnodup' : ks.Nodup := (List.nodup_cons.mp hnodup).2
      have hk_not_mem : k ∉ ks := (List.nodup_cons.mp hnodup).1
      have hdisj' : ∀ k' ∈ ks, σ k' ∉ σ k :: acc := by
        intro k' hk'
        simp only [List.mem_cons, not_or]
        refine ⟨fun heq ↦ hk_not_mem (σ.injective heq ▸ hk'), hdisj k' (by simp [hk'])⟩
      have ih := map_mem_searchPermLists hci hcj h ks (σ k :: acc) hnodup' hdisj'
      simpa [List.reverse_cons, List.append_assoc] using ih

private lemma fin6_mem_of_length_nodup {l : List (Fin 6)} (hlen : l.length = 6) (hnodup : l.Nodup)
    (y : Fin 6) : y ∈ l := by
  have hsub : l.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have heq : l.toFinset = Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub (by simp [List.toFinset_card_of_nodup hnodup, hlen])
  exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ y)

private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (k : ℕ) (hk : k < l.length) : l.idxOf l[k] = k := by
  have hlt : l.idxOf l[k] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
  exact (List.Nodup.getElem_inj_iff hl).mp (List.getElem_idxOf hlt)

private def permOfList6 (l : List (Fin 6)) : Equiv.Perm (Fin 6) :=
  if h : l.length = 6 ∧ l.Nodup then
    { toFun := fun k ↦ l[k.val]'(by omega)
      invFun := fun y ↦
        ⟨l.idxOf y, lt_of_lt_of_le
          (List.idxOf_lt_length_iff.mpr (fin6_mem_of_length_nodup h.1 h.2 y)) (by omega)⟩
      left_inv := fun k ↦ by
        ext
        exact nodup_idxOf_getElem h.2 k.val (by omega)
      right_inv := fun y ↦
        List.getElem_idxOf
          (List.idxOf_lt_length_iff.mpr (fin6_mem_of_length_nodup h.1 h.2 y)) }
  else 1

private lemma permOfList6_map_finRange (σ : Equiv.Perm (Fin 6)) :
    permOfList6 ((List.finRange 6).map σ) = σ := by
  have hlen : ((List.finRange 6).map σ).length = 6 := by simp
  have hnodup : ((List.finRange 6).map σ).Nodup := (List.nodup_finRange 6).map σ.injective
  ext k
  simp [permOfList6, hlen, hnodup]

private def findMatchingPerms (i j : Fin 60) : List (Equiv.Perm (Fin 6)) :=
  (searchPermLists (codeList6 i) (codeList6 j) (List.finRange 6) []).map permOfList6

private lemma mem_findMatchingPerms_of_code_eq {i j : Fin 60} {σ : Equiv.Perm (Fin 6)}
    (hcode : clusterCode ((canonicalCluster60 i).map (Equiv.mulRight σ).toEmbedding) =
      clusterCode (canonicalCluster60 j)) :
    σ ∈ findMatchingPerms i j := by
  have hpoint : ∀ k : Fin 6,
      (codeList6 i)[(σ k).val]'(by simp [codeList6]) =
        (codeList6 j)[k.val]'(by simp [codeList6]) := by
    intro k
    rw [codeList6_getElem i (σ k), codeList6_getElem j k, ← clusterCode_mul_right]
    exact congrFun hcode k
  have hmem := map_mem_searchPermLists (by simp [codeList6]) (by simp [codeList6]) hpoint
    (List.finRange 6) [] (List.nodup_finRange 6) (by simp)
  simp only [List.reverse_nil, List.nil_append] at hmem
  simp only [findMatchingPerms, List.mem_map]
  exact ⟨(List.finRange 6).map σ, hmem, permOfList6_map_finRange σ⟩

private def notDisjoint6B (i j : Fin 60) (σ : Equiv.Perm (Fin 6)) : Bool :=
  let li := (canonicalCluster60List i).map fun c ↦ permToList6 (c * σ)
  let lj := (canonicalCluster60List j).map permToList6
  li.any fun x ↦ lj.contains x

private lemma notDisjoint_of_notDisjoint6B {i j : Fin 60} {σ : Equiv.Perm (Fin 6)}
    (h : notDisjoint6B i j σ = true) :
    ¬ Disjoint ((canonicalCluster60 i).map (Equiv.mulRight σ).toEmbedding)
      (canonicalCluster60 j) := by
  simp only [notDisjoint6B, List.any_eq_true, List.mem_map, List.contains_iff_mem,
    exists_exists_and_eq_and] at h
  rcases h with ⟨c₁, hc₁, c₂, hc₂, heq⟩
  have hc_eq : c₁ * σ = c₂ := permToList6_injective heq.symm
  have hmem₁ : c₁ ∈ canonicalCluster60 i := by
    rw [canonicalCluster60_def]
    simp only [canonicalCluster60List] at hc₁
    split_ifs at hc₁ ⊢ <;> simp_all
  have hmem₂ : c₂ ∈ canonicalCluster60 j := by
    rw [canonicalCluster60_def]
    simp only [canonicalCluster60List] at hc₂
    split_ifs at hc₂ ⊢ <;> simp_all
  rw [Finset.not_disjoint_iff]
  refine ⟨c₂, ?_, hmem₂⟩
  rw [← hc_eq]
  exact Finset.mem_map.mpr ⟨c₁, hmem₁, rfl⟩

private def allMatchingNotDisjointB : Bool :=
  (List.finRange 60).all fun i ↦
    (List.finRange 60).all fun j ↦
      (findMatchingPerms i j).all fun σ ↦ notDisjoint6B i j σ

private lemma allMatchingNotDisjointB_eq_true : allMatchingNotDisjointB = true := by
  decide

/-- Exhaustive Case (3) verification on `Fin 6`: whenever a location permutation `σ` matches the
chromatic code of canonical cluster `i` to that of canonical cluster `j`, the permuted cluster
and cluster `j` must share at least one cell. -/
theorem canonicalCluster60_code_eq_not_disjoint (i j : Fin 60) (σ : Equiv.Perm (Fin 6))
    (hcode : clusterCode ((canonicalCluster60 i).map (Equiv.mulRight σ).toEmbedding) =
      clusterCode (canonicalCluster60 j)) :
    ¬ Disjoint ((canonicalCluster60 i).map (Equiv.mulRight σ).toEmbedding)
      (canonicalCluster60 j) := by
  have hi := List.all_eq_true.mp allMatchingNotDisjointB_eq_true i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  have hσ := List.all_eq_true.mp hj σ (mem_findMatchingPerms_of_code_eq hcode)
  exact notDisjoint_of_notDisjoint6B hσ

end Case3Disjointness

end Papers.arxiv_2610_37395
