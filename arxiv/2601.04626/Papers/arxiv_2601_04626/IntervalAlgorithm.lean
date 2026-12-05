module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_04626.BoothJohnson
public import Papers.arxiv_2601_04626.Geometry
public import Papers.arxiv_2601_04626.Preprocessing
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: $O(n)$-Time Minimum Dominating Set Algorithm for Interval Graphs

This module formalizes Section 4 of Biedl and Gokhale (`arXiv:2601.04626`, `main.tex:755-872`),
including:

1. **Path-preserving distinct-top preprocessing (`lem_path_distinct_top`, `main.tex:770-774`)**:
   any path-host RDV representation `(T, t, b)` of an interval graph can be converted into a
   path-host RDV representation `(T', t', b')` with distinct top nodes
   (`Function.Injective R'.top`) and size `|T'| ≤ |T| + |V|`.
2. **Literal Algorithm 2 counterexample on $P_3$**
   (`alg2Literal`, `alg2_literal_not_minimum_on_P3`):
   Algorithm 2 (`alg:greedyInterval`, `main.tex:858-867`) as literally written marks only
   `j = i .. q - 1` dominated in line 863, leaving `z_q` undominated until line 865 at iteration
   `q` — after line 858 has already fired a second time on `z_q`. On the 3-vertex path $P_3$ with
   distinct top nodes (`z_0 = [2, 2]`, `z_1 = [1, 2]`, `z_2 = [0, 1]`), literal Algorithm 2 returns
   `{z_1, z_2}` of size `2 > 1 = γ(P_3)`.
3. **Repaired Algorithm 2 and $O(n)$-time theorem (`intervalDomSetTime`,
   `interval_domset_linear_time`, `main.tex:837-840`)**:
   changing line 863 from `j = i to q - 1` to `j = i to q` (matching the prose at
   `main.tex:798, 806`) yields an exact `TimeM ℕ` algorithm using only an unsorted active set
   (no priority search tree or ray shooting), proved to match `boothJohnsonDomSet`
   (`IsMinDominatingSet`) in `≤ 15 * n + |T| + 1` steps — hence $O(n)$ when $|T| = O(n)$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.Algorithms.Lean

/-! ### 1. Path-Preserving Distinct-Top Preprocessing (`main.tex:770-774`) -/

section PathPreprocess

variable {V W : Type*} {G : SimpleGraph V}

/-- Parent function of the canonical rooted path `0 → 1 → ... → m` on `Fin (m + 1)`. -/
def pathParent (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨i.val - 1, by omega⟩

/-- The canonical path graph `SimpleGraph.parentGraph (pathParent m)` on `Fin (m + 1)` is a tree. -/
theorem isTree_pathGraph (m : ℕ) : (SimpleGraph.parentGraph (pathParent m)).IsTree :=
  isTree_parentGraph_of_level (pathParent m) ⟨0, Nat.zero_lt_succ m⟩ Fin.val
    (Fin.ext (by simp [pathParent]))
    (fun x hx => by
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
      change x.val - 1 < x.val
      omega)

/-- In the canonical path graph on `Fin (m + 1)`, the parent of `i` is `pathParent m i`. -/
theorem parent_pathGraph (m : ℕ) (i : Fin (m + 1)) :
    (isTree_pathGraph m).parent ⟨0, Nat.zero_lt_succ m⟩ i = pathParent m i :=
  parent_parentGraph_of_level (level := Fin.val) (isTree_pathGraph m)
    (Fin.ext (by simp [pathParent]))
    (fun x hx => by
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
      change x.val - 1 < x.val
      omega) i

/-- In the canonical path graph on `Fin (m + 1)`, the depth of node `i` is `i.val`. -/
theorem treeDepth_pathGraph (m : ℕ) (i : Fin (m + 1)) :
    treeDepth (isTree_pathGraph m) ⟨0, Nat.zero_lt_succ m⟩ i = i.val := by
  induction hk : i.val generalizing i with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk
    rw [hi, treeDepth_root]
  | succ k ih =>
    have hne : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => by rw [h] at hk; simp at hk
    have hstep := treeDepth_parent_add_one (isTree_pathGraph m) ⟨0, Nat.zero_lt_succ m⟩ hne
    rw [parent_pathGraph] at hstep
    have hpv : (pathParent m i).val = k := by simp [pathParent, hk]
    have hih := ih (pathParent m i) hpv
    omega

/-- In the canonical path graph on `Fin (m + 1)`, `u` is an ancestor of `v` iff `u.val ≤ v.val`. -/
theorem isTreeAncestor_pathGraph_iff (m : ℕ) {u v : Fin (m + 1)} :
    IsTreeAncestor (isTree_pathGraph m) ⟨0, Nat.zero_lt_succ m⟩ u v ↔ u.val ≤ v.val := by
  constructor
  · intro huv
    have hd := treeDepth_le_of_isTreeAncestor (isTree_pathGraph m) ⟨0, Nat.zero_lt_succ m⟩ huv
    rwa [treeDepth_pathGraph, treeDepth_pathGraph] at hd
  · intro huv
    induction hk : v.val - u.val generalizing v with
    | zero =>
      have hveq : u = v := Fin.ext (by omega)
      rw [hveq]
      exact isTreeAncestor_refl (isTree_pathGraph m) _ _
    | succ d ih =>
      have hv_ne : v ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => by rw [h] at hk; simp at hk
      have hp_anc : IsTreeAncestor (isTree_pathGraph m) ⟨0, Nat.zero_lt_succ m⟩
          u (pathParent m v) := by
        apply ih
        · change u.val ≤ v.val - 1; omega
        · change v.val - 1 - u.val = d; omega
      rw [← parent_pathGraph] at hp_anc
      exact isTreeAncestor_trans (isTree_pathGraph m) _ hp_anc
        (isTreeAncestor_parent (isTree_pathGraph m) _ v)

/-- Build a path-host `RDVRep G (Fin (m + 1))` directly from interval endpoints `t, b : V → ℕ`
with `t z ≤ b z ≤ m`. -/
def pathRDVRep (G : SimpleGraph V) (m : ℕ) (t b : V → ℕ)
    (htb : ∀ z, t z ≤ b z) (hbm : ∀ z, b z ≤ m)
    (hadj : ∀ z w, G.Adj z w ↔ z ≠ w ∧ t z ≤ b w ∧ t w ≤ b z) :
    RDVRep G (Fin (m + 1)) where
  tree := SimpleGraph.parentGraph (pathParent m)
  isTree := isTree_pathGraph m
  root := ⟨0, Nat.zero_lt_succ m⟩
  top z := ⟨t z, Nat.lt_succ_of_le ((htb z).trans (hbm z))⟩
  bot z := ⟨b z, Nat.lt_succ_of_le (hbm z)⟩
  top_isAncestor_bot z := (isTreeAncestor_pathGraph_iff m).mpr (htb z)
  adj_iff z w := by
    rw [hadj z w]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨max (t z) (t w), by have := hbm z; have := hbm w; omega⟩, ?_, ?_⟩
      · rw [mem_treeDownwardPath_iff, isTreeAncestor_pathGraph_iff, isTreeAncestor_pathGraph_iff]
        exact ⟨le_max_left _ _, max_le (htb z) h2⟩
      · rw [mem_treeDownwardPath_iff, isTreeAncestor_pathGraph_iff, isTreeAncestor_pathGraph_iff]
        exact ⟨le_max_right _ _, max_le h1 (htb w)⟩
    · rintro ⟨u, huz, huw⟩
      rw [mem_treeDownwardPath_iff, isTreeAncestor_pathGraph_iff, isTreeAncestor_pathGraph_iff]
        at huz huw
      exact ⟨huz.1.trans huw.2, huw.1.trans huz.2⟩

/-- `pathRDVRep` is always a path host (`IsPathHost`). -/
theorem pathRDVRep_isPathHost (G : SimpleGraph V) (m : ℕ) (t b : V → ℕ)
    (htb : ∀ z, t z ≤ b z) (hbm : ∀ z, b z ≤ m)
    (hadj : ∀ z w, G.Adj z w ↔ z ≠ w ∧ t z ≤ b w ∧ t w ≤ b z) :
    (pathRDVRep G m t b htb hbm hadj).IsPathHost := by
  rw [RDVRep.isPathHost_iff]
  intro u c₁ c₂ hc₁ hc₂
  rw [RDVRep.isChild_iff, isTreeChild_iff] at hc₁ hc₂
  have hp1 : pathParent m c₁ = u := (parent_pathGraph m c₁).symm.trans hc₁.2
  have hp2 : pathParent m c₂ = u := (parent_pathGraph m c₂).symm.trans hc₂.2
  have hpos1 : 0 < c₁.val := Nat.pos_of_ne_zero fun h => hc₁.1 (Fin.ext h)
  have hpos2 : 0 < c₂.val := Nat.pos_of_ne_zero fun h => hc₂.1 (Fin.ext h)
  have hv1 : c₁.val - 1 = u.val := congrArg Fin.val hp1
  have hv2 : c₂.val - 1 = u.val := congrArg Fin.val hp2
  exact Fin.ext (by omega)

/-- **Path-preserving distinct-top preprocessing (`main.tex:770-774`)**:
every path-host RDV representation `(T, t, b)` of a finite interval graph `G` can be converted
into a path-host RDV representation `(T', t', b')` with distinct top nodes (`Function.Injective
R'.top`) and host-path size `|T'| ≤ |T| + |V|`. -/
theorem lem_path_distinct_top [Fintype V] [Fintype W] (R : RDVRep G W) (hpath : R.IsPathHost) :
    ∃ (m' : ℕ) (R' : RDVRep G (Fin (m' + 1))),
      R'.IsPathHost ∧ Function.Injective R'.top ∧ m' + 1 ≤ Fintype.card W + Fintype.card V := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let M := Fintype.card W
  have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨R.root⟩
  let dt : V → ℕ := fun z => R.depth (R.top z)
  let db : V → ℕ := fun z => R.depth (R.bot z)
  have hdepth_lt : ∀ u : W, R.depth u < M := fun u => by
    have hnodup := (R.isTree.isPath_pathTo R.root u).support_nodup
    have hlen := SimpleGraph.Walk.length_support (R.isTree.pathTo R.root u)
    have hle := hnodup.length_le_card
    rw [R.depth_eq, treeDepth_eq_length]
    omega
  -- Count extra subdivision nodes needed at each depth `d` (`cnt d` vertices share depth `d`).
  let cnt (d : ℕ) : ℕ := (Finset.univ.filter fun z : V => dt z = d).card
  let extra (d : ℕ) : ℕ := cnt d - 1
  let shift (d : ℕ) : ℕ := (Finset.range d).sum extra
  let start (d : ℕ) : ℕ := d + shift d
  let stop (d : ℕ) : ℕ := start d + extra d
  let rank (z : V) : ℕ := (Finset.univ.filter fun w : V => dt w = dt z ∧ eV w < eV z).card
  have hrank_lt : ∀ z : V, rank z < cnt (dt z) := fun z => by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
    · have hz : z ∈ Finset.univ.filter fun w : V => dt w = dt z := by simp
      rw [← heq] at hz; simp at hz
  have hrank_le : ∀ z : V, rank z ≤ extra (dt z) := fun z => by
    have := hrank_lt z; dsimp only [extra]; omega
  have hrank_inj : ∀ z w : V, dt z = dt w → rank z = rank w → z = w := by
    intro z w hdt hreq
    by_contra hne
    have hene : eV z ≠ eV w := fun h => hne (eV.injective h)
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · have hlt_c : rank z < rank w := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1.trans hdt, hx.2.trans hlt⟩
        · have hz : z ∈ Finset.univ.filter fun x : V => dt x = dt w ∧ eV x < eV w := by
            simp [hdt, hlt]
          rw [← heq] at hz; simp at hz
      omega
    · have hlt_c : rank w < rank z := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1.trans hdt.symm, hx.2.trans hgt⟩
        · have hw : w ∈ Finset.univ.filter fun x : V => dt x = dt z ∧ eV x < eV z := by
            simp [hdt, hgt]
          rw [← heq] at hw; simp at hw
      omega
  have hblock_step : ∀ d : ℕ, stop d + 1 = start (d + 1) := fun d => by
    have hsum : (Finset.range (d + 1)).sum extra = (Finset.range d).sum extra + extra d :=
      Finset.sum_range_succ extra d
    change d + (Finset.range d).sum extra + extra d + 1 =
      (d + 1) + (Finset.range (d + 1)).sum extra
    rw [hsum]
    omega
  have hblock_lt : ∀ d₁ d₂ : ℕ, d₁ < d₂ → stop d₁ < start d₂ := by
    intro d₁ d₂ hlt
    induction d₂ with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · have h1 := ih h
        have h2 := hblock_step k
        have h3 : start k ≤ stop k := Nat.le_add_right _ _
        omega
      · have := hblock_step d₁
        omega
  have hstop_mono : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → stop d₁ ≤ stop d₂ := by
    intro d₁ d₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h1 := hblock_lt d₁ d₂ hlt
      have h2 : start d₂ ≤ stop d₂ := Nat.le_add_right _ _
      omega
  have hsum_extra : shift M ≤ Fintype.card V := by
    have h1 : shift M ≤ (Finset.range M).sum cnt := by
      apply Finset.sum_le_sum
      intro d _
      exact Nat.sub_le (cnt d) 1
    have h2 : (Finset.range M).sum cnt = Fintype.card V := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := dt) (s := Finset.univ)
        (t := Finset.range M) (fun z _ => Finset.mem_range.mpr (hdepth_lt (R.top z)))
      simpa only [Finset.card_univ, cnt] using hcard.symm
    omega
  let t' : V → ℕ := fun z => start (dt z) + rank z
  let b' : V → ℕ := fun z => stop (db z)
  let m' : ℕ := stop (M - 1)
  have hm'_eq : m' + 1 = M + shift M := by
    have hstep := hblock_step (M - 1)
    have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
    rw [hM1] at hstep
    exact hstep
  have htb' : ∀ z, t' z ≤ b' z := fun z => by
    have hle1 : t' z ≤ stop (dt z) := Nat.add_le_add_left (hrank_le z) _
    have hle2 : stop (dt z) ≤ stop (db z) := hstop_mono _ _ (R.depth_top_le_depth_bot z)
    exact hle1.trans hle2
  have hbm' : ∀ z, b' z ≤ m' := fun z =>
    hstop_mono _ _ (Nat.le_sub_one_of_lt (hdepth_lt (R.bot z)))
  have hadj' : ∀ z w, G.Adj z w ↔ z ≠ w ∧ t' z ≤ b' w ∧ t' w ≤ b' z := by
    intro z w
    have hbase : G.Adj z w ↔ z ≠ w ∧ dt z ≤ db w ∧ dt w ≤ db z := by
      have hmem := hpath.mem_closedNeighborSet_iff_interval_inter (z := w) (w := z)
      constructor
      · intro hadj
        have hne : z ≠ w := G.ne_of_adj hadj
        have hc : z ∈ closedNeighborSet G w := mem_closedNeighborSet_iff.mpr (Or.inr hadj.symm)
        have ⟨h1, h2⟩ := hmem.mp hc
        exact ⟨hne, h2, h1⟩
      · rintro ⟨hne, h1, h2⟩
        have hc := hmem.mpr ⟨h2, h1⟩
        rcases mem_closedNeighborSet_iff.mp hc with rfl | hadj
        · exact (hne rfl).elim
        · exact hadj.symm
    rw [hbase]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(Nat.add_le_add_left (hrank_le z) _).trans (hstop_mono _ _ h1),
        (Nat.add_le_add_left (hrank_le w) _).trans (hstop_mono _ _ h2)⟩
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hgt
        have hlt := hblock_lt (db w) (dt z) (by omega)
        dsimp only [t', b'] at h1
        omega
      · by_contra hgt
        have hlt := hblock_lt (db z) (dt w) (by omega)
        dsimp only [t', b'] at h2
        omega
  let R' := pathRDVRep G m' t' b' htb' hbm' hadj'
  refine ⟨m', R', pathRDVRep_isPathHost G m' t' b' htb' hbm' hadj', ?_, ?_⟩
  · intro z w htop
    have hteq : start (dt z) + rank z = start (dt w) + rank w := congrArg Fin.val htop
    have hdt_eq : dt z = dt w := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hblock_lt (dt z) (dt w) hlt
        have h2 : start (dt z) + rank z ≤ stop (dt z) := Nat.add_le_add_left (hrank_le z) _
        omega
      · have h1 := hblock_lt (dt w) (dt z) hgt
        have h2 : start (dt w) + rank w ≤ stop (dt w) := Nat.add_le_add_left (hrank_le w) _
        omega
    have hr_eq : rank z = rank w := by
      rw [hdt_eq] at hteq
      omega
    exact hrank_inj z w hdt_eq hr_eq
  · omega

end PathPreprocess

/-! ### 2. Literal Algorithm 2 (`main.tex:852-872`) & Case-1 Counterexample on $P_3$ -/

section LiteralCounterexample

/-- Transfer prefix of `rem` with `ti ≤ bVal p` into active list `P` (literal Algorithm 2
lines 853–855). -/
def transferList {n : ℕ} (bVal : Fin n → ℕ) (ti : ℕ) : List (Fin n) → List (Fin n) →
    List (Fin n) × List (Fin n)
  | [], P => ([], P)
  | p :: rest, P =>
    if ti ≤ bVal p then transferList bVal ti rest (p :: P)
    else (p :: rest, P)

/-- Maximum index in a list of `Fin n`, defaulting to `fallback` if empty. -/
def listMaxFin {n : ℕ} (fallback : Fin n) (l : List (Fin n)) : Fin n :=
  l.foldl (fun acc x => if acc.val ≤ x.val then x else acc) fallback

/-- State of Algorithm 2 after processing a prefix of vertices:
remaining bottom-sorted list `rem`, active list `P`, chosen dominating set `D`, and boolean
domination status `dom`. -/
structure Alg2State (n : ℕ) where
  /-- Remaining vertices in the bottom-sorted list `L`. -/
  rem : List (Fin n)
  /-- Active list `P` of vertices whose interval spans `t(z_i)`. -/
  active : List (Fin n)
  /-- Chosen dominating set `D`. -/
  domSet : Finset (Fin n)
  /-- Domination status array. -/
  dom : Fin n → Bool

/-- Single iteration of **literal** Algorithm 2 (`main.tex:852-870`):
line 863 marks ONLY `j = i .. q - 1` (`j < q`), NOT `j = q`, BEFORE line 865 checks `i ∈ D`. -/
def alg2LiteralStep {n : ℕ} (tVal bVal : Fin n → ℕ) (st : Alg2State n) (i : Fin n) :
    Alg2State n :=
  let (rem', P1) := transferList bVal (tVal i) st.rem st.active
  let (D1, dom1) :=
    if st.dom i then (st.domSet, st.dom)
    else
      let q := listMaxFin i P1
      let D' := insert q st.domSet
      let dom' := fun j : Fin n => if i.val ≤ j.val ∧ j.val < q.val then true else st.dom j
      (D', dom')
  let dom2 :=
    if i ∈ D1 then fun j : Fin n => if j ∈ P1 then true else dom1 j
    else dom1
  let P2 := P1.filter (fun x => decide (x ≠ i))
  ⟨rem', P2, D1, dom2⟩

/-- Output dominating set of **literal** Algorithm 2 (`main.tex:842-872`). -/
def alg2Literal {n : ℕ} (tVal bVal : Fin n → ℕ) (botSorted : List (Fin n)) : Finset (Fin n) :=
  ((List.finRange n).foldl (alg2LiteralStep tVal bVal)
    ⟨botSorted, [], ∅, fun _ => false⟩).domSet

/-- The 3-vertex path graph $P_3$ on `Fin 3` (`0 - 1 - 2`). -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Top depth coordinates of $P_3$: `z_0 = [2, 2]`, `z_1 = [1, 2]`, `z_2 = [0, 1]` (all distinct,
strictly decreasing in bottom-up order `0, 1, 2`). -/
def p3Top : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 0

/-- Bottom depth coordinates of $P_3$: `z_0 = [2, 2]`, `z_1 = [1, 2]`, `z_2 = [0, 1]`. -/
def p3Bot : Fin 3 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 1

/-- Valid path-host RDV representation of $P_3$ with distinct top nodes on host path `0 → 1 → 2`. -/
def p3RDVRep : RDVRep p3Graph (Fin 3) :=
  pathRDVRep p3Graph 2 p3Top p3Bot
    (fun z => by fin_cases z <;> simp [p3Top, p3Bot])
    (fun z => by fin_cases z <;> simp [p3Bot])
    (fun z w => by fin_cases z <;> fin_cases w <;> simp [p3Graph, p3Top, p3Bot])

/-- `p3RDVRep` has a path host, injective top map, and bottom-up order `Equiv.refl (Fin 3)`. -/
theorem p3RDVRep_properties :
    p3RDVRep.IsPathHost ∧
    Function.Injective p3RDVRep.top ∧
    p3RDVRep.IsBottomUpOrder (Equiv.refl (Fin 3)) := by
  refine ⟨pathRDVRep_isPathHost _ _ _ _ _ _ _, ?_, ?_⟩
  · intro z w h
    have hv : p3Top z = p3Top w := congrArg Fin.val h
    fin_cases z <;> fin_cases w <;> simp_all [p3Top]
  · rw [RDVRep.isBottomUpOrder_iff]
    intro i j hij
    rw [RDVRep.depth_eq, RDVRep.depth_eq]
    change treeDepth (isTree_pathGraph 2) ⟨0, _⟩ (p3RDVRep.top j) ≤
      treeDepth (isTree_pathGraph 2) ⟨0, _⟩ (p3RDVRep.top i)
    rw [treeDepth_pathGraph, treeDepth_pathGraph]
    fin_cases i <;> fin_cases j <;> simp_all [p3RDVRep, pathRDVRep, p3Top]

/-- Depth of `p3RDVRep.top i` equals `p3Top i`. -/
theorem p3RDVRep_depth_top (i : Fin 3) : p3RDVRep.depth (p3RDVRep.top i) = p3Top i := by
  rw [RDVRep.depth_eq]
  change treeDepth (isTree_pathGraph 2) ⟨0, _⟩ (p3RDVRep.top i) = p3Top i
  rw [treeDepth_pathGraph]
  rfl

/-- Depth of `p3RDVRep.bot i` equals `p3Bot i`. -/
theorem p3RDVRep_depth_bot (i : Fin 3) : p3RDVRep.depth (p3RDVRep.bot i) = p3Bot i := by
  rw [RDVRep.depth_eq]
  change treeDepth (isTree_pathGraph 2) ⟨0, _⟩ (p3RDVRep.bot i) = p3Bot i
  rw [treeDepth_pathGraph]
  rfl

/-- Every bottom coordinate of `p3RDVRep` is at most `3`. -/
theorem p3Bot_le_three (i : Fin 3) : p3Bot i ≤ 3 := by
  fin_cases i <;> simp [p3Bot]

/-- `{1}` is a minimum dominating set of $P_3$ (size 1). -/
theorem p3_singleton_isMinDominatingSet : IsMinDominatingSet p3Graph ({1} : Finset (Fin 3)) := by
  rw [isMinDominatingSet_iff]
  refine ⟨?_, ?_⟩
  · rw [isDominatingSet_iff_closedNeighborSet]
    intro v
    refine ⟨1, by simp, ?_⟩
    rw [mem_closedNeighborSet_iff]
    fin_cases v <;> simp [p3Graph]
  · intro S hS
    rw [Finset.card_singleton]
    by_contra hlt
    have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, isDominatingSet_iff_closedNeighborSet] at hS
    obtain ⟨w, hw, _⟩ := hS 0
    simp at hw

/-- **Case-1 Counterexample (`main.tex:858-867`)**: literal Algorithm 2 (with line 863 marking only
`j = i .. q - 1`) outputs `{1, 2}` of size `2` on `P_3` (`γ(P_3) = 1`), failing to return a
minimum dominating set despite satisfying all standing hypotheses (`IsPathHost`, distinct `top`,
bottom-up order, and bottom-sorted list `[0, 1, 2]`). -/
theorem alg2_literal_not_minimum_on_P3 :
    let botSorted : List (Fin 3) := [0, 1, 2]
    botSorted.Perm (List.finRange 3) ∧
    botSorted.Pairwise (fun a b => p3Bot b ≤ p3Bot a) ∧
    alg2Literal p3Top p3Bot botSorted = ({1, 2} : Finset (Fin 3)) ∧
    ¬ IsMinDominatingSet p3Graph (alg2Literal p3Top p3Bot botSorted) := by
  have hout : alg2Literal p3Top p3Bot [0, 1, 2] = ({1, 2} : Finset (Fin 3)) := by
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [alg2Literal, hfr]
    ext x
    fin_cases x <;> simp [alg2LiteralStep, transferList, listMaxFin, p3Top, p3Bot]
  refine ⟨by decide, by simp [p3Bot], hout, ?_⟩
  intro hmin
  have hcard_le := (isMinDominatingSet_iff.mp hmin).2 {1}
    (isMinDominatingSet_iff.mp p3_singleton_isMinDominatingSet).1
  rw [hout] at hcard_le
  have h2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have h1 : ({1} : Finset (Fin 3)).card = 1 := by decide
  omega

end LiteralCounterexample

/-! ### 3. Repaired Algorithm 2 in `TimeM ℕ` & $O(n)$ Optimality Theorem (`main.tex:837-840`) -/

section RepairedLinearTime

/-- Step-counted transfer from the front of `rem` into the unsorted active set `P`
(`main.tex:853-855`). Each popped element costs 2 ticks (remove from `L` + push to `P`), plus 1
tick for the terminating comparison. -/
def transferIntervalTime {n : ℕ} (bVal : Fin n → ℕ) (ti : ℕ) :
    List (Fin n) → Finset (Fin n) → TimeM ℕ (List (Fin n) × Finset (Fin n))
  | [], P => do
    TimeM.tick 1
    pure ([], P)
  | p :: rest, P =>
    if ti ≤ bVal p then do
      TimeM.tick 2
      transferIntervalTime bVal ti rest (insert p P)
    else do
      TimeM.tick 1
      pure (p :: rest, P)

/-- Step-counted brute-force maximum-index scan of the unsorted active set `P`
(`main.tex:794-795`), costing `|P| + 1` ticks. -/
def maxActiveTime {n : ℕ} (fallback : Fin n) (P : Finset (Fin n)) : TimeM ℕ (Fin n) := do
  TimeM.tick (P.card + 1)
  if h : P.Nonempty then pure (P.max' h) else pure fallback

/-- Single step of **repaired** Algorithm 2 (`main.tex:852-870` with line 863 repaired from
`j = i to q - 1` to `j = i to q`, matching `main.tex:798, 806`), charged in `TimeM ℕ` with zero
external data structures:
- transfer from `L` to `P`: `2 * Δ|L| + 1` ticks;
- domination check `dom i`: `1` tick;
- if undominated (Operation A + `N_<` marking): `|P| + 1` ticks to scan `P`, `q - i + 1` ticks
  to mark `j = i .. q` dominated;
- if `i ∈ D` (deferred Operation B `N_≥` marking): `|P| + 1` ticks to mark every vertex in `P`
  dominated;
- delete `i` from `P` via vertex-stored pointer (`main.tex:787`): `1` tick. -/
def intervalStepTime {n : ℕ} (tVal bVal : Fin n → ℕ) (i : Fin n)
    (rem : List (Fin n)) (P : Finset (Fin n)) (D : Finset (Fin n)) (dom : Fin n → Bool) :
    TimeM ℕ (List (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Bool)) := do
  let (rem', P1) ← transferIntervalTime bVal (tVal i) rem P
  TimeM.tick 1
  let (D1, dom1) ←
    if dom i then
      pure (D, dom)
    else do
      let q ← maxActiveTime i P1
      TimeM.tick (q.val - i.val + 1)
      let dom' := fun j : Fin n => if i.val ≤ j.val ∧ j.val ≤ q.val then true else dom j
      pure (insert q D, dom')
  let dom2 ←
    if i ∈ D1 then do
      TimeM.tick (P1.card + 1)
      pure (fun j : Fin n => if j ∈ P1 then true else dom1 j)
    else
      pure dom1
  TimeM.tick 1
  pure (rem', P1.erase i, D1, dom2)

/-- First `k` iterations (`0 ≤ k ≤ n`) of repaired Algorithm 2 in `TimeM ℕ`. -/
def intervalLoopPrefixTime {n : ℕ} (tVal bVal : Fin n → ℕ) (botSorted : List (Fin n)) :
    (k : ℕ) → k ≤ n →
    TimeM ℕ (List (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Bool))
  | 0, _ => pure (botSorted, ∅, ∅, fun _ => false)
  | k + 1, hk => do
    let (rem, P, D, dom) ← intervalLoopPrefixTime tVal bVal botSorted k (Nat.le_of_succ_le hk)
    intervalStepTime tVal bVal ⟨k, hk⟩ rem P D dom

/-- **Complete step-counted repaired Algorithm 2 (`alg:greedyInterval`, `main.tex:842-872` with
line 863 `j = i to q`)**: bucket-sorts `Fin n` by decreasing `bVal` in `2 * n + maxDepth + 1`
steps and executes the `n`-iteration main loop in `TimeM ℕ` with zero external data structures. -/
def intervalDomSetTime {n : ℕ} (maxDepth : ℕ) (tVal bVal : Fin n → ℕ) :
    TimeM ℕ (Finset (Fin n)) := do
  let botSorted ← bucketSortDescTime maxDepth bVal
  let (_, _, D, _) ← intervalLoopPrefixTime tVal bVal botSorted n le_rfl
  pure D

private def intervalUndom {n : ℕ} (dom : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n => dom p = false).card

private theorem transferIntervalTime_spec {n : ℕ} (bVal : Fin n → ℕ) (ti : ℕ)
    (rem : List (Fin n)) (P : Finset (Fin n))
    (hpw : rem.Pairwise (fun a b => bVal b ≤ bVal a)) :
    let res := transferIntervalTime bVal ti rem P
    let (rem', P') := res.ret
    rem'.Pairwise (fun a b => bVal b ≤ bVal a) ∧
    (∀ p, p ∈ rem' ↔ p ∈ rem ∧ bVal p < ti) ∧
    (∀ p, p ∈ P' ↔ p ∈ P ∨ (p ∈ rem ∧ ti ≤ bVal p)) ∧
    rem'.length ≤ rem.length ∧
    res.time + 2 * rem'.length = 1 + 2 * rem.length := by
  induction rem generalizing P with
  | nil =>
    simp [transferIntervalTime, TimeM.time_tick]
  | cons a t ih =>
    simp only [List.pairwise_cons] at hpw
    dsimp only [transferIntervalTime]
    by_cases hle : ti ≤ bVal a
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hih := ih (insert a P) hpw.2
      rcases hres : transferIntervalTime bVal ti t (insert a P) with ⟨⟨rem', P'⟩, t'⟩
      rw [hres] at hih
      obtain ⟨hpw', hrem', hP', hlen', htime'⟩ := hih
      refine ⟨hpw', ?_, ?_, ?_, ?_⟩
      · intro p
        rw [hrem' p]
        constructor
        · rintro ⟨hpt, hlt⟩; exact ⟨List.mem_cons_of_mem a hpt, hlt⟩
        · rintro ⟨hpa, hlt⟩
          rcases List.mem_cons.mp hpa with rfl | hpt
          · omega
          · exact ⟨hpt, hlt⟩
      · intro p
        rw [hP' p, Finset.mem_insert]
        constructor
        · rintro ((rfl | hpP) | ⟨hpt, hti⟩)
          · exact Or.inr ⟨List.mem_cons_self, hle⟩
          · exact Or.inl hpP
          · exact Or.inr ⟨List.mem_cons_of_mem a hpt, hti⟩
        · rintro (hpP | ⟨hpa, hti⟩)
          · exact Or.inl (Or.inr hpP)
          · rcases List.mem_cons.mp hpa with rfl | hpt
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hpt, hti⟩
      · simp only [List.length_cons]; omega
      · dsimp only [TimeM.time] at htime' ⊢
        simp only [List.length_cons]
        omega
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
      have hall_lt : ∀ p ∈ a :: t, bVal p < ti := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · omega
        · have := hpw.1 p hpt; omega
      refine ⟨List.pairwise_cons.mpr hpw, ?_, ?_, le_rfl, trivial⟩
      · intro p; exact ⟨fun hp => ⟨hp, hall_lt p hp⟩, fun ⟨hp, _⟩ => hp⟩
      · intro p
        constructor
        · intro hp; exact Or.inl hp
        · rintro (hp | ⟨hpa, hti⟩)
          · exact hp
          · have := hall_lt p hpa; omega

/-- Helper: in a path-host RDV graph in bottom-up order, `z_j ∈ N[z_i]` for `i ≤ j` iff
`t(z_i) ≤ b(z_j)`. -/
private theorem pathHost_mem_closedNeighborSet_of_le {V W : Type*} {G : SimpleGraph V}
    (R : RDVRep G W) (hpath : R.IsPathHost) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {i j : Fin n} (hij : i ≤ j) :
    order j ∈ closedNeighborSet G (order i) ↔
      R.depth (R.top (order i)) ≤ R.depth (R.bot (order j)) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  rw [hpath.mem_closedNeighborSet_iff_interval_inter]
  have h1 : R.depth (R.top (order j)) ≤ R.depth (R.bot (order i)) :=
    (hord' i j hij).trans (R.depth_top_le_depth_bot (order i))
  exact ⟨fun h => h.1, fun h => ⟨h, h1⟩⟩

/-- Key interval-graph property (`main.tex:798-804`): if `i ≤ p ≤ q` and `z_q ∈ N[z_i]`, then
`z_p ∈ N[z_q]`. -/
private theorem pathHost_mem_closedNeighborSet_between {V W : Type*} {G : SimpleGraph V}
    (R : RDVRep G W) (hpath : R.IsPathHost) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {i p q : Fin n} (hip : i ≤ p) (hpq : p ≤ q)
    (hq : order q ∈ closedNeighborSet G (order i)) :
    order p ∈ closedNeighborSet G (order q) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  have hti_bq : R.depth (R.top (order i)) ≤ R.depth (R.bot (order q)) :=
    (pathHost_mem_closedNeighborSet_of_le R hpath hord (hip.trans hpq)).mp hq
  have htp_bq : R.depth (R.top (order p)) ≤ R.depth (R.bot (order q)) :=
    (hord' i p hip).trans hti_bq
  exact mem_closedNeighborSet_comm.mp
    ((pathHost_mem_closedNeighborSet_of_le R hpath hord hpq).mpr htp_bq)

/-- Loop invariant for repaired Algorithm 2 after `k` iterations (`0 ≤ k ≤ n`):
tracks exact equivalence with `boothJohnsonPrefix G order k hk` (with delayed `N_≥[q]` marking
held until iteration `q` when `q ≥ k`), active list `P`, remaining list `rem`, and the
amortized-analysis boundary `opAEnd`. -/
private def IntervalInv {V W : Type*} {G : SimpleGraph V} (R : RDVRep G W)
    {n : ℕ} (order : Fin n ≃ V) (k : ℕ) (hk : k ≤ n)
    (rem : List (Fin n)) (P : Finset (Fin n)) (D : Finset (Fin n)) (dom : Fin n → Bool)
    (opAEnd : ℕ) : Prop :=
  let tVal := fun i => R.depth (R.top (order i))
  let bVal := fun i => R.depth (R.bot (order i))
  let bj := boothJohnsonPrefix G order k hk
  D = bj.domSet ∧
  -- Every `d ∈ D` with `d.val < k` has had its full closed neighborhood marked in `dom`,
  -- and at most one pending `q ∈ D` can have `k ≤ q.val` (namely `opAEnd = q.val + 1`).
  opAEnd ≤ n ∧
  (∀ d ∈ D, d.val < opAEnd) ∧
  (∀ j : Fin n, j.val < opAEnd → dom j = true) ∧
  (∀ j : Fin n, dom j = true → j ∈ bj.dominated) ∧
  (∀ j : Fin n, j ∈ bj.dominated →
    dom j = true ∨ ∃ q ∈ D, k ≤ q.val ∧ q.val < j.val ∧ order j ∈ closedNeighborSet G (order q)) ∧
  (∀ q ∈ D, k ≤ q.val → q.val + 1 = opAEnd ∧
    ∀ p : Fin n, q < p → dom p = false) ∧
  rem.Pairwise (fun a b => bVal b ≤ bVal a) ∧
  (k = 0 → (∀ p : Fin n, p ∈ rem) ∧ P = ∅) ∧
  (∀ hpos : 0 < k,
    let prev : Fin n := ⟨k - 1, by omega⟩
    (∀ p : Fin n, p ∈ rem ↔ bVal p < tVal prev) ∧
    (∀ p : Fin n, p ∈ P ↔ k ≤ p.val ∧ tVal prev ≤ bVal p))

private def intervalPot {n : ℕ} (rem : List (Fin n)) (k opAEnd : ℕ) (dom : Fin n → Bool) : ℕ :=
  2 * rem.length + 3 * (n - max k opAEnd) + 2 * intervalUndom dom

/-- Inductive correctness and exact linear-time amortized bound for `intervalLoopPrefixTime`. -/
private theorem intervalLoopPrefixTime_spec {V W : Type*} {G : SimpleGraph V}
    (R : RDVRep G W) (hpath : R.IsPathHost) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order)
    (botSorted : List (Fin n)) (hperm : botSorted.Perm (List.finRange n))
    (hpw : botSorted.Pairwise (fun a b =>
      R.depth (R.bot (order b)) ≤ R.depth (R.bot (order a)))) :
    let tVal := fun i => R.depth (R.top (order i))
    let bVal := fun i => R.depth (R.bot (order i))
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := intervalLoopPrefixTime tVal bVal botSorted k hk
      let (rem, P, D, dom) := res.ret
      ∃ opAEnd : ℕ,
        IntervalInv R order k hk rem P D dom opAEnd ∧
        res.time + intervalPot rem k opAEnd dom ≤ 7 * k + 7 * n := by
  dsimp only
  set tVal := fun i => R.depth (R.top (order i))
  set bVal := fun i => R.depth (R.bot (order i))
  have hord' := R.isBottomUpOrder_iff.mp hord
  intro k hk
  induction k with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · refine ⟨(by rw [boothJohnsonPrefix_zero]; rfl), Nat.zero_le n,
        (fun _ h => by simp [intervalLoopPrefixTime] at h),
        (fun _ h => by omega), (fun _ h => by cases h),
        (fun _ h => by simp [boothJohnsonPrefix_zero] at h),
        (fun _ h => by simp [intervalLoopPrefixTime] at h),
        hpw, fun _ => ⟨fun p => hperm.mem_iff.mpr (List.mem_finRange p), rfl⟩,
        fun h => by omega⟩
    · simp only [intervalLoopPrefixTime, TimeM.ret_pure, TimeM.time_pure, intervalPot,
        max_self, Nat.sub_zero, Nat.mul_zero, Nat.zero_add]
      have hlen : botSorted.length = n := by rw [hperm.length_eq, List.length_finRange]
      have hund : intervalUndom (fun _ : Fin n => false) = n := by
        simp [intervalUndom]
      rw [hlen, hund]
      omega
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨opAEnd, hinv_k, htime_k⟩ := ih hkn
    rcases hpre_full : intervalLoopPrefixTime tVal bVal botSorted k hkn with
      ⟨⟨rem, P, D, dom⟩, tpre⟩
    rw [hpre_full] at hinv_k htime_k
    dsimp only [TimeM.ret, TimeM.time] at hinv_k htime_k
    have hpre : (intervalLoopPrefixTime tVal bVal botSorted k hkn).ret = (rem, P, D, dom) := by
      rw [hpre_full]
    have htpre : (intervalLoopPrefixTime tVal bVal botSorted k hkn).time = tpre := by
      rw [hpre_full]
    obtain ⟨hD_eq, hopA_le, hd_lt_opA, hdom_lt_opA, hdom_imp_bj, hbj_imp_dom, hpend,
      hpw_rem, hk0, hkpos⟩ := hinv_k
    let i : Fin n := ⟨k, hk⟩
    -- Step 1: `transferIntervalTime`
    have htrans := transferIntervalTime_spec bVal (tVal i) rem P hpw_rem
    rcases htr_full : transferIntervalTime bVal (tVal i) rem P with ⟨⟨rem', P1⟩, ttr⟩
    rw [htr_full] at htrans
    dsimp only [TimeM.ret, TimeM.time] at htrans
    have htr_ret : (transferIntervalTime bVal (tVal i) rem P).ret = (rem', P1) := by
      rw [htr_full]
    have httr : (transferIntervalTime bVal (tVal i) rem P).time = ttr := by
      rw [htr_full]
    obtain ⟨hpw1, hrem1_iff, hP1_iff, _, htime_tr⟩ := htrans
    have hrem1_exact : ∀ p : Fin n, p ∈ rem' ↔ bVal p < tVal i := by
      intro p
      rw [hrem1_iff p]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [(hk0 rfl).1 p]
      · obtain ⟨hrem_iff, _⟩ := hkpos hpos
        rw [hrem_iff p]
        have hmono : tVal i ≤ tVal ⟨k - 1, by omega⟩ := hord' ⟨k - 1, by omega⟩ i (by simp [i])
        dsimp only [tVal, bVal] at hmono ⊢
        omega
    have hP1_exact : ∀ p : Fin n, p ∈ P1 ↔ k ≤ p.val ∧ tVal i ≤ bVal p := by
      intro p
      rw [hP1_iff p]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [(hk0 rfl).1 p, (hk0 rfl).2]
      · obtain ⟨hrem_iff, hP_iff⟩ := hkpos hpos
        rw [hP_iff p, hrem_iff p]
        have hmono : tVal i ≤ tVal ⟨k - 1, by omega⟩ := hord' ⟨k - 1, by omega⟩ i (by simp [i])
        dsimp only [tVal, bVal] at hmono ⊢
        constructor
        · rintro (⟨hkp, hge⟩ | ⟨hlt, hge⟩)
          · exact ⟨hkp, hmono.trans hge⟩
          · refine ⟨?_, hge⟩
            by_contra hlt_k
            have hp_le : p ≤ ⟨k - 1, by omega⟩ := by change p.val ≤ k - 1; omega
            have h1 : R.depth (R.top (order ⟨k - 1, by omega⟩)) ≤ R.depth (R.top (order p)) :=
              hord' p ⟨k - 1, by omega⟩ hp_le
            have h2 : R.depth (R.top (order p)) ≤ R.depth (R.bot (order p)) :=
              R.depth_top_le_depth_bot _
            omega
        · rintro ⟨hkp, hge⟩
          by_cases hprev : R.depth (R.top (order ⟨k - 1, by omega⟩)) ≤ R.depth (R.bot (order p))
          · exact Or.inl ⟨hkp, hprev⟩
          · exact Or.inr ⟨by omega, hge⟩
    have hP1_closed : ∀ p : Fin n, p ∈ P1 ↔ i ≤ p ∧ order p ∈ closedNeighborSet G (order i) := by
      intro p
      rw [hP1_exact p]
      constructor
      · rintro ⟨hkp, hge⟩
        have hip : i ≤ p := hkp
        exact ⟨hip, (pathHost_mem_closedNeighborSet_of_le R hpath hord hip).mpr hge⟩
      · rintro ⟨hip, hmem⟩
        exact ⟨hip, (pathHost_mem_closedNeighborSet_of_le R hpath hord hip).mp hmem⟩
    have hi_mem_P1 : i ∈ P1 := (hP1_closed i).mpr ⟨le_rfl, self_mem_closedNeighborSet G _⟩
    have hP1_ne : P1.Nonempty := ⟨i, hi_mem_P1⟩
    have hP1_max : P1.max' hP1_ne = maxClosedNeighborIdx G order i := by
      refine (eq_maxClosedNeighborIdx_iff order).mpr ⟨?_, fun j hj => ?_⟩
      · exact ((hP1_closed _).mp (Finset.max'_mem P1 hP1_ne)).2
      · rcases le_or_gt i j with hij | hji
        · exact Finset.le_max' P1 j ((hP1_closed j).mpr ⟨hij, hj⟩)
        · exact le_trans hji.le (Finset.le_max' P1 i hi_mem_P1)
    -- Crucially: `dom i = true ↔ i ∈ (boothJohnsonPrefix G order k hkn).dominated`!
    have hdom_i_iff : dom i = true ↔ i ∈ (boothJohnsonPrefix G order k hkn).dominated := by
      constructor
      · exact hdom_imp_bj i
      · intro hbj
        rcases hbj_imp_dom i hbj with htr | ⟨q, hqD, hkq, hqi, _⟩
        · exact htr
        · simp [i] at hqi; omega
    -- Compute step 2 (Operation A) and step 3 (deferred Operation B)
    have hbj_inv_k := boothJohnsonInv_prefix R hord k hkn
    -- Let's analyze the two cases: `dom i = true` vs `dom i = false`
    cases hdi : dom i with
    | true =>
      have hi_bj : i ∈ (boothJohnsonPrefix G order k hkn).dominated := hdom_i_iff.mp hdi
      have hbj_same : boothJohnsonPrefix G order (k + 1) hk =
          boothJohnsonPrefix G order k hkn := by
        rw [boothJohnsonPrefix_succ, boothJohnsonStep_of_mem G order _ hi_bj]
      -- Subcase: `i ∈ D` vs `i ∉ D`
      by_cases hiD : i ∈ D
      · -- `i ∈ D`: this is the deferred Operation B for `q = i`!
        have ⟨hi_end, hgt_undom⟩ := hpend i hiD (by simp [i])
        let dom2 : Fin n → Bool := fun j => if j ∈ P1 then true else dom j
        have hret_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).ret =
            (rem', P1.erase i, D, dom2) := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_bind, TimeM.ret_pure,
            hpre, htr_ret, hdi, ↓reduceIte, hiD, i]
          rfl
        have htime_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).time =
            tpre + ttr + 1 + (P1.card + 1) + 1 := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hpre, htr_ret, hdi, ↓reduceIte,
            hiD, i, htpre, httr]
          omega
        have hstep_eq : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk =
            ⟨(rem', P1.erase i, D, dom2), tpre + ttr + 1 + (P1.card + 1) + 1⟩ := by
          cases h : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk
          rw [h] at hret_eq htime_eq
          exact congrArg₂ TimeM.mk hret_eq htime_eq
        -- Bound `P1.card` using `intervalUndom dom - intervalUndom dom2`!
        have hund_drop : P1.card ≤ (intervalUndom dom - intervalUndom dom2) + 1 := by
          let S_dom := Finset.univ.filter fun p : Fin n => dom p = false
          let S_dom2 := Finset.univ.filter fun p : Fin n => dom2 p = false
          have hsub : S_dom2 ⊆ S_dom := by
            intro p hp
            simp only [S_dom2, S_dom, Finset.mem_filter, Finset.mem_univ, true_and, dom2] at hp ⊢
            split_ifs at hp
            exact hp
          have hdisj : Disjoint S_dom2 (P1.erase i) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            have hpP : p ∈ P1 := Finset.mem_of_mem_erase hp2
            simp only [S_dom2, Finset.mem_filter, Finset.mem_univ, true_and, dom2, hpP,
              ↓reduceIte] at hp1
            cases hp1
          have hsub2 : P1.erase i ⊆ S_dom := by
            intro p hp
            obtain ⟨hpne, hpP⟩ := Finset.mem_erase.mp hp
            have hlt_ip : i < p := lt_of_le_of_ne ((hP1_closed p).mp hpP).1 hpne.symm
            simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hgt_undom p hlt_ip
          have hunion : S_dom2 ∪ P1.erase i ⊆ S_dom := Finset.union_subset hsub hsub2
          have hcard_u := Finset.card_le_card hunion
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hi_mem_P1] at hcard_u
          have hpos : 1 ≤ P1.card := Finset.card_pos.mpr hP1_ne
          change S_dom2.card + (P1.card - 1) ≤ S_dom.card at hcard_u
          change P1.card ≤ (S_dom.card - S_dom2.card) + 1
          omega
        have hund_le : intervalUndom dom2 ≤ intervalUndom dom := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dom2] at hp ⊢
          split_ifs at hp
          exact hp
        refine ⟨opAEnd, ?_, ?_⟩
        · rw [hstep_eq]
          dsimp only [TimeM.ret]
          refine ⟨hD_eq.trans (by rw [hbj_same]), hopA_le, hd_lt_opA, ?_, ?_, ?_, ?_,
            hpw1, fun h => by omega, fun _ => ⟨hrem1_exact, fun p => ?_⟩⟩
          · intro j hj
            dsimp only [dom2]; split_ifs
            · rfl
            · exact hdom_lt_opA j hj
          · intro j hj
            rw [hbj_same]
            dsimp only [dom2] at hj
            split_ifs at hj with hp
            · rw [hbj_inv_k.dominated_iff j]
              exact ⟨i, hD_eq ▸ hiD, ((hP1_closed j).mp hp).2⟩
            · exact hdom_imp_bj j hj
          · intro j hj
            rw [hbj_same] at hj
            rcases hbj_imp_dom j hj with htr | ⟨q, hqD, hkq, hqj, hmem⟩
            · left; dsimp only [dom2]; split_ifs <;> first | rfl | exact htr
            · have hq_le : q.val < opAEnd := hd_lt_opA q hqD
              have hqi : q = i := Fin.ext (by simp only [i] at hi_end ⊢; omega)
              subst hqi
              left
              have hjP1 : j ∈ P1 := (hP1_closed j).mpr ⟨Nat.le_of_lt hqj, hmem⟩
              simp [dom2, hjP1]
          · intro q hqD hqk
            have hq_lt : q.val < opAEnd := hd_lt_opA q hqD
            simp only [i] at hi_end
            omega
          · rw [Finset.mem_erase, hP1_exact p, ← and_assoc]
            have hiff : p ≠ i ∧ k ≤ p.val ↔ k + 1 ≤ p.val := by
              constructor
              · rintro ⟨hne, hle⟩; have : p.val ≠ k := fun h => hne (Fin.ext h); omega
              · intro hle; exact ⟨fun h => by rw [h] at hle; simp [i] at hle, by omega⟩
            rw [hiff]
            rfl
        · rw [hstep_eq]
          dsimp only [TimeM.ret, TimeM.time]
          have hmax_eq : max (k + 1) opAEnd = max k opAEnd := by
            simp only [i] at hi_end; omega
          unfold intervalPot at htime_k ⊢
          rw [hmax_eq]
          omega
      · -- `dom i = true` and `i ∉ D`: completely cheap iteration!
        have hret_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).ret =
            (rem', P1.erase i, D, dom) := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_bind, TimeM.ret_pure,
            hpre, htr_ret, hdi, ↓reduceIte, hiD, i]
        have htime_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).time =
            tpre + ttr + 1 + 1 := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hpre, htr_ret, hdi, ↓reduceIte,
            hiD, i, htpre, httr]
          omega
        have hstep_eq : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk =
            ⟨(rem', P1.erase i, D, dom), tpre + ttr + 1 + 1⟩ := by
          cases h : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk
          rw [h] at hret_eq htime_eq
          exact congrArg₂ TimeM.mk hret_eq htime_eq
        refine ⟨opAEnd, ?_, ?_⟩
        · rw [hstep_eq]
          dsimp only [TimeM.ret]
          refine ⟨hD_eq.trans (by rw [hbj_same]), hopA_le, hd_lt_opA, hdom_lt_opA,
            fun j hj => hbj_same ▸ hdom_imp_bj j hj, ?_, ?_, hpw1,
            fun h => by omega, fun _ => ⟨hrem1_exact, fun p => ?_⟩⟩
          · intro j hj
            rw [hbj_same] at hj
            rcases hbj_imp_dom j hj with htr | ⟨q, hqD, hkq, hqj, hmem⟩
            · exact Or.inl htr
            · have hqne : q ≠ i := fun h => hiD (h ▸ hqD)
              have hq_gt : k + 1 ≤ q.val := by
                have : q.val ≠ k := fun h => hqne (Fin.ext h); omega
              exact Or.inr ⟨q, hqD, hq_gt, hqj, hmem⟩
          · intro q hqD hqk
            exact hpend q hqD (by omega)
          · rw [Finset.mem_erase, hP1_exact p, ← and_assoc]
            have hiff : p ≠ i ∧ k ≤ p.val ↔ k + 1 ≤ p.val := by
              constructor
              · rintro ⟨hne, hle⟩; have : p.val ≠ k := fun h => hne (Fin.ext h); omega
              · intro hle; exact ⟨fun h => by rw [h] at hle; simp [i] at hle, by omega⟩
            rw [hiff]
            rfl
        · rw [hstep_eq]
          dsimp only [TimeM.ret, TimeM.time]
          have hmax_le : n - max (k + 1) opAEnd ≤ n - max k opAEnd := by omega
          unfold intervalPot at htime_k ⊢
          omega
    | false =>
      -- `dom i = false`: Operation A runs!
      have hi_nbj : i ∉ (boothJohnsonPrefix G order k hkn).dominated :=
        fun h => by have := hdom_i_iff.mpr h; rw [hdi] at this; cases this
      have hopA_le_k : opAEnd ≤ k := by
        by_contra hlt
        have := hdom_lt_opA i (by simp [i]; omega)
        rw [hdi] at this; cases this
      have hall_D_lt : ∀ d ∈ D, d.val < k := fun d hd =>
        lt_of_lt_of_le (hd_lt_opA d hd) hopA_le_k
      let q := maxClosedNeighborIdx G order i
      have hiq : i ≤ q := self_le_maxClosedNeighborIdx G order i
      have hq_mem : order q ∈ closedNeighborSet G (order i) := maxClosedNeighborIdx_mem G order i
      -- Size bound `P1.card ≤ q.val - k + 1` (`main.tex:808`)!
      have hP1_card_le : P1.card ≤ q.val - k + 1 := by
        have hsub : P1.image Fin.val ⊆ Finset.Icc k q.val := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hip, hpmem⟩ := (hP1_closed p).mp hp
          have hpq : p ≤ q := le_maxClosedNeighborIdx G order hpmem
          exact Finset.mem_Icc.mpr ⟨hip, hpq⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hc
        have hk_le_q : k ≤ q.val := hiq
        omega
      -- Key disjointness property (`main.tex:821-825`): every `p > q` is undominated BEFORE step!
      have hgt_q_undom : ∀ p : Fin n, q < p → dom p = false := by
        intro p hqp
        by_contra hne
        have htr : dom p = true := Bool.eq_true_of_not_eq_false hne
        have hpbj : p ∈ (boothJohnsonPrefix G order k hkn).dominated := hdom_imp_bj p htr
        obtain ⟨d, hd, hpd⟩ := (hbj_inv_k.dominated_iff p).mp hpbj
        have hd_lt_k : d.val < k := hall_D_lt d (hD_eq.symm ▸ hd)
        have hdi_lt : d < i := Fin.mk_lt_mk.mpr hd_lt_k
        have hdp_lt : d < p := hdi_lt.trans (lt_of_le_of_lt hiq hqp)
        have htd_bp : R.depth (R.top (order d)) ≤ R.depth (R.bot (order p)) :=
          (pathHost_mem_closedNeighborSet_of_le R hpath hord hdp_lt.le).mp hpd
        have hti_td : R.depth (R.top (order i)) ≤ R.depth (R.top (order d)) :=
          hord' d i hdi_lt.le
        have hip_lt : i < p := lt_of_le_of_lt hiq hqp
        have hpi_mem : order p ∈ closedNeighborSet G (order i) :=
          (pathHost_mem_closedNeighborSet_of_le R hpath hord hip_lt.le).mpr (hti_td.trans htd_bp)
        have hpq : p ≤ q := le_maxClosedNeighborIdx G order hpi_mem
        exact not_lt_of_ge hpq hqp
      let D1 := insert q D
      let dom1 : Fin n → Bool := fun j => if k ≤ j.val ∧ j.val ≤ q.val then true else dom j
      have hmax_ret : (maxActiveTime i P1).ret = q := by
        simp only [maxActiveTime, TimeM.ret_bind, TimeM.ret_pure, hP1_ne, ↓reduceDIte, hP1_max]
        rfl
      have hmax_time : (maxActiveTime i P1).time = P1.card + 1 := by
        simp only [maxActiveTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          hP1_ne, ↓reduceDIte, Nat.add_zero]
      have hbj_new : boothJohnsonPrefix G order (k + 1) hk =
          ⟨insert q (boothJohnsonPrefix G order k hkn).domSet,
           (boothJohnsonPrefix G order k hkn).dominated ∪ closedNeighborIdxFinset G order q,
           insert i (boothJohnsonPrefix G order k hkn).packing⟩ := by
        rw [boothJohnsonPrefix_succ, boothJohnsonStep_of_notMem G order _ hi_nbj]
      -- Subcase A: `q = i` (so `i ∈ D1`, meaning BOTH Operation A AND Operation B fire at `i`!)
      -- Subcase B: `i < q` (so `i ∉ D1`, Operation B is deferred to iteration `q`!)
      by_cases hqi : q = i
      · have hiD1 : i ∈ D1 := by simp [D1, hqi]
        let dom2 : Fin n → Bool := fun j => if j ∈ P1 then true else dom1 j
        have hret_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).ret =
            (rem', P1.erase i, D1, dom2) := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_bind, TimeM.ret_pure,
            hpre, htr_ret, hdi, Bool.false_eq_true, ↓reduceIte, hmax_ret, D1, i, hiD1]
          rfl
        have htime_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).time =
            tpre + ttr + 1 + (P1.card + 1) + (q.val - k + 1) + (P1.card + 1) + 1 := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hpre, htr_ret, hdi,
            Bool.false_eq_true, ↓reduceIte, hmax_ret, hmax_time, D1, hiD1, i, htpre, httr]
          omega
        have hstep_eq : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk =
            ⟨(rem', P1.erase i, D1, dom2),
              tpre + ttr + 1 + (P1.card + 1) + (q.val - k + 1) + (P1.card + 1) + 1⟩ := by
          cases h : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk
          rw [h] at hret_eq htime_eq
          exact congrArg₂ TimeM.mk hret_eq htime_eq
        have hP1_eq_1 : P1.card = 1 := by
          have h1 : P1.card ≤ 1 := by
            rw [hqi] at hP1_card_le
            simpa [i] using hP1_card_le
          have h2 : 1 ≤ P1.card := Finset.card_pos.mpr hP1_ne
          omega
        have hund_le : intervalUndom dom2 ≤ intervalUndom dom := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dom2, dom1] at hp ⊢
          split_ifs at hp
          exact hp
        refine ⟨k + 1, ?_, ?_⟩
        · rw [hstep_eq]
          dsimp only [TimeM.ret]
          refine ⟨by dsimp only [D1]; rw [hbj_new, hD_eq], hk, ?_, ?_, ?_, ?_, ?_, hpw1,
            fun h => by omega, fun _ => ⟨hrem1_exact, fun p => ?_⟩⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hd'
            · rw [hqi]; simp [i]
            · exact (hall_D_lt d hd').trans (Nat.lt_succ_self k)
          · intro j hj
            dsimp only [dom2, dom1]
            split_ifs with hp hjq
            · rfl
            · rfl
            · have hqv : q.val = k := congrArg Fin.val hqi
              have hj_lt : j.val < k := by omega
              have hj_bj : j ∈ (boothJohnsonPrefix G order k hkn).dominated :=
                hbj_inv_k.lt_mem_dominated hj_lt
              rcases hbj_imp_dom j hj_bj with htr | ⟨d, hdD, hkd, _, _⟩
              · exact htr
              · have := hall_D_lt d hdD; omega
          · intro j hj
            rw [hbj_new, Finset.mem_union, mem_closedNeighborIdxFinset_iff]
            dsimp only [dom2, dom1] at hj
            split_ifs at hj with hp hjq
            · exact Or.inr (hqi ▸ ((hP1_closed j).mp hp).2)
            · have hqv : q.val = k := congrArg Fin.val hqi
              have hji : j = i := Fin.ext (by change j.val = k; omega)
              rw [hji, hqi]
              exact Or.inr (self_mem_closedNeighborSet G _)
            · exact Or.inl (hdom_imp_bj j hj)
          · intro j hj
            rw [hbj_new, Finset.mem_union, mem_closedNeighborIdxFinset_iff] at hj
            left
            rcases hj with hprev | hq_j
            · rcases hbj_imp_dom j hprev with htr | ⟨d, hdD, hkd, _, _⟩
              · dsimp only [dom2, dom1]; split_ifs <;> first | rfl | exact htr
              · have := hall_D_lt d hdD; omega
            · rcases le_or_gt i j with hij | hji
              · have hjP1 : j ∈ P1 := (hP1_closed j).mpr ⟨hij, hqi ▸ hq_j⟩
                simp [dom2, hjP1]
              · have hj_bj : j ∈ (boothJohnsonPrefix G order k hkn).dominated :=
                  hbj_inv_k.lt_mem_dominated hji
                rcases hbj_imp_dom j hj_bj with htr | ⟨d, hdD, hkd, _, _⟩
                · dsimp only [dom2, dom1]; split_ifs <;> first | rfl | exact htr
                · have := hall_D_lt d hdD; omega
          · intro d hd hdk
            rcases Finset.mem_insert.mp hd with rfl | hd'
            · rw [hqi] at hdk; simp [i] at hdk
            · have := hall_D_lt d hd'; omega
          · rw [Finset.mem_erase, hP1_exact p, ← and_assoc]
            have hiff : p ≠ i ∧ k ≤ p.val ↔ k + 1 ≤ p.val := by
              constructor
              · rintro ⟨hne, hle⟩; have : p.val ≠ k := fun h => hne (Fin.ext h); omega
              · intro hle; exact ⟨fun h => by rw [h] at hle; simp [i] at hle, by omega⟩
            rw [hiff]
            rfl
        · rw [hstep_eq]
          dsimp only [TimeM.ret, TimeM.time]
          have hq_val : q.val = k := by rw [hqi]
          have hmax_pre : max k opAEnd = k := max_eq_left hopA_le_k
          have hmax_post : max (k + 1) (k + 1) = k + 1 := max_self _
          unfold intervalPot at htime_k ⊢
          rw [hmax_pre] at htime_k
          rw [hmax_post]
          omega
      · -- `i < q` (`q ≠ i`): `i ∉ D1`, Operation B is deferred to iteration `q`!
        have hiq_lt : k < q.val := by
          have : q.val ≠ k := fun h => hqi (Fin.ext h)
          change k ≤ q.val at hiq
          omega
        have hi_not_D1 : i ∉ D1 := by
          simp only [D1, Finset.mem_insert, not_or]
          refine ⟨Ne.symm hqi, fun hiD => ?_⟩
          have := hall_D_lt i hiD
          simp [i] at this
        have hret_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).ret =
            (rem', P1.erase i, D1, dom1) := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_bind, TimeM.ret_pure,
            hpre, htr_ret, hdi, Bool.false_eq_true, ↓reduceIte, hmax_ret, D1, dom1, i, hi_not_D1]
        have htime_eq : (intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk).time =
            tpre + ttr + 1 + (P1.card + 1) + (q.val - k + 1) + 1 := by
          simp only [intervalLoopPrefixTime, intervalStepTime, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hpre, htr_ret, hdi,
            Bool.false_eq_true, ↓reduceIte, hmax_ret, hmax_time, D1, hi_not_D1, i, htpre, httr]
          omega
        have hstep_eq : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk =
            ⟨(rem', P1.erase i, D1, dom1),
              tpre + ttr + 1 + (P1.card + 1) + (q.val - k + 1) + 1⟩ := by
          cases h : intervalLoopPrefixTime tVal bVal botSorted (k + 1) hk
          rw [h] at hret_eq htime_eq
          exact congrArg₂ TimeM.mk hret_eq htime_eq
        have hund_le : intervalUndom dom1 ≤ intervalUndom dom := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dom1] at hp ⊢
          split_ifs at hp
          exact hp
        refine ⟨q.val + 1, ?_, ?_⟩
        · rw [hstep_eq]
          dsimp only [TimeM.ret]
          refine ⟨by dsimp only [D1]; rw [hbj_new, hD_eq], q.isLt, ?_, ?_, ?_, ?_, ?_, hpw1,
            fun h => by omega, fun _ => ⟨hrem1_exact, fun p => ?_⟩⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hd'
            · exact Nat.lt_succ_self _
            · have := hall_D_lt d hd'; omega
          · intro j hj
            dsimp only [dom1]
            split_ifs with hjk
            · rfl
            · have hj_lt : j.val < k := by omega
              have hj_bj : j ∈ (boothJohnsonPrefix G order k hkn).dominated :=
                hbj_inv_k.lt_mem_dominated hj_lt
              rcases hbj_imp_dom j hj_bj with htr | ⟨d, hdD, hkd, _, _⟩
              · exact htr
              · have := hall_D_lt d hdD; omega
          · intro j hj
            rw [hbj_new, Finset.mem_union, mem_closedNeighborIdxFinset_iff]
            dsimp only [dom1] at hj
            split_ifs at hj with hjk
            · exact Or.inr (pathHost_mem_closedNeighborSet_between R hpath hord hjk.1 hjk.2 hq_mem)
            · exact Or.inl (hdom_imp_bj j hj)
          · intro j hj
            rw [hbj_new, Finset.mem_union, mem_closedNeighborIdxFinset_iff] at hj
            rcases hj with hprev | hq_j
            · rcases hbj_imp_dom j hprev with htr | ⟨d, hdD, hkd, _, _⟩
              · left; dsimp only [dom1]; split_ifs <;> first | rfl | exact htr
              · have := hall_D_lt d hdD; omega
            · by_cases hjq : j.val ≤ q.val
              · left
                by_cases hkj : k ≤ j.val
                · simp only [dom1, hkj, hjq, and_self, ↓reduceIte]
                · have hj_bj : j ∈ (boothJohnsonPrefix G order k hkn).dominated :=
                    hbj_inv_k.lt_mem_dominated (by omega)
                  rcases hbj_imp_dom j hj_bj with htr | ⟨d, hdD, hkd, _, _⟩
                  · dsimp only [dom1]; split_ifs <;> first | rfl | exact htr
                  · have := hall_D_lt d hdD; omega
              · right
                exact ⟨q, Finset.mem_insert_self q D, by omega, by omega, hq_j⟩
          · intro d hd hdk
            rcases Finset.mem_insert.mp hd with rfl | hd'
            · refine ⟨rfl, fun p hp => ?_⟩
              have hp_not : ¬(k ≤ p.val ∧ p.val ≤ q.val) := by
                have : q.val < p.val := hp; omega
              simp only [dom1, hp_not, ↓reduceIte]
              exact hgt_q_undom p hp
            · have := hall_D_lt d hd'; omega
          · rw [Finset.mem_erase, hP1_exact p, ← and_assoc]
            have hiff : p ≠ i ∧ k ≤ p.val ↔ k + 1 ≤ p.val := by
              constructor
              · rintro ⟨hne, hle⟩; have : p.val ≠ k := fun h => hne (Fin.ext h); omega
              · intro hle; exact ⟨fun h => by rw [h] at hle; simp [i] at hle, by omega⟩
            rw [hiff]
            rfl
        · rw [hstep_eq]
          dsimp only [TimeM.ret, TimeM.time]
          have hmax_pre : max k opAEnd = k := max_eq_left hopA_le_k
          have hmax_post : max (k + 1) (q.val + 1) = q.val + 1 := max_eq_right (by omega)
          have hq_le_n : q.val + 1 ≤ n := q.isLt
          unfold intervalPot at htime_k ⊢
          rw [hmax_pre] at htime_k
          rw [hmax_post]
          omega

/-- **Exact correctness and linear runtime of repaired Algorithm 2 (`main.tex:837-840`)**:
given any path-host RDV representation `R` of a finite interval graph `G` with bottom-up order
`order`, `intervalDomSetTime` returns a **minimum dominating set** of `G` in at most
`16 * n + maxDepth + 1` steps (`O(|T| + n)`). -/
theorem intervalDomSetTime_spec {V W : Type*} [DecidableEq V] {G : SimpleGraph V}
    (R : RDVRep G W) (hpath : R.IsPathHost) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) (maxDepth : ℕ)
    (hbound : ∀ i : Fin n, R.depth (R.bot (order i)) ≤ maxDepth) :
    let tVal := fun i => R.depth (R.top (order i))
    let bVal := fun i => R.depth (R.bot (order i))
    let res := intervalDomSetTime maxDepth tVal bVal
    IsMinDominatingSet G (res.ret.image order) ∧
    res.time ≤ 16 * n + maxDepth + 1 := by
  let tVal := fun i => R.depth (R.top (order i))
  let bVal := fun i => R.depth (R.bot (order i))
  obtain ⟨hperm, hpw, htime_bs⟩ := bucketSortDescTime_spec maxDepth bVal hbound
  let botSorted := (bucketSortDescTime maxDepth bVal).ret
  obtain ⟨opAEnd, hinv, htime_loop⟩ :=
    intervalLoopPrefixTime_spec R hpath hord botSorted hperm hpw n le_rfl
  rcases hloop : intervalLoopPrefixTime tVal bVal botSorted n le_rfl with ⟨⟨rem, P, D, dom⟩, tloop⟩
  have hloop' : intervalLoopPrefixTime (fun i => R.depth (R.top (order i)))
      (fun i => R.depth (R.bot (order i))) botSorted n le_rfl = ⟨(rem, P, D, dom), tloop⟩ := hloop
  rw [hloop'] at hinv htime_loop
  dsimp only [intervalDomSetTime, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
  change IsMinDominatingSet G
      (((intervalLoopPrefixTime tVal bVal botSorted n le_rfl).ret.2.2.1).image order) ∧
    (bucketSortDescTime maxDepth bVal).time +
      ((intervalLoopPrefixTime tVal bVal botSorted n le_rfl).time + 0) ≤ 16 * n + maxDepth + 1
  rw [hloop]
  refine ⟨?_, ?_⟩
  · rw [hinv.1, ← boothJohnsonDomSet_eq G order]
    exact boothJohnsonDomSet_isMinDominatingSet R hord
  · omega

/-- **Section 4 Main Theorem (`main.tex:837-840`)**:
For any constant `K`, there exists a monotone function `f : ℕ → ℕ` with `f = O(n)`
(`Asymptotics.IsBigO`) such that given any $n$-vertex interval graph `G` with a path-host RDV
representation `R` of size `|T| ≤ K * n`, a minimum dominating set of `G` is computed in at most
`f n` steps in `TimeM ℕ` (with zero external data structures). -/
theorem interval_domset_linear_time (K : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ)) ∧
      ∀ {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {G : SimpleGraph V}
        (R : RDVRep G W), R.IsPathHost → Fintype.card W ≤ K * Fintype.card V →
        ∃ (order : Fin (Fintype.card V) ≃ V),
          R.IsBottomUpOrder order ∧
          let tVal := fun i => R.depth (R.top (order i))
          let bVal := fun i => R.depth (R.bot (order i))
          let res := intervalDomSetTime (Fintype.card W) tVal bVal
          IsMinDominatingSet G (res.ret.image order) ∧
          res.time ≤ f (Fintype.card V) := by
  refine ⟨fun n => (16 + K) * n + 1, ?_, ?_, ?_⟩
  · intro n m hnm; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hnm) 1
  · refine Asymptotics.IsBigO.of_bound ((17 + K : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnat : (16 + K) * n + 1 ≤ (17 + K) * n := by nlinarith
    have hcast : (((16 + K) * n + 1 : ℕ) : ℝ) ≤ ((17 + K : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    simpa only [Real.norm_natCast] using hcast
  · intro V W _ _ _ G R hpath hsize
    obtain ⟨order, hord⟩ := exists_bottomUpOrder R
    have hbound : ∀ i : Fin (Fintype.card V), R.depth (R.bot (order i)) ≤ Fintype.card W := by
      intro i
      have hnodup := (R.isTree.isPath_pathTo R.root (R.bot (order i))).support_nodup
      have hlen := SimpleGraph.Walk.length_support (R.isTree.pathTo R.root (R.bot (order i)))
      have hle := hnodup.length_le_card
      rw [R.depth_eq, treeDepth_eq_length]
      omega
    obtain ⟨hmin, htime⟩ := intervalDomSetTime_spec R hpath hord (Fintype.card W) hbound
    exact ⟨order, hord, hmin, by nlinarith⟩

end RepairedLinearTime

end Papers.arxiv_2601_04626
