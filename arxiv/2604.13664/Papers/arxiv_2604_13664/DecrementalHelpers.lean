module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree
public import Papers.arxiv_2604_13664.LoopNesting
public import Papers.arxiv_2604_13664.Defs
public import Papers.arxiv_2604_13664.Incremental

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Decremental Loop-Nesting Localization and Loop Specifications (`arXiv:2604.13664`)

This module provides the structural graph-theoretic localization theorems and worklist loop
specifications supporting **Theorem 4.3** (correctness of Algorithm 3, `removeEdgeLNF`) and the
Section 5 decremental work bounds.

## Main results

* `Papers.arxiv_2604_13664.findLoopHead_congr_of_stop`: invariance of `findLoopHead` under
  updates to children of `h` that target ancestors of `h` or `none`.
* `Papers.arxiv_2604_13664.collectHeaderAncestors_mem_iff`,
  `Papers.arxiv_2604_13664.findFirstInList_spec`: exact specifications of header-chain helpers.
* `Papers.arxiv_2604_13664.naturalLoop_eq_of_not_affected`,
  `Papers.arxiv_2604_13664.strict_anc_localization`,
  `Papers.arxiv_2604_13664.no_reentry_smaller_loop`: structural localization of decremental
  natural-loop changes in reducible flow graphs.
* `Papers.arxiv_2604_13664.seedBackPreds_spec`, `Papers.arxiv_2604_13664.decInnerBFS_spec`,
  `Papers.arxiv_2604_13664.decEvictLoop_eq_of_eq_some_h`,
  `Papers.arxiv_2604_13664.decEvictLoop_spec`: exact specifications and work counters for
  Algorithm 3's seeding, inner BFS, and eviction loops.
-/

public section

namespace Papers.arxiv_2604_13664

section ChainAndCongruence

variable {V : Type*}

/-- If `lh` agrees with `lh₀` except possibly on vertices `u` where `lh₀ u = some h` and `lh u`
is either `none` or `some g` with `isAnc g h = true`, then `findLoopHead lh isAnc k w h` equals
`findLoopHead lh₀ isAnc k w h` for every `k` and `w`. -/
theorem findLoopHead_congr_of_stop {lh₀ lh : V → Option V} {isAnc : V → V → Bool} {h : V}
    (hrefl : isAnc h h = true)
    (hcongr : ∀ u : V, lh u ≠ lh₀ u →
      lh₀ u = some h ∧ (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) :
    ∀ (k : ℕ) (w : V), findLoopHead lh isAnc k w h = findLoopHead lh₀ isAnc k w h
  | 0, _ => rfl
  | k + 1, w => by
    dsimp only [findLoopHead]
    by_cases heq : lh w = lh₀ w
    · rw [heq]
      cases lh₀ w with
      | none => rfl
      | some p =>
        by_cases ha : isAnc p h = true
        · simp only [ha, ↓reduceIte]
        · simp only [Bool.not_eq_true] at ha
          simp only [ha, Bool.false_eq_true, ↓reduceIte]
          exact findLoopHead_congr_of_stop hrefl hcongr k p
    · obtain ⟨h0, h1⟩ := hcongr w heq
      rw [h0]
      dsimp only
      rw [hrefl]
      simp only [↓reduceIte]
      rcases h1 with hnone | ⟨g, hg, hag⟩
      · rw [hnone]
      · rw [hg]; dsimp only; rw [hag]; simp only [↓reduceIte]

/-- Ancestor at step `j` along `lh` starting from `h`. -/
@[expose] def chainAt (lh : V → Option V) (h : V) : ℕ → Option V
  | 0 => some h
  | j + 1 => match chainAt lh h j with
    | none => none
    | some g => lh g

/-- Base step of `chainAt`. -/
theorem chainAt_zero (lh : V → Option V) (h : V) : chainAt lh h 0 = some h := rfl

/-- Recursive step of `chainAt`. -/
theorem chainAt_succ (lh : V → Option V) (h : V) (j : ℕ) :
    chainAt lh h (j + 1) =
      match chainAt lh h j with
      | none => none
      | some g => lh g := rfl

private noncomputable def ancCount [Fintype V] (lh : V → Option V) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => Relation.ReflTransGen (fun a b => lh b = some a) v u).card

private lemma ancCount_pos [Fintype V] (lh : V → Option V) (u : V) : 0 < ancCount lh u := by
  classical
  unfold ancCount
  exact Finset.card_pos.mpr
    ⟨u, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact .refl⟩

private lemma ancCount_le_card [Fintype V] (lh : V → Option V) (u : V) :
    ancCount lh u ≤ Fintype.card V := by
  classical
  unfold ancCount
  exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ])

private lemma ancCount_lt_of_step [Fintype V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v)
    {u p : V} (hp : lh u = some p) :
    ancCount lh p < ancCount lh u := by
  classical
  unfold ancCount
  have hpre_rt : ∀ {a b : V}, Relation.ReflTransGen (fun x y => lh y = some x) a b →
      pre a ≤ pre b := by
    intro a b hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans ih (le_of_lt (hpre _ _ hstep))
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun v hv => ?_, fun hEq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.tail hp
  · have hu_in : u ∈ Finset.univ.filter
        (fun v => Relation.ReflTransGen (fun a b => lh b = some a) v u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact .refl
    rw [← hEq] at hu_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
    have h1 := hpre_rt hu_in
    have h2 := hpre p u hp
    omega

private lemma collectHeaderAncestors_mem_iff_aux [Fintype V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v) :
    ∀ (k : ℕ) (x g : V),
      ancCount lh x ≤ k →
      (g ∈ collectHeaderAncestors lh k x ↔
        Relation.ReflTransGen (fun a b => lh b = some a) g x)
  | 0, x, g, hcard => by
    have hpos := ancCount_pos lh x
    omega
  | k + 1, x, g, hcard => by
    rw [collectHeaderAncestors_succ]
    cases hx : lh x with
    | none =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact .refl
      · intro hrt
        rcases hrt.cases_tail with rfl | ⟨p, _, hpx⟩
        · rfl
        · rw [hx] at hpx; cases hpx
    | some p =>
      simp only [List.mem_cons]
      have hlt := ancCount_lt_of_step hpre hx
      rw [collectHeaderAncestors_mem_iff_aux hpre k p g (by omega)]
      constructor
      · rintro (rfl | hgp)
        · exact .refl
        · exact hgp.tail hx
      · intro hrt
        rcases hrt.cases_tail with rfl | ⟨q, hgq, hqx⟩
        · exact Or.inl rfl
        · rw [hx, Option.some.injEq] at hqx
          subst hqx
          exact Or.inr hgq

/-- Exact membership characterization of `collectHeaderAncestors` under acyclic `lh`. -/
theorem collectHeaderAncestors_mem_iff [Fintype V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v) (x g : V) :
    g ∈ collectHeaderAncestors lh (Fintype.card V + 1) x ↔
      Relation.ReflTransGen (fun a b => lh b = some a) g x :=
  collectHeaderAncestors_mem_iff_aux hpre _ x g (Nat.le_succ_of_le (ancCount_le_card lh x))

private lemma findFirstInList_spec_aux [Fintype V] [DecidableEq V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v) (ancX : List V) :
    ∀ (k : ℕ) (y : V),
      ancCount lh y ≤ k →
      match findFirstInList lh ancX k (some y) with
      | none => ∀ g : V, Relation.ReflTransGen (fun a b => lh b = some a) g y → g ∉ ancX
      | some h =>
        h ∈ ancX ∧ Relation.ReflTransGen (fun a b => lh b = some a) h y ∧
          ∀ g : V, Relation.ReflTransGen (fun a b => lh b = some a) g y → g ∈ ancX →
            Relation.ReflTransGen (fun a b => lh b = some a) g h
  | 0, y, hcard => by
    have hpos := ancCount_pos lh y
    omega
  | k + 1, y, hcard => by
    rw [findFirstInList_some]
    split_ifs with hy
    · exact ⟨hy, .refl, fun g hgy _ => hgy⟩
    · cases hly : lh y with
      | none =>
        cases k with
        | zero =>
          rw [findFirstInList_zero]
          intro g hgy hgmem
          rcases hgy.cases_tail with rfl | ⟨p, _, hpy⟩
          · exact hy hgmem
          · rw [hly] at hpy; cases hpy
        | succ k' =>
          rw [findFirstInList_none]
          intro g hgy hgmem
          rcases hgy.cases_tail with rfl | ⟨p, _, hpy⟩
          · exact hy hgmem
          · rw [hly] at hpy; cases hpy
      | some p =>
        have hlt := ancCount_lt_of_step hpre hly
        have ih := findFirstInList_spec_aux hpre ancX k p (by omega)
        cases hres : findFirstInList lh ancX k (some p) with
        | none =>
          rw [hres] at ih
          intro g hgy hgmem
          rcases hgy.cases_tail with rfl | ⟨q, hgq, hqy⟩
          · exact hy hgmem
          · rw [hly, Option.some.injEq] at hqy; subst hqy
            exact ih g hgq hgmem
        | some h =>
          rw [hres] at ih
          refine ⟨ih.1, ih.2.1.tail hly, fun g hgy hgmem => ?_⟩
          rcases hgy.cases_tail with rfl | ⟨q, hgq, hqy⟩
          · exact absurd hgmem hy
          · rw [hly, Option.some.injEq] at hqy; subst hqy
            exact ih.2.2 g hgq hgmem

/-- Exact specification of `findFirstInList` under acyclic `lh`. -/
theorem findFirstInList_spec [Fintype V] [DecidableEq V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v) (ancX : List V) (y : V) :
    match findFirstInList lh ancX (Fintype.card V + 1) (some y) with
    | none => ∀ g : V, Relation.ReflTransGen (fun a b => lh b = some a) g y → g ∉ ancX
    | some h =>
      h ∈ ancX ∧ Relation.ReflTransGen (fun a b => lh b = some a) h y ∧
        ∀ g : V, Relation.ReflTransGen (fun a b => lh b = some a) g y → g ∈ ancX →
          Relation.ReflTransGen (fun a b => lh b = some a) g h :=
  findFirstInList_spec_aux hpre ancX _ y (Nat.le_succ_of_le (ancCount_le_card lh y))

/-- Every `g` appearing at `chainAt lh h j = some g` is a `lh`-ancestor of `h`. -/
theorem chainAt_reflTransGen {lh : V → Option V} {h : V} :
    ∀ {j : ℕ} {g : V}, chainAt lh h j = some g →
      Relation.ReflTransGen (fun a b => lh b = some a) g h
  | 0, g, hg => by
    simp only [chainAt, Option.some.injEq] at hg; rw [hg]
  | j + 1, g, hg => by
    dsimp only [chainAt] at hg
    cases hprev : chainAt lh h j with
    | none => rw [hprev] at hg; cases hg
    | some p =>
      rw [hprev] at hg
      exact Relation.ReflTransGen.head hg (chainAt_reflTransGen hprev)

/-- Every `lh`-ancestor `g` of `h` appears at some index `j` in `chainAt lh h`. -/
theorem exists_chainAt_of_reflTransGen {lh : V → Option V} {h g : V}
    (hrt : Relation.ReflTransGen (fun a b => lh b = some a) g h) :
    ∃ j : ℕ, chainAt lh h j = some g := by
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + 1, by dsimp only [chainAt]; rw [hj]; exact hab⟩

/-- Strict monotonicity of `TransGen` along `chainAt`. -/
theorem chainAt_transGen_of_lt {lh : V → Option V} {h : V} :
    ∀ {i j : ℕ} {g₁ g₂ : V}, i < j → chainAt lh h i = some g₁ → chainAt lh h j = some g₂ →
      Relation.TransGen (fun a b => lh b = some a) g₂ g₁
  | i, 0, _, _, hlt, _, _ => by omega
  | i, j + 1, g₁, g₂, hlt, hi, hj => by
    dsimp only [chainAt] at hj
    cases hp : chainAt lh h j with
    | none => rw [hp] at hj; cases hj
    | some p =>
      rw [hp] at hj
      by_cases hij : i = j
      · subst hij
        rw [hi, Option.some.injEq] at hp
        subst hp
        exact .single hj
      · exact Relation.TransGen.head hj (chainAt_transGen_of_lt (by omega) hi hp)

/-- Strict inequality of `pre` values along `chainAt` when `lh` decreases `pre`. -/
theorem chainAt_pre_lt {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v)
    {h g₁ g₂ : V} {i j : ℕ} (hlt : i < j)
    (hi : chainAt lh h i = some g₁) (hj : chainAt lh h j = some g₂) :
    pre g₂ < pre g₁ := by
  have haux : ∀ {a b : V}, Relation.TransGen (fun x y => lh y = some x) a b → pre a < pre b := by
    intro a b ht
    induction ht with
    | single hstep => exact hpre _ _ hstep
    | tail _ hstep ih => exact lt_trans ih (hpre _ _ hstep)
  exact haux (chainAt_transGen_of_lt hlt hi hj)

/-- If `chainAt lh h i = none`, then `chainAt lh h j = none` for all `j ≥ i`. -/
theorem chainAt_none_of_le {lh : V → Option V} {h : V} {i j : ℕ} (hle : i ≤ j)
    (hnone : chainAt lh h i = none) : chainAt lh h j = none := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact hnone
  | succ j ih =>
    by_cases hEq : i = j + 1
    · subst hEq; exact hnone
    · dsimp only [chainAt]
      rw [ih (by omega)]

/-- Under acyclic `lh`, `chainAt lh h j = some g` implies `j < Fintype.card V`. -/
theorem chainAt_index_lt_card [Fintype V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v)
    {h g : V} {j : ℕ} (hj : chainAt lh h j = some g) : j < Fintype.card V := by
  have haux : ∀ m : ℕ, ∀ u : V, chainAt lh h m = some u →
      m + ancCount lh u ≤ Fintype.card V := by
    intro m
    induction m with
    | zero =>
      intro u _
      simpa using ancCount_le_card lh u
    | succ m ih =>
      intro u hu
      dsimp only [chainAt] at hu
      cases hp : chainAt lh h m with
      | none => rw [hp] at hu; cases hu
      | some p =>
        rw [hp] at hu
        have hlt := ancCount_lt_of_step hpre hu
        have hih := ih p hp
        omega
  have h1 := haux j g hj
  have hpos := ancCount_pos lh g
  omega

/-- Ancestor-chain entries beyond `Fintype.card V - 1` are `none`. -/
theorem chainAt_none_of_ge_card [Fintype V]
    {lh : V → Option V} {pre : V → ℕ}
    (hpre : ∀ u v : V, lh v = some u → pre u < pre v)
    (h : V) {j : ℕ} (hj : Fintype.card V ≤ j) : chainAt lh h j = none := by
  cases hval : chainAt lh h j with
  | none => rfl
  | some g =>
    have hlt := chainAt_index_lt_card hpre hval
    omega

end ChainAndCongruence

section DecrementalLocalization

variable {V : Type*}

private lemma strict_dominates_walk_avoids {G : Digraph V} {r b h : V}
    (hrb : Relation.ReflTransGen G.Adj r b) (hdom : Dominates G r b h) (hne : b ≠ h) :
    ∃ lrb, IsWalk G r b lrb ∧ h ∉ lrb := by
  obtain ⟨l₀, hl₀⟩ := exists_isWalk_of_reflTransGen hrb
  obtain ⟨lrb, _, hlrb, _, _, _, hno_b, _⟩ := hl₀.split_first hl₀.getLast_mem
  refine ⟨lrb, hlrb, fun hh => ?_⟩
  obtain ⟨lrh, _, hlrh, _, _, _, _, hsub_drop⟩ := hlrb.split_first hh
  exact absurd rfl (hno_b b (hsub_drop hne.symm b (hdom.mem hlrh)))

private lemma walk_split_avoid_head {G : Digraph V} {h w b : V} {lp : List V}
    (hl : IsWalk G h w lp) (havoid : ∀ x ∈ lp.tail, x ≠ h) (hb : b ∈ lp) (hbh : b ≠ h) :
    ∃ l, IsWalk G b w l ∧ ∀ x ∈ l, x ≠ h := by
  cases lp with
  | nil => exact absurd rfl hl.ne_nil
  | cons a rest =>
    have ha : a = h := Option.some.inj hl.head?
    subst ha
    have hbrest : b ∈ rest := by
      rcases List.mem_cons.mp hb with rfl | hr
      · exact absurd rfl hbh
      · exact hr
    cases rest with
    | nil => simp at hbrest
    | cons c cs =>
      have htail : IsWalk G c w (c :: cs) :=
        isWalk_iff.mpr ⟨(List.isChain_cons_cons.mp hl.isChain).2, rfl, by simpa using hl.getLast?⟩
      obtain ⟨_, l₂, _, hl₂, _, hsub, _, _⟩ := htail.split_first hbrest
      refine ⟨l₂, hl₂, fun x hx => havoid x ?_⟩
      simpa using hsub x hx

/-- Splitting a `g`-avoiding `G₀`-reachability path across the deleted edge `(x, y)`:
either it avoids `(x, y)` completely (so it lies in `deleteEdge G₀ x y`), or its prefix up to
the first use of `(x, y)` lies in `deleteEdge G₀ x y` and `G₀.Adj x y`. -/
theorem reflTransGen_deleteEdge_split {G₀ : Digraph V} {x y g u v : V}
    (hrt : Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ g ∧ b ≠ g) u v) :
    Relation.ReflTransGen (fun a b => (deleteEdge G₀ x y).Adj a b ∧ a ≠ g ∧ b ≠ g) u v ∨
      (G₀.Adj x y ∧ x ≠ g ∧ y ≠ g ∧
        Relation.ReflTransGen (fun a b => (deleteEdge G₀ x y).Adj a b ∧ a ≠ g ∧ b ≠ g) u x ∧
        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ g ∧ b ≠ g) y v) := by
  classical
  induction hrt with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    rcases ih with hG | ⟨hxy0, hxg, hyg, hux, hyc⟩
    · by_cases hxy : c = x ∧ d = y
      · rcases hxy with ⟨rfl, rfl⟩
        exact Or.inr ⟨hcd.1, hcd.2.1, hcd.2.2, hG, .refl⟩
      · exact Or.inl (hG.tail ⟨⟨hcd.1, hxy⟩, hcd.2.1, hcd.2.2⟩)
    · exact Or.inr ⟨hxy0, hxg, hyg, hux, hyc.tail hcd⟩

/-- Under edge deletion keeping flow-graph reachability, back-edge status of every surviving edge
is invariant between `D₀` and any post-deletion DFS tree `D`. -/
theorem deleteEdge_backEdge_iff [Finite V] {G₀ : Digraph V} {r x y : V}
    (hred₀ : IsReducible G₀ r) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {u v : V} (huv : (deleteEdge G₀ x y).Adj u v) :
    IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u :=
  (isTreeAncestor_iff_of_reducible_supergraph (deleteEdge_le G₀ x y) hG
    (hred₀.anti (deleteEdge_le G₀ x y)) hred₀ D D₀ huv).symm

/-- Every natural loop of `(deleteEdge G₀ x y, D)` is a subset of the corresponding natural loop
of `(G₀, D₀)`. -/
theorem deleteEdge_naturalLoop_subset [Finite V] {G₀ : Digraph V} {r x y : V}
    (hred₀ : IsReducible G₀ r) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r) (g : V) :
    naturalLoop (deleteEdge G₀ x y) D g ⊆ naturalLoop G₀ D₀ g := by
  have hle := deleteEdge_le G₀ x y
  have hbe : ∀ {u v : V}, (deleteEdge G₀ x y).Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) :=
    fun huv => deleteEdge_backEdge_iff hred₀ hG D₀ D huv
  intro v hv
  obtain ⟨hb, hcases⟩ := mem_naturalLoop_iff.mp hv
  obtain ⟨z0, hz0_ne, hz0_adj, hz0_anc⟩ := hasBackEdge_iff.mp hb
  have hb0 : HasBackEdge G₀ D₀ g :=
    hasBackEdge_iff.mpr ⟨z0, hz0_ne, hle hz0_adj, (hbe hz0_adj).mp hz0_anc⟩
  rw [mem_naturalLoop_iff]
  refine ⟨hb0, ?_⟩
  rcases hcases with rfl | ⟨z, hzg, hz_adj, hz_anc, hvz⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨z, hzg, hle hz_adj, (hbe hz_adj).mp hz_anc, ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ hs => ⟨hle hs.1, hs.2.1, hs.2.2⟩) _ _ hvz

/-- Every pre-deletion `state₀.loopHeaders` relation remains a strict dominator and DFS-tree
ancestor in `(deleteEdge G₀ x y, D)`. -/
theorem deleteEdge_loopHeader_anc {G₀ : Digraph V} {r x y : V}
    (hred₀ : IsReducible G₀ r) (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    {z g : V} (hg : state₀.loopHeaders z = some g) :
    g ≠ z ∧ Dominates (deleteEdge G₀ x y) r g z ∧ IsTreeAncestor D.tree g z ∧
      D.pre g < D.pre z := by
  have hne := (hval₀.mem_naturalLoop_of_loopHeader hg).1
  have hdom := dominates_mono (deleteEdge_le G₀ x y) (hval₀.dominates_of_loopHeader hred₀ hg)
  have hanc := dominates_implies_isTreeAncestor D hdom
  exact ⟨hne, hdom, hanc, (D.strict_interval_iff.mpr ⟨hne, hanc⟩).1⟩

/-- If `g` is not an affected header (`¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧
y ∈ naturalLoop G₀ D₀ g)`), then deleting `(x, y)` changes neither `HasBackEdge` nor
`naturalLoop` at `g`. -/
theorem naturalLoop_eq_of_not_affected [Finite V] {G₀ : Digraph V} {r x y : V}
    (hred₀ : IsReducible G₀ r) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {g : V} (hnot : ¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g)) :
    (HasBackEdge (deleteEdge G₀ x y) D g ↔ HasBackEdge G₀ D₀ g) ∧
      naturalLoop (deleteEdge G₀ x y) D g = naturalLoop G₀ D₀ g := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hbe_iff : ∀ {u v : V}, G.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) :=
    fun huv => deleteEdge_backEdge_iff hred₀ hG D₀ D huv
  have hback_not_xy : ∀ z : V, z ≠ g → G₀.Adj z g → IsTreeAncestor D₀.tree g z →
      ¬ (z = x ∧ g = y) := by
    rintro z hzg hzg_adj hanc ⟨rfl, rfl⟩
    have hx_in : z ∈ naturalLoop G₀ D₀ g := mem_naturalLoop_of_backEdge hzg hzg_adj hanc
    exact hnot ⟨hzg.symm, hx_in, mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hx_in)⟩
  have hhb : HasBackEdge G D g ↔ HasBackEdge G₀ D₀ g := by
    rw [hasBackEdge_iff, hasBackEdge_iff]
    constructor
    · rintro ⟨z, hzg, hzG, hanc⟩
      exact ⟨z, hzg, hle hzG, (hbe_iff hzG).mp hanc⟩
    · rintro ⟨z, hzg, hz0, hanc0⟩
      have hzG : G.Adj z g := ⟨hz0, hback_not_xy z hzg hz0 hanc0⟩
      exact ⟨z, hzg, hzG, (hbe_iff hzG).mpr hanc0⟩
  refine ⟨hhb, Set.Subset.antisymm (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g) fun v hv => ?_⟩
  obtain ⟨hb0, hcases⟩ := mem_naturalLoop_iff.mp hv
  rcases hcases with rfl | ⟨z, hzg, hz0, hanc0, hvz⟩
  · exact mem_naturalLoop_self.mpr (hhb.mpr hb0)
  · have hzG : G.Adj z g := ⟨hz0, hback_not_xy z hzg hz0 hanc0⟩
    have hz_inG : z ∈ naturalLoop G D g :=
      mem_naturalLoop_of_backEdge hzg hzG ((hbe_iff hzG).mpr hanc0)
    rcases reflTransGen_deleteEdge_split (x := x) (y := y) hvz with hG_rt | ⟨hxy0, hxg, hyg, _, hyz⟩
    · exact mem_naturalLoop_of_reflTransGen hG_rt hz_inG
    · exfalso
      have hy_in : y ∈ naturalLoop G₀ D₀ g :=
        mem_naturalLoop_of_reflTransGen hyz (mem_naturalLoop_of_backEdge hzg hz0 hanc0)
      have hx_in : x ∈ naturalLoop G₀ D₀ g := mem_naturalLoop_of_adj_ne hxy0 hy_in hyg hxg
      exact hnot ⟨hxg.symm, hx_in, hy_in⟩

/-- **Strict-ancestor localization**: if `h` is an affected header (`x ∈ naturalLoop G₀ D₀ h`,
`y ∈ naturalLoop G₀ D₀ h`), then for every strict `state₀`-ancestor `g` of `h`:
1. `HasBackEdge (deleteEdge G₀ x y) D g` still holds,
2. `h ∈ naturalLoop (deleteEdge G₀ x y) D g`, and
3. every vertex outside `naturalLoop G₀ D₀ h` has unchanged membership in `naturalLoop _ _ g`. -/
theorem strict_anc_localization [Finite V] {G₀ : Digraph V} {r x y h g : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hh_x : x ∈ naturalLoop G₀ D₀ h) (hh_y : y ∈ naturalLoop G₀ D₀ h)
    (hg_anc : IsLoopAncestor state₀ g h) (hg_ne : g ≠ h) :
    HasBackEdge (deleteEdge G₀ x y) D g ∧
      h ∈ naturalLoop (deleteEdge G₀ x y) D g ∧
      ∀ v : V, v ∉ naturalLoop G₀ D₀ h →
        (v ∈ naturalLoop (deleteEdge G₀ x y) D g ↔ v ∈ naturalLoop G₀ D₀ g) := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hbe_iff : ∀ {u v : V}, G.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) :=
    fun huv => deleteEdge_backEdge_iff hred₀ hG D₀ D huv
  have hback_g0 : HasBackEdge G₀ D₀ g := by
    rcases (isLoopAncestor_iff.mp hg_anc).cases_head with hEq | ⟨p, hgp, _⟩
    · exact absurd hEq hg_ne
    · exact hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader hgp).2
  have hh_in_g0 : h ∈ naturalLoop G₀ D₀ g :=
    hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback_g0 hg_anc
  have hy_ne_g : y ≠ g := by
    intro hEq
    exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hg_ne.symm hh_in_g0).2 (hEq ▸ hh_y)
  have hback_surv : ∀ z : V, z ≠ g → G₀.Adj z g → IsTreeAncestor D₀.tree g z →
      G.Adj z g ∧ IsTreeAncestor D.tree g z := by
    intro z hzg hz0 hanc0
    have hzG : G.Adj z g := ⟨hz0, fun ⟨_, hEq⟩ => hy_ne_g hEq.symm⟩
    exact ⟨hzG, (hbe_iff hzG).mpr hanc0⟩
  have hback_g : HasBackEdge G D g := by
    obtain ⟨z, hzg, hz0, hanc0⟩ := hasBackEdge_iff.mp hback_g0
    obtain ⟨hzG, hanc⟩ := hback_surv z hzg hz0 hanc0
    exact hasBackEdge_iff.mpr ⟨z, hzg, hzG, hanc⟩
  have h_hy_walk : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ g ∧ b ≠ g) h y := by
    have hdom_hy : Dominates G r h y :=
      dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hh_y)
    have hdom_gh : Dominates G r g h :=
      dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hh_in_g0)
    obtain ⟨lry, hlry⟩ := exists_isWalk_of_reflTransGen (hG.reachable y)
    obtain ⟨h', _, lhy, hh'_mem, _, hlhy, _, _, hlhy_avoid⟩ :=
      hlry.split_last_set (S := {h}) ⟨h, hdom_hy.mem hlry, Set.mem_singleton h⟩
    have hh'_eq : h' = h := Set.mem_singleton_iff.mp hh'_mem
    subst h'
    have hg_notin : g ∉ lhy := by
      intro hg_mem
      obtain ⟨lgy, hlgy, hlgy_avoid⟩ := walk_split_avoid_head hlhy
        (fun u hu hEq => hlhy_avoid u hu (Set.mem_singleton_iff.mpr hEq)) hg_mem hg_ne
      obtain ⟨lrg, hlrg, hlrg_no⟩ := strict_dominates_walk_avoids (hG.reachable g) hdom_gh hg_ne
      have hcomb := hlrg.append hlgy
      have hh_mem := hdom_hy.mem hcomb
      rw [IsWalk.mem_append_iff hlgy.ne_nil (hlrg.getLast?.trans hlgy.head?.symm)] at hh_mem
      exact hh_mem.elim hlrg_no (fun hh => hlgy_avoid h hh rfl)
    exact hlhy.avoid_set_reflTransGen (S := {g})
      (fun u hu hug => hg_notin (Set.mem_singleton_iff.mp hug ▸ hu))
  have hh_in_g : h ∈ naturalLoop G D g := by
    obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hh_in_g0
    rcases hcases with rfl | ⟨z, hzg, hz0, hanc0, hhz⟩
    · exact absurd rfl hg_ne.symm
    · obtain ⟨hzG, hanc⟩ := hback_surv z hzg hz0 hanc0
      have hz_inG : z ∈ naturalLoop G D g := mem_naturalLoop_of_backEdge hzg hzG hanc
      have hex_last : ∀ {a b : V},
          Relation.ReflTransGen (fun u v => G₀.Adj u v ∧ u ≠ g ∧ v ≠ g) a b →
          Relation.ReflTransGen (fun u v => G.Adj u v ∧ u ≠ g ∧ v ≠ g) a b ∨
            Relation.ReflTransGen (fun u v => G.Adj u v ∧ u ≠ g ∧ v ≠ g) y b := by
        intro a b hrt
        classical
        induction hrt with
        | refl => exact Or.inl .refl
        | @tail c d _ hcd ih =>
          by_cases hxy : c = x ∧ d = y
          · rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr .refl
          · have hstep : G.Adj c d ∧ c ≠ g ∧ d ≠ g := ⟨⟨hcd.1, hxy⟩, hcd.2.1, hcd.2.2⟩
            rcases ih with h1 | h2
            · exact Or.inl (h1.tail hstep)
            · exact Or.inr (h2.tail hstep)
      rcases hex_last hhz with h1 | h2
      · exact mem_naturalLoop_of_reflTransGen h1 hz_inG
      · exact mem_naturalLoop_of_reflTransGen (h_hy_walk.trans h2) hz_inG
  refine ⟨hback_g, hh_in_g, fun v hv_not_h => ?_⟩
  refine ⟨fun hvG => deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hvG, fun hv0 => ?_⟩
  by_cases hvg : v = g
  · rw [hvg]; exact mem_naturalLoop_self.mpr hback_g
  obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hv0
  rcases hcases with rfl | ⟨z, hzg, hz0, hanc0, hvz⟩
  · exact absurd rfl hvg
  · obtain ⟨hzG, hanc⟩ := hback_surv z hzg hz0 hanc0
    have hz_inG : z ∈ naturalLoop G D g := mem_naturalLoop_of_backEdge hzg hzG hanc
    rcases reflTransGen_deleteEdge_split (x := x) (y := y) hvz with hG_rt | ⟨_, hxg, _, hvx, _⟩
    · exact mem_naturalLoop_of_reflTransGen hG_rt hz_inG
    · obtain ⟨lvx, hlvx, hlvx_avoid⟩ := reflTransGen_avoid_to_walk hvg hvx
      have hh_mem_lvx : h ∈ lvx := by
        by_contra hh_notin
        have hvx0 : Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) v x :=
          (hlvx.mono hle).avoid_set_reflTransGen (S := {h})
            (fun u hu huh => hh_notin (Set.mem_singleton_iff.mp huh ▸ hu))
        exact hv_not_h (mem_naturalLoop_of_reflTransGen hvx0 hh_x)
      obtain ⟨lvh, _, hlvh, _, hlvh_sub, _, _, _⟩ := hlvx.split_first hh_mem_lvx
      have hvh_rt : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ g ∧ b ≠ g) v h :=
        hlvh.avoid_set_reflTransGen (S := {g})
          (fun u hu hug => hlvx_avoid u (hlvh_sub u hu) (Set.mem_singleton_iff.mp hug))
      exact mem_naturalLoop_of_reflTransGen hvh_rt hh_in_g

/-- **No-reentry key lemma**: if `v` has `state₀.loopHeaders v = some h`, lies outside every
surviving loop `naturalLoop G D h_i` for `i < j`, and `l` is an `h_j`-free `G`-walk from `v` to
`z ∈ naturalLoop G D h_j`, then no vertex of `l` lies in any `naturalLoop G D h_i` (`i < j`). -/
theorem no_reentry_smaller_loop [Finite V] {G₀ : Digraph V} {r x y h h_j z : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    {j : ℕ} (hj : chainAt state₀.loopHeaders h j = some h_j)
    {v : V} (hv_lh : state₀.loopHeaders v = some h)
    (hv_out : ∀ i < j, ∀ g : V, chainAt state₀.loopHeaders h i = some g →
      v ∉ naturalLoop (deleteEdge G₀ x y) D g)
    {l : List V} (hl : IsWalk (deleteEdge G₀ x y) v z l)
    (hl_avoid : ∀ u ∈ l, u ≠ h_j)
    (hz_in : z ∈ naturalLoop (deleteEdge G₀ x y) D h_j) :
    ∀ u ∈ l, ∀ i < j, ∀ g : V, chainAt state₀.loopHeaders h i = some g →
      u ∉ naturalLoop (deleteEdge G₀ x y) D g := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hred : IsReducible G r := hred₀.anti hle
  intro u hu_mem i hi_lt g_i hg_i hu_in
  let A : Set V := { q | ∃ k < j, ∃ g : V, chainAt state₀.loopHeaders h k = some g ∧
    q ∈ naturalLoop G D g }
  obtain ⟨q, l₁, _, hqA, hl₁, _, hl₁_sub, _, hl₁_drop⟩ :=
    hl.split_first_set (S := A) ⟨u, hu_mem, i, hi_lt, g_i, hg_i, hu_in⟩
  obtain ⟨k, hk_lt, g_k, hg_k, hq_in⟩ := hqA
  have hv_notin : v ∉ A := by
    rintro ⟨k', hk', g', hg', hv'⟩; exact hv_out k' hk' g' hg' hv'
  have hqv : q ≠ v := fun hEq => hv_notin (hEq ▸ ⟨k, hk_lt, g_k, hg_k, hq_in⟩)
  have hl₁_len : 2 ≤ l₁.length := by
    cases l₁ with
    | nil => exact absurd rfl hl₁.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v := Option.some.inj hl₁.head?
        have h2 : a = q := Option.some.inj hl₁.getLast?
        exact absurd (h2.symm.trans h1) hqv
      | cons _ _ => simp
  obtain ⟨w, hvw, hwq, hvw_sub⟩ := hl₁.dropLast_snoc hl₁_len
  have hw_notin : w ∉ A := hl₁_drop.1 w hvw.getLast_mem
  have hq_eq : q = g_k := by
    by_contra hne
    have hw_ne_gk : w ≠ g_k := fun hEq =>
      hw_notin ⟨k, hk_lt, g_k, hg_k, by
        rw [hEq]; exact mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hq_in)⟩
    exact hw_notin ⟨k, hk_lt, g_k, hg_k, mem_naturalLoop_of_adj_ne hwq hq_in hne hw_ne_gk⟩
  subst q
  -- Build closed `G`-walk `c` from `g_k` through `v` back to `g_k`!
  have hv_anc_gk : IsLoopAncestor state₀ g_k v :=
    IsValidLNF.isLoopAncestor_trans (isLoopAncestor_iff.mpr (chainAt_reflTransGen hg_k))
      (IsValidLNF.isLoopAncestor_of_loopHeader hv_lh)
  have hdom_gkv : Dominates G r g_k v :=
    dominates_mono hle (hval₀.dominates_of_isLoopAncestor hred₀ hv_anc_gk)
  obtain ⟨ltree, hltree_T⟩ :=
    exists_isWalk_of_isTreeAncestor (dominates_implies_isTreeAncestor D hdom_gkv)
  have hltree : IsWalk G g_k v ltree := hltree_T.mono D.le
  have hc : IsWalk G g_k g_k (ltree ++ l₁.tail) := hltree.append hl₁
  have hv_mem_c : v ∈ ltree ++ l₁.tail := by
    rw [IsWalk.mem_append_iff hl₁.ne_nil (hltree.getLast?.trans hl₁.head?.symm)]
    exact Or.inl hltree.getLast_mem
  have hgk_mem_c : g_k ∈ ltree ++ l₁.tail := hc.head_mem
  have hv_ne_gk : v ≠ g_k := fun hEq => hv_out k hk_lt g_k hg_k (hEq ▸ hq_in)
  obtain ⟨g, hg_mem_c, hg_back, hg_all⟩ :=
    IsValidLNF.mem_naturalLoop_of_cycle D hc hgk_mem_c ⟨v, hv_mem_c, hv_ne_gk⟩
  have hv_in_g : v ∈ naturalLoop G D g := hg_all v hv_mem_c
  have hgk_in_g : g_k ∈ naturalLoop G D g := hg_all g_k hgk_mem_c
  by_cases hggk : g = g_k
  · subst hggk; exact hv_out k hk_lt g hg_k hv_in_g
  -- `g ≠ g_k`, so `g` cannot lie on `ltree` (where `D.pre g_k ≤ D.pre u`), hence `g ∈ l₁ ⊆ l`!
  have hg_lt_gk : D.pre g < D.pre g_k :=
    (D.strict_interval_iff.mpr ⟨hggk, isTreeAncestor_of_mem_naturalLoop hred hgk_in_g⟩).1
  have hg_mem_l : g ∈ l := by
    rw [IsWalk.mem_append_iff hl₁.ne_nil (hltree.getLast?.trans hl₁.head?.symm)] at hg_mem_c
    rcases hg_mem_c with hg_tr | hg_l1
    · exfalso
      obtain ⟨lpre, _, hlpre, _, _, _, _, _⟩ := hltree_T.split_first hg_tr
      have hanc_gkg : IsTreeAncestor D.tree g_k g := hlpre.isTreeAncestor
      have hle_pre : D.pre g_k ≤ D.pre g := by
        by_cases hEq : g_k = g
        · rw [hEq]
        · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hanc_gkg⟩).1
      omega
    · exact hl₁_sub g hg_l1
  -- Since `g ∈ l`, `g →* z` avoids `h_j`, so `g ∈ naturalLoop G D h_j` and `g ≠ h_j`!
  obtain ⟨_, lg_z, _, hlgz, _, hlgz_sub, _, _⟩ := hl.split_first hg_mem_l
  have hg_in_hj : g ∈ naturalLoop G D h_j :=
    mem_naturalLoop_of_reflTransGen
      (hlgz.avoid_set_reflTransGen (S := {h_j})
        (fun a ha hah => hl_avoid a (hlgz_sub a ha) (Set.mem_singleton_iff.mp hah))) hz_in
  have hg_ne_hj : g ≠ h_j := hl_avoid g hg_mem_l
  -- Thus `g` lies strictly between `g_k` and `h_j` on `chainAt state₀.loopHeaders h`!
  have hgk_in_g0 : g_k ∈ naturalLoop G₀ D₀ g :=
    deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hgk_in_g
  have hg_anc_gk : IsLoopAncestor state₀ g g_k :=
    (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
      (hasBackEdge_of_mem_naturalLoop hgk_in_g0)).mp hgk_in_g0
  have hg_anc_h : IsLoopAncestor state₀ g h :=
    IsValidLNF.isLoopAncestor_trans hg_anc_gk (isLoopAncestor_iff.mpr (chainAt_reflTransGen hg_k))
  obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hg_anc_h)
  have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hg_in_hj0 : g ∈ naturalLoop G₀ D₀ h_j :=
    deleteEdge_naturalLoop_subset hred₀ hG D₀ D h_j hg_in_hj
  have hpre_hj_g : D.pre h_j < D.pre g :=
    (D.strict_interval_iff.mpr ⟨hg_ne_hj.symm, isTreeAncestor_of_mem_naturalLoop hred hg_in_hj⟩).1
  have hm_lt_j : m < j := by
    by_contra hge
    push Not at hge
    by_cases hEq : m = j
    · subst hEq; rw [hm, Option.some.injEq] at hj; exact hg_ne_hj hj
    · have hlt := chainAt_pre_lt hpre_lh (by omega : j < m) hj hm
      omega
  exact hv_out m hm_lt_j g hm hv_in_g

end DecrementalLocalization

section DecrementalLoops

variable {V : Type*}

private lemma seedBackPreds_fold_spec [DecidableEq V]
    (isAnc : V → V → Bool) (lh : V → Option V) (cardV : ℕ) (h target : V)
    (allowedHead : V → Bool) (loopBody : List V) :
    ∀ (xs wl₀ : List V),
      wl₀.Nodup →
      (∀ u ∈ wl₀, allowedHead u = true ∧ u ∉ loopBody) →
      let res := xs.foldl
        (fun wl z =>
          if z == target then wl
          else if isAnc target z then
            let v := findLoopHead lh isAnc cardV z h
            if allowedHead v && !(v ∈ loopBody) && !(v ∈ wl) then wl ++ [v] else wl
          else wl) wl₀
      res.Nodup ∧
        ∀ v : V, v ∈ res ↔
          v ∈ wl₀ ∨
            ∃ z ∈ xs, z ≠ target ∧ isAnc target z = true ∧
              v = findLoopHead lh isAnc cardV z h ∧ allowedHead v = true ∧ v ∉ loopBody
  | [], wl₀, hnd, _ => by
    refine ⟨hnd, fun v => ?_⟩
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | z :: zs, wl₀, hnd, hok => by
    dsimp only [List.foldl_cons]
    by_cases hzt : (z == target) = true
    · simp only [hzt, ↓reduceIte]
      obtain ⟨hnd', hiff⟩ := seedBackPreds_fold_spec isAnc lh cardV h target allowedHead loopBody
        zs wl₀ hnd hok
      refine ⟨hnd', fun v => ?_⟩
      rw [hiff v]
      have hEq : z = target := beq_iff_eq.mp hzt
      constructor
      · rintro (h1 | ⟨z', hz', hne, hanc, hv, ha, hb⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨z', List.mem_cons_of_mem z hz', hne, hanc, hv, ha, hb⟩
      · rintro (h1 | ⟨z', hz', hne, hanc, hv, ha, hb⟩)
        · exact Or.inl h1
        · rcases List.mem_cons.mp hz' with rfl | hz'
          · exact absurd hEq hne
          · exact Or.inr ⟨z', hz', hne, hanc, hv, ha, hb⟩
    · simp only [Bool.not_eq_true] at hzt
      have hzne : z ≠ target := fun hEq => by simp [hEq] at hzt
      simp only [hzt, Bool.false_eq_true, ↓reduceIte]
      by_cases hanc : isAnc target z = true
      · simp only [hanc, ↓reduceIte]
        set v0 := findLoopHead lh isAnc cardV z h
        by_cases hcond : (allowedHead v0 && !(v0 ∈ loopBody) && !(v0 ∈ wl₀)) = true
        · simp only [hcond, ↓reduceIte]
          have h1 : allowedHead v0 = true ∧ v0 ∉ loopBody ∧ v0 ∉ wl₀ := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
            exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
          have hnd₁ : (wl₀ ++ [v0]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton v0, fun a ha b hb => ?_⟩
            rw [List.mem_singleton.mp hb]
            exact fun hEq => h1.2.2 (hEq ▸ ha)
          have hok₁ : ∀ u ∈ wl₀ ++ [v0], allowedHead u = true ∧ u ∉ loopBody := by
            intro u hu
            rcases List.mem_append.mp hu with h0 | h2
            · exact hok u h0
            · rw [List.mem_singleton.mp h2]; exact ⟨h1.1, h1.2.1⟩
          obtain ⟨hnd', hiff⟩ := seedBackPreds_fold_spec isAnc lh cardV h target allowedHead
            loopBody zs (wl₀ ++ [v0]) hnd₁ hok₁
          refine ⟨hnd', fun v => ?_⟩
          rw [hiff v]
          constructor
          · rintro (hmem | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
            · rcases List.mem_append.mp hmem with h0 | h2
              · exact Or.inl h0
              · rw [List.mem_singleton.mp h2]
                exact Or.inr ⟨z, List.mem_cons_self, hzne, hanc, rfl, h1.1, h1.2.1⟩
            · exact Or.inr ⟨z', List.mem_cons_of_mem z hz', hne', hanc', hv', ha', hb'⟩
          · rintro (h0 | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
            · exact Or.inl (List.mem_append.mpr (Or.inl h0))
            · rcases List.mem_cons.mp hz' with rfl | hz'
              · rw [hv']
                exact Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self))
              · exact Or.inr ⟨z', hz', hne', hanc', hv', ha', hb'⟩
        · simp only [Bool.not_eq_true] at hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hnd', hiff⟩ := seedBackPreds_fold_spec isAnc lh cardV h target allowedHead
            loopBody zs wl₀ hnd hok
          refine ⟨hnd', fun v => ?_⟩
          rw [hiff v]
          constructor
          · rintro (h0 | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
            · exact Or.inl h0
            · exact Or.inr ⟨z', List.mem_cons_of_mem z hz', hne', hanc', hv', ha', hb'⟩
          · rintro (h0 | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
            · exact Or.inl h0
            · rcases List.mem_cons.mp hz' with rfl | hz'
              · subst hv'
                by_cases hmem : v0 ∈ wl₀
                · exact Or.inl hmem
                · exfalso
                  have ht : (allowedHead v0 && !(v0 ∈ loopBody) && !(v0 ∈ wl₀)) = true := by
                    dsimp only [v0] at ha' hb' hmem ⊢
                    simp [ha', hb', hmem]
                  rw [ht] at hcond; cases hcond
              · exact Or.inr ⟨z', hz', hne', hanc', hv', ha', hb'⟩
      · simp only [Bool.not_eq_true] at hanc
        simp only [hanc, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hnd', hiff⟩ := seedBackPreds_fold_spec isAnc lh cardV h target allowedHead loopBody
          zs wl₀ hnd hok
        refine ⟨hnd', fun v => ?_⟩
        rw [hiff v]
        constructor
        · rintro (h0 | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨z', List.mem_cons_of_mem z hz', hne', hanc', hv', ha', hb'⟩
        · rintro (h0 | ⟨z', hz', hne', hanc', hv', ha', hb'⟩)
          · exact Or.inl h0
          · rcases List.mem_cons.mp hz' with rfl | hz'
            · rw [hanc'] at hanc; cases hanc
            · exact Or.inr ⟨z', hz', hne', hanc', hv', ha', hb'⟩

/-- Exact specification of `seedBackPreds`. -/
theorem seedBackPreds_spec [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (lh : V → Option V) (cardV : ℕ)
    (h target : V) (allowedHead : V → Bool) (loopBody : List V) :
    let res := seedBackPreds preds isAnc lh cardV h target allowedHead loopBody
    res.Nodup ∧
      ∀ v : V, v ∈ res ↔
        ∃ z ∈ preds target, z ≠ target ∧ isAnc target z = true ∧
          v = findLoopHead lh isAnc cardV z h ∧ allowedHead v = true ∧ v ∉ loopBody := by
  have hspec := seedBackPreds_fold_spec isAnc lh cardV h target allowedHead loopBody
    (preds target) [] List.nodup_nil (fun _ hu => by cases hu)
  dsimp only
  rw [seedBackPreds_eq_foldl]
  simpa using hspec

private lemma decInnerBFSFold_spec [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h newHead v : V)
    (body₁ : List V) :
    ∀ (xs wl₀ : List V) (pc₀ : ℕ),
      wl₀.Nodup →
      (∀ u ∈ wl₀, u ∉ body₁) →
      (∀ u ∈ wl₀, lh₁ u = some h ∨ lh₁ u = some newHead) →
      let (wl', pc') := xs.foldl
        (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          let p' := p + 1
          if w == v || isAnc v w then (wl, p')
          else
            let w' := findLoopHead lh₁ isAnc cardV w h
            let okHead := lh₁ w' == some h || lh₁ w' == some newHead
            if okHead && !(w' ∈ body₁) && !(w' ∈ wl) then (wl ++ [w'], p')
            else (wl, p')) (wl₀, pc₀)
      wl'.Nodup ∧
        (∀ u ∈ wl₀, u ∈ wl') ∧
        (∀ u ∈ wl', u ∉ body₁) ∧
        (∀ u ∈ wl', lh₁ u = some h ∨ lh₁ u = some newHead) ∧
        (∀ w ∈ xs, w ≠ v → isAnc v w = false →
          let w' := findLoopHead lh₁ isAnc cardV w h
          (lh₁ w' = some h ∨ lh₁ w' = some newHead) → w' ∈ body₁ ∨ w' ∈ wl') ∧
        pc' = pc₀ + xs.length
  | [], wl₀, pc₀, hnd, hdisj, hok => by
    simp only [List.foldl_nil, List.length_nil, add_zero]
    exact ⟨hnd, fun _ h => h, hdisj, hok, (fun _ hw => by cases hw), trivial⟩
  | w :: ws, wl₀, pc₀, hnd, hdisj, hok => by
    dsimp only [List.foldl_cons]
    by_cases hskip : (w == v || isAnc v w) = true
    · simp only [hskip, ↓reduceIte]
      obtain ⟨hnd', hsub', hdisj', hok', hws, hpc⟩ :=
        decInnerBFSFold_spec isAnc lh₁ cardV h newHead v body₁ ws wl₀ (pc₀ + 1) hnd hdisj hok
      refine ⟨hnd', hsub', hdisj', hok', ?_, by rw [hpc, List.length_cons]; omega⟩
      intro u hu hu_ne hna
      rcases List.mem_cons.mp hu with rfl | hu_ws
      · simp [hu_ne, hna] at hskip
      · exact hws u hu_ws hu_ne hna
    · simp only [Bool.not_eq_true] at hskip
      simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      set w' := findLoopHead lh₁ isAnc cardV w h
      by_cases hcond : ((lh₁ w' == some h || lh₁ w' == some newHead) &&
          !(w' ∈ body₁) && !(w' ∈ wl₀)) = true
      · simp only [hcond, ↓reduceIte]
        have h1 : (lh₁ w' = some h ∨ lh₁ w' = some newHead) ∧ w' ∉ body₁ ∧ w' ∉ wl₀ := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hcond
          exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
        have hnd₁ : (wl₀ ++ [w']).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w', fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; exact fun hEq => h1.2.2 (hEq ▸ ha)
        have hdisj₁ : ∀ u ∈ wl₀ ++ [w'], u ∉ body₁ := by
          intro u hu; rcases List.mem_append.mp hu with h0 | h2
          · exact hdisj u h0
          · rw [List.mem_singleton.mp h2]; exact h1.2.1
        have hok₁ : ∀ u ∈ wl₀ ++ [w'], lh₁ u = some h ∨ lh₁ u = some newHead := by
          intro u hu; rcases List.mem_append.mp hu with h0 | h2
          · exact hok u h0
          · rw [List.mem_singleton.mp h2]; exact h1.1
        obtain ⟨hnd', hsub', hdisj', hok', hws, hpc⟩ :=
          decInnerBFSFold_spec isAnc lh₁ cardV h newHead v body₁ ws (wl₀ ++ [w']) (pc₀ + 1)
            hnd₁ hdisj₁ hok₁
        refine ⟨hnd', fun u hu => hsub' u (List.mem_append.mpr (Or.inl hu)), hdisj', hok', ?_,
          by rw [hpc, List.length_cons]; omega⟩
        intro u hu hu_ne hna
        rcases List.mem_cons.mp hu with rfl | hu_ws
        · exact fun _ => Or.inr (hsub' w' (List.mem_append.mpr (Or.inr List.mem_cons_self)))
        · exact hws u hu_ws hu_ne hna
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hnd', hsub', hdisj', hok', hws, hpc⟩ :=
          decInnerBFSFold_spec isAnc lh₁ cardV h newHead v body₁ ws wl₀ (pc₀ + 1) hnd hdisj hok
        refine ⟨hnd', hsub', hdisj', hok', ?_, by rw [hpc, List.length_cons]; omega⟩
        intro u hu hu_ne hna
        rcases List.mem_cons.mp hu with rfl | hu_ws
        · intro hok_w'
          by_cases hmb : w' ∈ body₁
          · exact Or.inl hmb
          · by_cases hmw : w' ∈ wl₀
            · exact Or.inr (hsub' w' hmw)
            · exfalso
              have ht : ((lh₁ w' == some h || lh₁ w' == some newHead) &&
                  !(w' ∈ body₁) && !(w' ∈ wl₀)) = true := by
                dsimp only [w'] at hok_w' hmb hmw ⊢
                rcases hok_w' with h1 | h2
                · simp [h1, hmb, hmw]
                · simp [h2, hmb, hmw]
              rw [ht] at hcond; cases hcond
        · exact hws u hu_ws hu_ne hna

/-- Exact postcondition and work count of `decInnerBFS`. -/
theorem decInnerBFS_spec [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h newHead : V)
    (lh₀ : V → Option V) (hrefl : isAnc h h = true) (hanc_nh : isAnc newHead h = true) :
    ∀ (fuel : ℕ) (wl : List V) (lh : V → Option V) (body worklist : List V) (steps pc : ℕ),
      Fintype.card V - body.length + 1 ≤ fuel →
      wl.Nodup →
      body.Nodup →
      (∀ u ∈ wl, u ∉ body) →
      (∀ u ∈ wl, lh u = some h ∨ lh u = some newHead) →
      (∀ u : V, lh u ≠ lh₀ u →
        lh₀ u = some h ∧ (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) →
      let (lh', body', worklist', steps', pc') :=
        decInnerBFS preds isAnc cardV h newHead fuel wl lh body worklist steps pc
      body'.Nodup ∧
        (∀ u ∈ body, u ∈ body') ∧
        (∀ u ∈ wl, u ∈ body') ∧
        (∀ u ∈ body', u ∉ body → lh' u = some newHead ∧ (lh u = some h ∨ lh u = some newHead)) ∧
        (∀ u : V, u ∉ body' ∨ u ∈ body → lh' u = lh u) ∧
        (∀ u : V, lh' u ≠ lh₀ u →
          lh₀ u = some h ∧ (lh' u = none ∨ ∃ g : V, lh' u = some g ∧ isAnc g h = true)) ∧
        (∀ z : V, z ∈ worklist' ↔ z ∈ worklist ∧ (z ∉ body' ∨ z ∈ body)) ∧
        (∀ v ∈ body', v ∉ body → ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
          let w' := findLoopHead lh₀ isAnc cardV w h
          (lh' w' = some h ∨ lh' w' = some newHead) → w' ∈ body') ∧
        steps' = steps + (body'.length - body.length) ∧
        pc' = pc + ∑ u ∈ (body'.filter (fun u => !(u ∈ body))).toFinset, (preds u).length
  | 0, _, _, _, _, _, _, hfuel, _, _, _, _, _ => by omega
  | _ + 1, [], lh, body, worklist, steps, pc, _, _, hnd_b, _, _, hcongr => by
    rw [decInnerBFS_nil]
    have hempty : (body.filter (fun u => !(u ∈ body))).toFinset = ∅ := by
      ext u; simp
    refine ⟨hnd_b, fun _ hu => hu, (fun _ hu => by cases hu),
      fun _ hu hnot => absurd hu hnot, fun _ _ => rfl, hcongr,
      fun z => by by_cases hz : z ∈ body <;> simp [hz],
      fun _ hu hnot => absurd hu hnot, by simp, ?_⟩
    rw [hempty]; simp
  | k + 1, v :: rest, lh, body, worklist, steps, pc, hfuel, hnd_wl, hnd_b, hdisj, hok, hcongr => by
    rw [decInnerBFS_cons]
    dsimp only
    have hv_notin : v ∉ body := hdisj v List.mem_cons_self
    have hv_ok : lh v = some h ∨ lh v = some newHead := hok v List.mem_cons_self
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_wl).2
    have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnd_wl).1
    set lh₁ := Function.update lh v (some newHead)
    set body₁ := if v ∈ body then body else v :: body
    have hbody₁_eq : body₁ = v :: body := by dsimp only [body₁]; simp [hv_notin]
    have hnd_b₁ : body₁.Nodup := by rw [hbody₁_eq]; exact List.nodup_cons.mpr ⟨hv_notin, hnd_b⟩
    have hcard_b₁ : body₁.length ≤ Fintype.card V := hnd_b₁.length_le_card
    have hlen_b₁ : body₁.length = body.length + 1 := by rw [hbody₁_eq, List.length_cons]
    have hcongr₁ : ∀ u : V, lh₁ u ≠ lh₀ u →
        lh₀ u = some h ∧ (lh₁ u = none ∨ ∃ g : V, lh₁ u = some g ∧ isAnc g h = true) := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        dsimp only [lh₁] at hu ⊢
        rw [Function.update_self] at hu ⊢
        refine ⟨?_, Or.inr ⟨newHead, rfl, hanc_nh⟩⟩
        rcases hv_ok with h1 | h2
        · by_cases heq : lh u = lh₀ u
          · exact heq.symm.trans h1
          · exact (hcongr u heq).1
        · by_cases heq : lh u = lh₀ u
          · exact absurd (heq.symm.trans h2).symm hu
          · exact (hcongr u heq).1
      · dsimp only [lh₁] at hu ⊢
        rw [Function.update_of_ne huv] at hu ⊢
        exact hcongr u hu
    have hdisj_rest : ∀ u ∈ rest, u ∉ body₁ := by
      intro u hu; rw [hbody₁_eq, List.mem_cons]
      rintro (rfl | hb)
      · exact hv_not_rest hu
      · exact hdisj u (List.mem_cons_of_mem v hu) hb
    have hok_rest : ∀ u ∈ rest, lh₁ u = some h ∨ lh₁ u = some newHead := by
      intro u hu
      have huv : u ≠ v := fun hEq => hv_not_rest (hEq ▸ hu)
      dsimp only [lh₁]; rw [Function.update_of_ne huv]
      exact hok u (List.mem_cons_of_mem v hu)
    have hfold_spec := decInnerBFSFold_spec isAnc lh₁ cardV h newHead v body₁ (preds v) rest pc
      hnd_rest hdisj_rest hok_rest
    dsimp only at hfold_spec
    generalize hfold_eq : (preds v).foldl _ (rest, pc) = foldRes at hfold_spec ⊢
    rcases foldRes with ⟨wl₁, pc₁⟩
    dsimp only at hfold_spec
    obtain ⟨hnd_wl₁, hrest_sub, hdisj₁, hok₁, hpreds_v, hpc₁⟩ := hfold_spec
    have hih := decInnerBFS_spec preds isAnc cardV h newHead lh₀ hrefl hanc_nh k wl₁ lh₁ body₁
      (worklist.filter (fun z => z != v)) (steps + 1) pc₁ (by omega) hnd_wl₁ hnd_b₁ hdisj₁ hok₁
      hcongr₁
    generalize hrec_eq :
      decInnerBFS preds isAnc cardV h newHead k wl₁ lh₁ body₁ _ _ _ = recRes at hih ⊢
    rcases recRes with ⟨lh', body', worklist', steps', pc'⟩
    dsimp only at hih ⊢
    obtain ⟨hnd', hb₁_sub, hwl₁_sub, hnew', hsame', hcongr', hwl_out', hclosed', hsteps', hpc'⟩ :=
      hih
    have hv_in_b' : v ∈ body' := hb₁_sub v (by rw [hbody₁_eq]; exact List.mem_cons_self)
    have hflh_eq : ∀ w : V, findLoopHead lh₁ isAnc cardV w h = findLoopHead lh₀ isAnc cardV w h :=
      fun w => findLoopHead_congr_of_stop hrefl hcongr₁ cardV w
    refine ⟨hnd', fun u hu => hb₁_sub u (by rw [hbody₁_eq]; exact List.mem_cons_of_mem v hu),
      fun u hu => ?_, fun u hu hnot => ?_, fun u hu => ?_, hcongr', fun z => ?_,
      fun u hu hnot w hw hwne hna hokw => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hr
      · exact hv_in_b'
      · exact hwl₁_sub u (hrest_sub u hr)
    · by_cases huv : u = v
      · subst huv
        have h1 := hsame' u (Or.inr (by rw [hbody₁_eq]; exact List.mem_cons_self))
        dsimp only [lh₁] at h1
        rw [Function.update_self] at h1
        exact ⟨h1, hv_ok⟩
      · have hu_not_b₁ : u ∉ body₁ := by rw [hbody₁_eq, List.mem_cons]; push Not; exact ⟨huv, hnot⟩
        have h1 := hnew' u hu hu_not_b₁
        dsimp only [lh₁] at h1
        rw [Function.update_of_ne huv] at h1
        exact h1
    · have hu_not_v : u ≠ v := by
        rintro rfl
        rcases hu with h1 | h2
        · exact h1 hv_in_b'
        · exact hv_notin h2
      have h1 : lh' u = lh₁ u := hsame' u (hu.imp id (fun hb => by
        rw [hbody₁_eq]; exact List.mem_cons_of_mem v hb))
      dsimp only [lh₁] at h1
      rw [Function.update_of_ne hu_not_v] at h1
      exact h1
    · rw [hwl_out' z, List.mem_filter]
      simp only [bne_iff_ne, ne_eq]
      rw [hbody₁_eq, List.mem_cons]
      constructor
      · rintro ⟨⟨hz1, hzv⟩, hz2⟩
        refine ⟨hz1, ?_⟩
        rcases hz2 with h1 | (rfl | h2)
        · exact Or.inl h1
        · exact absurd rfl hzv
        · exact Or.inr h2
      · rintro ⟨hz1, hz2⟩
        rcases hz2 with h1 | h2
        · exact ⟨⟨hz1, fun hEq => h1 (hEq ▸ hv_in_b')⟩, Or.inl h1⟩
        · exact ⟨⟨hz1, fun hEq => hv_notin (hEq ▸ h2)⟩, Or.inr (Or.inr h2)⟩
    · by_cases huv : u = v
      · subst huv
        set w' := findLoopHead lh₀ isAnc cardV w h
        by_cases hw'_in : w' ∈ body'
        · exact hw'_in
        · have hw'_same : lh' w' = lh₁ w' := hsame' w' (Or.inl hw'_in)
          rw [hw'_same] at hokw
          have h1 := hpreds_v w hw hwne hna
          rw [hflh_eq w] at h1
          rcases h1 hokw with hmb | hmw
          · exact hb₁_sub w' hmb
          · exact hwl₁_sub w' hmw
      · have hu_not_b₁ : u ∉ body₁ := by rw [hbody₁_eq, List.mem_cons]; push Not; exact ⟨huv, hnot⟩
        exact hclosed' u hu hu_not_b₁ w hw hwne hna hokw
    · have hle_len : body₁.length ≤ body'.length := by
        have hsub : body₁.toFinset ⊆ body'.toFinset := fun a ha =>
          List.mem_toFinset.mpr (hb₁_sub a (List.mem_toFinset.mp ha))
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd_b₁, List.toFinset_card_of_nodup hnd'] at h1
        exact h1
      omega
    · have hfs : (body'.filter (fun u => !(u ∈ body))).toFinset =
          insert v (body'.filter (fun u => !(u ∈ body₁))).toFinset := by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          Finset.mem_insert, hbody₁_eq, List.mem_cons]
        constructor
        · rintro ⟨hu', hnb⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨hu', by push Not; exact ⟨huv, hnb⟩⟩
        · rintro (rfl | ⟨hu', hnb⟩)
          · exact ⟨hv_in_b', hv_notin⟩
          · push Not at hnb; exact ⟨hu', hnb.2⟩
      have hv_not_fs : v ∉ (body'.filter (fun u => !(u ∈ body₁))).toFinset := by
        simp [hbody₁_eq]
      rw [hfs, Finset.sum_insert hv_not_fs, hpc', hpc₁]
      omega

/-- When `newHead? = some h`, `decEvictLoop` only writes `some h` to vertices that already have
`loopHeaders = some h`, leaving `loopHeaders` completely unchanged. -/
theorem decEvictLoop_eq_of_eq_some_h [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V) (body : List V) :
    ∀ (fuel : ℕ) (wl : List V) (lh : V → Option V) (steps pc : ℕ),
      (∀ u ∈ wl, lh u = some h) →
      (decEvictLoop preds isAnc cardV h (some h) body fuel wl lh steps pc).1 = lh
  | 0, _, _, _, _, _ => rfl
  | _ + 1, [], _, _, _, _ => rfl
  | k + 1, v :: rest, lh, steps, pc, hwl => by
    rw [decEvictLoop_cons]
    have hv : lh v = some h := hwl v List.mem_cons_self
    have hlh₁ : Function.update lh v (some h) = lh := by
      funext u; by_cases huv : u = v
      · subst huv; rw [Function.update_self, hv]
      · rw [Function.update_of_ne huv]
    rw [hlh₁]
    have hfold_ok : ∀ (xs wl₀ : List V) (pc₀ : ℕ), (∀ u ∈ wl₀, lh u = some h) →
        ∀ u ∈ (xs.foldl (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          if w == v || isAnc v w then (wl, p + 1)
          else if lh (findLoopHead lh isAnc cardV w h) == some h &&
              !(findLoopHead lh isAnc cardV w h ∈ body) &&
              !(findLoopHead lh isAnc cardV w h ∈ wl) then
            (wl ++ [findLoopHead lh isAnc cardV w h], p + 1)
          else (wl, p + 1)) (wl₀, pc₀)).1, lh u = some h := by
      intro xs
      induction xs with
      | nil => intro wl₀ _ h0 u hu; exact h0 u hu
      | cons w ws ih =>
        intro wl₀ pc₀ h0
        dsimp only [List.foldl_cons]
        split_ifs with h1 h2
        · exact ih wl₀ (pc₀ + 1) h0
        · apply ih (wl₀ ++ [findLoopHead lh isAnc cardV w h]) (pc₀ + 1)
          intro u hu
          rcases List.mem_append.mp hu with ha | hb
          · exact h0 u ha
          · rw [List.mem_singleton.mp hb]
            simp only [Bool.and_eq_true, beq_iff_eq] at h2
            exact h2.1.1
        · exact ih wl₀ (pc₀ + 1) h0
    have hwl₁ := hfold_ok (preds v) rest pc (fun u hu => hwl u (List.mem_cons_of_mem v hu))
    exact decEvictLoop_eq_of_eq_some_h preds isAnc cardV h body k _ lh (steps + 1) _ hwl₁

private lemma decEvictFold_spec [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V) (body : List V) :
    ∀ (xs wl₀ : List V) (pc₀ : ℕ),
      wl₀.Nodup →
      (∀ u ∈ wl₀, lh₁ u = some h ∧ u ∉ body) →
      let (wl', pc') := xs.foldl
        (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          let p' := p + 1
          if w == v || isAnc v w then (wl, p')
          else
            let w' := findLoopHead lh₁ isAnc cardV w h
            if lh₁ w' == some h && !(w' ∈ body) && !(w' ∈ wl) then (wl ++ [w'], p')
            else (wl, p')) (wl₀, pc₀)
      wl'.Nodup ∧
        (∀ u ∈ wl₀, u ∈ wl') ∧
        (∀ u ∈ wl', lh₁ u = some h ∧ u ∉ body) ∧
        (∀ w ∈ xs, w ≠ v → isAnc v w = false →
          let w' := findLoopHead lh₁ isAnc cardV w h
          lh₁ w' = some h → w' ∈ body ∨ w' ∈ wl') ∧
        pc' = pc₀ + xs.length
  | [], wl₀, pc₀, hnd, hok => by
    simp only [List.foldl_nil, List.length_nil, add_zero]
    exact ⟨hnd, fun _ h => h, hok, (fun _ hw => by cases hw), trivial⟩
  | w :: ws, wl₀, pc₀, hnd, hok => by
    dsimp only [List.foldl_cons]
    by_cases hskip : (w == v || isAnc v w) = true
    · simp only [hskip, ↓reduceIte]
      obtain ⟨hnd', hsub', hok', hws, hpc⟩ :=
        decEvictFold_spec isAnc lh₁ cardV h v body ws wl₀ (pc₀ + 1) hnd hok
      refine ⟨hnd', hsub', hok', ?_, by rw [hpc, List.length_cons]; omega⟩
      intro u hu hu_ne hna
      rcases List.mem_cons.mp hu with rfl | hu_ws
      · simp [hu_ne, hna] at hskip
      · exact hws u hu_ws hu_ne hna
    · simp only [Bool.not_eq_true] at hskip
      simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      set w' := findLoopHead lh₁ isAnc cardV w h
      by_cases hcond : (lh₁ w' == some h && !(w' ∈ body) && !(w' ∈ wl₀)) = true
      · simp only [hcond, ↓reduceIte]
        have h1 : lh₁ w' = some h ∧ w' ∉ body ∧ w' ∉ wl₀ := by
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hcond
          exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
        have hnd₁ : (wl₀ ++ [w']).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w', fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; exact fun hEq => h1.2.2 (hEq ▸ ha)
        have hok₁ : ∀ u ∈ wl₀ ++ [w'], lh₁ u = some h ∧ u ∉ body := by
          intro u hu; rcases List.mem_append.mp hu with h0 | h2
          · exact hok u h0
          · rw [List.mem_singleton.mp h2]; exact ⟨h1.1, h1.2.1⟩
        obtain ⟨hnd', hsub', hok', hws, hpc⟩ :=
          decEvictFold_spec isAnc lh₁ cardV h v body ws (wl₀ ++ [w']) (pc₀ + 1) hnd₁ hok₁
        refine ⟨hnd', fun u hu => hsub' u (List.mem_append.mpr (Or.inl hu)), hok', ?_,
          by rw [hpc, List.length_cons]; omega⟩
        intro u hu hu_ne hna
        rcases List.mem_cons.mp hu with rfl | hu_ws
        · exact fun _ => Or.inr (hsub' w' (List.mem_append.mpr (Or.inr List.mem_cons_self)))
        · exact hws u hu_ws hu_ne hna
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hnd', hsub', hok', hws, hpc⟩ :=
          decEvictFold_spec isAnc lh₁ cardV h v body ws wl₀ (pc₀ + 1) hnd hok
        refine ⟨hnd', hsub', hok', ?_, by rw [hpc, List.length_cons]; omega⟩
        intro u hu hu_ne hna
        rcases List.mem_cons.mp hu with rfl | hu_ws
        · intro hlh_w'
          by_cases hmb : w' ∈ body
          · exact Or.inl hmb
          · by_cases hmw : w' ∈ wl₀
            · exact Or.inr (hsub' w' hmw)
            · exfalso
              have ht : (lh₁ w' == some h && !(w' ∈ body) && !(w' ∈ wl₀)) = true := by
                dsimp only [w'] at hlh_w' hmb hmw ⊢
                simp [hlh_w', hmb, hmw]
              rw [ht] at hcond; cases hcond
        · exact hws u hu_ws hu_ne hna

/-- Exact postcondition and work count of `decEvictLoop` whenever `newHead? ≠ some h`. -/
theorem decEvictLoop_spec [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V)
    (newHead? : Option V) (body : List V) (lh₀ : V → Option V)
    (hrefl : isAnc h h = true)
    (hnh_ne : newHead? ≠ some h)
    (hnh_ok : newHead? = none ∨ ∃ g : V, newHead? = some g ∧ isAnc g h = true) :
    ∀ (fuel : ℕ) (wl : List V) (lh : V → Option V) (steps pc : ℕ),
      (Finset.univ.filter fun u : V => lh u = some h).card + 1 ≤ fuel →
      wl.Nodup →
      (∀ u ∈ wl, lh u = some h ∧ u ∉ body) →
      (∀ u : V, lh u ≠ lh₀ u →
        lh₀ u = some h ∧ (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) →
      let (lh', steps', pc') := decEvictLoop preds isAnc cardV h newHead? body fuel wl lh steps pc
      (∀ u ∈ wl, lh' u = newHead?) ∧
        (∀ u : V, lh' u ≠ lh u → lh u = some h ∧ u ∉ body ∧ lh' u = newHead?) ∧
        (∀ v : V, lh' v ≠ lh v → ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
          let w' := findLoopHead lh₀ isAnc cardV w h
          lh' w' = some h → w' ∈ body) ∧
        steps' = steps + (Finset.univ.filter fun u : V => lh u = some h ∧ lh' u ≠ some h).card ∧
        pc' = pc + ∑ u ∈ Finset.univ.filter (fun u : V => lh u = some h ∧ lh' u ≠ some h),
          (preds u).length
  | 0, _, _, _, _, hfuel, _, _, _ => by omega
  | _ + 1, [], lh, steps, pc, _, _, _, _ => by
    rw [decEvictLoop_nil]
    have hempty : Finset.univ.filter (fun u : V => lh u = some h ∧ lh u ≠ some h) = ∅ := by
      ext u; simp
    refine ⟨(fun _ hu => by cases hu), fun _ hne => absurd rfl hne,
      fun _ hne => absurd rfl hne, ?_, ?_⟩
    · rw [hempty]; simp
    · rw [hempty]; simp
  | k + 1, v :: rest, lh, steps, pc, hfuel, hnd, hok, hcongr => by
    rw [decEvictLoop_cons]
    dsimp only
    have hv := hok v List.mem_cons_self
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnd).1
    set lh₁ := Function.update lh v newHead?
    have hcongr₁ : ∀ u : V, lh₁ u ≠ lh₀ u →
        lh₀ u = some h ∧ (lh₁ u = none ∨ ∃ g : V, lh₁ u = some g ∧ isAnc g h = true) := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        dsimp only [lh₁] at hu ⊢; rw [Function.update_self] at hu ⊢
        refine ⟨?_, hnh_ok⟩
        by_cases heq : lh u = lh₀ u
        · exact heq.symm.trans hv.1
        · exact (hcongr u heq).1
      · dsimp only [lh₁] at hu ⊢; rw [Function.update_of_ne huv] at hu ⊢
        exact hcongr u hu
    have hok_rest : ∀ u ∈ rest, lh₁ u = some h ∧ u ∉ body := by
      intro u hu
      have huv : u ≠ v := fun hEq => hv_not_rest (hEq ▸ hu)
      dsimp only [lh₁]; rw [Function.update_of_ne huv]
      exact hok u (List.mem_cons_of_mem v hu)
    have hcard_drop : (Finset.univ.filter fun u : V => lh₁ u = some h).card + 1 =
        (Finset.univ.filter fun u : V => lh u = some h).card := by
      have hfs : Finset.univ.filter (fun u : V => lh u = some h) =
          insert v (Finset.univ.filter fun u : V => lh₁ u = some h) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases huv : u = v
        · subst huv
          dsimp only [lh₁]; rw [Function.update_self]
          exact ⟨fun _ => Or.inl rfl, fun _ => hv.1⟩
        · dsimp only [lh₁]; rw [Function.update_of_ne huv]
          exact ⟨Or.inr, fun h1 => h1.resolve_left huv⟩
      have hv_not_fs : v ∉ Finset.univ.filter (fun u : V => lh₁ u = some h) := by
        simp [lh₁, hnh_ne]
      rw [hfs, Finset.card_insert_of_notMem hv_not_fs]
    have hfold_spec :=
      decEvictFold_spec isAnc lh₁ cardV h v body (preds v) rest pc hnd_rest hok_rest
    dsimp only at hfold_spec
    generalize hfold_eq : (preds v).foldl _ (rest, pc) = foldRes at hfold_spec ⊢
    rcases foldRes with ⟨wl₁, pc₁⟩
    dsimp only at hfold_spec
    obtain ⟨hnd₁, hrest_sub, hok₁, hpreds_v, hpc₁⟩ := hfold_spec
    have hih := decEvictLoop_spec preds isAnc cardV h newHead? body lh₀ hrefl hnh_ne hnh_ok
      k wl₁ lh₁ (steps + 1) pc₁ (by omega) hnd₁ hok₁ hcongr₁
    generalize hrec_eq :
      decEvictLoop preds isAnc cardV h newHead? body k wl₁ lh₁ _ _ = recRes at hih ⊢
    rcases recRes with ⟨lh', steps', pc'⟩
    dsimp only at hih ⊢
    obtain ⟨hwl₁', hdiff', hclosed', hsteps', hpc'⟩ := hih
    have hv_final : lh' v = newHead? := by
      by_cases hchg : lh' v = lh₁ v
      · rw [hchg]; dsimp only [lh₁]; rw [Function.update_self]
      · exact (hdiff' v hchg).2.2
    have hflh_eq : ∀ w : V, findLoopHead lh₁ isAnc cardV w h = findLoopHead lh₀ isAnc cardV w h :=
      fun w => findLoopHead_congr_of_stop hrefl hcongr₁ cardV w
    have hfs_eq : Finset.univ.filter (fun u : V => lh u = some h ∧ lh' u ≠ some h) =
        insert v (Finset.univ.filter fun u : V => lh₁ u = some h ∧ lh' u ≠ some h) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases huv : u = v
      · subst huv
        dsimp only [lh₁]; rw [Function.update_self]
        exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hv.1, hv_final ▸ hnh_ne⟩⟩
      · dsimp only [lh₁]; rw [Function.update_of_ne huv]
        exact ⟨Or.inr, fun h1 => h1.resolve_left huv⟩
    have hv_notin_fs : v ∉ Finset.univ.filter (fun u : V => lh₁ u = some h ∧ lh' u ≠ some h) := by
      simp [lh₁, hnh_ne]
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu w hw hwne hna hlh'w => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hr
      · exact hv_final
      · exact hwl₁' u (hrest_sub u hr)
    · by_cases huv : u = v
      · subst huv; exact ⟨hv.1, hv.2, hv_final⟩
      · have hne₁ : lh' u ≠ lh₁ u := by
          dsimp only [lh₁]; rw [Function.update_of_ne huv]; exact hu
        have h1 := hdiff' u hne₁
        dsimp only [lh₁] at h1; rw [Function.update_of_ne huv] at h1
        exact h1
    · by_cases huv : u = v
      · subst huv
        set w' := findLoopHead lh₀ isAnc cardV w h
        have hw'_lh₁ : lh₁ w' = some h := by
          by_cases hchg : lh' w' = lh₁ w'
          · exact hchg.symm.trans hlh'w
          · exact absurd (hlh'w.symm.trans (hdiff' w' hchg).2.2) hnh_ne.symm
        have h1 := hpreds_v w hw hwne hna
        rw [hflh_eq w] at h1
        rcases h1 hw'_lh₁ with hmb | hmw
        · exact hmb
        · exact absurd (hlh'w.symm.trans (hwl₁' w' hmw)) hnh_ne.symm
      · have hne₁ : lh' u ≠ lh₁ u := by
          dsimp only [lh₁]; rw [Function.update_of_ne huv]; exact hu
        exact hclosed' u hne₁ w hw hwne hna hlh'w
    · rw [hfs_eq, Finset.card_insert_of_notMem hv_notin_fs, hsteps']; omega
    · rw [hfs_eq, Finset.sum_insert hv_notin_fs, hpc', hpc₁]; omega

end DecrementalLoops

end Papers.arxiv_2604_13664
