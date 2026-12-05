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

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree
public import Papers.arxiv_2604_13664.LoopNesting
public import Papers.arxiv_2604_13664.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Incremental LNF Maintenance and Paired Repair of Algorithm 2 (`arXiv:2604.13664`, Section 4)

This module proves:
1. Loop invariants for Algorithm 1 (`findLoopHead`) and the repaired incremental BFS
   (`addEdgeWorklistLoop`), together with reducibility transfer theorems between a flow graph `G₀`
   and an edge-augmented supergraph `G`.
2. Concrete `0`-`sorry` Case-1 counterexample theorems showing where the verbatim pseudocode
   `literalAddEdgeLNF` (`alg:addedgelnf` L379, L382, L388, L407) fails on reducible insertions.
3. **Theorem 4.2 (`addEdgeLNF_isSome_iff_isReducible`, `addEdgeLNF_correct`)**: under repaired
   Algorithm 2 (`addEdgeLNF`), `addEdgeLNF` returns `some state'` if and only if the post-insertion
   flow graph is reducible, and in that case `IsValidLNF (insertEdge G₀ x y) D state'` holds.

## Main results

* `Papers.arxiv_2604_13664.literalAddEdgeLNF_fails_on_reducible_loop`: concrete `Fin 3` witness
  showing L379 of `alg:addedgelnf` misses a newly created reducible loop.
* `Papers.arxiv_2604_13664.literalAddEdgeLNF_seed_header_bug`: concrete `Fin 4` witness showing
  the seed `{h}` / L407 pattern self-loops and spuriously reports irreducibility.
* `Papers.arxiv_2604_13664.addEdgeLNF_isSome_iff_isReducible`: repaired Algorithm 2 detects
  irreducibility iff `¬ IsReducible (insertEdge G₀ x y) r`.
* `Papers.arxiv_2604_13664.addEdgeLNF_correct`: repaired Algorithm 2 produces a valid Havlak LNF
  for `(insertEdge G₀ x y, D)` whenever the updated graph is reducible.
-/

public section

namespace Papers.arxiv_2604_13664


section Counterexamples

private lemma dominates_of_closed_avoiding {V : Type*} {G : Digraph V} {r d v : V}
    (S : Set V) (hr : r ∈ S) (hv : v ∉ S)
    (hclosed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ≠ d → b ∈ S) :
    Dominates G r d v := by
  rw [dominates_iff_avoiding]
  right; right
  intro hreach
  have hin : ∀ {x : V}, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ d ∧ b ≠ d) r x →
      x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact hr
    | tail _ hstep ih => exact hclosed _ ih _ hstep.1 hstep.2.2
  exact hv (hin hreach)

private lemma isReducible_of_nat_level {V : Type*} {G : Digraph V} {r : V} (f : V → ℕ)
    (hedge : ∀ a b : V, G.Adj a b → f a < f b ∨ Dominates G r b a) :
    IsReducible G r := by
  rw [isReducible_iff]
  intro v htc
  have hlt : ∀ {a b : V}, Relation.TransGen (fun x y => G.Adj x y ∧ ¬ Dominates G r y x) a b →
      f a < f b := by
    intro a b h
    induction h with
    | single hs =>
      rcases hedge _ _ hs.1 with hlt | hdom
      · exact hlt
      · exact absurd hdom hs.2
    | tail _ hs ih =>
      rcases hedge _ _ hs.1 with hlt | hdom
      · exact Nat.lt_trans ih hlt
      · exact absurd hdom hs.2
  exact Nat.lt_irrefl _ (hlt htc)

/-- Case-1 discrepancy witness (`alg:addedgelnf` L379 of `arXiv:2604.13664`): on the 3-vertex
chain `0 → 1 → 2` rooted at `0`, inserting back edge `(2, 1)` leaves `literalAddEdgeLNF`
unchanged (`loopHeaders 2 = none`, `loopTypes 1 = .nonHeader`), because
`lHy = loopHeaders[1] = none = loopHeaders[findLoopHead 2 1]`. -/
theorem literalAddEdgeLNF_fails_on_reducible_loop :
    let graph0 : Digraph (Fin 3) := { Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) }
    let G₁ := insertEdge graph0 2 1
    let isAnc : Fin 3 → Fin 3 → Bool := fun a b => decide (a.val ≤ b.val)
    let preds : Fin 3 → List (Fin 3) := fun v =>
      match v with | 0 => [] | 1 => [0, 2] | 2 => [1]
    let isBack : Fin 3 → Fin 3 → Bool := fun a b => decide (b.val ≤ a.val)
    let isFwd : Fin 3 → Fin 3 → Bool := fun a b => decide (a.val < b.val)
    let isCross : Fin 3 → Fin 3 → Bool := fun _ _ => false
    let parent : Fin 3 → Option (Fin 3) := fun v =>
      match v with | 0 => none | 1 => some 0 | 2 => some 1
    let nca : Fin 3 → Fin 3 → Fin 3 := fun a b => if a.val ≤ b.val then a else b
    let st0 : LNFState (Fin 3) :=
      { loopTypes := fun _ => .nonHeader, loopHeaders := fun _ => none }
    let lit? := literalAddEdgeLNF preds isAnc isBack isFwd isCross parent nca st0 2 1
    let rep? := addEdgeLNF preds isAnc isAnc false [] st0 2 1
    lit? = some st0 ∧
      st0.loopHeaders 2 = none ∧
      st0.loopTypes 1 = LoopType.nonHeader ∧
      IsFlowGraph G₁ 0 ∧
      IsReducible G₁ 0 ∧
      ∃ st : LNFState (Fin 3), rep? = some st ∧
        st.loopTypes 1 = .reducible ∧ st.loopHeaders 2 = some 1 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [isFlowGraph_iff]
    intro v
    fin_cases v
    · exact .refl
    · exact .single (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact .tail (.single (Or.inl (Or.inl ⟨rfl, rfl⟩))) (Or.inl (Or.inr ⟨rfl, rfl⟩))
  · refine isReducible_of_nat_level (fun v : Fin 3 => v.val) ?_
    intro a b hab
    rw [insertEdge_adj_iff] at hab
    rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · left; decide
    · left; decide
    · right
      refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
      intro u hu v huv hne
      subst hu
      rcases huv with (⟨_, h2⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
      · exact absurd h2 hne
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
  · refine ⟨_, rfl, rfl, rfl⟩

/-- Case-1 discrepancy witness (`alg:addedgelnf` L379, L382, L388, L407 of `arXiv:2604.13664`):
on the 4-vertex reducible flow graph `0 → 1 → 2 → 3 → 1`, inserting inner back edge `(3, 2)`
keeps `literalAddEdgeLNF` at `st0`, seeding `{h} = {2}` into `literalAddEdgeWorklistLoop`
returns `none` (spurious `IRREDUCIBLE`), whereas `insertEdge graph0 3 2` is reducible and
repaired `addEdgeLNF` produces `loopTypes 2 = .reducible` and `loopHeaders 3 = some 2`. -/
theorem literalAddEdgeLNF_seed_header_bug :
    let graph0 : Digraph (Fin 4) :=
      { Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) }
    let G₁ := insertEdge graph0 3 2
    let isAnc : Fin 4 → Fin 4 → Bool := fun a b => decide (a.val ≤ b.val)
    let preds : Fin 4 → List (Fin 4) := fun v =>
      match v with | 0 => [] | 1 => [0, 3] | 2 => [1, 3] | 3 => [2]
    let isBack : Fin 4 → Fin 4 → Bool := fun a b => decide (b.val ≤ a.val)
    let isFwd : Fin 4 → Fin 4 → Bool := fun a b => decide (a.val < b.val)
    let isCross : Fin 4 → Fin 4 → Bool := fun _ _ => false
    let parent : Fin 4 → Option (Fin 4) := fun v =>
      match v with | 0 => none | 1 => some 0 | 2 => some 1 | 3 => some 2
    let nca : Fin 4 → Fin 4 → Fin 4 := fun a b => if a.val ≤ b.val then a else b
    let st0 : LNFState (Fin 4) :=
      { loopTypes := fun v => match v with | 1 => .reducible | _ => .nonHeader
        loopHeaders := fun v => match v with | 2 => some 1 | 3 => some 1 | _ => none }
    let lit? := literalAddEdgeLNF preds isAnc isBack isFwd isCross parent nca st0 3 2
    let seedH? := literalAddEdgeWorklistLoop preds isAnc isBack 4 2 17 [2] st0.loopHeaders
    let rep? := addEdgeLNF preds isAnc isAnc false [] st0 3 2
    lit? = some st0 ∧
      seedH? = none ∧
      IsFlowGraph G₁ 0 ∧
      IsReducible G₁ 0 ∧
      ∃ st : LNFState (Fin 4), rep? = some st ∧
        st.loopTypes 2 = .reducible ∧
        st.loopHeaders 3 = some 2 ∧
        st.loopHeaders 2 = some 1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [isFlowGraph_iff]
    intro v
    fin_cases v
    · exact .refl
    · exact .single (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact .tail (.single (Or.inl (Or.inl ⟨rfl, rfl⟩)))
        (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact .tail (.tail (.single (Or.inl (Or.inl ⟨rfl, rfl⟩)))
        (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · refine isReducible_of_nat_level (fun v : Fin 4 => v.val) ?_
    intro a b hab
    rw [insertEdge_adj_iff] at hab
    rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · left; decide
    · left; decide
    · left; decide
    · right
      refine dominates_of_closed_avoiding {0} rfl (by decide) ?_
      intro u hu v huv hne
      subst hu
      rcases huv with (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
      · exact absurd h2 hne
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
    · right
      refine dominates_of_closed_avoiding {0, 1} (by decide) (by decide) ?_
      intro u hu v huv hne
      rcases hu with rfl | rfl
      · rcases huv with (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
        · exact Or.inr rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
      · rcases huv with (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
        · exact absurd h1 (by decide)
        · exact absurd h2 hne
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
  · refine ⟨_, rfl, rfl, rfl, rfl⟩

end Counterexamples

section LoopHeadAndBFS

variable {V : Type*}

/-- Every recursive step of `findLoopHead` ascends along `lh`, so its output is an ancestor of
`xs` in `lh`. -/
theorem findLoopHead_reflTransGen (lh : V → Option V) (isAnc : V → V → Bool) :
    ∀ (k : ℕ) (xs h : V),
      Relation.ReflTransGen (fun a b => lh b = some a) (findLoopHead lh isAnc k xs h) xs
  | 0, _, _ => .refl
  | k + 1, xs, h => by
    rw [findLoopHead_succ]
    cases hlh : lh xs with
    | none => exact .refl
    | some p =>
      by_cases hanc : isAnc p h = true
      · simp only [hanc, ↓reduceIte]; exact .refl
      · simp only [Bool.not_eq_true] at hanc
        simp only [hanc, Bool.false_eq_true, ↓reduceIte]
        exact (findLoopHead_reflTransGen lh isAnc k p h).trans (.single hlh)

/-- If `findLoopHead` stops at a vertex different from `x`, it fails `isAnc · h`. -/
theorem findLoopHead_ne_not_isAnc (lh : V → Option V) (isAnc : V → V → Bool) :
    ∀ (k : ℕ) (x h : V),
      findLoopHead lh isAnc k x h ≠ x →
      isAnc (findLoopHead lh isAnc k x h) h = false
  | 0, x, h, hne => absurd rfl hne
  | k + 1, x, h, hne => by
    rw [findLoopHead_succ] at hne ⊢
    cases hlh : lh x with
    | none => simp [hlh] at hne
    | some p =>
      by_cases hanc : isAnc p h = true
      · simp [hlh, hanc] at hne
      · simp only [Bool.not_eq_true] at hanc
        simp only [hlh, hanc, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        by_cases hrec : findLoopHead lh isAnc k p h = p
        · rw [hrec]; exact hanc
        · exact findLoopHead_ne_not_isAnc lh isAnc k p h hrec

/-- If `lh` strictly decreases a rank `f : V → ℕ` and `k` is at least the number of elements below
`f x`, then `findLoopHead` stops only at `none` or at `some p` with `isAnc p h = true`. -/
theorem findLoopHead_stop_of_strict [Fintype V] (lh : V → Option V) (isAnc : V → V → Bool)
    (f : V → ℕ) (hf : ∀ z g : V, lh z = some g → f g < f z) (h : V) :
    ∀ (k : ℕ) (x : V),
      (Finset.univ.filter fun z : V => f z < f x).card ≤ k →
      match lh (findLoopHead lh isAnc k x h) with
      | none => True
      | some p => isAnc p h = true
  | 0, x, hk => by
    have hempty : (Finset.univ.filter fun z : V => f z < f x) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [findLoopHead_zero]
    cases hlh : lh x with
    | none => trivial
    | some p =>
      have hp : p ∈ Finset.univ.filter fun z : V => f z < f x := by
        simp [hf x p hlh]
      rw [hempty] at hp
      simp at hp
  | k + 1, x, hk => by
    rw [findLoopHead_succ]
    cases hlh : lh x with
    | none => simp [hlh]
    | some p =>
      by_cases hanc : isAnc p h = true
      · simp [hanc, hlh]
      · simp only [Bool.not_eq_true] at hanc
        simp only [hanc, Bool.false_eq_true, ↓reduceIte]
        have hfp : f p < f x := hf x p hlh
        have hss : (Finset.univ.filter fun z : V => f z < f p) ⊂
            (Finset.univ.filter fun z : V => f z < f x) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩, ?_⟩
            simp
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact Nat.lt_trans hz hfp
        have hlt := Finset.card_lt_card hss
        exact findLoopHead_stop_of_strict lh isAnc f hf h k p
          (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk))

/-- With fuel `Fintype.card V`, any strictly ranked `lh` guarantees `findLoopHead` meets its
stopping condition. -/
theorem findLoopHead_stop_card [Fintype V] (lh : V → Option V) (isAnc : V → V → Bool)
    (f : V → ℕ) (hf : ∀ z g : V, lh z = some g → f g < f z) (x h : V) :
    match lh (findLoopHead lh isAnc (Fintype.card V) x h) with
    | none => True
    | some p => isAnc p h = true :=
  findLoopHead_stop_of_strict lh isAnc f hf h (Fintype.card V) x (Finset.card_le_univ _)

/-- If `isAnc h h = true` and `x ≠ h`, `findLoopHead` stops before reaching `h`. -/
theorem findLoopHead_ne_of_ne (lh : V → Option V) (isAnc : V → V → Bool)
    (hrefl : ∀ u : V, isAnc u u = true) :
    ∀ (k : ℕ) (x h : V), x ≠ h → findLoopHead lh isAnc k x h ≠ h
  | 0, _, _, hne => hne
  | k + 1, x, h, hne => by
    simp only [findLoopHead]
    cases hlh : lh x with
    | none => exact hne
    | some p =>
      by_cases hanc : isAnc p h = true
      · simp [hanc, hne]
      · simp only [Bool.not_eq_true] at hanc
        simp only [hanc, Bool.false_eq_true, ↓reduceIte]
        have hpne : p ≠ h := fun hph => by subst hph; exact absurd (hrefl p) (by simp [hanc])
        exact findLoopHead_ne_of_ne lh isAnc hrefl k p h hpne

/-- Ancestors of a common element under a partial parent function `f : α → Option α` are
totally ordered by `ReflTransGen`. -/
theorem functional_reflTransGen_total {α : Type*} (f : α → Option α) {a b x : α}
    (ha : Relation.ReflTransGen (fun u v => f v = some u) a x)
    (hb : Relation.ReflTransGen (fun u v => f v = some u) b x) :
    Relation.ReflTransGen (fun u v => f v = some u) a b ∨
      Relation.ReflTransGen (fun u v => f v = some u) b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail c d hac hcd ih =>
    rcases hb.cases_tail with rfl | ⟨e, hbe, hed⟩
    · exact Or.inl (hac.tail hcd)
    · have hec : e = c := Option.some.inj (hed.symm.trans hcd)
      subst hec
      exact ih hbe

/-- Under a valid LNF `(G, D, state)` of a reducible flow graph, if `x ≠ h` and `x` is a loop
descendant of `h`, then `findLoopHead` ascends to the unique immediate child of `h` along the
header chain of `x`, which has `loopHeaders = some h`. -/
theorem findLoopHead_eq_child_of_isLoopAncestor [Fintype V] {G : Digraph V} {r : V}
    (hred : IsReducible G r) {D : DFSTree G r} {state : LNFState V}
    (hval : IsValidLNF G D state) (isAnc : V → V → Bool)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    {h x : V} (hne : x ≠ h) (hanc : IsLoopAncestor state h x) :
    state.loopHeaders (findLoopHead state.loopHeaders isAnc (Fintype.card V) x h) = some h := by
  have hf : ∀ z g : V, state.loopHeaders z = some g → D.pre g < D.pre z := fun z g hg =>
    (hval.isTreeAncestor_of_loopHeader hred hg).2.2
  have hrefl : ∀ u : V, isAnc u u = true := fun u => (hisAnc u u).mpr (isTreeAncestor_refl _ u)
  let x' := findLoopHead state.loopHeaders isAnc (Fintype.card V) x h
  have hx'ne : x' ≠ h :=
    findLoopHead_ne_of_ne state.loopHeaders isAnc hrefl (Fintype.card V) x h hne
  have hstop := findLoopHead_stop_card state.loopHeaders isAnc D.pre hf x h
  have hrt : Relation.ReflTransGen (fun a b => state.loopHeaders b = some a) x' x :=
    findLoopHead_reflTransGen state.loopHeaders isAnc (Fintype.card V) x h
  rw [isLoopAncestor_iff] at hanc
  have hanc' := functional_reflTransGen_total state.loopHeaders hanc hrt
  rcases hanc' with h_hx | h_xh
  · rcases h_hx.cases_tail with hEq | ⟨p, hhp, hpx⟩
    · exact absurd hEq hx'ne
    · have hstop_x : match state.loopHeaders x' with
        | none => True | some p => isAnc p h = true := hstop
      rw [hpx] at hstop_x
      have hph : IsTreeAncestor D.tree p h := (hisAnc p h).mp hstop_x
      have hhp_anc : IsTreeAncestor D.tree h p := by
        rcases hhp.cases_tail with hhp_eq | ⟨q, _, hqp⟩
        · rw [hhp_eq]; exact isTreeAncestor_refl D.tree h
        · have hdom := hval.dominates_of_isLoopAncestor hred (isLoopAncestor_iff.mpr hhp)
          exact dominates_implies_isTreeAncestor D hdom
      have hpeq : p = h := isTreeAncestor_antisymm D.arborescence hph hhp_anc
      subst hpeq
      exact hpx
  · exfalso
    have hx'x : x' ≠ x := by
      intro hEq
      have h1 : IsLoopAncestor state h x' := hEq ▸ (isLoopAncestor_iff.mpr hanc)
      have hdom1 := hval.dominates_of_isLoopAncestor hred h1
      have hdom2 := hval.dominates_of_isLoopAncestor hred (isLoopAncestor_iff.mpr h_xh)
      have hrh : Relation.ReflTransGen G.Adj r h :=
        (isTreeAncestor_root_of_isOutArborescence D.arborescence h).reflTransGen_mono
          (fun h1 => D.le h1)
      exact hx'ne (dominates_antisymm hrh hdom2 hdom1)
    have hnot : isAnc x' h = false :=
      findLoopHead_ne_not_isAnc state.loopHeaders isAnc (Fintype.card V) x h hx'x
    have hx'_anc : IsTreeAncestor D.tree x' h := by
      have hdom := hval.dominates_of_isLoopAncestor hred (isLoopAncestor_iff.mpr h_xh)
      exact dominates_implies_isTreeAncestor D hdom
    have htrue : isAnc x' h = true := (hisAnc x' h).mpr hx'_anc
    rw [htrue] at hnot
    cases hnot

private lemma reflTransGen_update_of_avoid {lh lh' : V → Option V} {h : V}
    (hagree : ∀ u : V, lh' u ≠ some h → lh' u = lh u)
    {a b : V} (hab : Relation.ReflTransGen (fun x y => lh y = some x) a b) :
    ∃ g : V, (g = a ∨ lh' g = some h) ∧
      Relation.ReflTransGen (fun x y => lh' y = some x) g b := by
  induction hab with
  | refl => exact ⟨a, Or.inl rfl, .refl⟩
  | @tail c d _ hcd ih =>
    by_cases hdh : lh' d = some h
    · exact ⟨d, Or.inr hdh, .refl⟩
    · obtain ⟨g, hg, hgc⟩ := ih
      have hc' : lh' d = some c := by
        rw [hagree d hdh]
        exact hcd
      exact ⟨g, hg, hgc.tail hc'⟩

end LoopHeadAndBFS

section BFSInvariants

variable {V : Type*}

/-- Number of vertices whose `loopHeaders` is not yet `some h` (termination potential for
`addEdgeWorklistLoop`). -/
def remCount [Fintype V] [DecidableEq V] (lh : V → Option V) (h : V) : ℕ :=
  (Finset.univ.filter fun v : V => lh v ≠ some h).card

/-- `remCount` is bounded by the total number of vertices. -/
theorem remCount_le_card [Fintype V] [DecidableEq V] (lh : V → Option V) (h : V) :
    remCount lh h ≤ Fintype.card V :=
  Finset.card_le_univ _

private lemma remCount_update_lt [Fintype V] [DecidableEq V] {lh : V → Option V} {v h : V}
    (hv : lh v ≠ some h) :
    remCount (Function.update lh v (some h)) h + 1 = remCount lh h := by
  classical
  have hv_mem : v ∈ Finset.univ.filter (fun u : V => lh u ≠ some h) := by simp [hv]
  have heq : Finset.univ.filter (fun u : V => Function.update lh v (some h) u ≠ some h) =
      (Finset.univ.filter (fun u : V => lh u ≠ some h)).erase v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Function.update, huv]
  unfold remCount
  rw [heq]
  exact Finset.card_erase_add_one hv_mem

private lemma foldl_opt_none {α β : Type*} (f : Option α → β → Option α)
    (hf : ∀ b : β, f none b = none) :
    ∀ xs : List β, xs.foldl f none = none
  | [] => rfl
  | x :: xs => by simp only [List.foldl_cons, hf x]; exact foldl_opt_none f hf xs

private lemma addEdgeWorklistFold_spec [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V) :
    ∀ (xs : List V) (wl₀ wl' : List V) (pc₀ pc' : ℕ),
      wl₀.Nodup →
      (∀ u ∈ wl₀, lh₁ u ≠ some h) →
      (∀ u ∈ wl₀, isAnc h u = true) →
      xs.foldl (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
        (some (wl₀, pc₀)) = some (wl', pc') →
      wl'.Nodup ∧
        (∀ u ∈ wl₀, u ∈ wl') ∧
        (∀ u ∈ wl', lh₁ u ≠ some h) ∧
        (∀ u ∈ wl', isAnc h u = true) ∧
        (∀ w ∈ xs, w ≠ v → isAnc v w = false →
          let w' := findLoopHead lh₁ isAnc cardV w h
          isAnc h w' = true ∧ (w' = h ∨ lh₁ w' = some h ∨ w' ∈ wl')) ∧
        pc' = pc₀ + xs.length
  | [], wl₀, wl', pc₀, pc', hnd, hne, hanc, hres => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    exact ⟨hnd, fun _ h => h, hne, hanc, fun w hw => (by cases hw), rfl⟩
  | w :: ws, wl₀, wl', pc₀, pc', hnd, hne, hanc, hres => by
    rw [List.foldl_cons, addEdgeWorklistFoldStep_some] at hres
    by_cases hskip : w == v || isAnc v w
    · simp only [hskip, ↓reduceIte] at hres
      obtain ⟨hnd', hsub', hne', hanc', hws, hpc⟩ :=
        addEdgeWorklistFold_spec isAnc lh₁ cardV h v ws wl₀ wl' (pc₀ + 1) pc' hnd hne hanc hres
      refine ⟨hnd', hsub', hne', hanc', ?_, by rw [hpc, List.length_cons]; omega⟩
      intro u hu hu_ne hna
      rcases List.mem_cons.mp hu with rfl | hu_ws
      · simp [hu_ne, hna] at hskip
      · exact hws u hu_ws hu_ne hna
    · simp only [Bool.not_eq_true] at hskip
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hres
      set w' := findLoopHead lh₁ isAnc cardV w h
      by_cases hw'_anc : isAnc h w' = true
      · simp only [hw'_anc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hstop : (w' == h || lh₁ w' == some h) = true
        · simp only [hstop, ↓reduceIte] at hres
          obtain ⟨hnd', hsub', hne', hanc', hws, hpc⟩ :=
            addEdgeWorklistFold_spec isAnc lh₁ cardV h v ws wl₀ wl' (pc₀ + 1) pc' hnd hne hanc hres
          refine ⟨hnd', hsub', hne', hanc', ?_, by rw [hpc, List.length_cons]; omega⟩
          intro u hu hu_ne hna
          rcases List.mem_cons.mp hu with rfl | hu_ws
          · refine ⟨hw'_anc, ?_⟩
            simp only [Bool.or_eq_true, beq_iff_eq] at hstop
            rcases hstop with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact hws u hu_ws hu_ne hna
        · simp only [Bool.not_eq_true] at hstop
          simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hmem : w' ∈ wl₀
          · simp only [hmem, ↓reduceIte] at hres
            obtain ⟨hnd', hsub', hne', hanc', hws, hpc⟩ :=
              addEdgeWorklistFold_spec isAnc lh₁ cardV h v ws wl₀ wl' (pc₀ + 1) pc'
                hnd hne hanc hres
            refine ⟨hnd', hsub', hne', hanc', ?_, by rw [hpc, List.length_cons]; omega⟩
            intro u hu hu_ne hna
            rcases List.mem_cons.mp hu with rfl | hu_ws
            · exact ⟨hw'_anc, Or.inr (Or.inr (hsub' w' hmem))⟩
            · exact hws u hu_ws hu_ne hna
          · simp only [hmem, ↓reduceIte] at hres
            have hnd₁ : (wl₀ ++ [w']).Nodup := by
              rw [List.nodup_append]
              refine ⟨hnd, List.nodup_singleton w', fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              exact fun heq => hmem (heq ▸ ha)
            have hne₁ : ∀ u ∈ wl₀ ++ [w'], lh₁ u ≠ some h := by
              intro u hu
              rcases List.mem_append.mp hu with hu0 | hu1
              · exact hne u hu0
              · rw [List.mem_singleton.mp hu1]
                intro heq
                simp [heq] at hstop
            have hanc₁ : ∀ u ∈ wl₀ ++ [w'], isAnc h u = true := by
              intro u hu
              rcases List.mem_append.mp hu with hu0 | hu1
              · exact hanc u hu0
              · rw [List.mem_singleton.mp hu1]
                exact hw'_anc
            obtain ⟨hnd', hsub', hne', hanc', hws, hpc⟩ :=
              addEdgeWorklistFold_spec isAnc lh₁ cardV h v ws (wl₀ ++ [w']) wl' (pc₀ + 1) pc'
                hnd₁ hne₁ hanc₁ hres
            refine ⟨hnd', fun u hu => hsub' u (List.mem_append.mpr (Or.inl hu)), hne', hanc',
              ?_, by rw [hpc, List.length_cons]; omega⟩
            intro u hu hu_ne hna
            rcases List.mem_cons.mp hu with rfl | hu_ws
            · exact ⟨hw'_anc,
                Or.inr (Or.inr (hsub' w' (List.mem_append.mpr (Or.inr List.mem_cons_self))))⟩
            · exact hws u hu_ws hu_ne hna
      · simp only [Bool.not_eq_true] at hw'_anc
        simp only [hw'_anc, Bool.not_false, ↓reduceIte] at hres
        have hnone := foldl_opt_none (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
          (addEdgeWorklistFoldStep_none isAnc lh₁ cardV h v) ws
        rw [hnone] at hres
        cases hres

/-- Exact postcondition of a successful `addEdgeWorklistLoop` run: monotonicity on existing
`some h` entries, exhaustion of `wl`, strict `isAnc h` containment of all modified vertices,
predecessor closure of all popped vertices, and exact `(steps, pc)` counts. -/
theorem addEdgeWorklistLoop_spec [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V) :
    ∀ (fuel : ℕ) (wl : List V) (lh lh' : V → Option V) (steps steps' pc pc' : ℕ),
      remCount lh h + 1 ≤ fuel →
      wl.Nodup →
      (∀ u ∈ wl, lh u ≠ some h) →
      (∀ u ∈ wl, isAnc h u = true) →
      addEdgeWorklistLoop preds isAnc cardV h fuel wl lh steps pc = some (lh', steps', pc') →
      (∀ u : V, lh u = some h → lh' u = some h) ∧
        (∀ u ∈ wl, lh' u = some h) ∧
        (∀ u : V, lh' u ≠ lh u → lh' u = some h ∧ lh u ≠ some h ∧ isAnc h u = true) ∧
        (∀ v : V, lh' v = some h → lh v ≠ some h → ∀ w ∈ preds v, w ≠ v →
          isAnc v w = false →
          ∃ g : V, (g = h ∨ lh' g = some h) ∧
            Relation.ReflTransGen (fun a b => lh' b = some a) g w) ∧
        steps' = steps + (Finset.univ.filter fun u : V => lh' u = some h ∧ lh u ≠ some h).card ∧
        pc' = pc +
          ∑ u ∈ Finset.univ.filter (fun u : V => lh' u = some h ∧ lh u ≠ some h),
            (preds u).length
  | 0, wl, lh, lh', steps, steps', pc, pc', hfuel, _, _, _, hres => by
    omega
  | k + 1, [], lh, lh', steps, steps', pc, pc', _, _, _, _, hres => by
    rw [addEdgeWorklistLoop_nil] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    have hempty : Finset.univ.filter (fun u : V => lh u = some h ∧ lh u ≠ some h) = ∅ := by
      ext u; simp
    refine ⟨fun _ h1 => h1, fun _ h2 => (by cases h2), fun _ hne => absurd rfl hne,
      fun _ hv hne => absurd hv hne, ?_, ?_⟩
    · rw [hempty]; simp
    · rw [hempty]; simp
  | k + 1, v :: rest, lh, lh', steps, steps', pc, pc', hfuel, hnd, hne, hanc, hres => by
    rw [addEdgeWorklistLoop_cons] at hres
    cases hfold : (preds v).foldl
      (addEdgeWorklistFoldStep isAnc (Function.update lh v (some h)) cardV h v)
      (some (rest, pc)) with
    | none =>
      rw [hfold] at hres
      cases hres
    | some val =>
      rcases val with ⟨wl₁, pc₁⟩
      rw [hfold] at hres
      classical
      set lh₁ := Function.update lh v (some h)
      have hv_ne : lh v ≠ some h := hne v (List.mem_cons_self)
      have hv_anc : isAnc h v = true := hanc v (List.mem_cons_self)
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hv_notin : v ∉ rest := (List.nodup_cons.mp hnd).1
      have hne_rest : ∀ u ∈ rest, lh₁ u ≠ some h := by
        intro u hu
        have huv : u ≠ v := fun hEq => hv_notin (hEq ▸ hu)
        dsimp only [lh₁]
        rw [Function.update_of_ne huv]
        exact hne u (List.mem_cons_of_mem v hu)
      have hanc_rest : ∀ u ∈ rest, isAnc h u = true :=
        fun u hu => hanc u (List.mem_cons_of_mem v hu)
      obtain ⟨hnd₁, hsub₁, hne₁, hanc₁, hws, hpc₁⟩ :=
        addEdgeWorklistFold_spec isAnc lh₁ cardV h v (preds v) rest wl₁ pc pc₁
          hnd_rest hne_rest hanc_rest hfold
      have hrem : remCount lh₁ h + 1 ≤ k := by
        have hdrop := remCount_update_lt hv_ne
        change remCount lh₁ h + 1 = remCount lh h at hdrop
        omega
      obtain ⟨hmono, hwl', hdiff, hpred', hsteps', hpc'⟩ :=
        addEdgeWorklistLoop_spec preds isAnc cardV h k wl₁ lh₁ lh' (steps + 1) steps' pc₁ pc'
          hrem hnd₁ hne₁ hanc₁ hres
      have hlh'v : lh' v = some h := hmono v (Function.update_self v (some h) lh)
      have hmono_orig : ∀ u : V, lh u = some h → lh' u = some h := by
        intro u hu
        by_cases huv : u = v
        · subst huv; exact hlh'v
        · exact hmono u (by dsimp only [lh₁]; rw [Function.update_of_ne huv]; exact hu)
      have hagree : ∀ u : V, lh' u ≠ some h → lh' u = lh₁ u := by
        intro u hu
        by_contra hneq
        exact hu (hdiff u hneq).1
      have hfilt : Finset.univ.filter (fun u : V => lh' u = some h ∧ lh u ≠ some h) =
          insert v (Finset.univ.filter fun u : V => lh' u = some h ∧ lh₁ u ≠ some h) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases huv : u = v
        · subst huv
          simp [hlh'v, hv_ne, lh₁]
        · simp [lh₁, huv]
      have hv_notin_filt :
          v ∉ Finset.univ.filter (fun u : V => lh' u = some h ∧ lh₁ u ≠ some h) := by
        simp [lh₁]
      refine ⟨hmono_orig, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_rest
        · exact hlh'v
        · exact hwl' u (hsub₁ u hu_rest)
      · intro u hu
        by_cases huv : u = v
        · subst huv; exact ⟨hlh'v, hv_ne, hv_anc⟩
        · have hu₁ : lh' u ≠ lh₁ u := by
            dsimp only [lh₁]
            rwa [Function.update_of_ne huv]
          obtain ⟨h1, h2, h3⟩ := hdiff u hu₁
          dsimp only [lh₁] at h2
          rw [Function.update_of_ne huv] at h2
          exact ⟨h1, h2, h3⟩
      · intro x hx_pop hx_ne w hw hwx hna
        by_cases hxv : x = v
        · subst hxv
          obtain ⟨_, hreach⟩ := hws w hw hwx hna
          set w' := findLoopHead lh₁ isAnc cardV w h
          have hrt_w' : Relation.ReflTransGen (fun a b => lh₁ b = some a) w' w :=
            findLoopHead_reflTransGen lh₁ isAnc cardV w h
          obtain ⟨g₀, hg₀, hgw⟩ := reflTransGen_update_of_avoid hagree hrt_w'
          rcases hg₀ with rfl | hg₀
          · refine ⟨w', ?_, hgw⟩
            rcases hreach with hw'eq | h1 | h2
            · exact Or.inl hw'eq
            · exact Or.inr (hmono _ h1)
            · exact Or.inr (hwl' _ h2)
          · exact ⟨g₀, Or.inr hg₀, hgw⟩
        · have hx₁ : lh₁ x ≠ some h := by
            dsimp only [lh₁]
            rwa [Function.update_of_ne hxv]
          exact hpred' x hx_pop hx₁ w hw hwx hna
      · rw [hfilt, Finset.card_insert_of_notMem hv_notin_filt, hsteps']
        omega
      · rw [hfilt, Finset.sum_insert hv_notin_filt, hpc', hpc₁]
        omega

private lemma addEdgeWorklistFold_some [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V)
    (P : V → Prop) :
    ∀ (xs : List V) (wl₀ : List V) (pc₀ : ℕ),
      wl₀.Nodup →
      (∀ u ∈ wl₀, lh₁ u ≠ some h ∧ P u) →
      (∀ w ∈ xs, w ≠ v → isAnc v w = false →
        let w' := findLoopHead lh₁ isAnc cardV w h
        isAnc h w' = true ∧ (w' ≠ h → lh₁ w' ≠ some h → P w')) →
      ∃ wl' pc',
        xs.foldl (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
          (some (wl₀, pc₀)) = some (wl', pc') ∧
          wl'.Nodup ∧
          (∀ u ∈ wl', lh₁ u ≠ some h ∧ P u)
  | [], wl₀, pc₀, hnd, hwl, _ => ⟨wl₀, pc₀, rfl, hnd, hwl⟩
  | w :: ws, wl₀, pc₀, hnd, hwl, hxs => by
    rw [List.foldl_cons, addEdgeWorklistFoldStep_some]
    by_cases hskip : w == v || isAnc v w
    · simp only [hskip, ↓reduceIte]
      exact addEdgeWorklistFold_some isAnc lh₁ cardV h v P ws wl₀ (pc₀ + 1) hnd hwl
        (fun u hu => hxs u (List.mem_cons_of_mem w hu))
    · simp only [Bool.not_eq_true] at hskip
      simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hne_w : w ≠ v := fun hEq => by simp [hEq] at hskip
      have hna_w : isAnc v w = false := by
        cases h0 : isAnc v w with
        | false => rfl
        | true => simp [h0] at hskip
      obtain ⟨hw'_anc, hw'_P⟩ := hxs w (List.mem_cons_self) hne_w hna_w
      simp only [hw'_anc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set w' := findLoopHead lh₁ isAnc cardV w h
      by_cases hstop : (w' == h || lh₁ w' == some h) = true
      · simp only [hstop, ↓reduceIte]
        exact addEdgeWorklistFold_some isAnc lh₁ cardV h v P ws wl₀ (pc₀ + 1) hnd hwl
          (fun u hu => hxs u (List.mem_cons_of_mem w hu))
      · simp only [Bool.not_eq_true] at hstop
        simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : w' ∈ wl₀
        · simp only [hmem, ↓reduceIte]
          exact addEdgeWorklistFold_some isAnc lh₁ cardV h v P ws wl₀ (pc₀ + 1) hnd hwl
            (fun u hu => hxs u (List.mem_cons_of_mem w hu))
        · simp only [hmem, ↓reduceIte]
          have hnd₁ : (wl₀ ++ [w']).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton w', fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb
            subst hb
            exact fun heq => hmem (heq ▸ ha)
          have hne_w'h : w' ≠ h := fun heq => by simp [heq] at hstop
          have hne_lh : lh₁ w' ≠ some h := fun heq => by simp [heq] at hstop
          have hwl₁ : ∀ u ∈ wl₀ ++ [w'], lh₁ u ≠ some h ∧ P u := by
            intro u hu
            rcases List.mem_append.mp hu with hu0 | hu1
            · exact hwl u hu0
            · rw [List.mem_singleton.mp hu1]
              exact ⟨hne_lh, hw'_P hne_w'h hne_lh⟩
          exact addEdgeWorklistFold_some isAnc lh₁ cardV h v P ws (wl₀ ++ [w']) (pc₀ + 1) hnd₁
            hwl₁ (fun u hu => hxs u (List.mem_cons_of_mem w hu))

/-- Lifting a vertex `w` dominated by `h` through a downward-dominating `lh` via `findLoopHead`
preserves domination by `h` and DFS ancestry whenever the result differs from `h`. -/
theorem dominates_lift_findLoopHead {V : Type*} {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (D : DFSTree G r) (lh : V → Option V)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hlh_dom : ∀ z g : V, lh z = some g → g ≠ z ∧ Dominates G r g z)
    (cardV : ℕ) {h w : V} (hdom_hw : Dominates G r h w) :
    let w' := findLoopHead lh isAnc cardV w h
    Dominates G r h w' ∧ (w' ≠ h → isAnc h w' = true) := by
  intro w'
  have hrt : Relation.ReflTransGen (fun a b => lh b = some a) w' w :=
    findLoopHead_reflTransGen lh isAnc cardV w h
  have hdom_w'w : Dominates G r w' w := by
    have hall : ∀ {x : V}, Relation.ReflTransGen (fun a b => lh b = some a) w' x →
        Dominates G r w' x := by
      intro x hx
      induction hx with
      | refl => exact dominates_refl G r w'
      | @tail c d _ hcd ih => exact dominates_trans ih (hlh_dom d c hcd).2
    exact hall hrt
  have hdom_tot : Dominates G r h w' ∨ Dominates G r w' h :=
    dominates_total (hG.reachable w) hdom_hw hdom_w'w
  rcases hdom_tot with h_hw' | h_w'h
  · exact ⟨h_hw', fun _ => (hisAnc h w').mpr (dominates_implies_isTreeAncestor D h_hw')⟩
  · by_cases hw'h : w' = h
    · refine ⟨?_, fun hne => absurd hw'h hne⟩
      rw [hw'h]
      exact dominates_refl G r h
    · exfalso
      have hw'w : w' ≠ w := by
        intro hEq
        rw [hEq] at h_w'h
        exact hw'h (hEq.trans (dominates_antisymm (hG.reachable h) h_w'h hdom_hw))
      have hfalse := findLoopHead_ne_not_isAnc lh isAnc cardV w h hw'w
      have htrue : isAnc w' h = true :=
        (hisAnc w' h).mpr (dominates_implies_isTreeAncestor D h_w'h)
      rw [htrue] at hfalse
      cases hfalse

/-- When `(G, r)` is a reducible flow graph with `lh` dominating downward, `addEdgeWorklistLoop`
with sufficient fuel always succeeds without false irreducibility failures. -/
theorem addEdgeWorklistLoop_exists_of_reducible [Fintype V] [DecidableEq V]
    {G : Digraph V} {r : V} (hG : IsFlowGraph G r) (D : DFSTree G r)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ G.Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (cardV : ℕ) (h : V) :
    ∀ (fuel : ℕ) (wl : List V) (lh : V → Option V) (steps pc : ℕ),
      remCount lh h + 1 ≤ fuel →
      wl.Nodup →
      (∀ u ∈ wl, lh u ≠ some h ∧ u ≠ h ∧ Dominates G r h u) →
      (∀ z g : V, lh z = some g → g ≠ z ∧ Dominates G r g z) →
      ∃ lh' s' p',
        addEdgeWorklistLoop preds isAnc cardV h fuel wl lh steps pc = some (lh', s', p')
  | 0, _, _, _, _, hfuel, _, _, _ => by omega
  | k + 1, [], lh, steps, pc, _, _, _, _ => ⟨lh, steps, pc, rfl⟩
  | k + 1, v :: rest, lh, steps, pc, hfuel, hnd, hwl, hlh_dom => by
    rw [addEdgeWorklistLoop_cons]
    have hv_spec := hwl v List.mem_cons_self
    have hv_ne_lh : lh v ≠ some h := hv_spec.1
    have hv_ne_h : v ≠ h := hv_spec.2.1
    have hv_dom : Dominates G r h v := hv_spec.2.2
    set lh₁ := Function.update lh v (some h)
    have hlh₁_dom : ∀ z g : V, lh₁ z = some g → g ≠ z ∧ Dominates G r g z := by
      intro z g hzg
      by_cases hzv : z = v
      · subst hzv
        dsimp only [lh₁] at hzg
        rw [Function.update_self, Option.some.injEq] at hzg
        subst hzg
        exact ⟨hv_ne_h.symm, hv_dom⟩
      · dsimp only [lh₁] at hzg
        rw [Function.update_of_ne hzv] at hzg
        exact hlh_dom z g hzg
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hv_notin : v ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_spec : ∀ u ∈ rest, lh₁ u ≠ some h ∧ (u ≠ h ∧ Dominates G r h u) := by
      intro u hu
      have huv : u ≠ v := fun hEq => hv_notin (hEq ▸ hu)
      have hu0 := hwl u (List.mem_cons_of_mem v hu)
      dsimp only [lh₁]
      rw [Function.update_of_ne huv]
      exact hu0
    have hpreds_ok : ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
        let w' := findLoopHead lh₁ isAnc cardV w h
        isAnc h w' = true ∧ (w' ≠ h → lh₁ w' ≠ some h → w' ≠ h ∧ Dominates G r h w') := by
      intro w hw _ _
      have hwv : G.Adj w v := (hpreds v w).mp hw
      have hdom_hw : Dominates G r h w := by
        by_cases hhr : h = r
        · subst hhr; exact dominates_root G h w
        · have hvr : v ≠ r := fun hvr => by
            subst hvr
            exact hhr (dominates_eq_root hv_dom)
          rcases (dominates_ne_iff_pred hvr).mp hv_dom with h_eq | h_pred
          · exact absurd h_eq.symm hv_ne_h
          · exact h_pred w hwv
      obtain ⟨hdom_w', hanc_w'⟩ :=
        dominates_lift_findLoopHead hG D lh₁ isAnc hisAnc hlh₁_dom cardV hdom_hw
      refine ⟨?_, fun hne _ => ⟨hne, hdom_w'⟩⟩
      by_cases hw'h : findLoopHead lh₁ isAnc cardV w h = h
      · rw [hw'h]
        exact (hisAnc h h).mpr (isTreeAncestor_refl _ h)
      · exact hanc_w' hw'h
    obtain ⟨wl₁, pc₁, hfold, hnd₁, hwl₁_dom⟩ :=
      addEdgeWorklistFold_some isAnc lh₁ cardV h v (fun u => u ≠ h ∧ Dominates G r h u)
        (preds v) rest pc hnd_rest hrest_spec hpreds_ok
    erw [hfold]
    have hrem : remCount lh₁ h + 1 ≤ k := by
      have hdrop := remCount_update_lt hv_ne_lh
      change remCount lh₁ h + 1 = remCount lh h at hdrop
      omega
    exact addEdgeWorklistLoop_exists_of_reducible hG D preds hpreds isAnc hisAnc cardV h
      k wl₁ lh₁ (steps + 1) pc₁ hrem hnd₁ hwl₁_dom hlh₁_dom

private lemma addEdgeWorklistFold_mem [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V)
    (P : V → Prop) :
    ∀ (xs : List V) (wl₀ wl' : List V) (pc₀ pc' : ℕ),
      (∀ u ∈ wl₀, P u) →
      (∀ w ∈ xs, w ≠ v → isAnc v w = false →
        let w' := findLoopHead lh₁ isAnc cardV w h
        isAnc h w' = true → w' ≠ h → lh₁ w' ≠ some h → P w') →
      xs.foldl (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
        (some (wl₀, pc₀)) = some (wl', pc') →
      ∀ u ∈ wl', P u
  | [], wl₀, wl', pc₀, pc', hP, _, hres => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    exact hP
  | w :: ws, wl₀, wl', pc₀, pc', hP, hxs, hres => by
    rw [List.foldl_cons, addEdgeWorklistFoldStep_some] at hres
    by_cases hskip : w == v || isAnc v w
    · simp only [hskip, ↓reduceIte] at hres
      exact addEdgeWorklistFold_mem isAnc lh₁ cardV h v P ws wl₀ wl' (pc₀ + 1) pc' hP
        (fun u hu => hxs u (List.mem_cons_of_mem w hu)) hres
    · simp only [Bool.not_eq_true] at hskip
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hres
      have hne_w : w ≠ v := fun hEq => by simp [hEq] at hskip
      have hna_w : isAnc v w = false := by
        cases h0 : isAnc v w with
        | false => rfl
        | true => simp [h0] at hskip
      set w' := findLoopHead lh₁ isAnc cardV w h
      by_cases hw'_anc : isAnc h w' = true
      · simp only [hw'_anc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hstop : (w' == h || lh₁ w' == some h) = true
        · simp only [hstop, ↓reduceIte] at hres
          exact addEdgeWorklistFold_mem isAnc lh₁ cardV h v P ws wl₀ wl' (pc₀ + 1) pc' hP
            (fun u hu => hxs u (List.mem_cons_of_mem w hu)) hres
        · simp only [Bool.not_eq_true] at hstop
          simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hmem : w' ∈ wl₀
          · simp only [hmem, ↓reduceIte] at hres
            exact addEdgeWorklistFold_mem isAnc lh₁ cardV h v P ws wl₀ wl' (pc₀ + 1) pc' hP
              (fun u hu => hxs u (List.mem_cons_of_mem w hu)) hres
          · simp only [hmem, ↓reduceIte] at hres
            have hne_w'h : w' ≠ h := fun heq => by simp [heq] at hstop
            have hne_lh : lh₁ w' ≠ some h := fun heq => by simp [heq] at hstop
            have hPw' : P w' := hxs w List.mem_cons_self hne_w hna_w hw'_anc hne_w'h hne_lh
            have hP₁ : ∀ u ∈ wl₀ ++ [w'], P u := by
              intro u hu
              rcases List.mem_append.mp hu with h1 | h2
              · exact hP u h1
              · rw [List.mem_singleton.mp h2]; exact hPw'
            exact addEdgeWorklistFold_mem isAnc lh₁ cardV h v P ws (wl₀ ++ [w']) wl'
              (pc₀ + 1) pc' hP₁ (fun u hu => hxs u (List.mem_cons_of_mem w hu)) hres
      · simp only [Bool.not_eq_true] at hw'_anc
        simp only [hw'_anc, Bool.not_false, ↓reduceIte] at hres
        have hnone := foldl_opt_none (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
          (addEdgeWorklistFoldStep_none isAnc lh₁ cardV h v) ws
        rw [hnone] at hres
        cases hres

/-- General predicate invariant for `addEdgeWorklistLoop`: any predicate `P` holding on the
initial worklist `wl` and preserved by `findLoopHead`-lifted non-back predecessors holds on every
vertex whose `loopHeaders` entry is modified by the BFS. -/
theorem addEdgeWorklistLoop_invariant [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V)
    (P : V → Prop) (lh₀ : V → Option V)
    (hstep : ∀ lh : V → Option V,
      (∀ u : V, lh u ≠ lh₀ u → lh u = some h ∧ P u) →
      ∀ v : V, P v → ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
        let w' := findLoopHead lh isAnc cardV w h
        isAnc h w' = true → w' ≠ h → lh w' ≠ some h → P w') :
    ∀ (fuel : ℕ) (wl : List V) (lh lh' : V → Option V) (steps steps' pc pc' : ℕ),
      (∀ u : V, lh u ≠ lh₀ u → lh u = some h ∧ P u) →
      (∀ u ∈ wl, P u) →
      addEdgeWorklistLoop preds isAnc cardV h fuel wl lh steps pc = some (lh', steps', pc') →
      ∀ u : V, lh' u ≠ lh₀ u → lh' u = some h ∧ P u
  | 0, _, _, _, _, _, _, _, _, _, hres => by cases hres
  | _ + 1, [], lh, lh', _, _, _, _, hlh, _, hres => by
    rw [addEdgeWorklistLoop_nil] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, _, _⟩
    exact hlh
  | k + 1, v :: rest, lh, lh', steps, steps', pc, pc', hlh, hwl, hres => by
    rw [addEdgeWorklistLoop_cons] at hres
    set lh₁ := Function.update lh v (some h)
    have hPv : P v := hwl v List.mem_cons_self
    have hlh₁ : ∀ u : V, lh₁ u ≠ lh₀ u → lh₁ u = some h ∧ P u := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        exact ⟨Function.update_self u (some h) lh, hPv⟩
      · dsimp only [lh₁] at hu ⊢
        rw [Function.update_of_ne huv] at hu ⊢
        exact hlh u hu
    cases hfold : (preds v).foldl (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
      (some (rest, pc)) with
    | none =>
      rw [hfold] at hres
      cases hres
    | some val =>
      rcases val with ⟨wl₁, pc₁⟩
      rw [hfold] at hres
      have hwl₁ : ∀ u ∈ wl₁, P u :=
        addEdgeWorklistFold_mem isAnc lh₁ cardV h v P (preds v) rest wl₁ pc pc₁
          (fun u hu => hwl u (List.mem_cons_of_mem v hu)) (hstep lh₁ hlh₁ v hPv) hfold
      exact addEdgeWorklistLoop_invariant preds isAnc cardV h P lh₀ hstep k wl₁ lh₁ lh'
        (steps + 1) steps' pc₁ pc' hlh₁ hwl₁ hres

end BFSInvariants

section ReducibilityTransfer

variable {V : Type*}

private lemma isTreeAncestor_walk_of_preMin {G : Digraph V} {r : V} (D : DFSTree G r) {b : V} :
    ∀ (n : ℕ) {u : V} {l : List V}, l.length = n → IsWalk G b u l →
      (∀ z ∈ l, D.pre b ≤ D.pre z) → IsTreeAncestor D.tree b u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u l hlen hl hmin
    by_cases h2 : 2 ≤ l.length
    · obtain ⟨p, hlp, hpu, hsub⟩ := hl.dropLast_snoc h2
      have hlen_lt : l.dropLast.length < n := by
        have hne : l ≠ [] := hl.ne_nil
        rw [List.length_dropLast, ← hlen]
        omega
      have hbp : IsTreeAncestor D.tree b p :=
        ih l.dropLast.length hlen_lt rfl hlp (fun z hz => hmin z (hsub z hz))
      by_contra hnbu
      have hub : u ≠ b := fun hEq => hnbu (hEq ▸ isTreeAncestor_refl D.tree b)
      have hnub : ¬ IsTreeAncestor D.tree u b := by
        intro hub_anc
        have hpre := (D.strict_interval_iff.mpr ⟨hub, hub_anc⟩).1
        exact absurd hpre (Nat.not_lt.mpr (hmin u hl.getLast_mem))
      have hdisj := (D.interval_disjoint_iff).mpr ⟨hnbu, hnub⟩
      have hbu_lt : D.post b < D.pre u := by
        rcases hdisj with h1 | h2
        · exact h1
        · exfalso
          have h1 := D.pre_lt_post u
          have h2' := hmin u hl.getLast_mem
          omega
      have hpb_post : D.post p ≤ D.post b := (D.interval_subset_iff.mpr hbp).2
      exact D.no_forward_cross hpu (lt_of_le_of_lt hpb_post hbu_lt)
    · have hlen1 : l.length = 1 := by
        have hne : l ≠ [] := hl.ne_nil
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
        omega
      cases l with
      | nil => simp at hlen1
      | cons a rest =>
        simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
        subst hlen1
        have h1 : a = b := Option.some.inj hl.head?
        have h2 : a = u := Option.some.inj hl.getLast?
        rw [← h2, h1]
        exact isTreeAncestor_refl D.tree b

private lemma split_first_mem_or {G : Digraph V} {u v x : V} :
    ∀ {l : List V}, IsWalk G u v l → x ∈ l →
      ∃ l₁ l₂, IsWalk G u x l₁ ∧ IsWalk G x v l₂ ∧
        (∀ z ∈ l₁, z ∈ l) ∧ (∀ z ∈ l₂, z ∈ l) ∧ (∀ z ∈ l, z ∈ l₁ ∨ z ∈ l₂)
  | [], _, hx => by simp at hx
  | a :: rest, h, hx => by
    have hau : a = u := Option.some.inj h.head?
    subst hau
    by_cases hxa : x = a
    · subst hxa
      refine ⟨[x], x :: rest, isWalk_singleton G x, h, by simp, fun _ hz => hz, ?_⟩
      exact fun _ hz => Or.inr hz
    · cases rest with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact absurd hx hxa
      | cons b bs =>
        have hxb : x ∈ b :: bs := by simpa [hxa] using hx
        have hab : G.Adj a b := (List.isChain_cons_cons.mp h.isChain).1
        have htail : IsWalk G b v (b :: bs) :=
          isWalk_iff.mpr ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
        obtain ⟨l₁, l₂, hl₁, hl₂, hs1, hs2, hor⟩ := split_first_mem_or htail hxb
        refine ⟨a :: l₁, l₂, hl₁.cons hab, hl₂, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hs1 z hz')
        · intro z hz
          exact List.mem_cons_of_mem a (hs2 z hz)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl List.mem_cons_self
          · rcases hor z hz' with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem a h1)
            · exact Or.inr h2

/-- Any vertex `b` minimizing `D.pre` on a closed walk `C` in a reducible flow graph dominates
every vertex on `C`. -/
theorem closedWalk_preMin_dominates {G : Digraph V} {r : V}
    (hred : IsReducible G r) (D : DFSTree G r) {w b : V} {l : List V}
    (hl : IsWalk G w w l) (hb : b ∈ l) (hmin : ∀ z ∈ l, D.pre b ≤ D.pre z) :
    ∀ z ∈ l, Dominates G r b z := by
  obtain ⟨l₁, l₂, hl₁, hl₂, hs1, hs2, hor⟩ := split_first_mem_or hl hb
  have hl' : IsWalk G b b (l₂ ++ l₁.tail) := hl₂.append hl₁
  have hl'_sub : ∀ x ∈ l₂ ++ l₁.tail, x ∈ l := by
    intro x hx
    rw [IsWalk.mem_append_iff hl₁.ne_nil (hl₂.getLast?.trans hl₁.head?.symm)] at hx
    rcases hx with hx2 | hx1
    · exact hs2 x hx2
    · exact hs1 x hx1
  intro z hz
  by_cases hzb : z = b
  · subst hzb; exact dominates_refl G r z
  have hz' : z ∈ l₂ ++ l₁.tail := by
    rw [IsWalk.mem_append_iff hl₁.ne_nil (hl₂.getLast?.trans hl₁.head?.symm)]
    exact (hor z hz).symm
  obtain ⟨m₁, m₂, hm₁, hm₂, hm₁_sub, hm₂_sub, _⟩ := split_first_mem_or hl' hz'
  obtain ⟨p₁, _, hp₁, _, hp₁_sub, _, hp₁_drop, _⟩ := hm₂.split_first hm₂.getLast_mem
  have hp₁_len : 2 ≤ p₁.length := by
    cases p₁ with
    | nil => exact absurd rfl hp₁.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = z := Option.some.inj hp₁.head?
        have h2 : a = b := Option.some.inj hp₁.getLast?
        exact absurd (h1.symm.trans h2) hzb
      | cons _ _ => simp
  obtain ⟨a, hza, hab, ha_sub⟩ := hp₁.dropLast_snoc hp₁_len
  have hba_anc : IsTreeAncestor D.tree b a := by
    have ha_in_l' : a ∈ l₂ ++ l₁.tail := hm₂_sub a (hp₁_sub a (ha_sub a hza.getLast_mem))
    obtain ⟨q₁, _, hq₁, _, hq₁_sub, _, _⟩ := split_first_mem_or hl' ha_in_l'
    exact isTreeAncestor_walk_of_preMin D q₁.length rfl hq₁
      (fun x hx => hmin x (hl'_sub x (hq₁_sub x hx)))
  have hba_dom : Dominates G r b a :=
    (hred.isTreeAncestor_iff_dominates_of_adj D hab).mp hba_anc
  rw [dominates_iff]
  intro lrz hlrz
  have hwalk := hlrz.append hza
  have hmem := hba_dom.mem hwalk
  rw [IsWalk.mem_append_iff hza.ne_nil (hlrz.getLast?.trans hza.head?.symm)] at hmem
  rcases hmem with h1 | h2
  · exact h1
  · exact absurd rfl (hp₁_drop b h2)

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

/-- Convert `ReflTransGen` avoiding a vertex `h` into a concrete `IsWalk` whose vertices all
avoid `h`. -/
theorem reflTransGen_avoid_to_walk {G : Digraph V} {h w u : V}
    (hw : w ≠ h)
    (hru : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) w u) :
    ∃ l, IsWalk G w u l ∧ ∀ x ∈ l, x ≠ h := by
  induction hru with
  | refl =>
    exact ⟨[w], isWalk_singleton G w, fun x hx => by
      simp only [List.mem_singleton] at hx; rw [hx]; exact hw⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hl, hno⟩ := ih
    refine ⟨l ++ [d], hl.concat hcd.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hno x hx1
    · rw [List.mem_singleton.mp hx2]; exact hcd.2.2

/-- Inserting any edge preserves flow-graph reachability from root `r`. -/
theorem insertEdge_isFlowGraph {G₀ : Digraph V} {r : V} (hG₀ : IsFlowGraph G₀ r) (x y : V) :
    IsFlowGraph (insertEdge G₀ x y) r := by
  rw [isFlowGraph_iff]
  intro v
  have hv := hG₀.reachable v
  induction hv with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (le_insertEdge G₀ x y hstep)

/-- If `G₀ ≤ G` are both reducible flow graphs rooted at `r`, then every natural loop of `(G₀, D₀)`
is still dominated by its header in `G`. -/
theorem naturalLoop_dominates_of_reducible_supergraph [Finite V] {G₀ G : Digraph V} {r : V}
    (hle : G₀ ≤ G) (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r) (hred : IsReducible G r)
    (D₀ : DFSTree G₀ r) (D : DFSTree G r) {h w : V} (hw : w ∈ naturalLoop G₀ D₀ h) :
    Dominates G r h w := by
  classical
  have := Fintype.ofFinite V
  by_cases hwh : w = h
  · rw [hwh]; exact dominates_refl G r h
  obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hw
  rcases hcases with rfl | ⟨u, hu_ne, huh, _, hwu⟩
  · exact absurd rfl hwh
  have hdom_hw0 : Dominates G₀ r h w := header_dominates_of_mem_naturalLoop hred₀ hw
  have hdom_hu0 : Dominates G₀ r h u :=
    header_dominates_of_mem_naturalLoop hred₀ (mem_naturalLoop_of_backEdge hu_ne huh ‹_›)
  obtain ⟨lrw, hlrw⟩ := exists_isWalk_of_reflTransGen (hG₀.reachable w)
  obtain ⟨_, lh_w, _, hhw, _, _, _⟩ := hlrw.split_first (hdom_hw0.mem hlrw)
  obtain ⟨h', _, lp, hh'_mem, _, hm_walk, _, _, hm_avoid⟩ :=
    hhw.split_last_set ⟨h, hhw.head_mem, Set.mem_singleton h⟩
  have hh'_eq : h' = h := Set.mem_singleton_iff.mp hh'_mem
  subst h'
  obtain ⟨lwu, hlwu, hlwu_avoid⟩ := reflTransGen_avoid_to_walk hwh hwu
  let lcyc : List V := (lp ++ lwu.tail) ++ [h]
  have hl_cyc_G : IsWalk G h h lcyc := ((hm_walk.append hlwu).concat huh).mono hle
  have hne : lcyc.toFinset.Nonempty := ⟨h, List.mem_toFinset.mpr hl_cyc_G.head_mem⟩
  obtain ⟨b, hb_fs, hb_min⟩ := lcyc.toFinset.exists_min_image D.pre hne
  have hb_mem : b ∈ lcyc := List.mem_toFinset.mp hb_fs
  have hmin : ∀ z ∈ lcyc, D.pre b ≤ D.pre z :=
    fun z hz => hb_min z (List.mem_toFinset.mpr hz)
  have hdom_G : ∀ z ∈ lcyc, Dominates G r b z :=
    closedWalk_preMin_dominates hred D hl_cyc_G hb_mem hmin
  have hdom_bv : Dominates G r b h := hdom_G h hl_cyc_G.head_mem
  have hdom_bw : Dominates G r b w := hdom_G w (by
    dsimp only [lcyc]
    rw [List.mem_append]; left
    rw [IsWalk.mem_append_iff hlwu.ne_nil (hm_walk.getLast?.trans hlwu.head?.symm)]
    exact Or.inr hlwu.head_mem)
  by_cases hbh : b = h
  · subst hbh; exact hdom_bw
  exfalso
  have hdom_bv0 : Dominates G₀ r b h := dominates_mono hle hdom_bv
  obtain ⟨lrb, hlrb, hlrb_no⟩ := strict_dominates_walk_avoids (hG₀.reachable b) hdom_bv0 hbh
  dsimp only [lcyc] at hb_mem
  rw [List.mem_append] at hb_mem
  rcases hb_mem with hb_app | hb_end
  · rw [IsWalk.mem_append_iff hlwu.ne_nil (hm_walk.getLast?.trans hlwu.head?.symm)] at hb_app
    rcases hb_app with hb_lp | hb_lwu
    · obtain ⟨hm2, hhm2, hno_h⟩ := walk_split_avoid_head hm_walk hm_avoid hb_lp hbh
      have hmem := hdom_hw0.mem (hlrb.append hhm2)
      rw [IsWalk.mem_append_iff hhm2.ne_nil (hlrb.getLast?.trans hhm2.head?.symm)] at hmem
      rcases hmem with h1 | h2
      · exact hlrb_no h1
      · exact hno_h h h2 rfl
    · obtain ⟨_, hu2, _, hhu2, _, hu2_sub, _, _⟩ := hlwu.split_first hb_lwu
      have hmem := hdom_hu0.mem (hlrb.append hhu2)
      rw [IsWalk.mem_append_iff hhu2.ne_nil (hlrb.getLast?.trans hhu2.head?.symm)] at hmem
      rcases hmem with h1 | h2
      · exact hlrb_no h1
      · exact hlwu_avoid h (hu2_sub h h2) rfl
  · rw [List.mem_singleton] at hb_end
    exact hbh hb_end

/-- If `G₀ ≤ G` are both reducible flow graphs rooted at `r`, every existing `G₀`-edge has the
same DFST back-edge status relative to any `D₀ : DFSTree G₀ r` and `D : DFSTree G r`. -/
theorem isTreeAncestor_iff_of_reducible_supergraph [Finite V] {G₀ G : Digraph V} {r : V}
    (hle : G₀ ≤ G) (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r) (hred : IsReducible G r)
    (D₀ : DFSTree G₀ r) (D : DFSTree G r) {u v : V} (huv : G₀.Adj u v) :
    IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u := by
  constructor
  · intro hanc
    have hdomG : Dominates G r v u := (hred.isTreeAncestor_iff_dominates_of_adj D (hle huv)).mp hanc
    exact dominates_implies_isTreeAncestor D₀ (dominates_mono hle hdomG)
  · intro hanc0
    by_cases huv_eq : u = v
    · subst huv_eq; exact isTreeAncestor_refl D.tree u
    have hmem : u ∈ naturalLoop G₀ D₀ v := mem_naturalLoop_of_backEdge huv_eq huv hanc0
    have hdomG : Dominates G r v u :=
      naturalLoop_dominates_of_reducible_supergraph hle hG₀ hred₀ hred D₀ D hmem
    exact dominates_implies_isTreeAncestor D hdomG

/-- If `y` lies strictly inside `naturalLoop G₀ D₀ v`, `x` is reachable from `r` in `G₀`
avoiding `v`, and `(x, y)` is an edge of `G ≥ G₀`, then some `D₀`-back-edge of `G₀` entering `v`
loses dominance in `G`. -/
theorem exists_d0_backEdge_not_dominates_of_entry {G₀ G : Digraph V} {r : V}
    (hle : G₀ ≤ G) (D₀ : DFSTree G₀ r) {v x y : V}
    (hy : y ∈ naturalLoop G₀ D₀ v) (hy_ne : y ≠ v)
    (hndom : ¬ Dominates G₀ r v x) (hxy : G.Adj x y) :
    ∃ u : V, u ≠ v ∧ G₀.Adj u v ∧ IsTreeAncestor D₀.tree v u ∧ ¬ Dominates G r v u := by
  obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hy
  rcases hcases with rfl | ⟨u, hu_ne, huv, hanc, hyu⟩
  · exact absurd rfl hy_ne
  refine ⟨u, hu_ne, huv, hanc, fun hdom => ?_⟩
  rw [dominates_iff] at hndom
  push Not at hndom
  obtain ⟨lrx, hlrx, hv_notin⟩ := hndom
  obtain ⟨lyu, hlyu, hlyu_avoid⟩ := reflTransGen_avoid_to_walk hy_ne hyu
  have hfront : IsWalk G r y (lrx ++ [y]) := (hlrx.mono hle).concat hxy
  have hback : IsWalk G y u lyu := hlyu.mono hle
  have hl_walk : IsWalk G r u ((lrx ++ [y]) ++ lyu.tail) := hfront.append hback
  have hv_mem := hdom.mem hl_walk
  rw [IsWalk.mem_append_iff hback.ne_nil (hfront.getLast?.trans hback.head?.symm)] at hv_mem
  rcases hv_mem with hv1 | hv2
  · rw [List.mem_append] at hv1
    rcases hv1 with hv1a | hv1b
    · exact hv_notin hv1a
    · rw [List.mem_singleton] at hv1b; exact hy_ne hv1b.symm
  · exact hlyu_avoid v hv2 rfl

/-- If the forward-cross pre-check in `addEdgeLNF` fails (`loopHeaders y = some h₀` with
`¬ IsTreeAncestor D₀.tree h₀ x`), then `insertEdge G₀ x y` is not reducible. -/
theorem not_isReducible_insertEdge_of_preCheck_false [Finite V] {G₀ : Digraph V} {r : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r) (D₀ : DFSTree G₀ r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀) {x y h₀ : V}
    (hh₀ : state₀.loopHeaders y = some h₀) (hnot : ¬ IsTreeAncestor D₀.tree h₀ x) :
    ¬ IsReducible (insertEdge G₀ x y) r := by
  intro hred
  have hy_mem := hval₀.mem_naturalLoop_of_loopHeader hh₀
  have hndom : ¬ Dominates G₀ r h₀ x := fun hd => hnot (dominates_implies_isTreeAncestor D₀ hd)
  obtain ⟨u, hu_ne, huh, hanc, hnd⟩ :=
    exists_d0_backEdge_not_dominates_of_entry (le_insertEdge G₀ x y) D₀
      hy_mem.2 hy_mem.1.symm hndom (insertEdge_adj_self G₀ x y)
  obtain ⟨D⟩ := (insertEdge_isFlowGraph hG₀ x y).exists_dfsTree
  have hmem_u : u ∈ naturalLoop G₀ D₀ h₀ := mem_naturalLoop_of_backEdge hu_ne huh hanc
  exact hnd (naturalLoop_dominates_of_reducible_supergraph (le_insertEdge G₀ x y) hG₀ hred₀ hred
    D₀ D hmem_u)

end ReducibilityTransfer

end Papers.arxiv_2604_13664

