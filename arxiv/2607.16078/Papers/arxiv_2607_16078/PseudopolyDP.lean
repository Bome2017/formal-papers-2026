module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.PseudopolyBase
public import Cslib.Algorithms.Lean.TimeM
import Papers.arxiv_2607_16078.SplitJoin
import Papers.arxiv_2607_16078.IntPrices
import Papers.arxiv_2607_16078.TreeStructure
import Papers.arxiv_2607_16078.LCABase
import Mathlib.Tactic.Linarith

/-!
# Pseudopolynomial DP Correctness, Counterexample, and `O(|V| w_max^3)` Runtime (Section 5)

This module proves the exact correctness of the repaired Section 5 dynamic program
(`pseudoDPVal_eq_optRev`), commits the 5-vertex uncommitted tree counterexample to the literal
`main.tex:885` edge base case (`paperDP_tree_counterexample`), and
provides the executable `TimeM ℕ` algorithm `solvePseudopoly` achieving `O(|V| w_max^3)` time
(`solvePseudopoly_correct`, `solvePseudopoly_time_le`, **Theorem `PseudopolyResult`**).

## Main definitions

* `Papers.arxiv_2607_16078.p5Adj`, `p5Graph`, `p5P`, `p5W`, `p5Tree`.
* `Papers.arxiv_2607_16078.combinePseudoChildTime`, `solvePseudopolyAux`, `solvePseudopoly`.

## Main results

* `Papers.arxiv_2607_16078.pseudoDPVal_eq_optRev`.
* `Papers.arxiv_2607_16078.paperDP_tree_counterexample`.
* `Papers.arxiv_2607_16078.solvePseudopoly_correct`,
  `Papers.arxiv_2607_16078.solvePseudopoly_time_le` (**Theorem `PseudopolyResult`**).
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph Cslib.Algorithms.Lean

section Correctness

private lemma rootedTree_mem_verts_of_adjRel {V : Type*} (t : RootedTree V) {x y : V}
    (h : t.AdjRel x y) : x ∈ t.verts ∧ y ∈ t.verts := by
  induction t using RootedTree.recOn' with
  | h r cs ih =>
    rw [RootedTree.adjRel_node_iff] at h
    rw [RootedTree.verts_node]
    rcases h with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨c, hc, hrel⟩
    · exact ⟨List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, RootedTree.root_mem_verts c⟩)⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, RootedTree.root_mem_verts c⟩),
        List.mem_cons_self⟩
    · obtain ⟨hx, hy⟩ := ih c hc hrel
      exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩),
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hy⟩)⟩

/-- Structural subtree predicate: `s` has no duplicate vertices and agrees with `T` on all
internal edges. -/
private structure IsSubtreeOf {V : Type*} (T : SimpleGraph V) (s : RootedTree V) : Prop where
  nodup : s.verts.Nodup
  adj_iff : ∀ x ∈ s.verts, ∀ y ∈ s.verts, s.AdjRel x y ↔ T.Adj x y

private lemma isSubtreeOf_of_isRootingOf {V : Type*} {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) : IsSubtreeOf T t :=
  ⟨ht.nodup, fun x _ y _ => ht.adj_iff x y⟩

private lemma isSubtreeOf_child {V : Type*} {T : SimpleGraph V} {u : V} {cs : List (RootedTree V)}
    (hs : IsSubtreeOf T (.node u cs)) {c : RootedTree V} (hc : c ∈ cs) :
    IsSubtreeOf T c := by
  have hnd := hs.nodup
  rw [RootedTree.verts_node, List.nodup_cons, List.nodup_flatMap] at hnd
  refine ⟨hnd.2.1 c hc, fun x hx y hy => ?_⟩
  have hx' : x ∈ (RootedTree.node u cs).verts := by
    rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
  have hy' : y ∈ (RootedTree.node u cs).verts := by
    rw [RootedTree.verts_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hy⟩)
  rw [← hs.adj_iff x hx' y hy', RootedTree.adjRel_node_iff]
  have hux : x ≠ u := fun h => by
    subst h; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
  have huy : y ≠ u := fun h => by
    subst h; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hc, hy⟩)
  constructor
  · intro h; exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ | ⟨c', hc', h'⟩)
    · exact absurd rfl hux
    · exact absurd rfl huy
    · by_cases hcc' : c' = c
      · subst hcc'; exact h'
      · exfalso
        have hdisj : List.Disjoint c'.verts c.verts := by
          have hpw := hnd.2.2
          rw [List.pairwise_iff_getElem] at hpw
          obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc'
          obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
          have hijNe : i ≠ j := fun hij => hcc' (by subst hij; rw [← hci, ← hcj])
          rcases lt_or_gt_of_ne hijNe with hlt | hgt
          · rw [← hci, ← hcj]; exact hpw i j hi hj hlt
          · rw [← hci, ← hcj]; exact (hpw j i hj hi hgt).symm
        exact hdisj (rootedTree_mem_verts_of_adjRel c' h').1 hx

private lemma isBipartite_inducedSubgraph {V : Type*} {G : SimpleGraph V}
    (hBip : G.IsBipartite) (S : Finset V) : (inducedSubgraph G S).IsBipartite := by
  obtain ⟨f⟩ := hBip
  exact ⟨⟨fun x => f x.1, fun {x y} hxy => f.valid hxy⟩⟩

private def prefixVerts {V : Type*} [DecidableEq V] (u : V) (cs : List (RootedTree V)) (i : ℕ) :
    Finset V :=
  insert u ((cs.take i).flatMap RootedTree.verts).toFinset

private def commitAt {V : Type*} (u : V) (b : Bool) : Commitment V :=
  if b then Commitment.singletonYes u else Commitment.singletonNo u

private lemma commitAt_hasAt {V : Type*} (u : V) (b : Bool) :
    (commitAt u b).HasAt u := by
  cases b <;> simp [commitAt, Commitment.hasAt_singletonYes, Commitment.hasAt_singletonNo]

private lemma optRev_singleton_graph {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (P : Finset V) (u : V) (x : ℕ) (hPu : u ∈ P → x = 0) (bu : Bool) :
    optNatToWithBot (pseudoDPBase x bu) =
      optRev (inducedSubgraph T ({u} : Finset V)) (restrictFinset ({u} : Finset V) P)
        (fun _ => (x : ℝ≥0)) (commitAt ⟨u, Finset.mem_singleton_self u⟩ bu) := by
  let u' : {v // v ∈ ({u} : Finset V)} := ⟨u, Finset.mem_singleton_self u⟩
  have hSub : ∀ a : {v // v ∈ ({u} : Finset V)}, a = u' := fun a =>
    Subtype.ext (Finset.mem_singleton.mp a.2)
  have hVC : ∀ S : Finset {v // v ∈ ({u} : Finset V)}, (inducedSubgraph T {u}).IsVertexCover S := by
    intro S a b hab
    have := T.ne_of_adj hab
    exact absurd (congrArg Subtype.val ((hSub a).trans (hSub b).symm)) this
  have hvcW : ∀ (f : {v // v ∈ ({u} : Finset V)} → ℝ≥0∞)
      (S : Finset {v // v ∈ ({u} : Finset V)}),
      vcWeight f S = if u' ∈ S then f u' else 0 := by
    intro f S
    rw [vcWeight_eq_sum]
    by_cases h : u' ∈ S
    · have hSe : S = {u'} := by ext a; rw [hSub a]; simp [h]
      rw [hSe, Finset.sum_singleton]; simp
    · have hSe : S = ∅ := by ext a; rw [hSub a]; simp [h]
      rw [hSe, Finset.sum_empty]; simp
  have hMin : ∀ (f : {v // v ∈ ({u} : Finset V)} → ℝ≥0∞)
      (S : Finset {v // v ∈ ({u} : Finset V)}),
      IsMinVertexCover (inducedSubgraph T {u}) f S ↔ (u' ∈ S → f u' = 0) := by
    intro f S
    constructor
    · rintro ⟨_, hmin⟩ huS
      have h0 := hmin ∅ (hVC ∅)
      rw [hvcW, hvcW] at h0
      simp only [huS, Finset.notMem_empty, ↓reduceIte, nonpos_iff_eq_zero] at h0
      exact h0
    · intro h
      refine ⟨hVC S, fun X _ => ?_⟩
      rw [hvcW, hvcW]
      by_cases huS : u' ∈ S
      · simp only [huS, h huS, ↓reduceIte, zero_le]
      · simp only [huS, ↓reduceIte, zero_le]
  cases bu
  · simp only [pseudoDPBase_false, optNatToWithBot_some, Nat.cast_zero]
    apply le_antisymm
    · let p : Pricing {v // v ∈ ({u} : Finset V)} := fun _ => ⊤
      have hp : IsFeasiblePricing (inducedSubgraph T {u}) (restrictFinset {u} P)
          (fun _ => (x : ℝ≥0)) (commitAt u' false) p := by
        refine isFeasiblePricing_of_witness (X := ∅) ?_ ?_ ?_ ?_
        · rw [hMin]; simp
        · rw [hvcW]; simp
        · intro a _ hlt; simp [p] at hlt
        · simp [commitAt, Commitment.satisfies_singletonNo_iff]
      have hrev : revenue (restrictFinset {u} P) p = 0 := by
        rw [revenue_eq_sum]; exact Finset.sum_eq_zero fun a _ => by simp [p]
      simpa [hrev] using le_optRev_of_isFeasible hp
    · rw [optRev_le_iff]
      intro p hp
      obtain ⟨S, _, _, hsell, hsat⟩ := hp.exists_witness
      simp only [commitAt, Bool.false_eq_true, ↓reduceIte,
        Commitment.satisfies_singletonNo_iff] at hsat
      have hrev : revenue (restrictFinset {u} P) p = 0 := by
        rw [revenue_eq_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hau : a = u' := hSub a
        subst hau
        have htop : p u' = ⊤ := by
          by_contra hne
          exact hsat (hsell u' ha (lt_top_iff_ne_top.mpr hne))
        simp [htop]
      simp [hrev]
  · simp only [pseudoDPBase_eq_ite, Bool.true_and, bne_iff_ne, ne_eq]
    by_cases hx0 : x = 0
    · simp only [hx0, not_true_eq_false, ↓reduceIte, optNatToWithBot_some, Nat.cast_zero]
      apply le_antisymm
      · let p : Pricing {v // v ∈ ({u} : Finset V)} := fun _ => 0
        have hp : IsFeasiblePricing (inducedSubgraph T {u}) (restrictFinset {u} P)
            (fun _ => ((0 : ℕ) : ℝ≥0)) (commitAt u' true) p := by
          refine isFeasiblePricing_of_witness (X := {u'}) ?_ ?_ ?_ ?_
          · rw [hMin]
            intro _
            by_cases h : u' ∈ restrictFinset {u} P
            · simp [combinedWeight_of_mem h, p]
            · simp [combinedWeight_of_notMem h]
          · rw [hvcW]
            by_cases h : u' ∈ restrictFinset {u} P
            · simp [combinedWeight_of_mem h, p]
            · simp [combinedWeight_of_notMem h]
          · intro a _ _; rw [hSub a]; simp
          · simp [commitAt, Commitment.satisfies_singletonYes_iff]
        have hrev : revenue (restrictFinset {u} P) p = 0 := by
          rw [revenue_eq_sum]; exact Finset.sum_eq_zero fun a _ => by simp [p]
        simpa [hrev] using le_optRev_of_isFeasible hp
      · rw [optRev_le_iff]
        intro p hp
        obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
        simp only [commitAt, ↓reduceIte, Commitment.satisfies_singletonYes_iff] at hsat
        have hz := (hMin _ S).mp hmin hsat
        have hrev : revenue (restrictFinset {u} P) p = 0 := by
          rw [revenue_eq_sum]
          refine Finset.sum_eq_zero fun a ha => ?_
          have hau : a = u' := hSub a
          subst hau
          simp only [combinedWeight_of_mem ha] at hz
          simp [hz]
        simp [hrev]
    · have huNotP : u ∉ P := fun h => hx0 (hPu h)
      simp only [hx0, not_false_eq_true, ↓reduceIte, optNatToWithBot_none]
      symm
      refine optRev_eq_bot_iff.mpr fun ⟨p, hp⟩ => ?_
      obtain ⟨S, hmin, _, _, hsat⟩ := hp.exists_witness
      simp only [commitAt, ↓reduceIte, Commitment.satisfies_singletonYes_iff] at hsat
      have hz := (hMin _ S).mp hmin hsat
      have huNotP' : u' ∉ restrictFinset {u} P := fun h => huNotP (mem_restrictFinset.mp h)
      simp only [combinedWeight_of_notMem huNotP'] at hz
      exact hx0 (Nat.cast_eq_zero.mp (ENNReal.coe_eq_zero.mp hz))

private lemma optRev_congr_fixed_weights {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w₁ w₂ : V → ℝ≥0} {C : Commitment V}
    (hw : ∀ v, v ∉ P → w₁ v = w₂ v) :
    optRev G P w₁ C = optRev G P w₂ C := by
  have hcw : ∀ p : Pricing V, combinedWeight P w₁ p = combinedWeight P w₂ p := fun p => by
    funext v
    by_cases hv : v ∈ P
    · rw [combinedWeight_of_mem hv, combinedWeight_of_mem hv]
    · rw [combinedWeight_of_notMem hv, combinedWeight_of_notMem hv, hw v hv]
  have hfeas : ∀ p : Pricing V,
      IsFeasiblePricing G P w₁ C p ↔ IsFeasiblePricing G P w₂ C p := fun p => by
    constructor <;> intro hp <;>
    · obtain ⟨X, hmin, hfin, hsell, hsat⟩ := hp.exists_witness
      exact isFeasiblePricing_of_witness (X := X) (by simpa [hcw p] using hmin)
        (by simpa [hcw p] using hfin) hsell hsat
  apply le_antisymm
  · rw [optRev_le_iff]; intro p hp
    exact le_optRev_of_isFeasible ((hfeas p).mp hp)
  · rw [optRev_le_iff]; intro p hp
    exact le_optRev_of_isFeasible ((hfeas p).mpr hp)

private lemma optRev_split_two {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hBip : G.IsBipartite) {u : V} {A B : Finset V}
    (huA : u ∈ A) (huB : u ∈ B)
    (hcover : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hinter : ∀ v, v ∈ A → v ∈ B → v = u)
    (hedge : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (P : Finset V) (w : V → ℕ) (C : Commitment V) (hCu : C.HasAt u) :
    optRev G P (fun v => (w v : ℝ≥0)) C =
      if u ∈ P then
        optRev (inducedSubgraph G A) (restrictFinset A P) (fun v => (w v.1 : ℝ≥0))
          (C.restrictSub A) +
        optRev (inducedSubgraph G B) (restrictFinset B P) (fun v => (w v.1 : ℝ≥0))
          (C.restrictSub B)
      else
        ⨆ (y : ℕ) (_ : y ≤ w u),
          optRev (inducedSubgraph G A) (restrictFinset A P)
            (fun v => ((if v.1 = u then y else w v.1 : ℕ) : ℝ≥0)) (C.restrictSub A) +
          optRev (inducedSubgraph G B) (restrictFinset B P)
            (fun v => ((if v.1 = u then w u - y else w v.1 : ℕ) : ℝ≥0)) (C.restrictSub B) := by
  let parts : Bool → Finset V := fun b => if b then B else A
  have hS : IsSplitAt G u parts :=
    { nonempty := ⟨false⟩
      mem_parts := fun b => by cases b <;> simp [parts, huA, huB]
      cover_verts := fun v => by
        rcases hcover v with h | h
        · exact ⟨false, by simp [parts, h]⟩
        · exact ⟨true, by simp [parts, h]⟩
      inter_eq := fun i j hij v hvi hvj => by
        cases i <;> cases j
        · exact absurd rfl hij
        · exact hinter v hvi hvj
        · exact hinter v hvj hvi
        · exact absurd rfl hij
      cover_edges := fun x y hxy => by
        rcases hedge x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨false, by simp [parts, hx], by simp [parts, hy]⟩
        · exact ⟨true, by simp [parts, hx], by simp [parts, hy]⟩ }
  by_cases huP : u ∈ P
  · simp only [huP, ↓reduceIte]
    rw [optRev_split_at_priceable hBip hS P (fun v => (w v : ℝ≥0)) C huP hCu]
    rw [Fintype.sum_bool, add_comm]
    rfl
  · simp only [huP, ↓reduceIte]
    rw [optRev_split_at_fixed_price_cut_nat hBip hS P w C huP hCu]
    apply le_antisymm
    · refine iSup₂_le fun xs hxs => ?_
      rw [Fintype.sum_bool] at hxs
      have hle : xs false ≤ w u := by omega
      have hsub : xs true = w u - xs false := by omega
      refine le_iSup₂_of_le (xs false) hle ?_
      rw [Fintype.sum_bool, add_comm]
      dsimp only [parts]
      simp only [hsub]
      exact le_rfl
    · refine iSup₂_le fun y hy => ?_
      let xs : Bool → ℕ := fun b => if b then w u - y else y
      have hxs : ∑ b : Bool, xs b = w u := by rw [Fintype.sum_bool]; dsimp [xs]; omega
      refine le_iSup₂_of_le xs hxs ?_
      rw [Fintype.sum_bool, add_comm]
      dsimp only [parts, xs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_rfl

private lemma pseudoDPRec_eq_optRev {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hBip : T.IsBipartite) (P : Finset V) (hInd : T.IsIndepSet (P : Set V)) (w : V → ℕ)
    {s : RootedTree V} (hs : IsSubtreeOf T s) :
    ∀ (x : ℕ), (s.root ∈ P → x = 0) → ∀ (bu : Bool),
      optNatToWithBot (pseudoDPRec edgeRev P w s x bu) =
        optRev (inducedSubgraph T s.verts.toFinset) (restrictFinset s.verts.toFinset P)
          (fun v => ((if v.1 = s.root then x else w v.1 : ℕ) : ℝ≥0))
          (commitAt ⟨s.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts s)⟩ bu) := by
  induction s using RootedTree.recOn' with
  | h u cs ih =>
    have hnd := hs.nodup
    rw [RootedTree.verts_node, List.nodup_cons, List.nodup_flatMap] at hnd
    have hpref : ∀ i ≤ cs.length, ∀ x, (u ∈ P → x = 0) → ∀ bu,
        optNatToWithBot (pseudoDPPrefix edgeRev P w u cs i x bu) =
          optRev (inducedSubgraph T (prefixVerts u cs i)) (restrictFinset (prefixVerts u cs i) P)
            (fun v => ((if v.1 = u then x else w v.1 : ℕ) : ℝ≥0))
            (commitAt ⟨u, Finset.mem_insert_self u _⟩ bu) := by
      intro i
      induction i with
      | zero =>
        intro _ x hPu bu
        have hVeq : prefixVerts u cs 0 = {u} := by simp [prefixVerts]
        rw [pseudoDPPrefix_zero, optRev_singleton_graph T P u x hPu bu]
        let e : {v // v ∈ ({u} : Finset V)} ≃ {v // v ∈ prefixVerts u cs 0} :=
          { toFun := fun v => ⟨v.1, by rw [hVeq]; exact v.2⟩
            invFun := fun v => ⟨v.1, by rw [← hVeq]; exact v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine iso_optRev_eq e (fun _ _ => Iff.rfl) (fun v => by simp [e]) (fun v => ?_)
          (fun v => by cases bu <;> simp [commitAt, e, Subtype.ext_iff])
          (fun v => by cases bu <;> simp [commitAt, e, Subtype.ext_iff])
        have hv : v.1 = u := Finset.mem_singleton.mp v.2
        simp [e, hv]
      | succ i ihPref =>
        intro hi x hPu bu
        set c := cs[i]'(by omega)
        have hcMem : c ∈ cs := List.getElem_mem _
        have hcSub : IsSubtreeOf T c := isSubtreeOf_child hs hcMem
        have htake : cs.take (i + 1) = cs.take i ++ [c] :=
          List.take_succ_eq_append_getElem (by omega)
        have hprefStep : pseudoDPPrefix edgeRev P w u cs (i + 1) x bu =
            combinePseudoChild edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) (effWeight P w c.root)
              (pseudoDPPrefix edgeRev P w u cs i) (pseudoDPRec edgeRev P w c) x bu :=
          congrFun (congrFun (pseudoDPPrefix_succ edgeRev P w u cs (by omega)) x) bu
        rw [hprefStep, optNatToWithBot_combinePseudoChild]
        set S := prefixVerts u cs (i + 1)
        set A := prefixVerts u cs i
        set B := insert u c.verts.toFinset
        have hAS : A ⊆ S := by
          intro v hv
          simp only [A, S, prefixVerts, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
            at hv ⊢
          rcases hv with rfl | ⟨t, ht, hvt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by rw [htake]; exact List.mem_append_left _ ht, hvt⟩
        have hBS : B ⊆ S := by
          intro v hv
          simp only [B, S, prefixVerts, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
            at hv ⊢
          rcases hv with rfl | hvc
          · exact Or.inl rfl
          · exact Or.inr ⟨c, by rw [htake]; simp, hvc⟩
        have hdisjAc : ∀ v, v ∈ A → v ∈ c.verts.toFinset → False := by
          intro v hvA hvc
          rw [List.mem_toFinset] at hvc
          simp only [A, prefixVerts, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap] at hvA
          rcases hvA with rfl | ⟨t, ht, hvt⟩
          · exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, hvc⟩)
          · rw [List.mem_iff_getElem] at ht
            obtain ⟨j, hj, rfl⟩ := ht
            rw [List.length_take] at hj
            have hjlt : j < i := by omega
            have hpw := hnd.2.2
            rw [List.pairwise_iff_getElem] at hpw
            have hdisj := hpw j i (by omega) (by omega) hjlt
            rw [List.getElem_take] at hvt
            exact hdisj hvt hvc
        let A' : Finset {v // v ∈ S} := A.subtype (· ∈ S)
        let B' : Finset {v // v ∈ S} := B.subtype (· ∈ S)
        let uS : {v // v ∈ S} := ⟨u, Finset.mem_insert_self u _⟩
        have huA' : uS ∈ A' := Finset.mem_subtype.mpr (Finset.mem_insert_self u _)
        have huB' : uS ∈ B' := Finset.mem_subtype.mpr (Finset.mem_insert_self u _)
        have hcovAB : ∀ v : {v // v ∈ S}, v ∈ A' ∨ v ∈ B' := by
          intro v
          have hv := v.2
          simp only [S, prefixVerts, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap,
            htake, List.mem_append, List.mem_singleton] at hv
          rcases hv with heq | ⟨t, ht | rfl, hvt⟩
          · left; exact Finset.mem_subtype.mpr (Finset.mem_insert.mpr (Or.inl heq))
          · left; exact Finset.mem_subtype.mpr
              (Finset.mem_insert_of_mem
                (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hvt⟩)))
          · right; exact Finset.mem_subtype.mpr
              (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hvt))
        have hinterAB : ∀ v : {v // v ∈ S}, v ∈ A' → v ∈ B' → v = uS := by
          intro v hvA hvB
          have h1 := Finset.mem_subtype.mp hvA
          have h2 := Finset.mem_subtype.mp hvB
          rcases Finset.mem_insert.mp h2 with heq | hvc
          · exact Subtype.ext heq
          · exact absurd hvc (hdisjAc v.1 h1)
        have hSsub : ∀ v ∈ S, v ∈ (RootedTree.node u cs).verts := by
          intro v hv
          rw [RootedTree.verts_node, List.mem_cons]
          simp only [S, prefixVerts, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap] at hv
          rcases hv with rfl | ⟨t, ht, hvt⟩
          · exact Or.inl rfl
          · exact Or.inr (List.mem_flatMap.mpr ⟨t, List.mem_of_mem_take ht, hvt⟩)
        have hdisjSub : ∀ {t : RootedTree V}, t ∈ cs → t ≠ c → List.Disjoint t.verts c.verts := by
          intro t ht hne
          have hpw := hnd.2.2
          rw [List.pairwise_iff_getElem] at hpw
          obtain ⟨j1, hj1, htj1⟩ := List.mem_iff_getElem.mp ht
          obtain ⟨j2, hj2, hcj2⟩ := List.mem_iff_getElem.mp hcMem
          have hjj : j1 ≠ j2 := fun h => hne (by subst h; rw [← htj1, ← hcj2])
          rcases lt_or_gt_of_ne hjj with hlt | hgt
          · rw [← htj1, ← hcj2]; exact hpw j1 j2 hj1 hj2 hlt
          · rw [← htj1, ← hcj2]; exact (hpw j2 j1 hj2 hj1 hgt).symm
        have hedgeAB : ∀ a b : {v // v ∈ S}, (inducedSubgraph T S).Adj a b →
            (a ∈ A' ∧ b ∈ A') ∨ (a ∈ B' ∧ b ∈ B') := by
          intro a b hab
          have habRel : (RootedTree.node u cs).AdjRel a.1 b.1 :=
            (hs.adj_iff a.1 (hSsub a.1 a.2) b.1 (hSsub b.1 b.2)).mpr hab
          rw [RootedTree.adjRel_node_iff] at habRel
          rcases habRel with ⟨t, ht, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨t, ht, hrel⟩
          · have ha' : a = uS := Subtype.ext ha
            rcases hcovAB b with hbA | hbB
            · exact Or.inl ⟨ha' ▸ huA', hbA⟩
            · exact Or.inr ⟨ha' ▸ huB', hbB⟩
          · have hb' : b = uS := Subtype.ext hb
            rcases hcovAB a with haA | haB
            · exact Or.inl ⟨haA, hb' ▸ huA'⟩
            · exact Or.inr ⟨haB, hb' ▸ huB'⟩
          · obtain ⟨haT, hbT⟩ := rootedTree_mem_verts_of_adjRel t hrel
            by_cases htc : t = c
            · subst htc
              exact Or.inr ⟨Finset.mem_subtype.mpr
                  (Finset.mem_insert_of_mem (List.mem_toFinset.mpr haT)),
                Finset.mem_subtype.mpr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hbT))⟩
            · have hdisj := hdisjSub ht htc
              have haA : a ∈ A' := by
                rcases hcovAB a with h | hB
                · exact h
                · rcases Finset.mem_insert.mp (Finset.mem_subtype.mp hB) with ha_eq | hac
                  · have hEq : a = uS := Subtype.ext ha_eq
                    exact hEq ▸ huA'
                  · exact absurd (List.mem_toFinset.mp hac) (fun h => hdisj haT h)
              have hbA : b ∈ A' := by
                rcases hcovAB b with h | hB
                · exact h
                · rcases Finset.mem_insert.mp (Finset.mem_subtype.mp hB) with hb_eq | hbc
                  · have hEq : b = uS := Subtype.ext hb_eq
                    exact hEq ▸ huA'
                  · exact absurd (List.mem_toFinset.mp hbc) (fun h => hdisj hbT h)
              exact Or.inl ⟨haA, hbA⟩
        have hBranch : ∀ (xe : ℕ), (u ∈ P → xe = 0) →
            optRev (inducedSubgraph T B) (restrictFinset B P)
              (fun v => ((if v.1 = u then xe else w v.1 : ℕ) : ℝ≥0))
              (commitAt ⟨u, Finset.mem_insert_self u _⟩ bu) =
            ⨆ (z : ℕ) (_ : z ≤ effWeight P w c.root),
              max (optNatToWithBot (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) xe
                    (effWeight P w c.root - z) bu true) +
                   optNatToWithBot (pseudoDPRec edgeRev P w c z true))
                  (optNatToWithBot (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) xe
                    (effWeight P w c.root - z) bu false) +
                   optNatToWithBot (pseudoDPRec edgeRev P w c z false)) := by
          intro xe _
          let uB : {v // v ∈ B} := ⟨u, Finset.mem_insert_self u _⟩
          let cB : {v // v ∈ B} := ⟨c.root, Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr (RootedTree.root_mem_verts c))⟩
          have hucNe : u ≠ c.root := fun h => by
            subst h; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, RootedTree.root_mem_verts c⟩)
          have huBcBNe : uB ≠ cB := fun h => hucNe (congrArg Subtype.val h)
          have hcNotInCommit : ¬(commitAt uB bu).HasAt cB := by
            cases bu <;> simp [commitAt, Commitment.hasAt_iff, huBcBNe.symm]
          have hNoC : cB ∉ (commitAt uB bu).no :=
            fun h => hcNotInCommit (Commitment.hasAt_iff.mpr (Or.inr h))
          have hYesC : cB ∉ (commitAt uB bu).yes :=
            fun h => hcNotInCommit (Commitment.hasAt_iff.mpr (Or.inl h))
          rw [optRev_eq_max_insertYes_insertNo (inducedSubgraph T B) (restrictFinset B P)
            (fun v => ((if v.1 = u then xe else w v.1 : ℕ) : ℝ≥0)) (commitAt uB bu) hYesC hNoC]
          have hSplitBranch (bc : Bool) :
              optRev (inducedSubgraph T B) (restrictFinset B P)
                (fun v => ((if v.1 = u then xe else w v.1 : ℕ) : ℝ≥0))
                (if bc then (commitAt uB bu).insertYes cB hNoC
                 else (commitAt uB bu).insertNo cB hYesC) =
              ⨆ (z : ℕ) (_ : z ≤ effWeight P w c.root),
                optNatToWithBot (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) xe
                  (effWeight P w c.root - z) bu bc) +
                optNatToWithBot (pseudoDPRec edgeRev P w c z bc) := by
            set E := ({u, c.root} : Finset V)
            set Csub := c.verts.toFinset
            have hCB : Csub ⊆ B := fun _ hv => Finset.mem_insert_of_mem hv
            let E' : Finset {v // v ∈ B} := E.subtype (· ∈ B)
            let C' : Finset {v // v ∈ B} := Csub.subtype (· ∈ B)
            have hcE' : cB ∈ E' := Finset.mem_subtype.mpr (by simp [E, cB])
            have hcC' : cB ∈ C' := Finset.mem_subtype.mpr
              (List.mem_toFinset.mpr (RootedTree.root_mem_verts c))
            have hcovEC : ∀ v : {v // v ∈ B}, v ∈ E' ∨ v ∈ C' := by
              intro v
              rcases Finset.mem_insert.mp v.2 with h | h
              · exact Or.inl (Finset.mem_subtype.mpr (by simp [E, h]))
              · exact Or.inr (Finset.mem_subtype.mpr h)
            have hinterEC : ∀ v : {v // v ∈ B}, v ∈ E' → v ∈ C' → v = cB := by
              intro v hvE hvC
              have h1 := Finset.mem_subtype.mp hvE
              have h2 := List.mem_toFinset.mp (Finset.mem_subtype.mp hvC)
              simp only [E, Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with hvu | hvc
              · exfalso; rw [hvu] at h2; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, h2⟩)
              · exact Subtype.ext hvc
            have hBsub : ∀ v ∈ B, v ∈ (RootedTree.node u cs).verts := fun v hv => hSsub v (hBS hv)
            have hedgeEC : ∀ a b : {v // v ∈ B}, (inducedSubgraph T B).Adj a b →
                (a ∈ E' ∧ b ∈ E') ∨ (a ∈ C' ∧ b ∈ C') := by
              intro a b hab
              have hrel := (hs.adj_iff a.1 (hBsub a.1 a.2) b.1 (hBsub b.1 b.2)).mpr hab
              rw [RootedTree.adjRel_node_iff] at hrel
              rcases hrel with ⟨t, ht, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨t, ht, hrel⟩
              · have htc : t = c := by
                  rcases Finset.mem_insert.mp b.2 with hbu | hbc
                  · exfalso
                    have hab' : T.Adj a.1 b.1 := hab
                    rw [ha, hbu] at hab'; exact T.loopless.irrefl u hab'
                  · by_contra hne
                    exact hdisjSub ht hne (hb ▸ RootedTree.root_mem_verts t)
                      (List.mem_toFinset.mp hbc)
                subst htc
                exact Or.inl ⟨Finset.mem_subtype.mpr (by simp [E, ha]),
                  Finset.mem_subtype.mpr (by simp [E, hb])⟩
              · have htc : t = c := by
                  rcases Finset.mem_insert.mp a.2 with hau | hac
                  · exfalso
                    have hab' : T.Adj a.1 b.1 := hab
                    rw [hb, hau] at hab'; exact T.loopless.irrefl u hab'
                  · by_contra hne
                    exact hdisjSub ht hne (ha ▸ RootedTree.root_mem_verts t)
                      (List.mem_toFinset.mp hac)
                subst htc
                exact Or.inl ⟨Finset.mem_subtype.mpr (by simp [E, ha]),
                  Finset.mem_subtype.mpr (by simp [E, hb])⟩
              · obtain ⟨haT, hbT⟩ := rootedTree_mem_verts_of_adjRel t hrel
                have htc : t = c := by
                  rcases Finset.mem_insert.mp a.2 with hau | hac
                  · exfalso; rw [hau] at haT; exact hnd.1 (List.mem_flatMap.mpr ⟨t, ht, haT⟩)
                  · by_contra hne
                    exact hdisjSub ht hne haT (List.mem_toFinset.mp hac)
                subst htc
                exact Or.inr ⟨Finset.mem_subtype.mpr (List.mem_toFinset.mpr haT),
                  Finset.mem_subtype.mpr (List.mem_toFinset.mpr hbT)⟩
            let Cbc : Commitment {v // v ∈ B} :=
              if bc then (commitAt uB bu).insertYes cB hNoC else (commitAt uB bu).insertNo cB hYesC
            have hCbc_has : Cbc.HasAt cB := by
              cases bc <;> simp [Cbc, Commitment.hasAt_iff]
            have hEdgeEval : ∀ (we : ℕ),
                optRev (inducedSubgraph (inducedSubgraph T B) E')
                  (restrictFinset E' (restrictFinset B P))
                  (fun v => ((if v.1 = cB then we
                              else if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                  (Cbc.restrictSub E') =
                optNatToWithBot (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) xe we bu bc) := by
              intro we
              let eK : {v // v ∈ E'} ≃ Bool :=
                { toFun := fun v => decide (v.1.1 = c.root)
                  invFun := fun b =>
                    if b then ⟨cB, hcE'⟩ else ⟨uB, Finset.mem_subtype.mpr (by simp [E, uB])⟩
                  left_inv := fun v => by
                    have hv := Finset.mem_subtype.mp v.2
                    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with hvu | hvc
                    · ext; simp [uB, hvu, hucNe]
                    · ext; simp [cB, hvc]
                  right_inv := fun b => by cases b <;> simp [uB, cB, hucNe] }
              have hTadjUC : T.Adj u c.root :=
                (hs.adj_iff u (by rw [RootedTree.verts_node]; exact List.mem_cons_self) c.root
                  (hBsub c.root cB.2)).mp
                  ((RootedTree.adjRel_node_iff ..).mpr (Or.inl ⟨c, hcMem, Or.inl ⟨rfl, rfl⟩⟩))
              have hadjK : ∀ a b : {v // v ∈ E'},
                  (inducedSubgraph (inducedSubgraph T B) E').Adj a b ↔
                    K2Graph.Adj (eK a) (eK b) := by
                intro a b
                have ha := Finset.mem_subtype.mp a.2
                have hb := Finset.mem_subtype.mp b.2
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at ha hb
                rw [K2Graph_adj]
                change T.Adj a.1.1 b.1.1 ↔ _
                rcases ha with hau | hac <;> rcases hb with hbu | hbc
                · simp [eK, hau, hbu, hucNe]
                · simp [eK, hau, hbc, hucNe, hTadjUC]
                · simp [eK, hac, hbu, hucNe, hTadjUC.symm]
                · simp [eK, hac, hbc]
              let PK : Finset Bool := Finset.univ.filter fun b => if b then c.root ∈ P else u ∈ P
              have hPnotBoth : ¬(false ∈ PK ∧ true ∈ PK) := by
                rintro ⟨h1, h2⟩
                simp only [PK, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
                  ↓reduceIte] at h1 h2
                exact hInd h1 h2 hucNe hTadjUC
              have hPK_iff : ∀ a : {v // v ∈ E'},
                  a ∈ restrictFinset E' (restrictFinset B P) ↔ eK a ∈ PK := by
                intro a
                have ha := Finset.mem_subtype.mp a.2
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with hau | hac
                · simp [eK, PK, hau, hucNe]
                · simp [eK, PK, hac]
              let wK : Bool → ℝ≥0 := fun b => ((if b then we else xe : ℕ) : ℝ≥0)
              have hWK : ∀ a : {v // v ∈ E'},
                  ((if a.1 = cB then we else if a.1.1 = u then xe else w a.1.1 : ℕ) : ℝ≥0) =
                    wK (eK a) := by
                intro a
                have ha := Finset.mem_subtype.mp a.2
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with hau | hac
                · have hne : a.1 ≠ cB := fun h => hucNe (hau ▸ congrArg Subtype.val h)
                  simp [eK, wK, hau, hne, hucNe]
                · have heq : a.1 = cB := Subtype.ext hac
                  simp [eK, wK, heq, cB]
              have hCyes : ∀ a : {v // v ∈ E'},
                  a ∈ (Cbc.restrictSub E').yes ↔ eK a ∈ (commitBoolPair bu bc).yes := by
                intro a
                have ha := Finset.mem_subtype.mp a.2
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at ha
                rw [Commitment.mem_restrictSub_yes, mem_commitBoolPair_yes]
                rcases ha with hau | hac
                · have haU : a.1 = uB := Subtype.ext hau
                  cases bu <;> cases bc <;>
                    simp [Cbc, commitAt, eK, haU, huBcBNe, uB, hucNe]
                · have haC : a.1 = cB := Subtype.ext hac
                  cases bu <;> cases bc <;>
                    simp [Cbc, commitAt, eK, haC, huBcBNe.symm, cB]
              have hCno : ∀ a : {v // v ∈ E'},
                  a ∈ (Cbc.restrictSub E').no ↔ eK a ∈ (commitBoolPair bu bc).no := by
                intro a
                have ha := Finset.mem_subtype.mp a.2
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at ha
                rw [Commitment.mem_restrictSub_no, mem_commitBoolPair_no]
                rcases ha with hau | hac
                · have haU : a.1 = uB := Subtype.ext hau
                  cases bu <;> cases bc <;>
                    simp [Cbc, commitAt, eK, haU, huBcBNe, uB, hucNe]
                · have haC : a.1 = cB := Subtype.ext hac
                  cases bu <;> cases bc <;>
                    simp [Cbc, commitAt, eK, haC, huBcBNe.symm, cB]
              rw [iso_optRev_eq eK hadjK hPK_iff hWK hCyes hCno]
              have hwK_eq : wK = fun b => (((if b then we else xe : ℕ) : ℝ≥0)) := rfl
              rw [hwK_eq, ← edgeRev_eq_optRev PK hPnotBoth (fun b => if b then we else xe) bu bc]
              have h0P : decide (false ∈ PK) = decide (u ∈ P) := by simp [PK]
              have h1P : decide (true ∈ PK) = decide (c.root ∈ P) := by simp [PK]
              simp [h0P, h1P]
            have hChildEval : ∀ (z : ℕ), (c.root ∈ P → z = 0) →
                optRev (inducedSubgraph (inducedSubgraph T B) C')
                  (restrictFinset C' (restrictFinset B P))
                  (fun v => ((if v.1 = cB then z
                              else if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                  (Cbc.restrictSub C') =
                optNatToWithBot (pseudoDPRec edgeRev P w c z bc) := by
              intro z hPz
              rw [ih c hcMem hcSub z hPz bc]
              let eC : {v // v ∈ C'} ≃ {v // v ∈ Csub} :=
                { toFun := fun v => ⟨v.1.1, Finset.mem_subtype.mp v.2⟩
                  invFun := fun v => ⟨⟨v.1, hCB v.2⟩, Finset.mem_subtype.mpr v.2⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              refine iso_optRev_eq eC (fun _ _ => Iff.rfl) (fun v => by simp [eC]) (fun v => ?_)
                (fun v => ?_) (fun v => ?_)
              · have hvNeU : v.1.1 ≠ u := fun h => by
                  have := List.mem_toFinset.mp (Finset.mem_subtype.mp v.2)
                  rw [h] at this; exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, this⟩)
                by_cases hvc : v.1 = cB
                · simp [eC, hvc, cB]
                · have hvc' : v.1.1 ≠ c.root := fun h => hvc (Subtype.ext h)
                  simp [eC, hvc, hvc', hvNeU]
              · have hvNeU : v.1 ≠ uB := fun h => by
                  have := List.mem_toFinset.mp (Finset.mem_subtype.mp v.2)
                  rw [congrArg Subtype.val h] at this
                  exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, this⟩)
                rw [Commitment.mem_restrictSub_yes]
                cases bc <;> cases bu <;>
                  simp [Cbc, commitAt, eC, hvNeU, Subtype.ext_iff, cB]
              · have hvNeU : v.1 ≠ uB := fun h => by
                  have := List.mem_toFinset.mp (Finset.mem_subtype.mp v.2)
                  rw [congrArg Subtype.val h] at this
                  exact hnd.1 (List.mem_flatMap.mpr ⟨c, hcMem, this⟩)
                rw [Commitment.mem_restrictSub_no]
                cases bc <;> cases bu <;>
                  simp [Cbc, commitAt, eC, hvNeU, Subtype.ext_iff, cB]
            rw [optRev_split_two (isBipartite_inducedSubgraph hBip B) hcE' hcC' hcovEC hinterEC
              hedgeEC (restrictFinset B P) (fun v => if v.1 = u then xe else w v.1) Cbc hCbc_has]
            by_cases hcP : c.root ∈ P
            · have hcP' : cB ∈ restrictFinset B P := mem_restrictFinset.mpr hcP
              have hEffC : effWeight P w c.root = 0 := effWeight_of_mem hcP
              simp only [hcP', ↓reduceIte, hEffC, Nat.le_zero, iSup_iSup_eq_left, Nat.sub_zero]
              have hE1 : optRev (inducedSubgraph (inducedSubgraph T B) E')
                  (restrictFinset E' (restrictFinset B P))
                  (fun v => ((if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                  (Cbc.restrictSub E') =
                  optNatToWithBot (edgeRev (decide (u ∈ P)) (decide (c.root ∈ P)) xe 0 bu bc) := by
                have hcongr : optRev (inducedSubgraph (inducedSubgraph T B) E')
                    (restrictFinset E' (restrictFinset B P))
                    (fun v => ((if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                    (Cbc.restrictSub E') =
                  optRev (inducedSubgraph (inducedSubgraph T B) E')
                    (restrictFinset E' (restrictFinset B P))
                    (fun v => ((if v.1 = cB then 0
                                else if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                    (Cbc.restrictSub E') := by
                  refine optRev_congr_fixed_weights fun v hvF => ?_
                  have hne : v.1 ≠ cB := fun h => hvF (mem_restrictFinset.mpr (h ▸ hcP'))
                  simp [hne]
                rw [hcongr, hEdgeEval 0]
              have hC1 : optRev (inducedSubgraph (inducedSubgraph T B) C')
                  (restrictFinset C' (restrictFinset B P))
                  (fun v => ((if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                  (Cbc.restrictSub C') =
                  optNatToWithBot (pseudoDPRec edgeRev P w c 0 bc) := by
                have hcongr : optRev (inducedSubgraph (inducedSubgraph T B) C')
                    (restrictFinset C' (restrictFinset B P))
                    (fun v => ((if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                    (Cbc.restrictSub C') =
                  optRev (inducedSubgraph (inducedSubgraph T B) C')
                    (restrictFinset C' (restrictFinset B P))
                    (fun v => ((if v.1 = cB then 0
                                else if v.1.1 = u then xe else w v.1.1 : ℕ) : ℝ≥0))
                    (Cbc.restrictSub C') := by
                  refine optRev_congr_fixed_weights fun v hvF => ?_
                  have hne : v.1 ≠ cB := fun h => hvF (mem_restrictFinset.mpr (h ▸ hcP'))
                  simp [hne]
                rw [hcongr, hChildEval 0 (fun _ => rfl)]
              rw [hE1, hC1]
            · have hcP' : cB ∉ restrictFinset B P := fun h => hcP (mem_restrictFinset.mp h)
              have hEffC : effWeight P w c.root = w c.root := effWeight_of_notMem hcP
              have hcNeU : c.root ≠ u := hucNe.symm
              have hcVal : cB.1 = c.root := rfl
              simp only [hcP', ↓reduceIte, hEffC, hcVal, hcNeU]
              apply le_antisymm
              · refine iSup₂_le fun y hy => ?_
                have hzy : w c.root - y ≤ w c.root := Nat.sub_le _ _
                refine le_iSup₂_of_le (w c.root - y) hzy ?_
                have hsub : w c.root - (w c.root - y) = y := by omega
                rw [hsub, ← hEdgeEval y, ← hChildEval (w c.root - y) (fun h => absurd h hcP)]
              · refine iSup₂_le fun z hz => ?_
                have hyz : w c.root - z ≤ w c.root := Nat.sub_le _ _
                refine le_iSup₂_of_le (w c.root - z) hyz ?_
                have hsub : w c.root - (w c.root - z) = z := by omega
                rw [hsub, ← hEdgeEval (w c.root - z), ← hChildEval z (fun h => absurd h hcP)]
          have hSBt := hSplitBranch true
          have hSBf := hSplitBranch false
          simp only [↓reduceIte, Bool.false_eq_true] at hSBt hSBf
          rw [hSBt, hSBf]
          apply le_antisymm
          · refine max_le (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
            · exact le_iSup₂_of_le z hz (le_max_left _ _)
            · exact le_iSup₂_of_le z hz (le_max_right _ _)
          · refine iSup₂_le fun z hz => max_le ?_ ?_
            · exact le_trans (le_iSup₂_of_le z hz le_rfl) (le_max_left _ _)
            · exact le_trans (le_iSup₂_of_le z hz le_rfl) (le_max_right _ _)
        have hAEval : ∀ (y : ℕ), (u ∈ P → y = 0) →
            optRev (inducedSubgraph (inducedSubgraph T S) A')
              (restrictFinset A' (restrictFinset S P))
              (fun v => ((if v.1 = uS then y
                          else if v.1.1 = u then x else w v.1.1 : ℕ) : ℝ≥0))
              ((commitAt uS bu).restrictSub A') =
            optNatToWithBot (pseudoDPPrefix edgeRev P w u cs i y bu) := by
          intro y hPy
          rw [ihPref (by omega) y hPy bu]
          let eA : {v // v ∈ A'} ≃ {v // v ∈ A} :=
            { toFun := fun v => ⟨v.1.1, Finset.mem_subtype.mp v.2⟩
              invFun := fun v => ⟨⟨v.1, hAS v.2⟩, Finset.mem_subtype.mpr v.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine iso_optRev_eq eA (fun _ _ => Iff.rfl) (fun v => by simp [eA]) (fun v => ?_)
            (fun v => by
              cases bu <;> simp [commitAt, eA, uS, Commitment.mem_restrictSub_yes, Subtype.ext_iff])
            (fun v => by
              cases bu <;> simp [commitAt, eA, uS, Commitment.mem_restrictSub_no, Subtype.ext_iff])
          by_cases hvu : v.1 = uS
          · simp [eA, hvu, uS]
          · have hvu' : v.1.1 ≠ u := fun h => hvu (Subtype.ext h)
            simp [eA, hvu, hvu']
        have hBEval : ∀ (xe : ℕ), (u ∈ P → xe = 0) →
            optRev (inducedSubgraph (inducedSubgraph T S) B')
              (restrictFinset B' (restrictFinset S P))
              (fun v => ((if v.1 = uS then xe
                          else if v.1.1 = u then x else w v.1.1 : ℕ) : ℝ≥0))
              ((commitAt uS bu).restrictSub B') =
            optRev (inducedSubgraph T B) (restrictFinset B P)
              (fun v => ((if v.1 = u then xe else w v.1 : ℕ) : ℝ≥0))
              (commitAt ⟨u, Finset.mem_insert_self u _⟩ bu) := by
          intro xe _
          let eB : {v // v ∈ B'} ≃ {v // v ∈ B} :=
            { toFun := fun v => ⟨v.1.1, Finset.mem_subtype.mp v.2⟩
              invFun := fun v => ⟨⟨v.1, hBS v.2⟩, Finset.mem_subtype.mpr v.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine iso_optRev_eq eB (fun _ _ => Iff.rfl) (fun v => by simp [eB]) (fun v => ?_)
            (fun v => by
              cases bu <;> simp [commitAt, eB, uS, Commitment.mem_restrictSub_yes, Subtype.ext_iff])
            (fun v => by
              cases bu <;> simp [commitAt, eB, uS, Commitment.mem_restrictSub_no, Subtype.ext_iff])
          by_cases hvu : v.1 = uS
          · simp [eB, hvu, uS]
          · have hvu' : v.1.1 ≠ u := fun h => hvu (Subtype.ext h)
            simp [eB, hvu, hvu']
        have hDistAdd : ∀ (a : WithBot ℝ≥0∞) (m : ℕ) (g : ℕ → WithBot ℝ≥0∞),
            a + (⨆ (z : ℕ) (_ : z ≤ m), g z) = ⨆ (z : ℕ) (_ : z ≤ m), a + g z := by
          intro a m g
          cases a with
          | bot =>
            simp only [WithBot.bot_add]
            symm
            exact iSup_eq_bot.mpr fun z => iSup_eq_bot.mpr fun _ => rfl
          | coe r =>
            apply le_antisymm
            · have hne : (Finset.range (m + 1)).Nonempty :=
                ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
              obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image (Finset.range (m + 1)) g hne
              have hz₀Le : z₀ ≤ m := by rw [Finset.mem_range] at hz₀; omega
              have hge : g z₀ = ⨆ (z : ℕ) (_ : z ≤ m), g z := le_antisymm
                (le_iSup₂_of_le z₀ hz₀Le le_rfl)
                (iSup₂_le fun z hz => hmax z (Finset.mem_range.mpr (by omega)))
              rw [← hge]
              exact le_iSup₂_of_le z₀ hz₀Le le_rfl
            · refine iSup₂_le fun z hz => ?_
              exact add_le_add le_rfl (le_iSup₂_of_le z hz le_rfl)
        have hDistMax (a b c : WithBot ℝ≥0∞) : a + max b c = max (a + b) (a + c) := by
          cases a with
          | bot => simp
          | coe r =>
            apply le_antisymm
            · rcases le_total b c with h | h
              · rw [max_eq_right h]; exact le_max_right _ _
              · rw [max_eq_left h]; exact le_max_left _ _
            · exact max_le (add_le_add le_rfl (le_max_left _ _))
                (add_le_add le_rfl (le_max_right _ _))
        rw [optRev_split_two (isBipartite_inducedSubgraph hBip S) huA' huB' hcovAB hinterAB
          hedgeAB (restrictFinset S P) (fun v => if v.1 = u then x else w v.1)
          (commitAt uS bu) (commitAt_hasAt uS bu)]
        by_cases huP : u ∈ P
        · have hx0 : x = 0 := hPu huP
          subst hx0
          have huP' : uS ∈ restrictFinset S P := mem_restrictFinset.mpr huP
          simp only [huP', ↓reduceIte, Nat.le_zero, iSup_iSup_eq_left, Nat.sub_zero]
          have hA0 : optRev (inducedSubgraph (inducedSubgraph T S) A')
              (restrictFinset A' (restrictFinset S P))
              (fun v => ((if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
              ((commitAt uS bu).restrictSub A') =
              optNatToWithBot (pseudoDPPrefix edgeRev P w u cs i 0 bu) := by
            have hcongr : optRev (inducedSubgraph (inducedSubgraph T S) A')
                (restrictFinset A' (restrictFinset S P))
                (fun v => ((if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
                ((commitAt uS bu).restrictSub A') =
              optRev (inducedSubgraph (inducedSubgraph T S) A')
                (restrictFinset A' (restrictFinset S P))
                (fun v => ((if v.1 = uS then 0
                            else if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
                ((commitAt uS bu).restrictSub A') := by
              refine optRev_congr_fixed_weights fun v hvF => ?_
              have hne : v.1 ≠ uS := fun h => hvF (mem_restrictFinset.mpr (h ▸ huP'))
              simp [hne]
            rw [hcongr, hAEval 0 (fun _ => rfl)]
          have hB0 : optRev (inducedSubgraph (inducedSubgraph T S) B')
              (restrictFinset B' (restrictFinset S P))
              (fun v => ((if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
              ((commitAt uS bu).restrictSub B') =
              optRev (inducedSubgraph T B) (restrictFinset B P)
                (fun v => ((if v.1 = u then 0 else w v.1 : ℕ) : ℝ≥0))
                (commitAt ⟨u, Finset.mem_insert_self u _⟩ bu) := by
            have hcongr : optRev (inducedSubgraph (inducedSubgraph T S) B')
                (restrictFinset B' (restrictFinset S P))
                (fun v => ((if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
                ((commitAt uS bu).restrictSub B') =
              optRev (inducedSubgraph (inducedSubgraph T S) B')
                (restrictFinset B' (restrictFinset S P))
                (fun v => ((if v.1 = uS then 0
                            else if v.1.1 = u then 0 else w v.1.1 : ℕ) : ℝ≥0))
                ((commitAt uS bu).restrictSub B') := by
              refine optRev_congr_fixed_weights fun v hvF => ?_
              have hne : v.1 ≠ uS := fun h => hvF (mem_restrictFinset.mpr (h ▸ huP'))
              simp [hne]
            rw [hcongr, hBEval 0 (fun _ => rfl)]
          rw [hA0, hB0, hBranch 0 (fun _ => rfl), hDistAdd]
          simp only [hDistMax]
        · have huP' : uS ∉ restrictFinset S P := fun h => huP (mem_restrictFinset.mp h)
          simp only [huP', ↓reduceIte, uS]
          refine iSup_congr fun y => iSup_congr fun hy => ?_
          rw [hAEval y (fun h => absurd h huP), hBEval (x - y) (fun h => absurd h huP),
            hBranch (x - y) (fun h => absurd h huP), hDistAdd]
          simp only [hDistMax]
    intro x hPu bu
    have hVeq : prefixVerts u cs cs.length = (RootedTree.node u cs).verts.toFinset := by
      ext v
      simp [prefixVerts, RootedTree.verts_node]
    have hrecEq : pseudoDPRec edgeRev P w (.node u cs) x bu =
        pseudoDPPrefix edgeRev P w u cs cs.length x bu :=
      congrFun (congrFun (pseudoDPRec_eq_prefix edgeRev P w u cs) x) bu
    rw [hrecEq, hpref cs.length le_rfl x (by simpa [RootedTree.root_node] using hPu) bu]
    let e : {v // v ∈ prefixVerts u cs cs.length} ≃
        {v // v ∈ (RootedTree.node u cs).verts.toFinset} :=
      { toFun := fun v => ⟨v.1, by rw [← hVeq]; exact v.2⟩
        invFun := fun v => ⟨v.1, by rw [hVeq]; exact v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine iso_optRev_eq e (fun _ _ => Iff.rfl) (fun v => by simp [e]) (fun v => by simp [e])
      (fun v => by cases bu <;> simp [commitAt, e, RootedTree.root_node, Subtype.ext_iff])
      (fun v => by cases bu <;> simp [commitAt, e, RootedTree.root_node, Subtype.ext_iff])

/-- **Main correctness of the Section 5 pseudopolynomial DP**: for any rooted tree `t` of `T`
whose priceable vertices `P` form an independent set and integer vertex weights `w : V → ℕ`,
`pseudoDPVal edgeRev P w t` computes `optRev T P (fun v => (w v : ℝ≥0)) Commitment.empty`
exactly. -/
theorem pseudoDPVal_eq_optRev {V : Type*} [DecidableEq V] {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) (P : Finset V) (hInd : T.IsIndepSet (P : Set V)) (w : V → ℕ) :
    optNatToWithBot (pseudoDPVal edgeRev P w t) =
      optRev T P (fun v => (w v : ℝ≥0)) Commitment.empty := by
  have hBip : T.IsBipartite := (RootedTree.IsRootingOf.isTree ht).isBipartite
  have hs := isSubtreeOf_of_isRootingOf ht
  have hEff : t.root ∈ P → effWeight P w t.root = 0 := fun h => effWeight_of_mem h
  rw [pseudoDPVal_eq_max, optNatToWithBot_maxOptNat,
    pseudoDPRec_eq_optRev hBip P hInd w hs (effWeight P w t.root) hEff true,
    pseudoDPRec_eq_optRev hBip P hInd w hs (effWeight P w t.root) hEff false]
  rw [optRev_root_eq_max T P (fun v => (w v : ℝ≥0)) t.root]
  have hSide (b : Bool) :
      optRev (inducedSubgraph T t.verts.toFinset) (restrictFinset t.verts.toFinset P)
        (fun v => ((if v.1 = t.root then effWeight P w t.root else w v.1 : ℕ) : ℝ≥0))
        (commitAt ⟨t.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩ b) =
      optRev T P (fun v => (w v : ℝ≥0)) (commitAt t.root b) := by
    let e : {v // v ∈ t.verts.toFinset} ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, List.mem_toFinset.mpr (ht.mem_all v)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hcongr : optRev (inducedSubgraph T t.verts.toFinset) (restrictFinset t.verts.toFinset P)
        (fun v => ((if v.1 = t.root then effWeight P w t.root else w v.1 : ℕ) : ℝ≥0))
        (commitAt ⟨t.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩ b) =
      optRev (inducedSubgraph T t.verts.toFinset) (restrictFinset t.verts.toFinset P)
        (fun v => (w v.1 : ℝ≥0))
        (commitAt ⟨t.root, List.mem_toFinset.mpr (RootedTree.root_mem_verts t)⟩ b) := by
      refine optRev_congr_fixed_weights fun v hvF => ?_
      have hvNotP : v.1 ∉ P := fun h => hvF (mem_restrictFinset.mpr h)
      by_cases hvr : v.1 = t.root
      · have htNotP : t.root ∉ P := hvr ▸ hvNotP
        rw [hvr]; simp [effWeight_of_notMem htNotP]
      · simp [hvr]
    rw [hcongr]
    refine iso_optRev_eq e ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Iff.rfl
    · intro v; simp [e]
    · intro _; rfl
    · intro v; cases b <;> simp [commitAt, e, Subtype.ext_iff]
    · intro v; cases b <;> simp [commitAt, e, Subtype.ext_iff]
  rw [hSide true, hSide false]
  rfl

end Correctness

section TreeCounterexample

/-- The 5-vertex path graph `0 — 1 — 2 — 3 — 4` used for the Case-1 tree counterexample to
`arXiv:2607.16078` Section 5 (`main.tex:885`). -/
@[expose] def p5Adj (u v : Fin 5) : Prop :=
  (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)

instance : DecidableRel p5Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

/-- 5-vertex path `P₅` on `Fin 5`. -/
def p5Graph : SimpleGraph (Fin 5) where
  Adj := p5Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by dsimp only [p5Adj] at h; omega⟩

instance : DecidableRel p5Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (p5Adj u v))

/-- Priceable vertices `{1, 4}` of the 5-vertex counterexample path `P₅`. -/
@[expose] def p5P : Finset (Fin 5) := {1, 4}

/-- Integer vertex weights `[10, 0, 5, 10, 0]` of the 5-vertex counterexample path `P₅`. -/
@[expose] def p5W : Fin 5 → ℕ
  | 0 => 10
  | 1 => 0
  | 2 => 5
  | 3 => 10
  | 4 => 0

/-- Explicit rooting of `p5Graph` at `0`. -/
@[expose] def p5Tree : RootedTree (Fin 5) :=
  .node 0 [.node 1 [.node 2 [.node 3 [.node 4 []]]]]

theorem p5Tree_isRootingOf : p5Tree.IsRootingOf p5Graph := by
  refine ⟨?_, ?_, ?_⟩
  · simp [p5Tree, RootedTree.verts_node]
  · intro v
    fin_cases v <;> simp [p5Tree, RootedTree.verts_node]
  · intro x y
    dsimp only [p5Tree]
    simp only [RootedTree.adjRel_node_iff, RootedTree.root_node, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_left, false_and, exists_false, or_assoc]
    fin_cases x <;> fin_cases y <;> decide

theorem p5Graph_isTree : p5Graph.IsTree :=
  RootedTree.IsRootingOf.isTree p5Tree_isRootingOf

theorem p5P_isIndepSet : p5Graph.IsIndepSet (p5P : Set (Fin 5)) := by
  intro u hu v hv hne
  fin_cases u <;> fin_cases v <;> simp_all [p5P, p5Graph, p5Adj]

/-- **Case-1 uncommitted tree counterexample to `arXiv:2607.16078` Section 5 (`main.tex:885`)**:
on the uncommitted 5-vertex path `0(F,10) — 1(P) — 2(F,5) — 3(F,10) — 4(P)`:
1. `p5Graph` is a tree and `p5P` is an independent set;
2. the true optimal revenue is `15` (and the repaired DP `pseudoDPVal edgeRev` outputs `some 15`);
3. the Section 5 DP using the literal `main.tex:885` edge formula `paperEdgeRev` outputs `some 20`,
   strictly overestimating the true optimum `15`. -/
theorem paperDP_tree_counterexample :
    p5Graph.IsTree ∧
      p5Graph.IsIndepSet (p5P : Set (Fin 5)) ∧
      optRev p5Graph p5P (fun v => (p5W v : ℝ≥0)) Commitment.empty = WithBot.some (15 : ℝ≥0∞) ∧
      pseudoDPVal edgeRev p5P p5W p5Tree = some 15 ∧
      pseudoDPVal paperEdgeRev p5P p5W p5Tree = some 20 := by
  have h15 : pseudoDPVal edgeRev p5P p5W p5Tree = some 15 := by
    simp only [pseudoDPVal_eq_max, pseudoDPRec_node, p5Tree, RootedTree.root_node,
      List.foldl_cons, List.foldl_nil]
    decide
  have h20 : pseudoDPVal paperEdgeRev p5P p5W p5Tree = some 20 := by
    simp only [pseudoDPVal_eq_max, pseudoDPRec_node, p5Tree, RootedTree.root_node,
      List.foldl_cons, List.foldl_nil]
    decide
  have hOpt : optRev p5Graph p5P (fun v => (p5W v : ℝ≥0)) Commitment.empty =
      WithBot.some (15 : ℝ≥0∞) := by
    rw [← pseudoDPVal_eq_optRev p5Tree_isRootingOf p5P p5P_isIndepSet p5W, h15]
    simp [optNatToWithBot_some]
  exact ⟨p5Graph_isTree, p5P_isIndepSet, hOpt, h15, h20⟩

end TreeCounterexample

section TimeComplexity

/-- Lookup entry `(x, b)` from a finite Section 5 DP table of `(yes, no)` pairs indexed by
`x ∈ {0, ..., wMax}`. -/
def pseudoTabGet (tab : List (Option ℕ × Option ℕ)) (x : ℕ) (b : Bool) : Option ℕ :=
  let p := tab.getD x (none, none)
  if b then p.1 else p.2

private lemma pseudoTabGet_map_range (wMax : ℕ) (f : ℕ → Bool → Option ℕ) {x : ℕ}
    (hx : x ≤ wMax) (b : Bool) :
    pseudoTabGet ((List.range (wMax + 1)).map fun k => (f k true, f k false)) x b = f x b := by
  have hlt : x < ((List.range (wMax + 1)).map fun k => (f k true, f k false)).length := by
    simp; omega
  simp only [pseudoTabGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, List.getElem_map, List.getElem_range]
  cases b <;> rfl

/-- Build the base table `rev[u, x, 0, ·]` for `x = 0, ..., wMax`, ticking `1` step per entry. -/
def pseudoBaseTabM (wMax : ℕ) : TimeM ℕ (List (Option ℕ × Option ℕ)) :=
  go (List.range (wMax + 1))
where
  go : List ℕ → TimeM ℕ (List (Option ℕ × Option ℕ))
    | [] => pure []
    | x :: xs => do
      TimeM.tick 1
      let rest ← go xs
      pure ((pseudoDPBase x true, pseudoDPBase x false) :: rest)

private lemma pseudoBaseTabM_go_ret (xs : List ℕ) :
    (pseudoBaseTabM.go xs).ret = xs.map fun x => (pseudoDPBase x true, pseudoDPBase x false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [pseudoBaseTabM.go, ih]

private lemma pseudoBaseTabM_go_time (xs : List ℕ) :
    (pseudoBaseTabM.go xs).time = xs.length := by
  induction xs with
  | nil => simp [pseudoBaseTabM.go]
  | cons x xs ih =>
    simp only [pseudoBaseTabM.go, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih,
      List.length_cons]
    omega

/-- Inner `(y, z)` loop computing one entry `(x, bu)` of `combinePseudoChild`, ticking `1`
elementary step per `(y, z)` pair. -/
def combineEntryTimeM (isPu isPc : Bool) (x wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (bu : Bool) :
    List ℕ → Option ℕ → TimeM ℕ (Option ℕ)
  | [], best => pure best
  | y :: ys, best => do
    let best' ← goZ y (List.range (wc + 1)) best
    combineEntryTimeM isPu isPc x wc accTab cTab bu ys best'
where
  goZ (y : ℕ) : List ℕ → Option ℕ → TimeM ℕ (Option ℕ)
    | [], best => pure best
    | z :: zs, best => do
      let rT := addOptNat (pseudoTabGet accTab y bu)
        (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu true) (pseudoTabGet cTab z true))
      let rF := addOptNat (pseudoTabGet accTab y bu)
        (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu false) (pseudoTabGet cTab z false))
      TimeM.tick 1
      goZ y zs (maxOptNat best (maxOptNat rT rF))

private lemma combineEntryTimeM_goZ_ret (isPu isPc : Bool) (x wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (bu : Bool) (y : ℕ) (zs : List ℕ)
    (best : Option ℕ) :
    (combineEntryTimeM.goZ isPu isPc x wc accTab cTab bu y zs best).ret =
      zs.foldl (fun best2 z =>
        let rT := addOptNat (pseudoTabGet accTab y bu)
          (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu true) (pseudoTabGet cTab z true))
        let rF := addOptNat (pseudoTabGet accTab y bu)
          (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu false) (pseudoTabGet cTab z false))
        maxOptNat best2 (maxOptNat rT rF)) best := by
  induction zs generalizing best with
  | nil => rfl
  | cons z zs ih =>
    simp [combineEntryTimeM.goZ, ih]

private lemma combineEntryTimeM_goZ_time (isPu isPc : Bool) (x wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (bu : Bool) (y : ℕ) (zs : List ℕ)
    (best : Option ℕ) :
    (combineEntryTimeM.goZ isPu isPc x wc accTab cTab bu y zs best).time = zs.length := by
  induction zs generalizing best with
  | nil => simp [combineEntryTimeM.goZ]
  | cons z zs ih =>
    simp only [combineEntryTimeM.goZ, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private lemma combineEntryTimeM_ret (isPu isPc : Bool) (x wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (bu : Bool) (ys : List ℕ) (best : Option ℕ) :
    (combineEntryTimeM isPu isPc x wc accTab cTab bu ys best).ret =
      ys.foldl (fun b y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let rT := addOptNat (pseudoTabGet accTab y bu)
            (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu true) (pseudoTabGet cTab z true))
          let rF := addOptNat (pseudoTabGet accTab y bu)
            (addOptNat (edgeRev isPu isPc (x - y) (wc - z) bu false) (pseudoTabGet cTab z false))
          maxOptNat best2 (maxOptNat rT rF)) b) best := by
  induction ys generalizing best with
  | nil => rfl
  | cons y ys ih =>
    simp only [combineEntryTimeM, TimeM.ret_bind, combineEntryTimeM_goZ_ret, ih, List.foldl_cons]

private lemma combineEntryTimeM_time (isPu isPc : Bool) (x wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (bu : Bool) (ys : List ℕ) (best : Option ℕ) :
    (combineEntryTimeM isPu isPc x wc accTab cTab bu ys best).time = ys.length * (wc + 1) := by
  induction ys generalizing best with
  | nil => simp [combineEntryTimeM]
  | cons y ys ih =>
    simp only [combineEntryTimeM, TimeM.time_bind, combineEntryTimeM_goZ_time, List.length_range,
      ih, List.length_cons]
    ring

/-- Explicit `TimeM ℕ` step combining one finite child table `cTab` into `accTab` across all
`x ∈ {0, ..., wMax}`, ticking `1` elementary step per `(x, y, z)` evaluation. -/
def combinePseudoChildTime (wMax : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) : TimeM ℕ (List (Option ℕ × Option ℕ)) :=
  go (min wc wMax) (List.range (wMax + 1))
where
  go (wcEff : ℕ) : List ℕ → TimeM ℕ (List (Option ℕ × Option ℕ))
    | [] => pure []
    | x :: xs => do
      let vT ← combineEntryTimeM isPu isPc x wcEff accTab cTab true (List.range (x + 1)) none
      let vF ← combineEntryTimeM isPu isPc x wcEff accTab cTab false (List.range (x + 1)) none
      let rest ← go wcEff xs
      pure ((vT, vF) :: rest)

private lemma combinePseudoChildTime_go_ret (isPu isPc : Bool) (wcEff : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) (xs : List ℕ) :
    (combinePseudoChildTime.go isPu isPc accTab cTab wcEff xs).ret =
      xs.map fun x =>
        (combinePseudoChild edgeRev isPu isPc wcEff (pseudoTabGet accTab) (pseudoTabGet cTab)
            x true,
          combinePseudoChild edgeRev isPu isPc wcEff (pseudoTabGet accTab) (pseudoTabGet cTab)
            x false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [combinePseudoChildTime.go, TimeM.ret_bind, TimeM.ret_pure, combineEntryTimeM_ret,
      ih, List.map_cons, combinePseudoChild_eq_foldl]

private lemma combinePseudoChildTime_go_time_le (wMax : ℕ) (isPu isPc : Bool)
    (accTab cTab : List (Option ℕ × Option ℕ)) {wcEff : ℕ} (hwc : wcEff ≤ wMax) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x ≤ wMax) :
    (combinePseudoChildTime.go isPu isPc accTab cTab wcEff xs).time ≤
      xs.length * (2 * (wMax + 1) * (wMax + 1)) := by
  induction xs with
  | nil => simp [combinePseudoChildTime.go]
  | cons x xs ih =>
    simp only [combinePseudoChildTime.go, TimeM.time_bind, TimeM.time_pure, add_zero,
      combineEntryTimeM_time, List.length_range, List.length_cons]
    have hx : x ≤ wMax := hxs x List.mem_cons_self
    have hrest := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have hstep : (x + 1) * (wcEff + 1) ≤ (wMax + 1) * (wMax + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith

private lemma combinePseudoChildTime_time_le (wMax : ℕ) (isPu isPc : Bool) (wc : ℕ)
    (accTab cTab : List (Option ℕ × Option ℕ)) :
    (combinePseudoChildTime wMax isPu isPc wc accTab cTab).time ≤ 2 * (wMax + 1) ^ 3 := by
  have h := combinePseudoChildTime_go_time_le wMax isPu isPc accTab cTab (Nat.min_le_right wc wMax)
    (List.range (wMax + 1)) (fun x hx => by
      have := List.mem_range.mp hx
      omega)
  rw [List.length_range] at h
  calc
    (combinePseudoChildTime wMax isPu isPc wc accTab cTab).time
        ≤ (wMax + 1) * (2 * (wMax + 1) * (wMax + 1)) := h
    _ = 2 * (wMax + 1) ^ 3 := by ring

/-- Explicit `TimeM ℕ` bottom-up Section 5 DP over a rooted tree `t`, maintaining finite DP tables
of length `wMax + 1` and ticking `1` elementary step per `(x, y, z)` evaluation. -/
def solvePseudopolyAux {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ) (wMax : ℕ) :
    RootedTree V → TimeM ℕ (List (Option ℕ × Option ℕ))
  | .node u cs =>
      go u cs (pseudoBaseTabM wMax)
where
  go (u : V) :
      List (RootedTree V) → TimeM ℕ (List (Option ℕ × Option ℕ)) →
        TimeM ℕ (List (Option ℕ × Option ℕ))
    | [], accM => accM
    | c :: rest, accM =>
        go u rest do
          let acc ← accM
          let cTab ← solvePseudopolyAux P w wMax c
          combinePseudoChildTime wMax (decide (u ∈ P)) (decide (c.root ∈ P))
            (effWeight P w c.root) acc cTab

/-- **Executable Section 5 pseudopolynomial algorithm (`PseudopolyResult`)** in `TimeM ℕ`:
computes finite DP tables of length `wMax + 1` bottom-up in `O(|V| * (wMax + 1)^3)` elementary
steps (`TimeM.tick 1` per inner loop iteration). -/
def solvePseudopoly {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ) (wMax : ℕ)
    (t : RootedTree V) : TimeM ℕ (Option ℕ) := do
  let tab ← solvePseudopolyAux P w wMax t
  let wr := effWeight P w t.root
  TimeM.tick 1
  pure (maxOptNat (pseudoTabGet tab wr true) (pseudoTabGet tab wr false))

private lemma effWeight_le_of_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    {v : V} {wMax : ℕ} (hv : w v ≤ wMax) : effWeight P w v ≤ wMax :=
  (effWeight_le P w v).trans hv

private lemma combinePseudoChild_congr {f : EdgeRevFn} {isPu isPc : Bool} {wc : ℕ}
    {acc₁ acc₂ cTab₁ cTab₂ : ℕ → Bool → Option ℕ} {x : ℕ} {bu : Bool}
    (hacc : ∀ y ≤ x, acc₁ y bu = acc₂ y bu)
    (hcTab : ∀ z ≤ wc, ∀ bc, cTab₁ z bc = cTab₂ z bc) :
    combinePseudoChild f isPu isPc wc acc₁ cTab₁ x bu =
      combinePseudoChild f isPu isPc wc acc₂ cTab₂ x bu := by
  rw [combinePseudoChild_eq_foldl, combinePseudoChild_eq_foldl]
  have hfold : ∀ (ys : List ℕ) (init : Option ℕ), (∀ y ∈ ys, y ≤ x) →
      ys.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let rT := addOptNat (acc₁ y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₁ z true))
          let rF := addOptNat (acc₁ y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₁ z false))
          maxOptNat best2 (maxOptNat rT rF)) best) init =
      ys.foldl (fun best y =>
        (List.range (wc + 1)).foldl (fun best2 z =>
          let rT := addOptNat (acc₂ y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₂ z true))
          let rF := addOptNat (acc₂ y bu)
            (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₂ z false))
          maxOptNat best2 (maxOptNat rT rF)) best) init := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro init hys
      have hy : y ≤ x := hys y List.mem_cons_self
      have hinner : ∀ (zs : List ℕ) (b0 : Option ℕ), (∀ z ∈ zs, z ≤ wc) →
          zs.foldl (fun best2 z =>
            let rT := addOptNat (acc₁ y bu)
              (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₁ z true))
            let rF := addOptNat (acc₁ y bu)
              (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₁ z false))
            maxOptNat best2 (maxOptNat rT rF)) b0 =
          zs.foldl (fun best2 z =>
            let rT := addOptNat (acc₂ y bu)
              (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₂ z true))
            let rF := addOptNat (acc₂ y bu)
              (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₂ z false))
            maxOptNat best2 (maxOptNat rT rF)) b0 := by
        intro zs
        induction zs with
        | nil => intro _ _; rfl
        | cons z zs ihZ =>
          intro b0 hzs
          have hz : z ≤ wc := hzs z List.mem_cons_self
          rw [List.foldl_cons, List.foldl_cons]
          have hstep :
              (let rT := addOptNat (acc₁ y bu)
                  (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₁ z true))
               let rF := addOptNat (acc₁ y bu)
                  (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₁ z false))
               maxOptNat b0 (maxOptNat rT rF)) =
              (let rT := addOptNat (acc₂ y bu)
                  (addOptNat (f isPu isPc (x - y) (wc - z) bu true) (cTab₂ z true))
               let rF := addOptNat (acc₂ y bu)
                  (addOptNat (f isPu isPc (x - y) (wc - z) bu false) (cTab₂ z false))
               maxOptNat b0 (maxOptNat rT rF)) := by
            simp only [hacc y hy, hcTab z hz true, hcTab z hz false]
          rw [hstep]
          exact ihZ _ fun z' hz' => hzs z' (List.mem_cons_of_mem _ hz')
      simp only [List.foldl_cons]
      rw [hinner (List.range (wc + 1)) init fun z hz => by have := List.mem_range.mp hz; omega]
      exact ih _ fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')
  exact hfold (List.range (x + 1)) none fun y hy => by have := List.mem_range.mp hy; omega

private lemma solvePseudopolyAux_ret {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    (wMax : ℕ) (t : RootedTree V) (hw : ∀ v ∈ t.verts, w v ≤ wMax) :
    ∀ x ≤ wMax, ∀ b : Bool,
      pseudoTabGet (solvePseudopolyAux P w wMax t).ret x b = pseudoDPRec edgeRev P w t x b := by
  induction t using RootedTree.recOn' with
  | h u cs ih =>
    have hverts : ∀ c ∈ cs, ∀ v ∈ c.verts, w v ≤ wMax := fun c hc v hv =>
      hw v (by
        rw [RootedTree.verts_node]
        exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    have hgo : ∀ (l : List (RootedTree V)) (accM : TimeM ℕ (List (Option ℕ × Option ℕ)))
        (accF : ℕ → Bool → Option ℕ),
        (∀ c ∈ l, ∀ x ≤ wMax, ∀ b,
          pseudoTabGet (solvePseudopolyAux P w wMax c).ret x b = pseudoDPRec edgeRev P w c x b) →
        (∀ c ∈ l, w c.root ≤ wMax) →
        (∀ x ≤ wMax, ∀ b, pseudoTabGet accM.ret x b = accF x b) →
        ∀ x ≤ wMax, ∀ b,
          pseudoTabGet (solvePseudopolyAux.go P w wMax u l accM).ret x b =
            l.foldl (fun acc c =>
              combinePseudoChild edgeRev (decide (u ∈ P)) (decide (c.root ∈ P))
                (effWeight P w c.root) acc (pseudoDPRec edgeRev P w c)) accF x b := by
      intro l
      induction l with
      | nil =>
        intro accM accF _ _ hacc x hx b
        simpa [solvePseudopolyAux.go] using hacc x hx b
      | cons c rest ihL =>
        intro accM accF hcs hwc hacc x hx b
        simp only [solvePseudopolyAux.go, List.foldl_cons]
        refine ihL _ _
          (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
          (fun d hd => hwc d (List.mem_cons_of_mem _ hd))
          (fun x' hx' b' => ?_) x hx b
        have heff : effWeight P w c.root ≤ wMax :=
          effWeight_le_of_le P w (hwc c List.mem_cons_self)
        simp only [TimeM.ret_bind, combinePseudoChildTime, min_eq_left heff,
          combinePseudoChildTime_go_ret]
        rw [pseudoTabGet_map_range wMax _ hx' b']
        exact combinePseudoChild_congr
          (fun y hy => hacc y (hy.trans hx') b')
          (fun z hz bc => hcs c List.mem_cons_self z (hz.trans heff) bc)
    rw [solvePseudopolyAux, pseudoDPRec_node]
    exact hgo cs (pseudoBaseTabM wMax) pseudoDPBase
      (fun c hc => ih c hc (hverts c hc))
      (fun c hc => hverts c hc c.root (RootedTree.root_mem_verts c))
      (fun x hx b => by
        simp only [pseudoBaseTabM, pseudoBaseTabM_go_ret]
        exact pseudoTabGet_map_range wMax pseudoDPBase hx b)

/-- **Correctness of `solvePseudopoly`** (Theorem `PseudopolyResult`, Section 5 of
`arXiv:2607.16078`): whenever all vertex weights are bounded by `wMax`, `solvePseudopoly` returns
the exact optimal Stackelberg Vertex Cover revenue. -/
theorem solvePseudopoly_correct {V : Type*} [DecidableEq V] {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) (P : Finset V) (hInd : T.IsIndepSet (P : Set V)) (w : V → ℕ)
    (wMax : ℕ) (hw : ∀ v ∈ t.verts, w v ≤ wMax) :
    optNatToWithBot (solvePseudopoly P w wMax t).ret =
      optRev T P (fun v => (w v : ℝ≥0)) Commitment.empty := by
  have hrootLe : effWeight P w t.root ≤ wMax :=
    effWeight_le_of_le P w (hw t.root (RootedTree.root_mem_verts t))
  have htab := solvePseudopolyAux_ret P w wMax t hw (effWeight P w t.root) hrootLe
  simp only [solvePseudopoly, TimeM.ret_bind, TimeM.ret_pure, htab true, htab false]
  exact pseudoDPVal_eq_optRev ht P hInd w

private lemma solvePseudopolyAux_go_time_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    (wMax : ℕ) (u : V) (cs : List (RootedTree V))
    (accM : TimeM ℕ (List (Option ℕ × Option ℕ))) :
    (solvePseudopolyAux.go P w wMax u cs accM).time ≤
      accM.time + (cs.map fun c => (solvePseudopolyAux P w wMax c).time).sum +
        cs.length * (2 * (wMax + 1) ^ 3) := by
  induction cs generalizing accM with
  | nil => simp [solvePseudopolyAux.go]
  | cons c rest ih =>
    simp only [solvePseudopolyAux.go, List.map_cons, List.sum_cons, List.length_cons]
    have hrest := ih (do
      let acc ← accM
      let cTab ← solvePseudopolyAux P w wMax c
      combinePseudoChildTime wMax (decide (u ∈ P)) (decide (c.root ∈ P))
        (effWeight P w c.root) acc cTab)
    simp only [TimeM.time_bind] at hrest
    have hcomb := combinePseudoChildTime_time_le wMax (decide (u ∈ P)) (decide (c.root ∈ P))
      (effWeight P w c.root) accM.ret (solvePseudopolyAux P w wMax c).ret
    nlinarith

private lemma solvePseudopolyAux_time_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    (wMax : ℕ) (t : RootedTree V) :
    (solvePseudopolyAux P w wMax t).time + 2 * (wMax + 1) ^ 3 ≤
      4 * t.size * (wMax + 1) ^ 3 := by
  induction t using RootedTree.recOn' with
  | h u cs ih =>
    rw [solvePseudopolyAux, RootedTree.size_node]
    have hgo := solvePseudopolyAux_go_time_le P w wMax u cs (pseudoBaseTabM wMax)
    have hbase : (pseudoBaseTabM wMax).time = wMax + 1 := by
      rw [pseudoBaseTabM, pseudoBaseTabM_go_time, List.length_range]
    rw [hbase] at hgo
    have hsum : (cs.map fun c => (solvePseudopolyAux P w wMax c).time).sum +
        cs.length * (2 * (wMax + 1) ^ 3) ≤
        4 * (cs.map RootedTree.size).sum * (wMax + 1) ^ 3 := by
      clear * - ih
      induction cs with
      | nil => simp
      | cons c rest ihL =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hc := ih c List.mem_cons_self
        have hr := ihL fun d hd => ih d (List.mem_cons_of_mem _ hd)
        nlinarith
    have hpow1 : wMax + 1 ≤ (wMax + 1) ^ 3 := by
      have : 1 ≤ (wMax + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      nlinarith
    nlinarith

/-- **Theorem `PseudopolyResult` (runtime bound)** (Section 1.2, lines 269–271 & Section 5,
lines 880 and 962 of `arXiv:2607.16078`): `solvePseudopoly` runs in `O(|V| * w_max^3)` elementary
steps, explicitly bounded by `4 * t.size * (wMax + 1) ^ 3`. -/
theorem solvePseudopoly_time_le {V : Type*} [DecidableEq V] (P : Finset V) (w : V → ℕ)
    (wMax : ℕ) (t : RootedTree V) :
    (solvePseudopoly P w wMax t).time ≤ 4 * t.size * (wMax + 1) ^ 3 := by
  simp only [solvePseudopoly, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have haux := solvePseudopolyAux_time_le P w wMax t
  have hpow1 : 1 ≤ (wMax + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  nlinarith

end TimeComplexity

end Papers.arxiv_2607_16078
