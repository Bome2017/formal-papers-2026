module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_132.Basic
public import Papers.lipics_icalp_2026_132.Homogenization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Parse-Tree Hypercube Expansion for Multiplicatively Disjoint DAGs (`§3.3`)

This module proves the general parse-tree indicator expansion for any multiplicatively disjoint
`MDPreGraph` `G` over any commutative semiring `K`:

* `MDSubTree G fuel u`: bounded-depth parse trees rooted at `u`.
* `sum_evalTree_eq_evalAt`: the sum of monomial values over all parse trees of `G` equals
  `G.evalAt x G.root`.
* `ValidMDAssign G p a`: the boolean indicator predicate on vertex indicators `p : V → Bool` and
  directed port indicators `a : V × Fin 2 → Bool`, shown equivalent to parse trees of `G`.
* `sum_mdFactorEval_eq_evalAt`: summing the hypercube indicator product over all `(p, a)` equals
  `G.evalAt x G.root` over any `[CommSemiring K]`.
-/

public section

namespace Papers.lipics_icalp_2026_132

section ParseTrees

variable {K : Type*} {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Target child of vertex `u` along port `dir : Fin 2` (`0` = left, `1` = right), if `u` is an
internal gate. -/
@[expose] def childOpt (G : MDPreGraph K N V) (u : V) (dir : Fin 2) : Option V :=
  match G.node u with
  | .leaf _ => none
  | .add l r => some (if dir = 0 then l else r)
  | .mul l r => some (if dir = 0 then l else r)

/-- Bounded-fuel parse tree rooted at `u`. When `G.rank u < fuel`, this represents full parse
trees of `G` rooted at `u`. -/
@[expose] def MDSubTree (G : MDPreGraph K N V) : ℕ → V → Type
  | 0, _ => Empty
  | fuel + 1, u =>
    match G.node u with
    | .leaf _ => Unit
    | .add l r => MDSubTree G fuel l ⊕ MDSubTree G fuel r
    | .mul l r => MDSubTree G fuel l × MDSubTree G fuel r

instance (G : MDPreGraph K N V) (fuel : ℕ) (u : V) : Fintype (MDSubTree G fuel u) := by
  induction fuel generalizing u with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ fuel ih =>
    dsimp only [MDSubTree]
    cases G.node u with
    | leaf _ => exact inferInstanceAs (Fintype Unit)
    | add l r =>
      exact @instFintypeSum _ _ (ih l) (ih r)
    | mul l r =>
      exact @instFintypeProd _ _ (ih l) (ih r)

/-- Evaluate a parse tree at input `x : Fin N → K`. -/
@[expose] def evalTree [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K) :
    ∀ (fuel : ℕ) (u : V), MDSubTree G fuel u → K
  | 0, _, t => Empty.elim t
  | fuel + 1, u, t =>
    match h : G.node u with
    | .leaf lbl => lbl.eval x
    | .add l r =>
      let t' : MDSubTree G fuel l ⊕ MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      match t' with
      | .inl tl => evalTree G x fuel l tl
      | .inr tr => evalTree G x fuel r tr
    | .mul l r =>
      let t' : MDSubTree G fuel l × MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      evalTree G x fuel l t'.1 * evalTree G x fuel r t'.2

/-- Equivalence for `MDSubTree` at a `leaf` node. -/
@[expose] def mdSubTreeLeafEquiv (G : MDPreGraph K N V) (fuel : ℕ) (u : V)
    {lbl : WeakestLabel K N} (h : G.node u = .leaf lbl) :
    MDSubTree G (fuel + 1) u ≃ Unit :=
  Equiv.cast (by rw [MDSubTree, h])

/-- Equivalence for `MDSubTree` at an `add` node. -/
@[expose] def mdSubTreeAddEquiv (G : MDPreGraph K N V) (fuel : ℕ) (u l r : V)
    (h : G.node u = .add l r) :
    MDSubTree G (fuel + 1) u ≃ MDSubTree G fuel l ⊕ MDSubTree G fuel r :=
  Equiv.cast (by rw [MDSubTree, h])

/-- Equivalence for `MDSubTree` at a `mul` node. -/
@[expose] def mdSubTreeMulEquiv (G : MDPreGraph K N V) (fuel : ℕ) (u l r : V)
    (h : G.node u = .mul l r) :
    MDSubTree G (fuel + 1) u ≃ MDSubTree G fuel l × MDSubTree G fuel r :=
  Equiv.cast (by rw [MDSubTree, h])

@[simp] theorem evalTree_leaf [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K)
    (fuel : ℕ) (u : V) {lbl : WeakestLabel K N} (h : G.node u = .leaf lbl)
    (t : MDSubTree G (fuel + 1) u) :
    evalTree G x (fuel + 1) u t = lbl.eval x := by
  dsimp only [evalTree]
  split <;> simp_all

theorem evalTree_add [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K)
    (fuel : ℕ) (u l r : V) (h : G.node u = .add l r) (t : MDSubTree G (fuel + 1) u) :
    evalTree G x (fuel + 1) u t =
      match mdSubTreeAddEquiv G fuel u l r h t with
      | .inl tl => evalTree G x fuel l tl
      | .inr tr => evalTree G x fuel r tr := by
  dsimp only [evalTree, mdSubTreeAddEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    have hl : l' = l := (MDNode.add.inj (h'.symm.trans h)).1
    have hr : r' = r := (MDNode.add.inj (h'.symm.trans h)).2
    subst hl; subst hr; rfl
  · cases h.symm.trans ‹_›

theorem evalTree_mul [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K)
    (fuel : ℕ) (u l r : V) (h : G.node u = .mul l r) (t : MDSubTree G (fuel + 1) u) :
    evalTree G x (fuel + 1) u t =
      evalTree G x fuel l (mdSubTreeMulEquiv G fuel u l r h t).1 *
        evalTree G x fuel r (mdSubTreeMulEquiv G fuel u l r h t).2 := by
  dsimp only [evalTree, mdSubTreeMulEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    have hl : l' = l := (MDNode.mul.inj (h'.symm.trans h)).1
    have hr : r' = r := (MDNode.mul.inj (h'.symm.trans h)).2
    subst hl; subst hr; rfl

theorem sum_evalTree_eq_evalAt [CommSemiring K]
    (G : MDPreGraph K N V) (x : Fin N → K) :
    ∀ (n fuel : ℕ) (u : V), G.rank u ≤ n → G.rank u < fuel →
      ∑ t : MDSubTree G fuel u, evalTree G x fuel u t = G.evalAt x u := by
  intro n
  induction n with
  | zero =>
    intro fuel u hrank hlt
    rcases fuel with _ | fuel
    · omega
    · rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
      · rw [G.evalAt_leaf x u h]
        let e := mdSubTreeLeafEquiv G fuel u h
        rw [Fintype.sum_equiv e _ (fun _ => lbl.eval x) fun t => evalTree_leaf G x fuel u h t]
        simp
      · exfalso; have := (G.rank_lt u l r (Or.inl h)).1; omega
      · exfalso; have := (G.rank_lt u l r (Or.inr h)).1; omega
  | succ n ih =>
    intro fuel u hrank hlt
    rcases fuel with _ | fuel
    · omega
    · rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
      · rw [G.evalAt_leaf x u h]
        let e := mdSubTreeLeafEquiv G fuel u h
        rw [Fintype.sum_equiv e _ (fun _ => lbl.eval x) fun t => evalTree_leaf G x fuel u h t]
        simp
      · have hltl := (G.rank_lt u l r (Or.inl h)).1
        have hltr := (G.rank_lt u l r (Or.inl h)).2
        rw [G.evalAt_add x u l r h]
        let e := mdSubTreeAddEquiv G fuel u l r h
        rw [Fintype.sum_equiv e _
          (fun s => match s with
            | .inl tl => evalTree G x fuel l tl
            | .inr tr => evalTree G x fuel r tr)
          fun t => evalTree_add G x fuel u l r h t]
        rw [Fintype.sum_sum_type]
        rw [ih fuel l (by omega) (by omega), ih fuel r (by omega) (by omega)]
      · have hltl := (G.rank_lt u l r (Or.inr h)).1
        have hltr := (G.rank_lt u l r (Or.inr h)).2
        rw [G.evalAt_mul x u l r h]
        let e := mdSubTreeMulEquiv G fuel u l r h
        rw [Fintype.sum_equiv e _
          (fun p => evalTree G x fuel l p.1 * evalTree G x fuel r p.2)
          fun t => evalTree_mul G x fuel u l r h t]
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_mul_sum]
        rw [ih fuel l (by omega) (by omega), ih fuel r (by omega) (by omega)]

section Indicators

/-- Vertices visited by a parse tree `t`. -/
def treeVerts (G : MDPreGraph K N V) : ∀ (fuel : ℕ) (u : V), MDSubTree G fuel u → Finset V
  | 0, _, t => Empty.elim t
  | fuel + 1, u, t =>
    match h : G.node u with
    | .leaf _ => {u}
    | .add l r =>
      let t' : MDSubTree G fuel l ⊕ MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      match t' with
      | .inl tl => insert u (treeVerts G fuel l tl)
      | .inr tr => insert u (treeVerts G fuel r tr)
    | .mul l r =>
      let t' : MDSubTree G fuel l × MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      insert u (treeVerts G fuel l t'.1 ∪ treeVerts G fuel r t'.2)

/-- Directed ports `(w, dir)` used by a parse tree `t`. -/
def treePorts (G : MDPreGraph K N V) :
    ∀ (fuel : ℕ) (u : V), MDSubTree G fuel u → Finset (V × Fin 2)
  | 0, _, t => Empty.elim t
  | fuel + 1, u, t =>
    match h : G.node u with
    | .leaf _ => ∅
    | .add l r =>
      let t' : MDSubTree G fuel l ⊕ MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      match t' with
      | .inl tl => insert (u, 0) (treePorts G fuel l tl)
      | .inr tr => insert (u, 1) (treePorts G fuel r tr)
    | .mul l r =>
      let t' : MDSubTree G fuel l × MDSubTree G fuel r := cast (by rw [MDSubTree, h]) t
      insert (u, 0) (insert (u, 1) (treePorts G fuel l t'.1 ∪ treePorts G fuel r t'.2))

theorem mem_treeVerts_self (G : MDPreGraph K N V) (fuel : ℕ) (u : V)
    (t : MDSubTree G (fuel + 1) u) :
    u ∈ treeVerts G (fuel + 1) u t := by
  dsimp only [treeVerts]
  split
  · simp
  · split <;> simp
  · simp

theorem treeVerts_subset_reach (G : MDPreGraph K N V) :
    ∀ (fuel : ℕ) (u : V) (t : MDSubTree G fuel u), treeVerts G fuel u t ⊆ G.reach u := by
  intro fuel
  induction fuel with
  | zero => intro _ t; exact Empty.elim t
  | succ fuel ih =>
    intro u t
    dsimp only [treeVerts]
    split
    · next h => rw [G.reach_leaf h]
    · next l r h =>
      rw [G.reach_add h]
      split
      · exact Finset.insert_subset_insert u ((ih _ _).trans Finset.subset_union_left)
      · exact Finset.insert_subset_insert u ((ih _ _).trans Finset.subset_union_right)
    · next l r h =>
      rw [G.reach_mul h]
      exact Finset.insert_subset_insert u
        (Finset.union_subset ((ih _ _).trans Finset.subset_union_left)
          ((ih _ _).trans Finset.subset_union_right))

private theorem mem_treeVerts_nonempty (G : MDPreGraph K N V) (fuel : ℕ) (u : V)
    (t : MDSubTree G fuel u) : u ∈ treeVerts G fuel u t := by
  cases fuel with
  | zero => exact Empty.elim t
  | succ f => exact mem_treeVerts_self G f u t

theorem treePorts_subset (G : MDPreGraph K N V) :
    ∀ (fuel : ℕ) (u : V) (t : MDSubTree G fuel u) (w : V) (dir : Fin 2),
      (w, dir) ∈ treePorts G fuel u t →
        w ∈ treeVerts G fuel u t ∧
        ∃ c, childOpt G w dir = some c ∧ c ∈ treeVerts G fuel u t := by
  intro fuel
  induction fuel with
  | zero => intro _ t; exact Empty.elim t
  | succ fuel ih =>
    intro u t w dir hmem
    rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
    · dsimp only [treePorts] at hmem
      split at hmem <;> simp_all
    · have htp : treePorts G (fuel + 1) u t =
          match mdSubTreeAddEquiv G fuel u l r h t with
          | .inl tl => insert (u, 0) (treePorts G fuel l tl)
          | .inr tr => insert (u, 1) (treePorts G fuel r tr) := by
        dsimp only [treePorts, mdSubTreeAddEquiv, Equiv.cast_apply]
        split
        · cases h.symm.trans ‹_›
        · rename_i l' r' h'
          obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h); rfl
        · cases h.symm.trans ‹_›
      have htv : treeVerts G (fuel + 1) u t =
          match mdSubTreeAddEquiv G fuel u l r h t with
          | .inl tl => insert u (treeVerts G fuel l tl)
          | .inr tr => insert u (treeVerts G fuel r tr) := by
        dsimp only [treeVerts, mdSubTreeAddEquiv, Equiv.cast_apply]
        split
        · cases h.symm.trans ‹_›
        · rename_i l' r' h'
          obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h); rfl
        · cases h.symm.trans ‹_›
      rw [htp] at hmem; rw [htv]
      cases hc : mdSubTreeAddEquiv G fuel u l r h t with
      | inl tl =>
        rw [hc] at hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with hpair | hmem
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨Finset.mem_insert_self _ _, l, ?_,
            Finset.mem_insert_of_mem (mem_treeVerts_nonempty G fuel l tl)⟩
          simp [childOpt, h]
        · obtain ⟨hw, c, hco, hcv⟩ := ih l tl w dir hmem
          exact ⟨Finset.mem_insert_of_mem hw, c, hco, Finset.mem_insert_of_mem hcv⟩
      | inr tr =>
        rw [hc] at hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with hpair | hmem
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨Finset.mem_insert_self _ _, r, ?_,
            Finset.mem_insert_of_mem (mem_treeVerts_nonempty G fuel r tr)⟩
          simp [childOpt, h]
        · obtain ⟨hw, c, hco, hcv⟩ := ih r tr w dir hmem
          exact ⟨Finset.mem_insert_of_mem hw, c, hco, Finset.mem_insert_of_mem hcv⟩
    · have htp : treePorts G (fuel + 1) u t =
          insert (u, 0) (insert (u, 1)
            (treePorts G fuel l (mdSubTreeMulEquiv G fuel u l r h t).1 ∪
              treePorts G fuel r (mdSubTreeMulEquiv G fuel u l r h t).2)) := by
        dsimp only [treePorts, mdSubTreeMulEquiv, Equiv.cast_apply]
        split
        · cases h.symm.trans ‹_›
        · cases h.symm.trans ‹_›
        · rename_i l' r' h'
          obtain ⟨rfl, rfl⟩ := MDNode.mul.inj (h'.symm.trans h); rfl
      have htv : treeVerts G (fuel + 1) u t =
          insert u (treeVerts G fuel l (mdSubTreeMulEquiv G fuel u l r h t).1 ∪
            treeVerts G fuel r (mdSubTreeMulEquiv G fuel u l r h t).2) := by
        dsimp only [treeVerts, mdSubTreeMulEquiv, Equiv.cast_apply]
        split
        · cases h.symm.trans ‹_›
        · cases h.symm.trans ‹_›
        · rename_i l' r' h'
          obtain ⟨rfl, rfl⟩ := MDNode.mul.inj (h'.symm.trans h); rfl
      rw [htp] at hmem; rw [htv]
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at hmem
      rcases hmem with h0 | h1 | hml | hmr
      · obtain ⟨hwu, hdir⟩ := Prod.mk.inj h0
        rw [hwu, hdir]
        refine ⟨Finset.mem_insert_self _ _, l, ?_,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_treeVerts_nonempty G fuel l _))⟩
        simp [childOpt, h]
      · obtain ⟨hwu, hdir⟩ := Prod.mk.inj h1
        rw [hwu, hdir]
        refine ⟨Finset.mem_insert_self _ _, r, ?_,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_treeVerts_nonempty G fuel r _))⟩
        simp [childOpt, h]
      · obtain ⟨hw, c, hco, hcv⟩ := ih l _ w dir hml
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hw), c, hco,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hcv)⟩
      · obtain ⟨hw, c, hco, hcv⟩ := ih r _ w dir hmr
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hw), c, hco,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hcv)⟩

private theorem treeVerts_add_cast (G : MDPreGraph K N V) {fuel : ℕ} {u l r : V}
    (h : G.node u = .add l r) (t : MDSubTree G (fuel + 1) u) :
    treeVerts G (fuel + 1) u t =
      match mdSubTreeAddEquiv G fuel u l r h t with
      | .inl tl => insert u (treeVerts G fuel l tl)
      | .inr tr => insert u (treeVerts G fuel r tr) := by
  dsimp only [treeVerts, mdSubTreeAddEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h); rfl
  · cases h.symm.trans ‹_›

private theorem treeVerts_mul_cast (G : MDPreGraph K N V) {fuel : ℕ} {u l r : V}
    (h : G.node u = .mul l r) (t : MDSubTree G (fuel + 1) u) :
    treeVerts G (fuel + 1) u t =
      insert u (treeVerts G fuel l (mdSubTreeMulEquiv G fuel u l r h t).1 ∪
        treeVerts G fuel r (mdSubTreeMulEquiv G fuel u l r h t).2) := by
  dsimp only [treeVerts, mdSubTreeMulEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.mul.inj (h'.symm.trans h); rfl

private theorem treePorts_add_cast (G : MDPreGraph K N V) {fuel : ℕ} {u l r : V}
    (h : G.node u = .add l r) (t : MDSubTree G (fuel + 1) u) :
    treePorts G (fuel + 1) u t =
      match mdSubTreeAddEquiv G fuel u l r h t with
      | .inl tl => insert (u, 0) (treePorts G fuel l tl)
      | .inr tr => insert (u, 1) (treePorts G fuel r tr) := by
  dsimp only [treePorts, mdSubTreeAddEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h); rfl
  · cases h.symm.trans ‹_›

private theorem treePorts_mul_cast (G : MDPreGraph K N V) {fuel : ℕ} {u l r : V}
    (h : G.node u = .mul l r) (t : MDSubTree G (fuel + 1) u) :
    treePorts G (fuel + 1) u t =
      insert (u, 0) (insert (u, 1)
        (treePorts G fuel l (mdSubTreeMulEquiv G fuel u l r h t).1 ∪
          treePorts G fuel r (mdSubTreeMulEquiv G fuel u l r h t).2)) := by
  dsimp only [treePorts, mdSubTreeMulEquiv, Equiv.cast_apply]
  split
  · cases h.symm.trans ‹_›
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.mul.inj (h'.symm.trans h); rfl

private theorem treePorts_leaf_cast (G : MDPreGraph K N V) {fuel : ℕ} {u : V}
    {lbl : WeakestLabel K N} (h : G.node u = .leaf lbl) (t : MDSubTree G (fuel + 1) u) :
    treePorts G (fuel + 1) u t = ∅ := by
  dsimp only [treePorts]
  split <;> simp_all

private theorem treeVerts_leaf_cast (G : MDPreGraph K N V) {fuel : ℕ} {u : V}
    {lbl : WeakestLabel K N} (h : G.node u = .leaf lbl) (t : MDSubTree G (fuel + 1) u) :
    treeVerts G (fuel + 1) u t = {u} := by
  dsimp only [treeVerts]
  split <;> simp_all

theorem evalTree_eq_prod_leafLabels [CommSemiring K] (G : MDPreGraph K N V)
    (hmd : G.IsMultDisjoint) (x : Fin N → K) :
    ∀ (fuel : ℕ) (u : V) (t : MDSubTree G fuel u),
      evalTree G x fuel u t =
        ∏ w ∈ treeVerts G fuel u t,
          match G.node w with
          | .leaf lbl => lbl.eval x
          | _ => 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ t; exact Empty.elim t
  | succ fuel ih =>
    intro u t
    rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
    · rw [evalTree_leaf G x fuel u h t, treeVerts_leaf_cast G h t, Finset.prod_singleton, h]
    · rw [evalTree_add G x fuel u l r h t, treeVerts_add_cast G h t]
      cases hcase : mdSubTreeAddEquiv G fuel u l r h t with
      | inl tl =>
        have hnotl : u ∉ treeVerts G fuel l tl := fun hin => by
          have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl hin)
          have hlt := (G.rank_lt u l r (Or.inl h)).1
          omega
        dsimp only
        rw [Finset.prod_insert hnotl, h, one_mul, ih l tl]
      | inr tr =>
        have hnotr : u ∉ treeVerts G fuel r tr := fun hin => by
          have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
          have hlt := (G.rank_lt u l r (Or.inl h)).2
          omega
        dsimp only
        rw [Finset.prod_insert hnotr, h, one_mul, ih r tr]
    · rw [evalTree_mul G x fuel u l r h t, treeVerts_mul_cast G h t]
      set tl := (mdSubTreeMulEquiv G fuel u l r h t).1
      set tr := (mdSubTreeMulEquiv G fuel u l r h t).2
      have hdisjReach := hmd u l r h
      have hdisj : Disjoint (treeVerts G fuel l tl) (treeVerts G fuel r tr) :=
        hdisjReach.mono (treeVerts_subset_reach G fuel l tl) (treeVerts_subset_reach G fuel r tr)
      have hnotu : u ∉ treeVerts G fuel l tl ∪ treeVerts G fuel r tr := by
        rw [Finset.mem_union]
        rintro (hin | hin)
        · have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl hin)
          have hlt := (G.rank_lt u l r (Or.inr h)).1; omega
        · have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
          have hlt := (G.rank_lt u l r (Or.inr h)).2; omega
      rw [Finset.prod_insert hnotu, h, one_mul, Finset.prod_union hdisj, ih l tl, ih r tr]

/-- Incoming edge ports pointing to `v`. -/
@[expose] def incomingPorts (G : MDPreGraph K N V) (v : V) : Finset (V × Fin 2) :=
  Finset.univ.filter fun e => childOpt G e.1 e.2 = some v

theorem treePorts_props (G : MDPreGraph K N V) (hmd : G.IsMultDisjoint) :
    ∀ (fuel : ℕ) (u : V) (t : MDSubTree G fuel u),
      (∀ w ∈ treeVerts G fuel u t,
        match G.node w with
        | .leaf _ => True
        | .add _ _ => ((w, 0) ∈ treePorts G fuel u t) ≠ ((w, 1) ∈ treePorts G fuel u t)
        | .mul _ _ => (w, 0) ∈ treePorts G fuel u t ∧ (w, 1) ∈ treePorts G fuel u t) ∧
      (∀ e ∈ treePorts G fuel u t, childOpt G e.1 e.2 ≠ some u) ∧
      (∀ v ∈ treeVerts G fuel u t, v ≠ u →
        ∃! e, e ∈ treePorts G fuel u t ∧ childOpt G e.1 e.2 = some v) := by
  intro fuel
  induction fuel with
  | zero => intro _ t; exact Empty.elim t
  | succ fuel ih =>
    intro u t
    rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
    · rw [treeVerts_leaf_cast G h t, treePorts_leaf_cast G h t]
      refine ⟨fun w hw => ?_, fun e he => by simp at he, fun v hv hne => ?_⟩
      · rw [Finset.mem_singleton.mp hw, h]; trivial
      · rw [Finset.mem_singleton] at hv; exact absurd hv hne
    · rw [treeVerts_add_cast G h t, treePorts_add_cast G h t]
      cases hc : mdSubTreeAddEquiv G fuel u l r h t with
      | inl tl =>
        have hnotul : u ∉ treeVerts G fuel l tl := fun hin => by
          have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl hin)
          have hlt := (G.rank_lt u l r (Or.inl h)).1; omega
        obtain ⟨ih1, ih2, ih3⟩ := ih l tl
        refine ⟨fun w hw => ?_, fun e he => ?_, fun v hv hne => ?_⟩
        · rw [Finset.mem_insert] at hw
          rcases hw with hwu | hw
          · rw [hwu, h]; dsimp only
            intro heq
            have hmem : (u, (1 : Fin 2)) ∈ insert (u, 0) (treePorts G fuel l tl) :=
              heq ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hmem with h01 | hmem
            · exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj h01).2
            · exact hnotul (treePorts_subset G fuel l tl u 1 hmem).1
          · have hwn : w ≠ u := fun heq => hnotul (heq ▸ hw)
            have ihw := ih1 w hw
            cases hnw : G.node w <;> simp only [hnw] at ihw ⊢
            · simp only [Finset.mem_insert, Prod.mk.injEq, hwn, false_and, false_or]
              exact ihw
            · simp only [Finset.mem_insert, Prod.mk.injEq, hwn, false_and, false_or]
              exact ihw
        · rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · dsimp only
            simp only [childOpt, h, ↓reduceIte]
            intro hlu
            have hlt := (G.rank_lt u l r (Or.inl h)).1
            rw [Option.some.inj hlu] at hlt; omega
          · obtain ⟨_, c, hco, hcv⟩ := treePorts_subset G fuel l tl e.1 e.2 he
            rw [hco]
            intro hcu
            apply hnotul
            rwa [← Option.some.inj hcu]
        · rw [Finset.mem_insert] at hv
          rcases hv with rfl | hv
          · exact absurd rfl hne
          · by_cases hvl : v = l
            · subst hvl
              refine ⟨(u, 0), ⟨Finset.mem_insert_self _ _, by simp [childOpt, h]⟩, ?_⟩
              rintro e ⟨he, hco⟩
              rw [Finset.mem_insert] at he
              rcases he with rfl | he
              · rfl
              · exact absurd hco (ih2 e he)
            · obtain ⟨e0, ⟨he0, hco0⟩, huniq⟩ := ih3 v hv hvl
              refine ⟨e0, ⟨Finset.mem_insert_of_mem he0, hco0⟩, ?_⟩
              rintro e ⟨he, hco⟩
              rw [Finset.mem_insert] at he
              rcases he with rfl | he
              · simp [childOpt, h] at hco; exact absurd hco.symm hvl
              · exact huniq e ⟨he, hco⟩
      | inr tr =>
        have hnotur : u ∉ treeVerts G fuel r tr := fun hin => by
          have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
          have hlt := (G.rank_lt u l r (Or.inl h)).2; omega
        obtain ⟨ih1, ih2, ih3⟩ := ih r tr
        refine ⟨fun w hw => ?_, fun e he => ?_, fun v hv hne => ?_⟩
        · rw [Finset.mem_insert] at hw
          rcases hw with hwu | hw
          · rw [hwu, h]; dsimp only
            intro heq
            have hmem : (u, (0 : Fin 2)) ∈ insert (u, 1) (treePorts G fuel r tr) :=
              heq.symm ▸ Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hmem with h01 | hmem
            · exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj h01).2
            · exact hnotur (treePorts_subset G fuel r tr u 0 hmem).1
          · have hwn : w ≠ u := fun heq => hnotur (heq ▸ hw)
            have ihw := ih1 w hw
            cases hnw : G.node w <;> simp only [hnw] at ihw ⊢
            · simp only [Finset.mem_insert, Prod.mk.injEq, hwn, false_and, false_or]
              exact ihw
            · simp only [Finset.mem_insert, Prod.mk.injEq, hwn, false_and, false_or]
              exact ihw
        · rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · dsimp only
            simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
            intro hru
            have hlt := (G.rank_lt u l r (Or.inl h)).2
            rw [Option.some.inj hru] at hlt; omega
          · obtain ⟨_, c, hco, hcv⟩ := treePorts_subset G fuel r tr e.1 e.2 he
            rw [hco]
            intro hcu
            apply hnotur
            rwa [← Option.some.inj hcu]
        · rw [Finset.mem_insert] at hv
          rcases hv with rfl | hv
          · exact absurd rfl hne
          · by_cases hvr : v = r
            · subst hvr
              refine ⟨(u, 1), ⟨Finset.mem_insert_self _ _, by simp [childOpt, h]⟩, ?_⟩
              rintro e ⟨he, hco⟩
              rw [Finset.mem_insert] at he
              rcases he with rfl | he
              · rfl
              · exact absurd hco (ih2 e he)
            · obtain ⟨e0, ⟨he0, hco0⟩, huniq⟩ := ih3 v hv hvr
              refine ⟨e0, ⟨Finset.mem_insert_of_mem he0, hco0⟩, ?_⟩
              rintro e ⟨he, hco⟩
              rw [Finset.mem_insert] at he
              rcases he with rfl | he
              · simp [childOpt, h] at hco; exact absurd hco.symm hvr
              · exact huniq e ⟨he, hco⟩
    · rw [treeVerts_mul_cast G h t, treePorts_mul_cast G h t]
      set tl := (mdSubTreeMulEquiv G fuel u l r h t).1
      set tr := (mdSubTreeMulEquiv G fuel u l r h t).2
      have hdisjReach := hmd u l r h
      have hdisjV : Disjoint (treeVerts G fuel l tl) (treeVerts G fuel r tr) :=
        hdisjReach.mono (treeVerts_subset_reach G fuel l tl) (treeVerts_subset_reach G fuel r tr)
      have hnotul : u ∉ treeVerts G fuel l tl := fun hin => by
        have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl hin)
        have hlt := (G.rank_lt u l r (Or.inr h)).1; omega
      have hnotur : u ∉ treeVerts G fuel r tr := fun hin => by
        have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
        have hlt := (G.rank_lt u l r (Or.inr h)).2; omega
      obtain ⟨ih1L, ih2L, ih3L⟩ := ih l tl
      obtain ⟨ih1R, ih2R, ih3R⟩ := ih r tr
      have hdisjPortsL : ∀ w ∈ treeVerts G fuel l tl, ∀ d, (w, d) ∉ treePorts G fuel r tr :=
        fun w hw d hm => Finset.disjoint_left.mp hdisjV hw (treePorts_subset G fuel r tr w d hm).1
      have hdisjPortsR : ∀ w ∈ treeVerts G fuel r tr, ∀ d, (w, d) ∉ treePorts G fuel l tl :=
        fun w hw d hm => Finset.disjoint_right.mp hdisjV hw (treePorts_subset G fuel l tl w d hm).1
      refine ⟨fun w hw => ?_, fun e he => ?_, fun v hv hne => ?_⟩
      · rw [Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hwl | hwr
        · simp [h]
        · have hwn : w ≠ u := fun heq => hnotul (heq ▸ hwl)
          have ihw := ih1L w hwl
          cases hnw : G.node w <;> simp only [hnw] at ihw ⊢
          · simp only [Finset.mem_insert, Finset.mem_union, Prod.mk.injEq, hwn, false_and,
              false_or, hdisjPortsL w hwl 0, hdisjPortsL w hwl 1, or_false]
            exact ihw
          · simp only [Finset.mem_insert, Finset.mem_union, Prod.mk.injEq, hwn, false_and,
              false_or, hdisjPortsL w hwl 0, hdisjPortsL w hwl 1, or_false]
            exact ihw
        · have hwn : w ≠ u := fun heq => hnotur (heq ▸ hwr)
          have ihw := ih1R w hwr
          cases hnw : G.node w <;> simp only [hnw] at ihw ⊢
          · simp only [Finset.mem_insert, Finset.mem_union, Prod.mk.injEq, hwn, false_and,
              false_or, hdisjPortsR w hwr 0, hdisjPortsR w hwr 1, false_or]
            exact ihw
          · simp only [Finset.mem_insert, Finset.mem_union, Prod.mk.injEq, hwn, false_and,
              false_or, hdisjPortsR w hwr 0, hdisjPortsR w hwr 1, false_or]
            exact ihw
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
        rcases he with rfl | rfl | heL | heR
        · dsimp only
          simp only [childOpt, h, ↓reduceIte]
          intro hlu; have hlt := (G.rank_lt u l r (Or.inr h)).1
          rw [Option.some.inj hlu] at hlt; omega
        · dsimp only
          simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
          intro hru; have hlt := (G.rank_lt u l r (Or.inr h)).2
          rw [Option.some.inj hru] at hlt; omega
        · obtain ⟨_, c, hco, hcv⟩ := treePorts_subset G fuel l tl e.1 e.2 heL
          rw [hco]; intro hcu; exact hnotul (Option.some.inj hcu ▸ hcv)
        · obtain ⟨_, c, hco, hcv⟩ := treePorts_subset G fuel r tr e.1 e.2 heR
          rw [hco]; intro hcu; exact hnotur (Option.some.inj hcu ▸ hcv)
      · rw [Finset.mem_insert, Finset.mem_union] at hv
        rcases hv with rfl | hvL | hvR
        · exact absurd rfl hne
        · have hne_r : v ≠ r := by
            intro hvr
            have hrmem : r ∈ G.reach r := G.mem_reach_self r
            have hvreach := treeVerts_subset_reach G fuel l tl hvL
            exact Finset.disjoint_left.mp hdisjReach hvreach (hvr ▸ hrmem)
          by_cases hvl : v = l
          · subst hvl
            refine ⟨(u, 0), ⟨Finset.mem_insert_self _ _, by simp [childOpt, h]⟩, ?_⟩
            rintro e ⟨he, hco⟩
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
            rcases he with rfl | rfl | heL | heR
            · rfl
            · dsimp only at hco
              simp only [childOpt, h, one_ne_zero, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco hne_r.symm
            · exact absurd hco (ih2L e heL)
            · obtain ⟨_, c, hcoR, hcvR⟩ := treePorts_subset G fuel r tr e.1 e.2 heR
              rw [hcoR] at hco
              have hvR' := Option.some.inj hco ▸ hcvR
              exact absurd hvR' (Finset.disjoint_left.mp hdisjV hvL)
          · obtain ⟨e0, ⟨he0, hco0⟩, huniq⟩ := ih3L v hvL hvl
            refine ⟨e0, ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ he0)), hco0⟩, ?_⟩
            rintro e ⟨he, hco⟩
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
            rcases he with rfl | rfl | heL | heR
            · dsimp only at hco
              simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco.symm hvl
            · dsimp only at hco
              simp only [childOpt, h, one_ne_zero, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco.symm hne_r
            · exact huniq e ⟨heL, hco⟩
            · obtain ⟨_, c, hcoR, hcvR⟩ := treePorts_subset G fuel r tr e.1 e.2 heR
              rw [hcoR] at hco
              have hvR' := Option.some.inj hco ▸ hcvR
              exact absurd hvR' (Finset.disjoint_left.mp hdisjV hvL)
        · have hne_l : v ≠ l := by
            intro hvl
            have hlmem : l ∈ G.reach l := G.mem_reach_self l
            have hvreach := treeVerts_subset_reach G fuel r tr hvR
            exact Finset.disjoint_right.mp hdisjReach hvreach (hvl ▸ hlmem)
          by_cases hvr : v = r
          · subst hvr
            refine ⟨(u, 1), ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              by simp [childOpt, h]⟩, ?_⟩
            rintro e ⟨he, hco⟩
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
            rcases he with rfl | rfl | heL | heR
            · dsimp only at hco
              simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco hne_l.symm
            · rfl
            · obtain ⟨_, c, hcoL, hcvL⟩ := treePorts_subset G fuel l tl e.1 e.2 heL
              rw [hcoL] at hco
              have hvL' := Option.some.inj hco ▸ hcvL
              exact absurd hvL' (Finset.disjoint_right.mp hdisjV hvR)
            · exact absurd hco (ih2R e heR)
          · obtain ⟨e0, ⟨he0, hco0⟩, huniq⟩ := ih3R v hvR hvr
            refine ⟨e0, ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ he0)), hco0⟩, ?_⟩
            rintro e ⟨he, hco⟩
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at he
            rcases he with rfl | rfl | heL | heR
            · dsimp only at hco
              simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco.symm hne_l
            · dsimp only at hco
              simp only [childOpt, h, one_ne_zero, ↓reduceIte, Option.some.injEq] at hco
              exact absurd hco.symm hvr
            · obtain ⟨_, c, hcoL, hcvL⟩ := treePorts_subset G fuel l tl e.1 e.2 heL
              rw [hcoL] at hco
              have hvL' := Option.some.inj hco ▸ hcvL
              exact absurd hvL' (Finset.disjoint_right.mp hdisjV hvR)
            · exact huniq e ⟨heR, hco⟩

/-- Boolean validity conditions for a `(p, a)` indicator assignment to describe a valid parse
tree of `G`. -/
@[expose] def ValidMDAssign (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool) : Prop :=
  p G.root = true ∧
  (∀ u, p u = true →
    match G.node u with
    | .leaf _ => True
    | .add _ _ => a (u, 0) ≠ a (u, 1)
    | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true) ∧
  (∀ u dir, a (u, dir) = true →
    ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true) ∧
  (∀ v, v ≠ G.root → p v = true →
    ∃ e ∈ incomingPorts G v, a e = true)

private def extractSubTree (G : MDPreGraph K N V) (p : V → Bool) (a : V × Fin 2 → Bool)
    (hgate : ∀ u, p u = true →
      match G.node u with
      | .leaf _ => True
      | .add _ _ => a (u, 0) ≠ a (u, 1)
      | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true)
    (hedge : ∀ u dir, a (u, dir) = true →
      ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true) :
    ∀ (fuel : ℕ) (u : V), p u = true → G.rank u < fuel → MDSubTree G fuel u
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, u, hpu, hlt =>
    match h : G.node u with
    | .leaf _ => (mdSubTreeLeafEquiv G fuel u h).symm ()
    | .add l r =>
      if ha0 : a (u, 0) = true then
        have hpc : p l = true := by
          obtain ⟨c, hco, _, hpc⟩ := hedge u 0 ha0
          simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
          rwa [← hco] at hpc
        have hltl := (G.rank_lt u l r (Or.inl h)).1
        (mdSubTreeAddEquiv G fuel u l r h).symm
          (.inl (extractSubTree G p a hgate hedge fuel l hpc (by omega)))
      else
        have ha1 : a (u, 1) = true := by
          have ha := hgate u hpu; rw [h] at ha
          cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
        have hpc : p r = true := by
          obtain ⟨c, hco, _, hpc⟩ := hedge u 1 ha1
          simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
            Option.some.injEq] at hco
          rwa [← hco] at hpc
        have hltr := (G.rank_lt u l r (Or.inl h)).2
        (mdSubTreeAddEquiv G fuel u l r h).symm
          (.inr (extractSubTree G p a hgate hedge fuel r hpc (by omega)))
    | .mul l r =>
      have hpc0 : p l = true := by
        have ha := hgate u hpu; rw [h] at ha
        obtain ⟨c, hco, _, hpc⟩ := hedge u 0 ha.1
        simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
        rwa [← hco] at hpc
      have hpc1 : p r = true := by
        have ha := hgate u hpu; rw [h] at ha
        obtain ⟨c, hco, _, hpc⟩ := hedge u 1 ha.2
        simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
          Option.some.injEq] at hco
        rwa [← hco] at hpc
      have hltl := (G.rank_lt u l r (Or.inr h)).1
      have hltr := (G.rank_lt u l r (Or.inr h)).2
      (mdSubTreeMulEquiv G fuel u l r h).symm
        (extractSubTree G p a hgate hedge fuel l hpc0 (by omega),
         extractSubTree G p a hgate hedge fuel r hpc1 (by omega))

private theorem extractSubTree_add_pos (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool)
    (hgate : ∀ u, p u = true →
      match G.node u with
      | .leaf _ => True
      | .add _ _ => a (u, 0) ≠ a (u, 1)
      | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true)
    (hedge : ∀ u dir, a (u, dir) = true →
      ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true)
    {fuel : ℕ} {u l r : V} (hpu : p u = true) (hlt : G.rank u < fuel + 1)
    (h : G.node u = .add l r) (ha0 : a (u, 0) = true) :
    ∃ hpc hltl, mdSubTreeAddEquiv G fuel u l r h
      (extractSubTree G p a hgate hedge (fuel + 1) u hpu hlt) =
      .inl (extractSubTree G p a hgate hedge fuel l hpc hltl) := by
  dsimp only [extractSubTree]
  split
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h)
    simp only [ha0, ↓reduceDIte]
    have hltl : G.rank l' < fuel :=
      Nat.lt_of_lt_of_le (G.rank_lt u l' r' (Or.inl h)).1 (Nat.lt_succ_iff.mp hlt)
    have hpc : p l' = true := by
      obtain ⟨c, hco, _, hpc⟩ := hedge u 0 ha0
      simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
      rwa [← hco] at hpc
    exact ⟨hpc, hltl, Equiv.apply_symm_apply _ _⟩
  · cases h.symm.trans ‹_›

private theorem extractSubTree_add_neg (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool)
    (hgate : ∀ u, p u = true →
      match G.node u with
      | .leaf _ => True
      | .add _ _ => a (u, 0) ≠ a (u, 1)
      | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true)
    (hedge : ∀ u dir, a (u, dir) = true →
      ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true)
    {fuel : ℕ} {u l r : V} (hpu : p u = true) (hlt : G.rank u < fuel + 1)
    (h : G.node u = .add l r) (ha0 : a (u, 0) ≠ true) :
    ∃ hpc hltr, mdSubTreeAddEquiv G fuel u l r h
      (extractSubTree G p a hgate hedge (fuel + 1) u hpu hlt) =
      .inr (extractSubTree G p a hgate hedge fuel r hpc hltr) := by
  dsimp only [extractSubTree]
  split
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.add.inj (h'.symm.trans h)
    split_ifs
    · exact absurd ‹_› ha0
    have ha1 : a (u, 1) = true := by
      have ha := hgate u hpu; rw [h] at ha
      cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
    have hltr : G.rank r' < fuel :=
      Nat.lt_of_lt_of_le (G.rank_lt u l' r' (Or.inl h)).2 (Nat.lt_succ_iff.mp hlt)
    have hpc : p r' = true := by
      obtain ⟨c, hco, _, hpc⟩ := hedge u 1 ha1
      simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        Option.some.injEq] at hco
      rwa [← hco] at hpc
    exact ⟨hpc, hltr, Equiv.apply_symm_apply _ _⟩
  · cases h.symm.trans ‹_›

private theorem extractSubTree_mul (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool)
    (hgate : ∀ u, p u = true →
      match G.node u with
      | .leaf _ => True
      | .add _ _ => a (u, 0) ≠ a (u, 1)
      | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true)
    (hedge : ∀ u dir, a (u, dir) = true →
      ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true)
    {fuel : ℕ} {u l r : V} (hpu : p u = true) (hlt : G.rank u < fuel + 1)
    (h : G.node u = .mul l r) :
    ∃ hpc0 hpc1 hltl hltr, mdSubTreeMulEquiv G fuel u l r h
      (extractSubTree G p a hgate hedge (fuel + 1) u hpu hlt) =
      (extractSubTree G p a hgate hedge fuel l hpc0 hltl,
       extractSubTree G p a hgate hedge fuel r hpc1 hltr) := by
  dsimp only [extractSubTree]
  split
  · cases h.symm.trans ‹_›
  · cases h.symm.trans ‹_›
  · rename_i l' r' h'
    obtain ⟨rfl, rfl⟩ := MDNode.mul.inj (h'.symm.trans h)
    have hltl : G.rank l' < fuel :=
      Nat.lt_of_lt_of_le (G.rank_lt u l' r' (Or.inr h)).1 (Nat.lt_succ_iff.mp hlt)
    have hltr : G.rank r' < fuel :=
      Nat.lt_of_lt_of_le (G.rank_lt u l' r' (Or.inr h)).2 (Nat.lt_succ_iff.mp hlt)
    have hpc0 : p l' = true := by
      have ha := hgate u hpu; rw [h] at ha
      obtain ⟨c, hco, _, hpc⟩ := hedge u 0 ha.1
      simp only [childOpt, h, ↓reduceIte, Option.some.injEq] at hco
      rwa [← hco] at hpc
    have hpc1 : p r' = true := by
      have ha := hgate u hpu; rw [h] at ha
      obtain ⟨c, hco, _, hpc⟩ := hedge u 1 ha.2
      simp only [childOpt, h, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        Option.some.injEq] at hco
      rwa [← hco] at hpc
    exact ⟨hpc0, hpc1, hltl, hltr, Equiv.apply_symm_apply _ _⟩

private theorem extractSubTree_mem_sub (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool)
    (hgate : ∀ u, p u = true →
      match G.node u with
      | .leaf _ => True
      | .add _ _ => a (u, 0) ≠ a (u, 1)
      | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true)
    (hedge : ∀ u dir, a (u, dir) = true →
      ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true) :
    ∀ (fuel : ℕ) (u : V) (hpu : p u = true) (hlt : G.rank u < fuel),
      (∀ w ∈ treeVerts G fuel u (extractSubTree G p a hgate hedge fuel u hpu hlt),
        p w = true) ∧
      (∀ e ∈ treePorts G fuel u (extractSubTree G p a hgate hedge fuel u hpu hlt),
        a e = true) ∧
      (∀ w ∈ treeVerts G fuel u (extractSubTree G p a hgate hedge fuel u hpu hlt),
        ∀ dir c, childOpt G w dir = some c → a (w, dir) = true →
          c ∈ treeVerts G fuel u (extractSubTree G p a hgate hedge fuel u hpu hlt) ∧
          (w, dir) ∈ treePorts G fuel u (extractSubTree G p a hgate hedge fuel u hpu hlt)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro u hpu hlt
    rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
    · rw [treeVerts_leaf_cast G h, treePorts_leaf_cast G h]
      refine ⟨fun w hw => (Finset.mem_singleton.mp hw) ▸ hpu, fun e he => by simp at he,
        fun w hw dir c hco ha => ?_⟩
      rw [Finset.mem_singleton.mp hw] at hco
      simp [childOpt, h] at hco
    · rw [treeVerts_add_cast G h, treePorts_add_cast G h]
      by_cases ha0 : a (u, 0) = true
      · obtain ⟨hpc, hltl, hmd⟩ := extractSubTree_add_pos G p a hgate hedge hpu hlt h ha0
        rw [hmd]
        obtain ⟨ihV, ihP, ihC⟩ := ih l hpc hltl
        have ha1 : a (u, 1) ≠ true := by
          have hg := hgate u hpu; rw [h] at hg; intro heq; exact hg (ha0.trans heq.symm)
        refine ⟨fun w hw => ?_, fun e he => ?_, fun w hw dir c hco ha => ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hpu
          · exact ihV w hw
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact ha0
          · exact ihP e he
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · fin_cases dir
            · simp only [childOpt, h, Option.some.injEq] at hco
              subst hco
              refine ⟨Finset.mem_insert_of_mem ?_, Finset.mem_insert_self _ _⟩
              cases fuel with
              | zero => exact absurd hltl (Nat.not_lt_zero _)
              | succ f => exact mem_treeVerts_self G f l _
            · exact absurd ha ha1
          · obtain ⟨hcV, hcP⟩ := ihC w hw dir c hco ha
            exact ⟨Finset.mem_insert_of_mem hcV, Finset.mem_insert_of_mem hcP⟩
      · obtain ⟨hpc, hltr, hmd⟩ := extractSubTree_add_neg G p a hgate hedge hpu hlt h ha0
        rw [hmd]
        obtain ⟨ihV, ihP, ihC⟩ := ih r hpc hltr
        have ha1 : a (u, 1) = true := by
          have hg := hgate u hpu; rw [h] at hg
          cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
        refine ⟨fun w hw => ?_, fun e he => ?_, fun w hw dir c hco ha => ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hpu
          · exact ihV w hw
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact ha1
          · exact ihP e he
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · fin_cases dir
            · exact absurd ha ha0
            · simp only [childOpt, h, Option.some.injEq] at hco
              subst hco
              refine ⟨Finset.mem_insert_of_mem ?_, Finset.mem_insert_self _ _⟩
              cases fuel with
              | zero => exact absurd hltr (Nat.not_lt_zero _)
              | succ f => exact mem_treeVerts_self G f r _
          · obtain ⟨hcV, hcP⟩ := ihC w hw dir c hco ha
            exact ⟨Finset.mem_insert_of_mem hcV, Finset.mem_insert_of_mem hcP⟩
    · rw [treeVerts_mul_cast G h, treePorts_mul_cast G h]
      obtain ⟨hpc0, hpc1, hltl, hltr, hmd⟩ := extractSubTree_mul G p a hgate hedge hpu hlt h
      rw [hmd]
      obtain ⟨ihVL, ihPL, ihCL⟩ := ih l hpc0 hltl
      obtain ⟨ihVR, ihPR, ihCR⟩ := ih r hpc1 hltr
      have ha := hgate u hpu; rw [h] at ha
      refine ⟨fun w hw => ?_, fun e he => ?_, fun w hw dir c hco hae => ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hpu
        · rcases Finset.mem_union.mp hw with hwL | hwR
          · exact ihVL w hwL
          · exact ihVR w hwR
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact ha.1
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact ha.2
          · rcases Finset.mem_union.mp he with heL | heR
            · exact ihPL e heL
            · exact ihPR e heR
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · fin_cases dir
          · simp only [childOpt, h, Option.some.injEq] at hco; subst hco
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_),
              Finset.mem_insert_self _ _⟩
            cases fuel with
            | zero => exact absurd hltl (Nat.not_lt_zero _)
            | succ f => exact mem_treeVerts_self G f l _
          · simp only [childOpt, h, Option.some.injEq] at hco
            subst hco
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            cases fuel with
            | zero => exact absurd hltr (Nat.not_lt_zero _)
            | succ f => exact mem_treeVerts_self G f r _
        · rcases Finset.mem_union.mp hw with hwL | hwR
          · obtain ⟨hcV, hcP⟩ := ihCL w hwL dir c hco hae
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hcV),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hcP))⟩
          · obtain ⟨hcV, hcP⟩ := ihCR w hwR dir c hco hae
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hcV),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hcP))⟩

private theorem childOpt_rank_lt (G : MDPreGraph K N V) {u c : V} {dir : Fin 2}
    (hco : childOpt G u dir = some c) : G.rank c < G.rank u := by
  rcases h : G.node u with _ | ⟨l, r⟩ | ⟨l, r⟩ <;> simp only [childOpt, h] at hco
  · cases hco
  · have hrc := Option.some.inj hco
    split_ifs at hrc
    · exact hrc ▸ (G.rank_lt u l r (Or.inl h)).1
    · exact hrc ▸ (G.rank_lt u l r (Or.inl h)).2
  · have hrc := Option.some.inj hco
    split_ifs at hrc
    · exact hrc ▸ (G.rank_lt u l r (Or.inr h)).1
    · exact hrc ▸ (G.rank_lt u l r (Or.inr h)).2

private theorem extractSubTree_eq_assign (G : MDPreGraph K N V) (p : V → Bool)
    (a : V × Fin 2 → Bool) (hv : ValidMDAssign G p a) :
    let t := extractSubTree G p a hv.2.1 hv.2.2.1 (G.rank G.root + 1) G.root hv.1
      (Nat.lt_succ_self _)
    (∀ w, p w = decide (w ∈ treeVerts G (G.rank G.root + 1) G.root t)) ∧
    (∀ e, a e = decide (e ∈ treePorts G (G.rank G.root + 1) G.root t)) := by
  intro t
  obtain ⟨hVsub, hPsub, hClose⟩ := extractSubTree_mem_sub G p a hv.2.1 hv.2.2.1
    (G.rank G.root + 1) G.root hv.1 (Nat.lt_succ_self _)
  have hVall : ∀ v, p v = true → v ∈ treeVerts G (G.rank G.root + 1) G.root t := by
    let S : Finset V := Finset.univ.filter fun v =>
      p v = true ∧ v ∉ treeVerts G (G.rank G.root + 1) G.root t
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨v0, hp0, hnv0⟩
    have hSne : S.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hnv0⟩⟩
    obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image G.rank hSne
    rw [Finset.mem_filter] at hvS
    have hvne : v ≠ G.root := fun heq =>
      hvS.2.2 (heq ▸ mem_treeVerts_self G (G.rank G.root) G.root t)
    obtain ⟨e, he_in, hae⟩ := hv.2.2.2 v hvne hvS.2.1
    rw [incomingPorts, Finset.mem_filter] at he_in
    obtain ⟨c, hco, hpu, hpc⟩ := hv.2.2.1 e.1 e.2 hae
    have hcv : c = v := Option.some.inj (hco.symm.trans he_in.2)
    have hrank : G.rank v < G.rank e.1 := hcv ▸ childOpt_rank_lt G hco
    by_cases huT : e.1 ∈ treeVerts G (G.rank G.root + 1) G.root t
    · have hmem := (hClose e.1 huT e.2 v (hcv ▸ hco) hae).1
      exact hvS.2.2 hmem
    · have he1S : e.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu, huT⟩
      have hle := hvmax e.1 he1S
      omega
  have hPall : ∀ e, a e = true → e ∈ treePorts G (G.rank G.root + 1) G.root t := by
    intro ⟨u, dir⟩ hae
    obtain ⟨c, hco, hpu, _⟩ := hv.2.2.1 u dir hae
    exact (hClose u (hVall u hpu) dir c hco hae).2
  constructor
  · intro w
    cases hpw : p w <;> cases hdw : decide (w ∈ treeVerts G (G.rank G.root + 1) G.root t)
    · rfl
    · exact absurd (hpw.symm.trans (hVsub w (of_decide_eq_true hdw))) Bool.false_ne_true
    · exact absurd (decide_eq_true (hVall w hpw)) (by simp [hdw])
    · rfl
  · intro e
    cases hae : a e <;> cases hde : decide (e ∈ treePorts G (G.rank G.root + 1) G.root t)
    · rfl
    · exact absurd (hae.symm.trans (hPsub e (of_decide_eq_true hde))) Bool.false_ne_true
    · exact absurd (decide_eq_true (hPall e hae)) (by simp [hde])
    · rfl

private theorem extractSubTree_leftInv (G : MDPreGraph K N V) (hmd : G.IsMultDisjoint) :
    ∀ (fuel : ℕ) (u : V) (t : MDSubTree G fuel u) (p : V → Bool) (a : V × Fin 2 → Bool)
      (hgate : ∀ w, p w = true →
        match G.node w with
        | .leaf _ => True
        | .add _ _ => a (w, 0) ≠ a (w, 1)
        | .mul _ _ => a (w, 0) = true ∧ a (w, 1) = true)
      (hedge : ∀ w dir, a (w, dir) = true →
        ∃ c, childOpt G w dir = some c ∧ p w = true ∧ p c = true)
      (_ : ∀ w ∈ treeVerts G fuel u t, p w = true)
      (_ : ∀ w ∈ treeVerts G fuel u t, ∀ d,
        a (w, d) = true ↔ (w, d) ∈ treePorts G fuel u t)
      (hpu : p u = true) (hlt : G.rank u < fuel),
      extractSubTree G p a hgate hedge fuel u hpu hlt = t := by
  intro fuel
  induction fuel with
  | zero => intro _ t; exact Empty.elim t
  | succ fuel ih =>
    intro u t p a hgate hedge hp ha0 hpu hlt
    rcases h : G.node u with lbl | ⟨l, r⟩ | ⟨l, r⟩
    · apply (mdSubTreeLeafEquiv G fuel u h).injective
      exact Subsingleton.elim _ _
    · apply (mdSubTreeAddEquiv G fuel u l r h).injective
      have htv := treeVerts_add_cast G h t
      have htp := treePorts_add_cast G h t
      have hprops := treePorts_props G hmd (fuel + 1) u t
      cases hcase : mdSubTreeAddEquiv G fuel u l r h t with
      | inl tl =>
        have hmemu : u ∈ treeVerts G (fuel + 1) u t := mem_treeVerts_self G fuel u t
        have hp0 : (u, 0) ∈ treePorts G (fuel + 1) u t := by
          rw [htp, hcase]; exact Finset.mem_insert_self _ _
        have hau0 : a (u, 0) = true := (ha0 u hmemu 0).mpr hp0
        obtain ⟨hpc, hltl, hmdex⟩ := extractSubTree_add_pos G p a hgate hedge hpu hlt h hau0
        rw [hmdex]
        congr 1
        refine ih l tl p a hgate hedge (fun w hw => hp w ?_) (fun w hw d => ?_) hpc hltl
        · rw [htv, hcase]; exact Finset.mem_insert_of_mem hw
        · rw [ha0 w ?_ d]
          · rw [htp, hcase, Finset.mem_insert]
            constructor
            · rintro (heq | hm)
              · obtain ⟨hwu, _⟩ := Prod.mk.inj heq
                have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl (hwu ▸ hw))
                have hlt1 := (G.rank_lt u l r (Or.inl h)).1; omega
              · exact hm
            · exact Or.inr
          · rw [htv, hcase]; exact Finset.mem_insert_of_mem hw
      | inr tr =>
        have hmemu : u ∈ treeVerts G (fuel + 1) u t := mem_treeVerts_self G fuel u t
        have hp0 : (u, 0) ∉ treePorts G (fuel + 1) u t := by
          rw [htp, hcase, Finset.mem_insert]
          rintro (heq | hm)
          · cases (Prod.ext_iff.mp heq).2
          · exact absurd (treePorts_subset G fuel r tr u 0 hm).1 (fun hin => by
              have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
              have hlt1 := (G.rank_lt u l r (Or.inl h)).2; omega)
        have hau0 : a (u, 0) ≠ true := fun heq => hp0 ((ha0 u hmemu 0).mp heq)
        obtain ⟨hpc, hltr, hmdex⟩ := extractSubTree_add_neg G p a hgate hedge hpu hlt h hau0
        rw [hmdex]
        congr 1
        refine ih r tr p a hgate hedge (fun w hw => hp w ?_) (fun w hw d => ?_) hpc hltr
        · rw [htv, hcase]; exact Finset.mem_insert_of_mem hw
        · rw [ha0 w ?_ d]
          · rw [htp, hcase, Finset.mem_insert]
            constructor
            · rintro (heq | hm)
              · obtain ⟨hwu, _⟩ := Prod.mk.inj heq
                have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr (hwu ▸ hw))
                have hlt1 := (G.rank_lt u l r (Or.inl h)).2; omega
              · exact hm
            · exact Or.inr
          · rw [htv, hcase]; exact Finset.mem_insert_of_mem hw
    · apply (mdSubTreeMulEquiv G fuel u l r h).injective
      obtain ⟨hpc0, hpc1, hltl, hltr, hmdex⟩ := extractSubTree_mul G p a hgate hedge hpu hlt h
      rw [hmdex]
      have htv := treeVerts_mul_cast G h t
      have htp := treePorts_mul_cast G h t
      set tl := (mdSubTreeMulEquiv G fuel u l r h t).1
      set tr := (mdSubTreeMulEquiv G fuel u l r h t).2
      have hdisj := (hmd u l r h).mono (treeVerts_subset_reach G fuel l tl)
        (treeVerts_subset_reach G fuel r tr)
      have hnotul : u ∉ treeVerts G fuel l tl := fun hin => by
        have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel l tl hin)
        have hlt1 := (G.rank_lt u l r (Or.inr h)).1; omega
      have hnotur : u ∉ treeVerts G fuel r tr := fun hin => by
        have hk := G.rank_le_of_mem_reach (treeVerts_subset_reach G fuel r tr hin)
        have hlt1 := (G.rank_lt u l r (Or.inr h)).2; omega
      ext
      · dsimp only
        refine ih l tl p a hgate hedge (fun w hw => hp w ?_) (fun w hw d => ?_) hpc0 hltl
        · rw [htv]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
        · rw [ha0 w ?_ d]
          · rw [htp, Finset.mem_insert, Finset.mem_insert, Finset.mem_union]
            have hwn : w ≠ u := fun heq => hnotul (heq ▸ hw)
            constructor
            · rintro (heq | heq | hm | hm)
              · exact absurd (Prod.ext_iff.mp heq).1 hwn
              · exact absurd (Prod.ext_iff.mp heq).1 hwn
              · exact hm
              · exact absurd (treePorts_subset G fuel r tr w d hm).1
                  (Finset.disjoint_left.mp hdisj hw)
            · exact fun hm => Or.inr (Or.inr (Or.inl hm))
          · rw [htv]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
      · dsimp only
        refine ih r tr p a hgate hedge (fun w hw => hp w ?_) (fun w hw d => ?_) hpc1 hltr
        · rw [htv]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)
        · rw [ha0 w ?_ d]
          · rw [htp, Finset.mem_insert, Finset.mem_insert, Finset.mem_union]
            have hwn : w ≠ u := fun heq => hnotur (heq ▸ hw)
            constructor
            · rintro (heq | heq | hm | hm)
              · exact absurd (Prod.ext_iff.mp heq).1 hwn
              · exact absurd (Prod.ext_iff.mp heq).1 hwn
              · exact absurd (treePorts_subset G fuel l tl w d hm).1
                  (Finset.disjoint_right.mp hdisj hw)
              · exact hm
            · exact fun hm => Or.inr (Or.inr (Or.inr hm))
          · rw [htv]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)

/-- Bijection between valid boolean hypercube indicator pairs `(p, a)` and parse trees of `G`. -/
noncomputable def validMDAssignEquiv (G : MDPreGraph K N V) (hmd : G.IsMultDisjoint) :
    {pa : (V → Bool) × (V × Fin 2 → Bool) // ValidMDAssign G pa.1 pa.2} ≃
      MDSubTree G (G.rank G.root + 1) G.root where
  toFun pa := extractSubTree G pa.1.1 pa.1.2 pa.2.2.1 pa.2.2.2.1
    (G.rank G.root + 1) G.root pa.2.1 (Nat.lt_succ_self _)
  invFun t :=
    ⟨(fun v => decide (v ∈ treeVerts G (G.rank G.root + 1) G.root t),
      fun e => decide (e ∈ treePorts G (G.rank G.root + 1) G.root t)), by
      obtain ⟨hp1, _, hp3⟩ := treePorts_props G hmd (G.rank G.root + 1) G.root t
      refine ⟨decide_eq_true (mem_treeVerts_self G (G.rank G.root) G.root t), ?_, ?_, ?_⟩
      · intro u hpu
        have hmem := of_decide_eq_true hpu
        have hgu := hp1 u hmem
        cases hn : G.node u <;> simp only [hn] at hgu ⊢
        · intro heq
          have heq' : decide ((u, 0) ∈ treePorts G (G.rank G.root + 1) G.root t) =
              decide ((u, 1) ∈ treePorts G (G.rank G.root + 1) G.root t) := heq
          simp only [decide_eq_decide] at heq'
          exact hgu (propext heq')
        · exact ⟨decide_eq_true hgu.1, decide_eq_true hgu.2⟩
      · intro u dir hae
        have hmem := of_decide_eq_true hae
        obtain ⟨_, c, hco, hcv⟩ := treePorts_subset G (G.rank G.root + 1) G.root t u dir hmem
        have hu := (treePorts_subset G (G.rank G.root + 1) G.root t u dir hmem).1
        exact ⟨c, hco, decide_eq_true hu, decide_eq_true hcv⟩
      · intro v hvne hpv
        have hmem := of_decide_eq_true hpv
        obtain ⟨e, ⟨heT, hco⟩, _⟩ := hp3 v hmem hvne
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hco⟩, decide_eq_true heT⟩⟩
  left_inv pa := by
    apply Subtype.ext
    obtain ⟨hp, ha⟩ := extractSubTree_eq_assign G pa.1.1 pa.1.2 pa.2
    ext v
    · exact (hp v).symm
    · exact (ha v).symm
  right_inv t := by
    refine extractSubTree_leftInv G hmd (G.rank G.root + 1) G.root t _ _ _ _
      (fun w hw => decide_eq_true hw) (fun w _ d => by simp)
      (decide_eq_true (mem_treeVerts_self G (G.rank G.root) G.root t)) (Nat.lt_succ_self _)

/-- Evaluated product of the hypercube indicator factors for `G` at input `x` and indicators
`(p, a)`. -/
@[expose] def mdFactorsEval [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K)
    (p : V → Bool) (a : V × Fin 2 → Bool) : K :=
  boolToSemiring (K := K) (p G.root) *
    (∏ e : V × Fin 2,
      match childOpt G e.1 e.2 with
      | none => boolToSemiring (!a e)
      | some c => boolToSemiring (!a e) +
          boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c)) *
    (∏ u : V,
      match G.node u with
      | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval x
      | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
          (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
           boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
      | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
          boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1))) *
    (∏ v : V,
      if v = G.root then 1
      else boolToSemiring (!p v) + boolToSemiring (p v) *
        ∑ e ∈ incomingPorts G v, boolToSemiring (a e))

theorem mdFactorsEval_eq [CommSemiring K] (G : MDPreGraph K N V) (x : Fin N → K)
    (p : V → Bool) (a : V × Fin 2 → Bool) :
    mdFactorsEval G x p a =
      boolToSemiring (K := K) (p G.root) *
        (∏ e : V × Fin 2,
          match childOpt G e.1 e.2 with
          | none => boolToSemiring (!a e)
          | some c => boolToSemiring (!a e) +
              boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c)) *
        (∏ u : V,
          match G.node u with
          | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval x
          | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
              (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
               boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
          | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
              boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1))) *
        (∏ v : V,
          if v = G.root then 1
          else boolToSemiring (!p v) + boolToSemiring (p v) *
            ∑ e ∈ incomingPorts G v, boolToSemiring (a e)) := rfl

private theorem mdFactorsEval_eq_zero_of_not_valid [CommSemiring K] (G : MDPreGraph K N V)
    (x : Fin N → K) (p : V → Bool) (a : V × Fin 2 → Bool) (hn : ¬ ValidMDAssign G p a) :
    mdFactorsEval G x p a = 0 := by
  classical
  simp only [ValidMDAssign, not_and, not_forall] at hn
  by_cases hroot : p G.root = true
  · by_cases hgate : ∀ u, p u = true →
        match G.node u with
        | .leaf _ => True
        | .add _ _ => a (u, 0) ≠ a (u, 1)
        | .mul _ _ => a (u, 0) = true ∧ a (u, 1) = true
    · by_cases hedge : ∀ u dir, a (u, dir) = true →
          ∃ c, childOpt G u dir = some c ∧ p u = true ∧ p c = true
      · have hinc := hn hroot hgate hedge
        push Not at hinc
        rcases hinc with ⟨v, hvne, hpv, hno⟩
        have hzero : (if v = G.root then (1 : K)
            else boolToSemiring (!p v) + boolToSemiring (p v) *
              ∑ e ∈ incomingPorts G v, boolToSemiring (a e)) = 0 := by
          rw [ite_eq_right_iff.mpr fun h => absurd h hvne, hpv]
          have hsum : ∑ e ∈ incomingPorts G v, boolToSemiring (K := K) (a e) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have hfalse : a e = false := Bool.eq_false_iff.mpr (hno e he)
            rw [hfalse]; rfl
          rw [hsum]; simp
        have hprod : (∏ w : V,
            if w = G.root then (1 : K)
            else boolToSemiring (!p w) + boolToSemiring (p w) *
              ∑ e ∈ incomingPorts G w, boolToSemiring (a e)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) hzero
        simp [mdFactorsEval, hprod]
      · push Not at hedge
        rcases hedge with ⟨u, dir, hae, hbad⟩
        have hzero : (match childOpt G u dir with
            | none => boolToSemiring (K := K) (!a (u, dir))
            | some c => boolToSemiring (!a (u, dir)) +
                boolToSemiring (a (u, dir)) * boolToSemiring (p u) * boolToSemiring (p c)) = 0 := by
          rcases hco : childOpt G u dir with _ | c
          · rw [hae]; rfl
          · have hnot := hbad c hco
            cases hpu : p u <;> cases hpc : p c <;> simp_all
        have hprod : (∏ e : V × Fin 2,
            match childOpt G e.1 e.2 with
            | none => boolToSemiring (K := K) (!a e)
            | some c => boolToSemiring (!a e) +
                boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (u, dir)) hzero
        simp [mdFactorsEval, hprod]
    · push Not at hgate
      rcases hgate with ⟨u, hpu, hbad⟩
      have hzero : (match G.node u with
          | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval x
          | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
              (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
               boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
          | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
              boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1))) = 0 := by
        cases hn : G.node u <;> simp only [hn] at hbad
        · exact False.elim (hbad trivial)
        · have heq : a (u, 0) = a (u, 1) := by_contra hbad
          cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
        · cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
      have hprod : (∏ w : V,
          match G.node w with
          | .leaf lbl => boolToSemiring (!p w) + boolToSemiring (p w) * lbl.eval x
          | .add _ _ => boolToSemiring (!p w) + boolToSemiring (p w) *
              (boolToSemiring (a (w, 0)) * boolToSemiring (!a (w, 1)) +
               boolToSemiring (!a (w, 0)) * boolToSemiring (a (w, 1)))
          | .mul _ _ => boolToSemiring (!p w) + boolToSemiring (p w) *
              boolToSemiring (a (w, 0)) * boolToSemiring (a (w, 1))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) hzero
      simp [mdFactorsEval, hprod]
  · have hfalse : p G.root = false := Bool.eq_false_iff.mpr hroot
    simp [mdFactorsEval, hfalse]

private theorem mdFactorsEval_eq_evalTree_of_valid [CommSemiring K] (G : MDPreGraph K N V)
    (hmd : G.IsMultDisjoint) (x : Fin N → K) (p : V → Bool) (a : V × Fin 2 → Bool)
    (hv : ValidMDAssign G p a) :
    mdFactorsEval G x p a = evalTree G x (G.rank G.root + 1) G.root
      (validMDAssignEquiv G hmd ⟨(p, a), hv⟩) := by
  set t := validMDAssignEquiv G hmd ⟨(p, a), hv⟩
  have hroot : boolToSemiring (K := K) (p G.root) = 1 := by rw [hv.1]; rfl
  have hedges : (∏ e : V × Fin 2,
      match childOpt G e.1 e.2 with
      | none => boolToSemiring (K := K) (!a e)
      | some c => boolToSemiring (!a e) +
          boolToSemiring (a e) * boolToSemiring (p e.1) * boolToSemiring (p c)) = 1 := by
    refine Finset.prod_eq_one fun e _ => ?_
    rcases hco : childOpt G e.1 e.2 with _ | c
    · by_cases hae : a e = true
      · obtain ⟨c, hc, _⟩ := hv.2.2.1 e.1 e.2 hae
        rw [hco] at hc; cases hc
      · have hf : a e = false := Bool.eq_false_iff.mpr hae
        rw [hf]; rfl
    · by_cases hae : a e = true
      · obtain ⟨c', hc', hpu, hpc⟩ := hv.2.2.1 e.1 e.2 hae
        have hcc' : c = c' := Option.some.inj (hco.symm.trans hc')
        subst hcc'
        simp [hae, hpu, hpc]
      · have hf : a e = false := Bool.eq_false_iff.mpr hae
        rw [hf]; simp
  have ⟨hp_eq, ha_eq⟩ := extractSubTree_eq_assign G p a hv
  have ht_eq : t = extractSubTree G p a hv.2.1 hv.2.2.1 (G.rank G.root + 1) G.root hv.1
      (Nat.lt_succ_self _) := rfl
  obtain ⟨_, _, huniq⟩ := treePorts_props G hmd (G.rank G.root + 1) G.root t
  have hinc : (∏ v : V,
      if v = G.root then (1 : K)
      else boolToSemiring (!p v) + boolToSemiring (p v) *
        ∑ e ∈ incomingPorts G v, boolToSemiring (a e)) = 1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    split_ifs with hvr
    · rfl
    · by_cases hpv : p v = true
      · have hvT : v ∈ treeVerts G (G.rank G.root + 1) G.root t :=
          of_decide_eq_true ((hp_eq v).symm.trans hpv)
        obtain ⟨e0, ⟨he0T, hco0⟩, heuniq⟩ := huniq v hvT hvr
        have hsum : ∑ e ∈ incomingPorts G v, boolToSemiring (K := K) (a e) = 1 := by
          rw [Finset.sum_eq_single e0]
          · have ha0 : a e0 = true := (ha_eq e0).trans (decide_eq_true he0T)
            rw [ha0]; rfl
          · intro e he hne
            rw [incomingPorts, Finset.mem_filter] at he
            by_cases hae : a e = true
            · have heT : e ∈ treePorts G (G.rank G.root + 1) G.root t :=
                of_decide_eq_true ((ha_eq e).symm.trans hae)
              exact absurd (heuniq e ⟨heT, he.2⟩) hne
            · have hf : a e = false := Bool.eq_false_iff.mpr hae
              rw [hf]; rfl
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hco0⟩) hnot
        rw [hpv, hsum]; simp
      · have hf : p v = false := Bool.eq_false_iff.mpr hpv
        rw [hf]; simp
  have hgates : (∏ u : V,
      match G.node u with
      | .leaf lbl => boolToSemiring (!p u) + boolToSemiring (p u) * lbl.eval x
      | .add _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
          (boolToSemiring (a (u, 0)) * boolToSemiring (!a (u, 1)) +
           boolToSemiring (!a (u, 0)) * boolToSemiring (a (u, 1)))
      | .mul _ _ => boolToSemiring (!p u) + boolToSemiring (p u) *
          boolToSemiring (a (u, 0)) * boolToSemiring (a (u, 1))) =
      evalTree G x (G.rank G.root + 1) G.root t := by
    rw [evalTree_eq_prod_leafLabels G hmd x (G.rank G.root + 1) G.root t]
    rw [← Finset.prod_subset (Finset.subset_univ (treeVerts G (G.rank G.root + 1) G.root t))]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hpu : p u = true := (hp_eq u).trans (decide_eq_true hu)
      have hgu := hv.2.1 u hpu
      cases hn : G.node u <;> simp only [hn] at hgu ⊢
      · rw [hpu]; simp
      · rw [hpu]
        cases h0 : a (u, 0) <;> cases h1 : a (u, 1) <;> simp_all
      · rw [hpu, hgu.1, hgu.2]; simp
    · intro u _ hnu
      have hpu : p u = false := by
        rw [hp_eq u]; exact decide_eq_false hnu
      cases hn : G.node u <;> simp [hpu]
  rw [mdFactorsEval, hroot, one_mul, hedges, one_mul, hgates, hinc, mul_one]

theorem sum_mdFactorsEval_eq_evalAt [CommSemiring K] (G : MDPreGraph K N V)
    (hmd : G.IsMultDisjoint) (x : Fin N → K) :
    ∑ pa : (V → Bool) × (V × Fin 2 → Bool), mdFactorsEval G x pa.1 pa.2 =
      G.evalAt x G.root := by
  classical
  let univPA : Finset ((V → Bool) × (V × Fin 2 → Bool)) := Finset.univ
  rw [← Finset.sum_filter_add_sum_filter_not univPA (fun pa => ValidMDAssign G pa.1 pa.2)]
  have hzero : (∑ pa ∈ univPA.filter (fun pa => ¬ ValidMDAssign G pa.1 pa.2),
      mdFactorsEval G x pa.1 pa.2) = 0 := by
    refine Finset.sum_eq_zero fun pa hpa => ?_
    exact mdFactorsEval_eq_zero_of_not_valid G x pa.1 pa.2 (Finset.mem_filter.mp hpa).2
  rw [hzero, add_zero]
  let s := univPA.filter (fun pa => ValidMDAssign G pa.1 pa.2)
  change (∑ pa ∈ s, mdFactorsEval G x pa.1 pa.2) = G.evalAt x G.root
  rw [← Finset.sum_coe_sort s (fun pa => mdFactorsEval G x pa.1 pa.2)]
  let eSub : ↥s ≃ {pa : (V → Bool) × (V × Fin 2 → Bool) // ValidMDAssign G pa.1 pa.2} :=
    Equiv.subtypeEquivRight fun pa => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [Fintype.sum_equiv (eSub.trans (validMDAssignEquiv G hmd)) _
    (fun t => evalTree G x (G.rank G.root + 1) G.root t)
    fun ⟨⟨p, a⟩, hp⟩ => mdFactorsEval_eq_evalTree_of_valid G hmd x p a
      (Finset.mem_filter.mp hp).2]
  exact sum_evalTree_eq_evalAt G x (G.rank G.root) (G.rank G.root + 1) G.root le_rfl
    (Nat.lt_succ_self _)

end Indicators

end ParseTrees

end Papers.lipics_icalp_2026_132

