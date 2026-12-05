module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2609_19728.FourierBoundary

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Rooted Tree Edge-Increment Bijection and Poisson-Binomial Monotonicity

This module develops the tree-increment machinery needed for the acyclic cases of
Proposition `\label{prop:single-class}` and Proposition `\label{prop:lazy-contraction}` in
Yinfeng Zhu, "Paths maximize the expected range of graph-indexed random walks"
(`arXiv:2609.19728`):

1. **Rooted tree edge-increment bijection**: On any finite tree `T` rooted at `o`, orienting
   each edge away from `o` along unique paths from `o` gives a bijection `treeLazyEquiv`
   between `lazyHeights T o` and `(T.edgeFinset → Option Bool)`, sending zero edges to `none`
   and `±1` steps to `some true` / `some false`.
2. **Edge-factorized tree expectation formula**: Under any nonnegative edge-factorized weight
   `∏ e ∈ T.edgeFinset, (if e ∈ zeroEdgeSet T g then lam e else 1)`, the normalized expectation
   of `φ (componentCount (zeroEdgeSet T g) - 1)` equals the Poisson-Binomial expectation over
   `S ⊆ T.edgeFinset` with independent nonzero probabilities `p_e = 2 / (lam e + 2)`.
   In particular:
   - Taking `lam ≡ 1` gives the exact `Bin(d, 2 / 3)` expectation for the uniform lazy model
     (`uniform_tree_expectation_eq_binomial`).
   - Taking `lam ≡ 2` gives the exact `Bin(d, 1 / 2)` expectation
     (`weighted_tree_expectation_eq_half`).
3. **Poisson-Binomial stochastic dominance**: For any monotone function `φ : ℕ → ℝ` and
   independent Bernoulli probabilities `0 ≤ p_e ≤ q ≤ 1`, the Poisson-Binomial expectation of
   `φ(|S|)` is bounded above by the `Bin(|E|, q)` expectation
   (`poissonBinomial_expectation_le_binomial`), yielding the `Bin(d, 1 / 2)` upper bound
   whenever `2 ≤ lam e` (`weighted_tree_expectation_le_half`).

## Main declarations

- `Papers.«arxiv-2609.19728».treeLazyEquiv`,
  `Papers.«arxiv-2609.19728».treeLazyEquiv_apply_eq_none_iff`
- `Papers.«arxiv-2609.19728».treeEdgeProdWeight`,
  `Papers.«arxiv-2609.19728».treeEdgeProdWeight_eq_prod_edgeWeightOnPair`,
  `Papers.«arxiv-2609.19728».weighted_tree_expectation_eq_poissonBinomial`
- `Papers.«arxiv-2609.19728».poissonBinomial_expectation_le_binomial`,
  `Papers.«arxiv-2609.19728».weighted_tree_expectation_le_half`,
  `Papers.«arxiv-2609.19728».weighted_tree_expectation_eq_half`,
  `Papers.«arxiv-2609.19728».uniform_tree_expectation_eq_binomial`

## Source correspondence

- `bhm_proof.tex`, Section 4.3 (proof of
  `\label{prop:single-class}` in the acyclic case, and `\label{eq:path-decimation}`).
- `lnr_corollary.tex`, Section 5.3 (proof of
  `\label{prop:lazy-contraction}` in the tree case).

-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ### 1. Rooted Tree Edge-Increment Bijection -/

section TreeBijection

private noncomputable def treePath {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o x : U) :
    T.Walk o x :=
  (hT.existsUnique_path o x).choose

private lemma treePath_isPath {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o x : U) :
    (treePath hT o x).IsPath :=
  (hT.existsUnique_path o x).choose_spec.1

private lemma treePath_unique {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {o x : U}
    {q : T.Walk o x} (hq : q.IsPath) : q = treePath hT o x :=
  (hT.existsUnique_path o x).choose_spec.2 q hq

private lemma treePath_self {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o : U) :
    treePath hT o o = .nil :=
  (treePath_unique hT .nil).symm

private noncomputable def treeDepth {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o x : U) : ℕ :=
  (treePath hT o x).length

private lemma treeDepth_self {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o : U) :
    treeDepth hT o o = 0 := by
  simp [treeDepth, treePath_self]

private lemma treePath_adj_cases {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (o : U)
    {u v : U} (hadj : T.Adj u v) :
    (treePath hT o v = (treePath hT o u).concat hadj ∧
        treeDepth hT o u < treeDepth hT o v) ∨
      (treePath hT o u = (treePath hT o v).concat hadj.symm ∧
        treeDepth hT o v < treeDepth hT o u) := by
  have hpu := treePath_isPath hT o u
  have hpv := treePath_isPath hT o v
  by_cases hu : u ∈ (treePath hT o v).support
  · left
    have hcat := hT.isAcyclic.path_concat hpu hpv hadj hu
    refine ⟨hcat, ?_⟩
    simp [treeDepth, hcat]
  · right
    have hv : v ∈ (treePath hT o u).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpu hpv hadj hu
    have hcat := hT.isAcyclic.path_concat hpv hpu hadj.symm hv
    refine ⟨hcat, ?_⟩
    simp [treeDepth, hcat]

private def encodeStep (d : ℤ) : Option Bool :=
  if d = 0 then none else some (decide (0 < d))

private def decodeStep : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private lemma decodeStep_encodeStep {d : ℤ} (hd : |d| ≤ 1) :
    decodeStep (encodeStep d) = d := by
  rcases abs_le.mp hd with ⟨_, _⟩
  rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl <;> rfl

private lemma encodeStep_decodeStep (x : Option Bool) :
    encodeStep (decodeStep x) = x := by
  rcases x with _ | b
  · rfl
  · cases b <;> rfl

private lemma abs_decodeStep_le_one (x : Option Bool) : |decodeStep x| ≤ 1 := by
  rcases x with _ | b
  · simp [decodeStep]
  · cases b <;> simp [decodeStep]

private noncomputable def orientedEdgeDiff {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (o : U) (f : U → ℤ) : Sym2 U → ℤ :=
  Sym2.lift ⟨fun u v ↦
    if treeDepth hT o u < treeDepth hT o v then f v - f u
    else if treeDepth hT o v < treeDepth hT o u then f u - f v
    else 0,
    fun u v ↦ by
      by_cases h1 : treeDepth hT o u < treeDepth hT o v
      · have h2 : ¬ (treeDepth hT o v < treeDepth hT o u) := by omega
        simp [h1, h2]
      · by_cases h2 : treeDepth hT o v < treeDepth hT o u
        · simp [h1, h2]
        · simp [h1, h2]⟩

private lemma orientedEdgeDiff_mk_of_lt {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (o : U) (f : U → ℤ) {u v : U}
    (huv : treeDepth hT o u < treeDepth hT o v) :
    orientedEdgeDiff hT o f s(u, v) = f v - f u := by
  simp [orientedEdgeDiff, huv]

private lemma orientedEdgeDiff_mk_of_gt {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (o : U) (f : U → ℤ) {u v : U}
    (hvu : treeDepth hT o v < treeDepth hT o u) :
    orientedEdgeDiff hT o f s(u, v) = f u - f v := by
  have huv : ¬ (treeDepth hT o u < treeDepth hT o v) := by omega
  simp [orientedEdgeDiff, huv, hvu]

private noncomputable def orientedEdgeVal {U : Type*} {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool)
    (u v : U) (hadj : T.Adj u v) : ℤ :=
  if treeDepth hT o u < treeDepth hT o v then
    decodeStep (σ ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩)
  else
    - decodeStep (σ ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩)

private noncomputable def walkStepSum {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool) :
    ∀ {a b : U}, T.Walk a b → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) hadj q =>
    orientedEdgeVal hT o σ u w hadj + walkStepSum hT o σ q

private lemma walkStepSum_concat {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool)
    {a u v : U} (p : T.Walk a u) (hadj : T.Adj u v) :
    walkStepSum hT o σ (p.concat hadj) =
      walkStepSum hT o σ p + orientedEdgeVal hT o σ u v hadj := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil, walkStepSum]
  | cons hadj' q ih => simp [walkStepSum, ih, add_assoc]

private noncomputable def reconstructTreeHeight {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool) (x : U) : ℤ :=
  walkStepSum hT o σ (treePath hT o x)

private lemma reconstructTreeHeight_self {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool) :
    reconstructTreeHeight hT o σ o = 0 := by
  simp [reconstructTreeHeight, treePath_self, walkStepSum]

private lemma reconstructTreeHeight_adj {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (o : U) (σ : T.edgeFinset → Option Bool)
    {u v : U} (hadj : T.Adj u v) :
    (treeDepth hT o u < treeDepth hT o v ∧
        reconstructTreeHeight hT o σ v - reconstructTreeHeight hT o σ u =
          decodeStep (σ ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩)) ∨
      (treeDepth hT o v < treeDepth hT o u ∧
        reconstructTreeHeight hT o σ u - reconstructTreeHeight hT o σ v =
          decodeStep (σ ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩)) := by
  rcases treePath_adj_cases hT o hadj with ⟨hcat, hlt⟩ | ⟨hcat, hlt⟩
  · left
    refine ⟨hlt, ?_⟩
    rw [reconstructTreeHeight, reconstructTreeHeight, hcat, walkStepSum_concat]
    simp [orientedEdgeVal, hlt]
  · right
    refine ⟨hlt, ?_⟩
    rw [reconstructTreeHeight, reconstructTreeHeight, hcat, walkStepSum_concat]
    have hsub : (⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hadj.symm⟩ : T.edgeFinset) =
        ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩ := Subtype.ext Sym2.eq_swap
    simp [orientedEdgeVal, hlt, hsub]

private lemma reconstructTreeHeight_mem_lazyHeights {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (σ : T.edgeFinset → Option Bool) :
    reconstructTreeHeight hT o σ ∈ lazyHeights T o := by
  rw [mem_lazyHeights_iff hT.connected, isLazyHeight_iff]
  refine ⟨reconstructTreeHeight_self hT o σ, fun u v hadj ↦ ?_⟩
  rcases reconstructTreeHeight_adj hT o σ hadj with ⟨_, hdiff⟩ | ⟨_, hdiff⟩
  · rw [← abs_neg, neg_sub, hdiff]
    exact abs_decodeStep_le_one _
  · rw [hdiff]
    exact abs_decodeStep_le_one _

private lemma reconstructTreeHeight_left_inv_aux {U : Type*} [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    {f : U → ℤ} (hfl : isLazyHeight T o f) :
    ∀ (n : ℕ) (x : U), treeDepth hT o x = n →
      reconstructTreeHeight hT o
        (fun e : T.edgeFinset ↦ encodeStep (orientedEdgeDiff hT o f e.1)) x = f x := by
  let σ : T.edgeFinset → Option Bool :=
    fun e ↦ encodeStep (orientedEdgeDiff hT o f e.1)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hn
    by_cases hxo : x = o
    · subst hxo; rw [reconstructTreeHeight_self, hfl.1]
    · have hrev_nnil : ¬ (treePath hT o x).reverse.Nil := SimpleGraph.Walk.not_nil_of_ne hxo
      let y : U := (treePath hT o x).reverse.snd
      have hadj_xy : T.Adj x y := (treePath hT o x).reverse.adj_snd hrev_nnil
      let q : T.Walk y o := (treePath hT o x).reverse.tail
      have hr : (treePath hT o x).reverse = SimpleGraph.Walk.cons hadj_xy q :=
        (SimpleGraph.Walk.cons_tail_eq _ hrev_nnil).symm
      have hr_path : (treePath hT o x).reverse.IsPath := (treePath_isPath hT o x).reverse
      rw [hr] at hr_path
      have hq_path : q.reverse.IsPath := hr_path.of_cons.reverse
      have hpy : q.reverse = treePath hT o y := treePath_unique hT hq_path
      have hpx : treePath hT o x = (treePath hT o y).concat hadj_xy.symm := by
        have h1 := congrArg SimpleGraph.Walk.reverse hr
        rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons, hpy] at h1
        exact h1
      have hdepth : treeDepth hT o y < treeDepth hT o x := by
        simp [treeDepth, hpx]
      have hy_eq : reconstructTreeHeight hT o σ y = f y :=
        ih (treeDepth hT o y) (hn ▸ hdepth) y rfl
      have hadj_yx : T.Adj y x := hadj_xy.symm
      have hrec_diff : reconstructTreeHeight hT o σ x - reconstructTreeHeight hT o σ y =
          decodeStep (σ ⟨s(y, x), SimpleGraph.mem_edgeFinset.mpr hadj_yx⟩) := by
        rw [reconstructTreeHeight, reconstructTreeHeight, hpx, walkStepSum_concat]
        simp [orientedEdgeVal, hdepth]
      have hdiff_val : orientedEdgeDiff hT o f s(y, x) = f x - f y :=
        orientedEdgeDiff_mk_of_lt hT o f hdepth
      have habs : |f y - f x| ≤ 1 := hfl.2 hadj_yx
      have habs' : |f x - f y| ≤ 1 := by rwa [abs_sub_comm]
      have hdec : decodeStep (σ ⟨s(y, x), SimpleGraph.mem_edgeFinset.mpr hadj_yx⟩) = f x - f y := by
        dsimp only [σ]
        rw [hdiff_val]
        exact decodeStep_encodeStep habs'
      change reconstructTreeHeight hT o σ x = f x
      omega

private lemma reconstructTreeHeight_left_inv {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    {f : U → ℤ} (hf : f ∈ lazyHeights T o) :
    reconstructTreeHeight hT o
      (fun e : T.edgeFinset ↦ encodeStep (orientedEdgeDiff hT o f e.1)) = f :=
  funext fun x ↦ reconstructTreeHeight_left_inv_aux hT o
    ((mem_lazyHeights_iff hT.connected).mp hf) (treeDepth hT o x) x rfl

/-- Rooted tree edge-increment bijection: on a finite tree `T` rooted at `o`, `lazyHeights T o`
is in bijection with edge-increment assignments `T.edgeFinset → Option Bool`. -/
noncomputable def treeLazyEquiv {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U) :
    {f : U → ℤ // f ∈ lazyHeights T o} ≃ (T.edgeFinset → Option Bool) where
  toFun f e := encodeStep (orientedEdgeDiff hT o f.1 e.1)
  invFun σ := ⟨reconstructTreeHeight hT o σ, reconstructTreeHeight_mem_lazyHeights hT o σ⟩
  left_inv f := Subtype.ext (reconstructTreeHeight_left_inv hT o f.2)
  right_inv σ := by
    ext ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : T.Adj u v := (T.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases reconstructTreeHeight_adj hT o σ hadj with ⟨hlt, hdiff⟩ | ⟨hlt, hdiff⟩
      · have hod : orientedEdgeDiff hT o (reconstructTreeHeight hT o σ) s(u, v) =
            reconstructTreeHeight hT o σ v - reconstructTreeHeight hT o σ u :=
          orientedEdgeDiff_mk_of_lt hT o _ hlt
        dsimp only
        rw [hod, hdiff, encodeStep_decodeStep]
      · have hod : orientedEdgeDiff hT o (reconstructTreeHeight hT o σ) s(u, v) =
            reconstructTreeHeight hT o σ u - reconstructTreeHeight hT o σ v :=
          orientedEdgeDiff_mk_of_gt hT o _ hlt
        dsimp only
        rw [hod, hdiff, encodeStep_decodeStep]

private lemma treeLazyEquiv_apply_eq_none_iff_aux {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (f : {f : U → ℤ // f ∈ lazyHeights T o}) (e : T.edgeFinset) :
    encodeStep (orientedEdgeDiff hT o f.1 e.1) = none ↔ e.1 ∈ zeroEdgeSet T f.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : T.Adj u v := (T.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [mk_mem_zeroEdgeSet_iff]
    rcases treePath_adj_cases hT o hadj with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · rw [orientedEdgeDiff_mk_of_lt hT o f.1 hlt]
      simp only [encodeStep, hadj, true_and]
      by_cases heq : f.1 u = f.1 v
      · simp [heq]
      · have hne : f.1 v - f.1 u ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        simp [heq, hne]
    · rw [orientedEdgeDiff_mk_of_gt hT o f.1 hlt]
      simp only [encodeStep, hadj, true_and]
      by_cases heq : f.1 u = f.1 v
      · simp [heq]
      · have hne : f.1 u - f.1 v ≠ 0 := sub_ne_zero.mpr heq
        simp [heq, hne]

/-- Under `treeLazyEquiv`, an edge of `T` lies in `zeroEdgeSet T f` if and only if its assigned
step is `none`. -/
@[simp]
theorem treeLazyEquiv_apply_eq_none_iff {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (f : {f : U → ℤ // f ∈ lazyHeights T o}) (e : T.edgeFinset) :
    treeLazyEquiv hT o f e = none ↔ e.1 ∈ zeroEdgeSet T f.1 := by
  rw [← treeLazyEquiv_apply_eq_none_iff_aux hT o f e]
  exact Iff.rfl

/-- On a finite tree `T`, `componentCount (zeroEdgeSet T g) - 1` equals the number of nonzero edges
`(T.edgeFinset \ zeroEdgeSet T g).card`. -/
theorem componentCount_sub_one_eq_card_sdiff_of_isTree {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (g : U → ℤ) :
    componentCount (zeroEdgeSet T g) - 1 = (T.edgeFinset \ zeroEdgeSet T g).card := by
  have : Nonempty U := hT.connected.nonempty
  have hsub := zeroEdgeSet_subset T g
  have hrank := (isAcyclic_edgeSubgraph_of_subset_isTree le_rfl hT hsub).2
  have hadd := graphicRank_add_componentCount (zeroEdgeSet T g)
  have hcard := hT.card_edgeFinset
  have hsdiff := Finset.card_sdiff_of_subset hsub
  omega

/-- Under `treeLazyEquiv`, `componentCount (zeroEdgeSet T f.1) - 1` equals the number of edges
mapped to `some _` (`Option.isSome`). -/
theorem componentCount_sub_one_eq_card_isSome {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (f : {f : U → ℤ // f ∈ lazyHeights T o}) :
    componentCount (zeroEdgeSet T f.1) - 1 =
      (Finset.univ.filter (fun e : T.edgeFinset ↦ (treeLazyEquiv hT o f e).isSome)).card := by
  rw [componentCount_sub_one_eq_card_sdiff_of_isTree hT f.1]
  refine Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_sdiff.mp he).1⟩)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none, ne_eq,
        treeLazyEquiv_apply_eq_none_iff]
      exact (Finset.mem_sdiff.mp he).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none, ne_eq,
        treeLazyEquiv_apply_eq_none_iff] at he
      exact ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, he⟩, Subtype.ext rfl⟩)

end TreeBijection

/-! ### 2. Edge-Factorized Tree Expectation Formula -/

section TreeExpectation

/-- The edge-factorized weight `∏ e ∈ T.edgeFinset, (if e ∈ zeroEdgeSet T g then lam e else 1)`
on a graph `T`. -/
@[expose] noncomputable def treeEdgeProdWeight {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [Fintype T.edgeSet] (lam : Sym2 U → ℝ) (g : U → ℤ) : ℝ :=
  ∏ e ∈ T.edgeFinset, if e ∈ zeroEdgeSet T g then lam e else 1

/-- Definitional characterization of `treeEdgeProdWeight`. -/
theorem treeEdgeProdWeight_def {U : Type*} [Fintype U] [DecidableEq U] (T : SimpleGraph U)
    [Fintype T.edgeSet] (lam : Sym2 U → ℝ) (g : U → ℤ) :
    treeEdgeProdWeight T lam g =
      ∏ e ∈ T.edgeFinset, if e ∈ zeroEdgeSet T g then lam e else 1 :=
  rfl

/-- On any `g ∈ lazyHeights T o`, `treeEdgeProdWeight T lam g` coincides with the product of
`edgeWeightOnPair lam g e` over `e ∈ T.edgeFinset`. -/
theorem treeEdgeProdWeight_eq_prod_edgeWeightOnPair {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [Fintype T.edgeSet] (lam : Sym2 U → ℝ)
    {o : U} {g : U → ℤ} (hg : g ∈ lazyHeights T o) :
    treeEdgeProdWeight T lam g = ∏ e ∈ T.edgeFinset, edgeWeightOnPair lam g e := by
  have hgl : ∀ u v : U, T.Adj u v → |g u - g v| ≤ 1 := by
    intro u v huv
    simp only [lazyHeights_def, Finset.mem_filter] at hg
    exact hg.2.2 huv
  rw [treeEdgeProdWeight_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : T.Adj u v := (T.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [edgeWeightOnPair_mk, edgeModelStepWeight_def]
    by_cases heq : g u = g v
    · have hmem : s(u, v) ∈ zeroEdgeSet T g := mk_mem_zeroEdgeSet_iff.mpr ⟨hadj, heq⟩
      have h0 : g u - g v = 0 := sub_eq_zero.mpr heq
      simp [hmem, h0]
    · have hmem : s(u, v) ∉ zeroEdgeSet T g := by
        rw [mk_mem_zeroEdgeSet_iff]; exact fun ⟨_, h⟩ ↦ heq h
      have h0 : g u - g v ≠ 0 := sub_ne_zero.mpr heq
      have hle := abs_le.mp (hgl u v hadj)
      have habs : |g u - g v| = 1 := by
        have hpos : g u - g v = 1 ∨ g u - g v = -1 := by omega
        rcases hpos with h | h <;> simp [h]
      simp [hmem, h0, habs]

private def optEdgeFactor {E : Type*} (w : E → ℝ) (e : E) : Option Bool → ℝ
  | none => w e
  | some _ => 1

private def optSupport {E : Type*} [Fintype E] (σ : E → Option Bool) : Finset E :=
  Finset.univ.filter (fun e ↦ (σ e).isSome)

private def optFiberEquiv {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) :
    {σ : E → Option Bool // optSupport σ = S} ≃ (S → Bool) where
  toFun σ e := Option.get (σ.1 e.1) (by
    have hmem : e.1 ∈ optSupport σ.1 := by rw [σ.2]; exact e.2
    exact (Finset.mem_filter.mp hmem).2)
  invFun τ := ⟨fun e ↦ if he : e ∈ S then some (τ ⟨e, he⟩) else none, by
    ext e; by_cases he : e ∈ S <;> simp [optSupport, he]⟩
  left_inv := by
    rintro ⟨σ, hσ⟩; ext1; funext e
    by_cases he : e ∈ S
    · have hmem : e ∈ optSupport σ := by rw [hσ]; exact he
      have hsome : (σ e).isSome = true := (Finset.mem_filter.mp hmem).2
      dsimp only; rw [dite_eq_left he]; exact Option.some_get hsome
    · have hnot : e ∉ optSupport σ := by rw [hσ]; exact he
      dsimp only; rw [dite_eq_right he]
      cases h : σ e with
      | none => rfl
      | some b => exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [h]⟩))
  right_inv τ := by
    ext ⟨e, he⟩
    simp [he]

private lemma prod_optEdgeFactor_eq {E : Type*} [Fintype E] [DecidableEq E]
    (w : E → ℝ) (σ : E → Option Bool) :
    (∏ e : E, optEdgeFactor w e (σ e)) = ∏ e ∈ Finset.univ \ optSupport σ, w e := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ (σ e).isSome)]
  have h1 : (∏ e ∈ Finset.univ.filter (fun e ↦ (σ e).isSome), optEdgeFactor w e (σ e)) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2
      rw [hb]; rfl
  have h2 : (∏ e ∈ Finset.univ.filter (fun e ↦ ¬ (σ e).isSome), optEdgeFactor w e (σ e)) =
      ∏ e ∈ Finset.univ \ optSupport σ, w e := by
    have hfilt : Finset.univ.filter (fun e : E ↦ ¬ (σ e).isSome) = Finset.univ \ optSupport σ := by
      ext e; simp [optSupport]
    rw [hfilt]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, optSupport, Finset.mem_filter,
      Option.not_isSome_iff_eq_none] at he
    rw [he]; rfl
  rw [h1, one_mul, h2]

private lemma sum_pi_option_bool_mul {E : Type*} [Fintype E] [DecidableEq E]
    (w : E → ℝ) (φ : ℕ → ℝ) :
    (∑ σ : E → Option Bool, (∏ e : E, optEdgeFactor w e (σ e)) * φ (optSupport σ).card) =
      ∑ S ∈ (Finset.univ : Finset E).powerset,
        (2 : ℝ) ^ S.card * (∏ e ∈ Finset.univ \ S, w e) * φ S.card := by
  have hfib := (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (E → Option Bool))
    (Finset.univ : Finset E).powerset optSupport
    (fun σ ↦ (∏ e : E, optEdgeFactor w e (σ e)) * φ (optSupport σ).card)).symm
  have hfilt : (Finset.univ : Finset (E → Option Bool)).filter
      (fun σ ↦ optSupport σ ∈ (Finset.univ : Finset E).powerset) = Finset.univ :=
    Finset.filter_true_of_mem fun σ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [hfilt] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcongr : (∑ σ ∈ (Finset.univ : Finset (E → Option Bool)).filter (fun σ ↦ optSupport σ = S),
      (∏ e : E, optEdgeFactor w e (σ e)) * φ (optSupport σ).card) =
      ∑ _σ ∈ (Finset.univ : Finset (E → Option Bool)).filter (fun σ ↦ optSupport σ = S),
        (∏ e ∈ Finset.univ \ S, w e) * φ S.card := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hS : optSupport σ = S := (Finset.mem_filter.mp hσ).2
    rw [prod_optEdgeFactor_eq w σ, hS]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (E → Option Bool)).filter
      (fun σ ↦ optSupport σ = S)).card = 2 ^ S.card := by
    let eqv := optFiberEquiv S
    have hb : ((Finset.univ : Finset (E → Option Bool)).filter
        (fun σ ↦ optSupport σ = S)).card = Fintype.card (S → Bool) :=
      Finset.card_bij (fun σ hσ ↦ eqv ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (eqv.injective h))
        (fun τ _ ↦ ⟨(eqv.symm τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv.symm τ).2⟩,
          eqv.apply_symm_apply τ⟩)
    rw [hb, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard]
  push_cast
  ring

private lemma sdiff_map_subtype_val {α : Type*} [DecidableEq α] (E : Finset α) (S : Finset E) :
    E \ S.map ⟨Subtype.val, Subtype.val_injective⟩ =
      (Finset.univ \ S).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨he, hnot⟩
    exact ⟨⟨e, he⟩, fun h ↦ hnot ⟨⟨e, he⟩, h, rfl⟩, rfl⟩
  · rintro ⟨⟨e, he⟩, hnot, rfl⟩
    exact ⟨he, fun ⟨e', he', heq⟩ ↦ hnot (Subtype.ext heq ▸ he')⟩

/-- Sum of `treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)` over
`g ∈ lazyHeights T o` expanded over subsets `S ⊆ T.edgeFinset`. -/
theorem sum_treeEdgeProdWeight_mul {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (lam : Sym2 U → ℝ) (φ : ℕ → ℝ) :
    (∑ g ∈ lazyHeights T o,
        treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)) =
      ∑ S ∈ T.edgeFinset.powerset,
        (2 : ℝ) ^ S.card * (∏ e ∈ T.edgeFinset \ S, lam e) * φ S.card := by
  let eEquiv := treeLazyEquiv hT o
  let w : T.edgeFinset → ℝ := fun e ↦ lam e.1
  have hsum_pi : (∑ g ∈ lazyHeights T o,
      treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)) =
      ∑ σ : T.edgeFinset → Option Bool,
        (∏ e : T.edgeFinset, optEdgeFactor w e (σ e)) * φ (optSupport σ).card := by
    rw [← Finset.sum_coe_sort (lazyHeights T o)]
    refine Fintype.sum_equiv eEquiv _ _ fun f ↦ ?_
    have hprod : treeEdgeProdWeight T lam f.1 =
        ∏ e : T.edgeFinset, optEdgeFactor w e (eEquiv f e) := by
      rw [treeEdgeProdWeight_def, ← Finset.prod_coe_sort T.edgeFinset]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 ∈ zeroEdgeSet T f.1
      · have hnone : eEquiv f e = none := (treeLazyEquiv_apply_eq_none_iff hT o f e).mpr he
        rw [ite_eq_left he, hnone]; rfl
      · have hne : eEquiv f e ≠ none := by
          rwa [ne_eq, treeLazyEquiv_apply_eq_none_iff hT o f e]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
        rw [ite_eq_right he, hb]; rfl
    have hcard := componentCount_sub_one_eq_card_isSome hT o f
    change treeEdgeProdWeight T lam f.1 * φ (componentCount (zeroEdgeSet T f.1) - 1) =
      (∏ e : T.edgeFinset, optEdgeFactor w e (eEquiv f e)) * φ (optSupport (eEquiv f)).card
    rw [hprod, hcard]; rfl
  rw [hsum_pi, sum_pi_option_bool_mul w φ]
  refine Finset.sum_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun S _ ↦ Finset.mem_powerset.mpr (fun e he ↦ by
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he; exact e'.2))
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h)
    (fun S' hS' ↦ by
      refine ⟨Finset.univ.filter (fun e : T.edgeFinset ↦ e.1 ∈ S'), Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨e', he', h⟩ ↦ h ▸ he',
        fun he ↦ ⟨⟨e, Finset.mem_powerset.mp hS' he⟩, he, rfl⟩⟩)
    (fun S _ ↦ by
      rw [Finset.card_map, sdiff_map_subtype_val T.edgeFinset S, Finset.prod_map]
      rfl)

/-- Normalized expectation of `φ (componentCount (zeroEdgeSet T g) - 1)` under the
edge-factorized measure `treeEdgeProdWeight T lam` on a tree `T`, expressed as a
Poisson-Binomial expectation over `S ⊆ T.edgeFinset` with `p_e = 2 / (lam e + 2)`. -/
theorem weighted_tree_expectation_eq_poissonBinomial {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (lam : Sym2 U → ℝ) (hlam : ∀ e ∈ T.edgeFinset, 0 ≤ lam e) (φ : ℕ → ℝ) :
    (∑ g ∈ lazyHeights T o, treeEdgeProdWeight T lam g)⁻¹ *
        (∑ g ∈ lazyHeights T o,
          treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)) =
      ∑ S ∈ T.edgeFinset.powerset,
        (∏ e ∈ S, (2 / (lam e + 2))) *
          (∏ e ∈ T.edgeFinset \ S, (1 - 2 / (lam e + 2))) * φ S.card := by
  have hden_sum := sum_treeEdgeProdWeight_mul hT o lam (fun _ ↦ 1)
  simp_rw [mul_one] at hden_sum
  have hden_prod : (∑ S ∈ T.edgeFinset.powerset,
      (2 : ℝ) ^ S.card * ∏ e ∈ T.edgeFinset \ S, lam e) =
      ∏ e ∈ T.edgeFinset, (2 + lam e) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [Finset.prod_const]
  have hden_eq : (∑ g ∈ lazyHeights T o, treeEdgeProdWeight T lam g) =
      ∏ e ∈ T.edgeFinset, (lam e + 2) := by
    rw [hden_sum, hden_prod]
    exact Finset.prod_congr rfl fun e _ ↦ add_comm 2 (lam e)
  have hnum := sum_treeEdgeProdWeight_mul hT o lam φ
  rw [hden_eq, hnum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSsub : S ⊆ T.edgeFinset := Finset.mem_powerset.mp hS
  have hsplit : (∏ e ∈ T.edgeFinset, (lam e + 2)) =
      (∏ e ∈ S, (lam e + 2)) * (∏ e ∈ T.edgeFinset \ S, (lam e + 2)) :=
    (Finset.prod_sdiff hSsub).symm.trans (mul_comm _ _)
  have hne : ∀ e ∈ T.edgeFinset, lam e + 2 ≠ 0 := fun e he ↦ by
    have := hlam e he; linarith
  have h1 : (∏ e ∈ S, (lam e + 2))⁻¹ * (2 : ℝ) ^ S.card = ∏ e ∈ S, (2 / (lam e + 2)) := by
    have hconst : (2 : ℝ) ^ S.card = ∏ _e ∈ S, (2 : ℝ) := (Finset.prod_const (2 : ℝ)).symm
    have hinv : (∏ e ∈ S, (lam e + 2))⁻¹ = ∏ e ∈ S, (lam e + 2)⁻¹ :=
      (Finset.prod_inv_distrib (fun e ↦ lam e + 2)).symm
    rw [hconst, hinv, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by rw [inv_mul_eq_div]
  have h2 : (∏ e ∈ T.edgeFinset \ S, (lam e + 2))⁻¹ * (∏ e ∈ T.edgeFinset \ S, lam e) =
      ∏ e ∈ T.edgeFinset \ S, (1 - 2 / (lam e + 2)) := by
    have hinv : (∏ e ∈ T.edgeFinset \ S, (lam e + 2))⁻¹ =
        ∏ e ∈ T.edgeFinset \ S, (lam e + 2)⁻¹ :=
      (Finset.prod_inv_distrib (fun e ↦ lam e + 2)).symm
    rw [hinv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne_e := hne e (Finset.mem_sdiff.mp he).1
    field_simp
    ring
  rw [hsplit, mul_inv]
  calc
    ((∏ e ∈ S, (lam e + 2))⁻¹ * (∏ e ∈ T.edgeFinset \ S, (lam e + 2))⁻¹) *
        ((2 : ℝ) ^ S.card * (∏ e ∈ T.edgeFinset \ S, lam e) * φ S.card)
        = (((∏ e ∈ S, (lam e + 2))⁻¹ * (2 : ℝ) ^ S.card) *
            ((∏ e ∈ T.edgeFinset \ S, (lam e + 2))⁻¹ * (∏ e ∈ T.edgeFinset \ S, lam e))) *
          φ S.card := by ring
    _ = (∏ e ∈ S, (2 / (lam e + 2))) *
          (∏ e ∈ T.edgeFinset \ S, (1 - 2 / (lam e + 2))) * φ S.card := by
        rw [h1, h2]

end TreeExpectation

/-! ### 3. Poisson-Binomial Stochastic Dominance Monotonicity -/

section PoissonBinomialMonotonicity

private def pbExp {E : Type*} [DecidableEq E] (s : Finset E) (p : E → ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ S ∈ s.powerset, (∏ e ∈ S, p e) * (∏ e ∈ s \ S, (1 - p e)) * φ S.card

private lemma pbExp_empty {E : Type*} [DecidableEq E] (p : E → ℝ) (φ : ℕ → ℝ) :
    pbExp (∅ : Finset E) p φ = φ 0 := by
  simp [pbExp]

private lemma pbExp_insert {E : Type*} [DecidableEq E] {a : E} {s : Finset E} (ha : a ∉ s)
    (p : E → ℝ) (φ : ℕ → ℝ) :
    pbExp (insert a s) p φ =
      (1 - p a) * pbExp s p φ + p a * pbExp s p (fun k ↦ φ (k + 1)) := by
  rw [pbExp, Finset.powerset_insert s a]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS2
    exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))
  rw [Finset.sum_union hdisj]
  have hleft : (∑ S ∈ s.powerset,
      (∏ e ∈ S, p e) * (∏ e ∈ insert a s \ S, (1 - p e)) * φ S.card) =
      (1 - p a) * pbExp s p φ := by
    rw [pbExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    have ha_sdiff : a ∉ s \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
    have hsdiff : insert a s \ S = insert a (s \ S) := Finset.insert_sdiff_of_notMem s haS
    rw [hsdiff, Finset.prod_insert ha_sdiff]
    ring
  have hright : (∑ S ∈ s.powerset.image (insert a),
      (∏ e ∈ S, p e) * (∏ e ∈ insert a s \ S, (1 - p e)) * φ S.card) =
      p a * pbExp s p (fun k ↦ φ (k + 1)) := by
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset E)) := by
      intro S₁ hS₁ S₂ hS₂ h
      have ha1 : a ∉ S₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hS₁ hmem)
      have ha2 : a ∉ S₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hS₂ hmem)
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_insert] at hx
      by_cases hxa : x = a
      · subst hxa; exact ⟨fun hmem ↦ absurd hmem ha1, fun hmem ↦ absurd hmem ha2⟩
      · simpa [hxa] using hx
    rw [Finset.sum_image hinj, pbExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
    have hsdiff : insert a s \ insert a S = s \ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]
    rw [Finset.prod_insert haS, hsdiff, Finset.card_insert_of_notMem haS]
    ring
  rw [hleft, hright]

private lemma pbExp_le_pbExp_succ {E : Type*} [DecidableEq E] (s : Finset E)
    (p : E → ℝ) (hp0 : ∀ e ∈ s, 0 ≤ p e) (hp1 : ∀ e ∈ s, p e ≤ 1)
    {φ : ℕ → ℝ} (hφ : Monotone φ) :
    pbExp s p φ ≤ pbExp s p (fun k ↦ φ (k + 1)) := by
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hSsub : S ⊆ s := Finset.mem_powerset.mp hS
  have hp_nonneg : 0 ≤ (∏ e ∈ S, p e) * (∏ e ∈ s \ S, (1 - p e)) := by
    refine mul_nonneg (Finset.prod_nonneg fun e he ↦ hp0 e (hSsub he))
      (Finset.prod_nonneg fun e he ↦ sub_nonneg.mpr (hp1 e (Finset.mem_sdiff.mp he).1))
  exact mul_le_mul_of_nonneg_left (hφ (Nat.le_succ S.card)) hp_nonneg

private lemma pbExp_le_pbExp_const {E : Type*} [DecidableEq E] (s : Finset E)
    (p : E → ℝ) (q : ℝ) (hp : ∀ e ∈ s, 0 ≤ p e ∧ p e ≤ q) (hq : q ≤ 1) :
    ∀ {φ : ℕ → ℝ}, Monotone φ → pbExp s p φ ≤ pbExp s (fun _ ↦ q) φ := by
  induction s using Finset.induction_on with
  | empty =>
    intro φ _
    simp [pbExp_empty]
  | @insert a s ha ih =>
    intro φ hφ
    have hps : ∀ e ∈ s, 0 ≤ p e ∧ p e ≤ q := fun e he ↦ hp e (Finset.mem_insert_of_mem he)
    have hpa := hp a (Finset.mem_insert_self a s)
    have hq0 : 0 ≤ q := hpa.1.trans hpa.2
    have hφ_succ : Monotone (fun k ↦ φ (k + 1)) := fun _ _ hmn ↦ hφ (Nat.add_le_add_right hmn 1)
    have ih1 := ih hps hφ
    have ih2 := ih hps hφ_succ
    have hmono_q : pbExp s (fun _ ↦ q) φ ≤ pbExp s (fun _ ↦ q) (fun k ↦ φ (k + 1)) :=
      pbExp_le_pbExp_succ s (fun _ ↦ q) (fun _ _ ↦ hq0) (fun _ _ ↦ hq) hφ
    rw [pbExp_insert ha p φ, pbExp_insert ha (fun _ ↦ q) φ]
    have hstep : (1 - p a) * pbExp s p φ + p a * pbExp s p (fun k ↦ φ (k + 1)) ≤
        (1 - p a) * pbExp s (fun _ ↦ q) φ + p a * pbExp s (fun _ ↦ q) (fun k ↦ φ (k + 1)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left ih1 (sub_nonneg.mpr (hpa.2.trans hq)))
        (mul_le_mul_of_nonneg_left ih2 hpa.1)
    nlinarith

private lemma pbExp_const_eq_binomial {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℝ) (φ : ℕ → ℝ) :
    pbExp (Finset.univ : Finset E) (fun _ ↦ q) φ =
      ∑ k ∈ Finset.range (Fintype.card E + 1),
        (Nat.choose (Fintype.card E) k : ℝ) * q ^ k * (1 - q) ^ (Fintype.card E - k) * φ k := by
  rw [pbExp]
  have hfib := (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset E).powerset
    (Finset.range (Fintype.card E + 1)) Finset.card
    (fun S ↦ (∏ _e ∈ S, q) * (∏ _e ∈ Finset.univ \ S, (1 - q)) * φ S.card)).symm
  have hfilt : (Finset.univ : Finset E).powerset.filter
      (fun S ↦ S.card ∈ Finset.range (Fintype.card E + 1)) =
      (Finset.univ : Finset E).powerset :=
    Finset.filter_true_of_mem fun S _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  rw [hfilt] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (Finset.univ : Finset E).powerset.filter (fun S ↦ S.card = k) =
      (Finset.univ : Finset E).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hpow]
  have hcongr : (∑ S ∈ (Finset.univ : Finset E).powersetCard k,
      (∏ _e ∈ S, q) * (∏ _e ∈ Finset.univ \ S, (1 - q)) * φ S.card) =
      ∑ _S ∈ (Finset.univ : Finset E).powersetCard k,
        q ^ k * (1 - q) ^ (Fintype.card E - k) * φ k := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsdiff : (Finset.univ \ S).card = Fintype.card E - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
    rw [Finset.prod_const, Finset.prod_const, hScard, hsdiff]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Poisson-Binomial stochastic dominance inequality: if `0 ≤ p e ≤ q ≤ 1` for all `e : E` and
`φ : ℕ → ℝ` is monotone increasing, then the Poisson-Binomial expectation of `φ (|S|)` is bounded
above by the `Bin(|E|, q)` expectation of `φ`. -/
theorem poissonBinomial_expectation_le_binomial {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (q : ℝ) (hp : ∀ e : E, 0 ≤ p e ∧ p e ≤ q) (hq : q ≤ 1)
    {φ : ℕ → ℝ} (hφ : Monotone φ) :
    (∑ S ∈ (Finset.univ : Finset E).powerset,
        (∏ e ∈ S, p e) * (∏ e ∈ Finset.univ \ S, (1 - p e)) * φ S.card) ≤
      ∑ k ∈ Finset.range (Fintype.card E + 1),
        (Nat.choose (Fintype.card E) k : ℝ) * q ^ k * (1 - q) ^ (Fintype.card E - k) * φ k := by
  rw [← pbExp_const_eq_binomial q φ]
  exact pbExp_le_pbExp_const Finset.univ p q (fun e _ ↦ hp e) hq hφ

private lemma sum_powerset_edgeFinset_eq_univ {U : Type*}
    {T : SimpleGraph U} [Fintype T.edgeSet] (f : Finset (Sym2 U) → ℝ) :
    (∑ S ∈ T.edgeFinset.powerset, f S) =
      ∑ S ∈ (Finset.univ : Finset T.edgeFinset).powerset,
        f (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun S _ ↦ Finset.mem_powerset.mpr (fun e he ↦ by
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he; exact e'.2))
    (fun _ _ _ _ h ↦ Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h)
    (fun S' hS' ↦ ⟨Finset.univ.filter (fun e : T.edgeFinset ↦ e.1 ∈ S'),
      Finset.mem_powerset.mpr (Finset.subset_univ _), by
        ext e
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨e', he', h⟩ ↦ h ▸ he',
          fun he ↦ ⟨⟨e, Finset.mem_powerset.mp hS' he⟩, he, rfl⟩⟩⟩)
    (fun _ _ ↦ rfl)

/-- When `T` is a finite tree and `2 ≤ lam e` for every edge `e ∈ T.edgeFinset`, the
edge-factorized expectation of a monotone function `φ (componentCount (zeroEdgeSet T g) - 1)` is
bounded above by the `Bin(|U| - 1, 1 / 2)` expectation of `φ`. -/
theorem weighted_tree_expectation_le_half {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (lam : Sym2 U → ℝ) (hlam : ∀ e ∈ T.edgeFinset, 2 ≤ lam e)
    {φ : ℕ → ℝ} (hφ : Monotone φ) :
    (∑ g ∈ lazyHeights T o, treeEdgeProdWeight T lam g)⁻¹ *
        (∑ g ∈ lazyHeights T o,
          treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)) ≤
      ∑ k ∈ Finset.range (Fintype.card U),
        (Nat.choose (Fintype.card U - 1) k : ℝ) *
          (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ ((Fintype.card U - 1) - k) * φ k := by
  have : Nonempty U := hT.connected.nonempty
  have hcard_edge : T.edgeFinset.card + 1 = Fintype.card U := hT.card_edgeFinset
  rw [weighted_tree_expectation_eq_poissonBinomial hT o lam
    (fun e he ↦ by have := hlam e he; linarith) φ]
  let p : T.edgeFinset → ℝ := fun e ↦ 2 / (lam e.1 + 2)
  have hp : ∀ e : T.edgeFinset, 0 ≤ p e ∧ p e ≤ 1 / 2 := fun e ↦ by
    have hle : 2 ≤ lam e.1 := hlam e.1 e.2
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpb := poissonBinomial_expectation_le_binomial p (1 / 2) hp (by norm_num) hφ
  rw [Fintype.card_coe,
    show T.edgeFinset.card + 1 = Fintype.card U from hcard_edge,
    show T.edgeFinset.card = Fintype.card U - 1 by omega] at hpb
  refine le_trans ?_ hpb
  rw [sum_powerset_edgeFinset_eq_univ]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have h1 : (∏ e ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, (2 / (lam e + 2))) =
      ∏ e ∈ S, p e := by
    rw [Finset.prod_map]
    rfl
  have h2 : (∏ e ∈ T.edgeFinset \ S.map ⟨Subtype.val, Subtype.val_injective⟩,
      (1 - 2 / (lam e + 2))) = ∏ e ∈ Finset.univ \ S, (1 - p e) := by
    rw [sdiff_map_subtype_val T.edgeFinset S, Finset.prod_map]
    rfl
  rw [h1, h2, Finset.card_map]

/-- Exact `Bin(|U| - 1, 1 / 2)` expectation formula on a finite tree `T` when `lam ≡ 2`. -/
theorem weighted_tree_expectation_eq_half {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (o : U)
    (lam : Sym2 U → ℝ) (hlam : ∀ e ∈ T.edgeFinset, lam e = 2) (φ : ℕ → ℝ) :
    (∑ g ∈ lazyHeights T o, treeEdgeProdWeight T lam g)⁻¹ *
        (∑ g ∈ lazyHeights T o,
          treeEdgeProdWeight T lam g * φ (componentCount (zeroEdgeSet T g) - 1)) =
      ∑ k ∈ Finset.range (Fintype.card U),
        (Nat.choose (Fintype.card U - 1) k : ℝ) *
          (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ ((Fintype.card U - 1) - k) * φ k := by
  have : Nonempty U := hT.connected.nonempty
  have hcard_edge : T.edgeFinset.card + 1 = Fintype.card U := hT.card_edgeFinset
  rw [weighted_tree_expectation_eq_poissonBinomial hT o lam
    (fun e he ↦ by rw [hlam e he]; norm_num) φ]
  have hpb := pbExp_const_eq_binomial (E := T.edgeFinset) (1 / 2 : ℝ) φ
  rw [pbExp, Fintype.card_coe,
    show T.edgeFinset.card + 1 = Fintype.card U from hcard_edge,
    show T.edgeFinset.card = Fintype.card U - 1 by omega] at hpb
  rw [← hpb, sum_powerset_edgeFinset_eq_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : (∏ e ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, (2 / (lam e + 2))) =
      ∏ _e ∈ S, (1 / 2 : ℝ) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change 2 / (lam e.1 + 2) = 1 / 2
    rw [hlam e.1 e.2]
    norm_num
  have h2 : (∏ e ∈ T.edgeFinset \ S.map ⟨Subtype.val, Subtype.val_injective⟩,
      (1 - 2 / (lam e + 2))) = ∏ _e ∈ Finset.univ \ S, (1 - (1 / 2 : ℝ)) := by
    rw [sdiff_map_subtype_val T.edgeFinset S, Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change 1 - 2 / (lam e.1 + 2) = 1 - 1 / 2
    rw [hlam e.1 e.2]
    norm_num
  rw [h1, h2, Finset.card_map]

/-- Exact `Bin(|U| - 1, 2 / 3)` expectation formula for the uniform lazy model on any finite
tree `T`. -/
theorem uniform_tree_expectation_eq_binomial {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree) (o : U) (φ : ℕ → ℝ) :
    ((lazyHeights T o).card : ℝ)⁻¹ *
        (∑ g ∈ lazyHeights T o, φ (componentCount (zeroEdgeSet T g) - 1)) =
      ∑ k ∈ Finset.range (Fintype.card U),
        (Nat.choose (Fintype.card U - 1) k : ℝ) *
          (2 / 3 : ℝ) ^ k * (1 - 2 / 3 : ℝ) ^ ((Fintype.card U - 1) - k) * φ k := by
  classical
  have : Nonempty U := hT.connected.nonempty
  have hcard_edge : T.edgeFinset.card + 1 = Fintype.card U := hT.card_edgeFinset
  have hw : ∀ g : U → ℤ, treeEdgeProdWeight T (fun _ ↦ 1) g = 1 := fun g ↦ by
    rw [treeEdgeProdWeight_def]
    exact Finset.prod_eq_one fun e _ ↦ by split_ifs <;> rfl
  have hwt := weighted_tree_expectation_eq_poissonBinomial hT o (fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) φ
  simp_rw [hw, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hwt
  rw [hwt]
  have hpb := pbExp_const_eq_binomial (E := T.edgeFinset) (2 / 3 : ℝ) φ
  rw [pbExp, Fintype.card_coe,
    show T.edgeFinset.card + 1 = Fintype.card U from hcard_edge,
    show T.edgeFinset.card = Fintype.card U - 1 by omega] at hpb
  rw [← hpb, sum_powerset_edgeFinset_eq_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : (∏ _e ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, ((2 : ℝ) / (1 + 2))) =
      ∏ _e ∈ S, (2 / 3 : ℝ) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun _ _ ↦ by norm_num
  have h2 : (∏ _e ∈ T.edgeFinset \ S.map ⟨Subtype.val, Subtype.val_injective⟩,
      (1 - (2 : ℝ) / (1 + 2))) = ∏ _e ∈ Finset.univ \ S, (1 - (2 / 3 : ℝ)) := by
    rw [sdiff_map_subtype_val T.edgeFinset S, Finset.prod_map]
    refine Finset.prod_congr rfl fun _ _ ↦ by norm_num
  rw [h1, h2, Finset.card_map]

end PoissonBinomialMonotonicity

end Papers.arxiv_2609_19728

end
