module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed Walks, Occupation Profiles, and Volume Growth on the Bethe Lattice

This module formalizes the combinatorial and metric structure of closed walks rooted at $0$ on
the Bethe lattice $\mathbb{T}_q$ (modeled as the canonical $(q + 1)$-regular tree
`SimpleGraph.regularTreeGraph (q + 1)` on `SimpleGraph.RegularTreeVertex (q + 1)` with root
`SimpleGraph.regularTreeRoot (q + 1)`), proving all results under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2605_00478.BetheVertex`, `Papers.arxiv_2605_00478.betheGraph`,
  `Papers.arxiv_2605_00478.betheRoot`: canonical Bethe lattice carriers on
  `SimpleGraph.regularTreeGraph (q + 1)`.
* `Papers.arxiv_2605_00478.ClosedWalk`, `Papers.arxiv_2605_00478.ClosedWalk.vert`,
  `Papers.arxiv_2605_00478.ClosedWalk.adj_vert`,
  `Papers.arxiv_2605_00478.ClosedWalk.vert_zero`,
  `Papers.arxiv_2605_00478.ClosedWalk.vert_last`: rooted closed walks $\Gamma_n(0, 0)$ of
  length $n$ and their indexed vertex sequences.
* `Papers.arxiv_2605_00478.card_closedWalk_le`: upper bound $|\Gamma_n(0, 0)| \le (q + 1)^n$.
* `Papers.arxiv_2605_00478.occupationNum`, `Papers.arxiv_2605_00478.visitedVertices`,
  `Papers.arxiv_2605_00478.sum_occupationNum`,
  `Papers.arxiv_2605_00478.occupationProfile`,
  `Papers.arxiv_2605_00478.sum_mul_occupationProfile`: vertex occupation numbers $\nu_\gamma(x)$
  and multiplicity profiles $m_k(\gamma)$ with $\sum_{k=1}^{n+1} k\,m_k(\gamma) = n + 1$.
* `Papers.arxiv_2605_00478.depth_parity_of_adj`,
  `Papers.arxiv_2605_00478.isEmpty_closedWalk_of_odd`,
  `Papers.arxiv_2605_00478.card_closedWalk_of_odd`: bipartite depth-parity flip along edges and
  vanishing of $\Gamma_n(0, 0)$ for odd $n$.
* `Papers.arxiv_2605_00478.card_closedWalk_zero`,
  `Papers.arxiv_2605_00478.closedWalk_zero_spec`,
  `Papers.arxiv_2605_00478.card_closedWalk_two`,
  `Papers.arxiv_2605_00478.closedWalk_two_spec`,
  `Papers.arxiv_2605_00478.closedWalkFourType1`,
  `Papers.arxiv_2605_00478.closedWalkFourType2`,
  `Papers.arxiv_2605_00478.closedWalkFourType3`,
  `Papers.arxiv_2605_00478.card_closedWalk_four`: exact classification and counts of closed
  walks of lengths $0, 2, 4$.
* `Papers.arxiv_2605_00478.betheSphere`, `Papers.arxiv_2605_00478.betheBall`,
  `Papers.arxiv_2605_00478.card_betheSphere`, `Papers.arxiv_2605_00478.card_betheBall`,
  `Papers.arxiv_2605_00478.tendsto_card_betheSphere_div_betheBall`: sphere and ball volumes
  and boundary-to-volume limit $(q - 1)/q$ as $R \to \infty$ for $q \ge 2$.

## Source correspondence
* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Section 2, walk and occupation definitions (lines 292–304) and walk bound (line 604):
    `ClosedWalk`, `ClosedWalk.vert`, `occupationNum`, `visitedVertices`, `occupationProfile`,
    `card_closedWalk_le`, `sum_occupationNum`.
  * Remark 2.3 (lines 438–460): `betheSphere`, `betheBall`, `card_betheSphere`, `card_betheBall`,
    `tendsto_card_betheSphere_div_betheBall`.
  * Lemma `\label{lem:odd-vanish}` (lines 666–679): `depth_parity_of_adj`,
    `isEmpty_closedWalk_of_odd`, `card_closedWalk_of_odd`.
  * Lemma `\label{lem:low-coefficients}` (lines 683–724): `card_closedWalk_zero`,
    `closedWalk_zero_spec`, `card_closedWalk_two`, `closedWalk_two_spec`,
    `closedWalkFourType1`, `closedWalkFourType2`, `closedWalkFourType3`, `card_closedWalk_four`.
  * Lemma `\label{lem:coefficient-structure}` (line 749): `sum_mul_occupationProfile`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open SimpleGraph Filter Topology

/-! ### Canonical Bethe lattice and closed walks -/

section ClosedWalkDefs

/-- Vertex type of the Bethe lattice $\mathbb{T}_q$, i.e. the canonical $(q + 1)$-regular tree. -/
abbrev BetheVertex (q : ℕ) : Type := SimpleGraph.RegularTreeVertex (q + 1)

/-- Graph structure of the Bethe lattice $\mathbb{T}_q$ as the $(q + 1)$-regular tree. -/
abbrev betheGraph (q : ℕ) : SimpleGraph (BetheVertex q) := SimpleGraph.regularTreeGraph (q + 1)

/-- Distinguished root vertex $0$ of the Bethe lattice $\mathbb{T}_q$. -/
abbrev betheRoot (q : ℕ) : BetheVertex q := SimpleGraph.regularTreeRoot (q + 1)

/-- The set $\Gamma_n(0, 0)$ of closed walks of length $n$ starting and ending at the root
`betheRoot q` in `regularTreeGraph (q + 1)`. -/
abbrev ClosedWalk (q n : ℕ) : Type :=
  {p : (SimpleGraph.regularTreeGraph (q + 1)).Walk (betheRoot q) (betheRoot q) // p.length = n}

/-- Extensionality for `ClosedWalk q n`: two closed walks are equal iff their underlying walks
coincide. -/
@[ext]
theorem ClosedWalk.ext {q n : ℕ} {γ₁ γ₂ : ClosedWalk q n} (h : γ₁.val = γ₂.val) : γ₁ = γ₂ :=
  Subtype.ext h

/-- Decidable equality on `ClosedWalk q n` inherited from `RegularTreeVertex (q + 1)`. -/
instance instDecidableEqClosedWalk (q n : ℕ) : DecidableEq (ClosedWalk q n) :=
  inferInstanceAs (DecidableEq
    {p : (SimpleGraph.regularTreeGraph (q + 1)).Walk (betheRoot q) (betheRoot q) // p.length = n})

/-- The $j$-th vertex $x_j$ visited along a closed walk $\gamma \in \Gamma_n(0, 0)$, for
$j \in \{0, \ldots, n\}$. -/
def ClosedWalk.vert {q n : ℕ} (γ : ClosedWalk q n) (j : Fin (n + 1)) :
    SimpleGraph.RegularTreeVertex (q + 1) :=
  γ.val.getVert j.val

/-- Definitional unfolding of `ClosedWalk.vert`. -/
theorem ClosedWalk.vert_def {q n : ℕ} (γ : ClosedWalk q n) (j : Fin (n + 1)) :
    γ.vert j = γ.val.getVert j.val := rfl

/-- The initial vertex $x_0$ of any closed walk $\gamma \in \Gamma_n(0, 0)$ is `betheRoot q`. -/
@[simp, grind =]
theorem ClosedWalk.vert_zero {q n : ℕ} (γ : ClosedWalk q n) : γ.vert 0 = betheRoot q :=
  γ.val.getVert_zero

/-- The final vertex $x_n$ of any closed walk $\gamma \in \Gamma_n(0, 0)$ is `betheRoot q`. -/
@[simp, grind =]
theorem ClosedWalk.vert_last {q n : ℕ} (γ : ClosedWalk q n) :
    γ.vert (Fin.last n) = betheRoot q := by
  rcases γ with ⟨p, hp⟩
  rw [ClosedWalk.vert, Fin.val_last]
  subst hp
  exact p.getVert_length

/-- Consecutive vertices $x_j$ and $x_{j+1}$ along $\gamma \in \Gamma_n(0, 0)$ are adjacent in
`regularTreeGraph (q + 1)`. -/
theorem ClosedWalk.adj_vert {q n : ℕ} (γ : ClosedWalk q n) (j : Fin n) :
    (SimpleGraph.regularTreeGraph (q + 1)).Adj (γ.vert j.castSucc) (γ.vert j.succ) := by
  have hj : j.val < γ.val.length := by
    rw [γ.property]
    exact j.isLt
  rw [ClosedWalk.vert, ClosedWalk.vert, Fin.val_castSucc, Fin.val_succ]
  exact γ.val.adj_getVert_succ hj

end ClosedWalkDefs

/-! ### Finiteness of fixed-length walks and upper bound `(q + 1)^n` -/

section WalkCounting

/-- Sigma type of all walks of length $n$ starting at a fixed vertex $u$ in $\mathbb{T}_q$. -/
abbrev WalkFrom (q : ℕ) (u : BetheVertex q) (n : ℕ) : Type :=
  Σ v : BetheVertex q, {p : (betheGraph q).Walk u v // p.length = n}

/-- Equivalence between length-$0$ walks starting at $u$ and `Unit`. -/
def walkFromZeroEquiv (q : ℕ) (u : BetheVertex q) : WalkFrom q u 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨u, ⟨Walk.nil, rfl⟩⟩
  left_inv := by
    rintro ⟨v, ⟨p, hp⟩⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  right_inv _ := rfl

/-- Decomposition of length-$(n + 1)$ walks from $u$ by their first step to a neighbor $w$. -/
def walkFromSuccEquiv (q n : ℕ) (u : BetheVertex q) :
    WalkFrom q u (n + 1) ≃
      Σ w : {w : BetheVertex q // (betheGraph q).Adj u w}, WalkFrom q w.1 n where
  toFun
    | ⟨v, ⟨p, hp⟩⟩ =>
      match p with
      | .nil => False.elim (by simp only [Walk.length_nil] at hp; omega)
      | Walk.cons hadj q' =>
        ⟨⟨_, hadj⟩, ⟨v, ⟨q', by simp only [Walk.length_cons] at hp; omega⟩⟩⟩
  invFun
    | ⟨⟨_, hadj⟩, ⟨v, ⟨q', hq'⟩⟩⟩ =>
      ⟨v, ⟨Walk.cons hadj q', by simp only [Walk.length_cons, hq']⟩⟩
  left_inv := by
    rintro ⟨v, ⟨p, hp⟩⟩
    cases p with
    | nil => simp only [Walk.length_nil] at hp; omega
    | cons hadj q' => rfl
  right_inv := by
    rintro ⟨⟨w, hadj⟩, ⟨v, ⟨q', hq'⟩⟩⟩
    rfl

/-- Equivalence between `SimpleGraph.regularTreeBranchNeighbors u` and adjacent vertices to `u`. -/
def adjVertexEquiv (q : ℕ) (u : BetheVertex q) :
    SimpleGraph.regularTreeBranchNeighbors u ≃
      {w : BetheVertex q // (betheGraph q).Adj u w} where
  toFun w := ⟨w.1, SimpleGraph.mem_regularTreeBranchNeighbors.mp w.2⟩
  invFun w := ⟨w.1, SimpleGraph.mem_regularTreeBranchNeighbors.mpr w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` structure on neighbors of `u` via `SimpleGraph.regularTreeBranchNeighbors`. -/
@[instance_reducible]
def adjVertexFintype (q : ℕ) (u : BetheVertex q) :
    Fintype {w : BetheVertex q // (betheGraph q).Adj u w} :=
  Fintype.ofEquiv (SimpleGraph.regularTreeBranchNeighbors u) (adjVertexEquiv q u)

/-- Inductive `Fintype` structure on walks of length $n$ starting at $u$. -/
@[instance_reducible]
def fintypeWalkFrom (q : ℕ) : (n : ℕ) → (u : BetheVertex q) → Fintype (WalkFrom q u n)
  | 0, u => Fintype.ofEquiv Unit (walkFromZeroEquiv q u).symm
  | n + 1, u => by
    let _ : Fintype {w : BetheVertex q // (betheGraph q).Adj u w} := adjVertexFintype q u
    let _ : ∀ w : {w : BetheVertex q // (betheGraph q).Adj u w}, Fintype (WalkFrom q w.1 n) :=
      fun w ↦ fintypeWalkFrom q n w.1
    exact Fintype.ofEquiv
      (Σ w : {w : BetheVertex q // (betheGraph q).Adj u w}, WalkFrom q w.1 n)
      (walkFromSuccEquiv q n u).symm

private lemma card_walkFrom (q : ℕ) :
    ∀ (n : ℕ) (u : BetheVertex q),
      @Fintype.card (WalkFrom q u n) (fintypeWalkFrom q n u) = (q + 1) ^ n
  | 0, u => by
    let _ : Fintype (WalkFrom q u 0) := fintypeWalkFrom q 0 u
    rw [Fintype.card_congr (walkFromZeroEquiv q u), Fintype.card_unit, pow_zero]
  | n + 1, u => by
    let _ : Fintype (WalkFrom q u (n + 1)) := fintypeWalkFrom q (n + 1) u
    let _ : Fintype {w : BetheVertex q // (betheGraph q).Adj u w} := adjVertexFintype q u
    let _ : ∀ w : {w : BetheVertex q // (betheGraph q).Adj u w}, Fintype (WalkFrom q w.1 n) :=
      fun w ↦ fintypeWalkFrom q n w.1
    rw [Fintype.card_congr (walkFromSuccEquiv q n u), Fintype.card_sigma]
    have hdeg : Fintype.card {w : BetheVertex q // (betheGraph q).Adj u w} = q + 1 := by
      rw [← Fintype.card_congr (adjVertexEquiv q u), Fintype.card_coe]
      exact SimpleGraph.card_regularTreeBranchNeighbors u
    simp only [card_walkFrom q n, Finset.sum_const, Finset.card_univ, hdeg, smul_eq_mul, pow_succ']

/-- `Fintype` instance on `ClosedWalk q n` induced from finite branching of `regularTreeGraph`. -/
instance instFintypeClosedWalk (q n : ℕ) : Fintype (ClosedWalk q n) := by
  let _ : Fintype (WalkFrom q (betheRoot q) n) := fintypeWalkFrom q n (betheRoot q)
  refine Fintype.ofEquiv
    {x : WalkFrom q (betheRoot q) n // x.1 = betheRoot q}
    { toFun := fun ⟨⟨v, ⟨p, hp⟩⟩, hv⟩ ↦ ⟨hv ▸ p, by cases hv; exact hp⟩
      invFun := fun γ ↦ ⟨⟨betheRoot q, γ⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨v, ⟨p, hp⟩⟩, hv⟩
        cases hv
        rfl
      right_inv := fun _ ↦ rfl }

/-- Upper bound $|\Gamma_n(0, 0)| \le (q + 1)^n$ on the number of closed walks of length $n$. -/
theorem card_closedWalk_le (q n : ℕ) : Fintype.card (ClosedWalk q n) ≤ (q + 1) ^ n := by
  let _ : Fintype (WalkFrom q (betheRoot q) n) := fintypeWalkFrom q n (betheRoot q)
  have hinj : Function.Injective (fun γ : ClosedWalk q n ↦ (⟨betheRoot q, γ⟩ : WalkFrom q _ n)) :=
    fun γ₁ γ₂ h ↦ by
      have hp : (⟨betheRoot q, γ₁⟩ : WalkFrom q (betheRoot q) n).2 =
          (⟨betheRoot q, γ₂⟩ : WalkFrom q (betheRoot q) n).2 := eq_of_heq (Sigma.mk.inj h).2
      exact hp
  calc
    Fintype.card (ClosedWalk q n) ≤ Fintype.card (WalkFrom q (betheRoot q) n) :=
      Fintype.card_le_of_injective _ hinj
    _ = (q + 1) ^ n := card_walkFrom q n (betheRoot q)

end WalkCounting

/-! ### Vertex occupation numbers and occupation profiles -/

section Occupation

/-- Occupation number $\nu_\gamma(x)$ counting visits of $\gamma \in \Gamma_n(0, 0)$ to $x$. -/
def occupationNum {q n : ℕ} (γ : ClosedWalk q n) (x : SimpleGraph.RegularTreeVertex (q + 1)) : ℕ :=
  γ.val.support.count x

/-- Definitional unfolding of `occupationNum`. -/
theorem occupationNum_def {q n : ℕ} (γ : ClosedWalk q n)
    (x : SimpleGraph.RegularTreeVertex (q + 1)) :
    occupationNum γ x = γ.val.support.count x := rfl

/-- The finite set of vertices visited by $\gamma \in \Gamma_n(0, 0)$. -/
def visitedVertices {q n : ℕ} (γ : ClosedWalk q n) :
    Finset (SimpleGraph.RegularTreeVertex (q + 1)) :=
  γ.val.support.toFinset

/-- Definitional unfolding of `visitedVertices`. -/
theorem visitedVertices_def {q n : ℕ} (γ : ClosedWalk q n) :
    visitedVertices γ = γ.val.support.toFinset := rfl

/-- Membership in `visitedVertices γ` is equivalent to membership in `γ.val.support`. -/
@[simp, grind =]
theorem mem_visitedVertices_iff {q n : ℕ} (γ : ClosedWalk q n)
    (x : SimpleGraph.RegularTreeVertex (q + 1)) :
    x ∈ visitedVertices γ ↔ x ∈ γ.val.support :=
  List.mem_toFinset

/-- The root `betheRoot q` is always visited by any closed walk $\gamma \in \Gamma_n(0, 0)$. -/
theorem betheRoot_mem_visitedVertices {q n : ℕ} (γ : ClosedWalk q n) :
    betheRoot q ∈ visitedVertices γ :=
  (mem_visitedVertices_iff γ _).mpr γ.val.start_mem_support

/-- A vertex has positive occupation number iff it belongs to `visitedVertices γ`. -/
theorem occupationNum_pos_iff_mem_visitedVertices {q n : ℕ} (γ : ClosedWalk q n)
    (x : SimpleGraph.RegularTreeVertex (q + 1)) :
    0 < occupationNum γ x ↔ x ∈ visitedVertices γ := by
  rw [occupationNum_def, mem_visitedVertices_iff, List.count_pos_iff]

/-- Any vertex outside `visitedVertices γ` has occupation number $0$. -/
theorem occupationNum_eq_zero_of_notMem {q n : ℕ} (γ : ClosedWalk q n)
    {x : SimpleGraph.RegularTreeVertex (q + 1)} (hx : x ∉ visitedVertices γ) :
    occupationNum γ x = 0 := by
  rw [occupationNum_def, List.count_eq_zero]
  rwa [mem_visitedVertices_iff] at hx

/-- Every vertex occupation number of $\gamma \in \Gamma_n(0, 0)$ is at most $n + 1$. -/
theorem occupationNum_le_succ {q n : ℕ} (γ : ClosedWalk q n)
    (x : SimpleGraph.RegularTreeVertex (q + 1)) :
    occupationNum γ x ≤ n + 1 := by
  calc
    occupationNum γ x ≤ γ.val.support.length := List.count_le_length
    _ = γ.val.length + 1 := γ.val.length_support
    _ = n + 1 := by rw [γ.property]

private lemma sum_toFinset_count {α : Type*} [DecidableEq α] (l : List α) :
    ∑ x ∈ l.toFinset, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ l
    · have hto : (a :: l).toFinset = l.toFinset := by
        ext x
        simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hxa ↦ hxa ▸ ha) id, Or.inr⟩
      rw [hto]
      have hcnt : ∑ x ∈ l.toFinset, (a :: l).count x =
          ∑ x ∈ l.toFinset, (l.count x + if a = x then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [List.count_cons, beq_iff_eq]
      rw [hcnt, Finset.sum_add_distrib, ih]
      have h1 : ∑ x ∈ l.toFinset, (if a = x then 1 else 0) = 1 := by
        simp [List.mem_toFinset.mpr ha]
      simp only [List.length_cons]
      omega
    · have hto : (a :: l).toFinset = insert a l.toFinset := List.toFinset_cons
      rw [hto, Finset.sum_insert (by simp [ha]), List.count_cons_self,
        List.count_eq_zero.mpr ha]
      have h0 : ∑ x ∈ l.toFinset, (a :: l).count x = ∑ x ∈ l.toFinset, l.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hax : a ≠ x := fun h ↦ ha (h ▸ List.mem_toFinset.mp hx)
        simp [hax]
      rw [h0, ih, List.length_cons]
      omega

/-- The sum of occupation numbers over `visitedVertices γ` equals $n + 1$. -/
theorem sum_occupationNum {q n : ℕ} (γ : ClosedWalk q n) :
    ∑ x ∈ visitedVertices γ, occupationNum γ x = n + 1 := by
  rw [visitedVertices_def]
  change ∑ x ∈ γ.val.support.toFinset, γ.val.support.count x = n + 1
  rw [sum_toFinset_count, γ.val.length_support, γ.property]

/-- The sum of occupation numbers over any finite set containing `visitedVertices γ` equals
$n + 1$. -/
theorem sum_occupationNum_of_subset {q n : ℕ} (γ : ClosedWalk q n)
    {S : Finset (SimpleGraph.RegularTreeVertex (q + 1))} (hS : visitedVertices γ ⊆ S) :
    ∑ x ∈ S, occupationNum γ x = n + 1 := by
  rw [← Finset.sum_subset hS (fun x _ hx ↦ occupationNum_eq_zero_of_notMem γ hx)]
  exact sum_occupationNum γ

/-- Occupation multiplicity $m_k(\gamma) = \#\{x \in \mathbb{T}_q : \nu_\gamma(x) = k\}$. -/
def occupationProfile {q n : ℕ} (γ : ClosedWalk q n) (k : ℕ) : ℕ :=
  ((visitedVertices γ).filter fun x ↦ occupationNum γ x = k).card

/-- Definitional unfolding of `occupationProfile`. -/
theorem occupationProfile_def {q n : ℕ} (γ : ClosedWalk q n) (k : ℕ) :
    occupationProfile γ k = ((visitedVertices γ).filter fun x ↦ occupationNum γ x = k).card :=
  rfl

/-- Partition identity $\sum_{k=1}^{n+1} k\,m_k(\gamma) = n + 1$ for any closed walk
$\gamma \in \Gamma_n(0, 0)$. -/
theorem sum_mul_occupationProfile {q n : ℕ} (γ : ClosedWalk q n) :
    ∑ k ∈ Finset.Icc 1 (n + 1), k * occupationProfile γ k = n + 1 := by
  have hmaps : Set.MapsTo (occupationNum γ) (visitedVertices γ) (Finset.Icc 1 (n + 1)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨(occupationNum_pos_iff_mem_visitedVertices γ x).mpr hx, occupationNum_le_succ γ x⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (g := occupationNum γ)
    (f := occupationNum γ) hmaps
  rw [sum_occupationNum γ] at hfib
  conv_rhs => rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ x ∈ (visitedVertices γ).filter (fun x ↦ occupationNum γ x = k),
      occupationNum γ x =
      ∑ _x ∈ (visitedVertices γ).filter (fun x ↦ occupationNum γ x = k), k :=
    Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
  rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm, occupationProfile_def]

end Occupation

/-! ### Bipartite depth parity and odd-length vanishing (`lem:odd-vanish`) -/

section OddVanishing

/-- Along every edge of `regularTreeGraph (q + 1)`, the depth parity flips. -/
theorem depth_parity_of_adj {q : ℕ} {u v : SimpleGraph.RegularTreeVertex (q + 1)}
    (h : (SimpleGraph.regularTreeGraph (q + 1)).Adj u v) :
    v.depth % 2 = (u.depth + 1) % 2 := by
  rcases SimpleGraph.regularTreeBranchGraph_adj.mp h with hpar | hpar
  · have hd := SimpleGraph.RegularTreeBranch.depth_of_parent_eq_some hpar
    omega
  · have hd := SimpleGraph.RegularTreeBranch.depth_of_parent_eq_some hpar
    omega

/-- Along any walk in `regularTreeGraph (q + 1)`, the endpoint depth parity shifts by the walk
length modulo $2$. -/
theorem depth_parity_of_walk {q : ℕ} {u v : SimpleGraph.RegularTreeVertex (q + 1)}
    (p : (SimpleGraph.regularTreeGraph (q + 1)).Walk u v) :
    v.depth % 2 = (u.depth + p.length) % 2 := by
  induction p with
  | nil => rfl
  | cons hadj q' ih =>
    have hstep := depth_parity_of_adj hadj
    simp only [Walk.length_cons]
    omega

/-- For every odd $n$, $\Gamma_n(0, 0)$ is empty. -/
theorem isEmpty_closedWalk_of_odd {q n : ℕ} (hn : Odd n) : IsEmpty (ClosedWalk q n) := by
  refine ⟨fun γ ↦ ?_⟩
  have hpar := depth_parity_of_walk γ.val
  rw [γ.property] at hpar
  obtain ⟨m, rfl⟩ := hn
  omega

/-- For every odd $n$, $|\Gamma_n(0, 0)| = 0$. -/
theorem card_closedWalk_of_odd {q n : ℕ} (hn : Odd n) : Fintype.card (ClosedWalk q n) = 0 := by
  have : IsEmpty (ClosedWalk q n) := isEmpty_closedWalk_of_odd hn
  exact Fintype.card_eq_zero

end OddVanishing

/-! ### Classification of closed walks of lengths 0, 2, and 4 (`lem:low-coefficients`) -/

section LowLengthWalks

/-- The trivial closed walk of length $0$ at `betheRoot q`. -/
def closedWalkZero (q : ℕ) : ClosedWalk q 0 := ⟨Walk.nil, rfl⟩

/-- There is a unique closed walk of length $0$: $|\Gamma_0(0, 0)| = 1$. -/
theorem card_closedWalk_zero (q : ℕ) : Fintype.card (ClosedWalk q 0) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨closedWalkZero q, fun γ ↦ ?_⟩
  rcases γ with ⟨p, hp⟩
  cases p with
  | nil => rfl
  | cons _ _ => simp only [Walk.length_cons] at hp; omega

/-- Every closed walk of length $0$ visits only `betheRoot q` with occupation number $1$. -/
theorem closedWalk_zero_spec (q : ℕ) (γ : ClosedWalk q 0) :
    visitedVertices γ = {betheRoot q} ∧ occupationNum γ (betheRoot q) = 1 := by
  have hγ : γ = closedWalkZero q := by
    rcases γ with ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  subst hγ
  exact ⟨rfl, rfl⟩

/-- Construct the closed walk $0 \to x \to 0$ of length $2$ from a neighbor $x \sim 0$. -/
def closedWalkTwoOfAdj {q : ℕ} (x : BetheVertex q)
    (hx : (betheGraph q).Adj (betheRoot q) x) : ClosedWalk q 2 :=
  ⟨Walk.cons hx (Walk.cons hx.symm Walk.nil), rfl⟩

private lemma closedWalkTwoOfAdj_inj {q : ℕ} {x y : BetheVertex q}
    (hx : (betheGraph q).Adj (betheRoot q) x) (hy : (betheGraph q).Adj (betheRoot q) y)
    (h : closedWalkTwoOfAdj x hx = closedWalkTwoOfAdj y hy) : x = y :=
  congrArg (fun γ : ClosedWalk q 2 ↦ γ.vert 1) h

private lemma closedWalk_two_decompose {q : ℕ} (γ : ClosedWalk q 2) :
    ∃ (x : BetheVertex q) (hx : (betheGraph q).Adj (betheRoot q) x),
      γ = closedWalkTwoOfAdj x hx := by
  rcases γ with ⟨p, hp⟩
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | @cons _ x _ hx p1 =>
    cases p1 with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
    | @cons _ z _ hz p2 =>
      cases p2 with
      | cons _ _ => simp only [Walk.length_cons] at hp; omega
      | nil => exact ⟨x, hx, rfl⟩

/-- Exact count of closed walks of length $2$: $|\Gamma_2(0, 0)| = q + 1$. -/
theorem card_closedWalk_two (q : ℕ) : Fintype.card (ClosedWalk q 2) = q + 1 := by
  let N := (betheGraph q).neighborFinset (betheRoot q)
  have huniv : (Finset.univ : Finset (ClosedWalk q 2)) =
      N.attach.image fun x ↦ closedWalkTwoOfAdj x.1 ((mem_neighborFinset ..).mp x.2) := by
    ext γ
    simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_attach, true_and, true_iff]
    obtain ⟨x, hx, rfl⟩ := closedWalk_two_decompose γ
    exact ⟨⟨x, (mem_neighborFinset ..).mpr hx⟩, rfl⟩
  rw [← Finset.card_univ, huniv, Finset.card_image_of_injective _ (fun a b h ↦
    Subtype.ext (closedWalkTwoOfAdj_inj _ _ h)), Finset.card_attach,
    (betheGraph q).card_neighborFinset_eq_degree, SimpleGraph.degree_regularTreeGraph]

private lemma ite_one_zero_of_eq {α : Type*} [DecidableEq α] {a b : α} (h : a = b) :
    (if a = b then 1 else 0) = 1 :=
  ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)

private lemma ite_one_zero_of_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (if a = b then 1 else 0) = 0 :=
  ite_eq_right_iff.mpr fun hab ↦ False.elim (h hab)

private lemma count_list3 {α : Type*} [DecidableEq α] (a b c x : α) :
    [a, b, c].count x =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

private lemma count_list5 {α : Type*} [DecidableEq α] (a b c d e x : α) :
    [a, b, c, d, e].count x =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) +
      (if c = x then 1 else 0) + (if d = x then 1 else 0) +
      (if e = x then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

/-- Structural characterization of every closed walk $\gamma \in \Gamma_2(0, 0)$: it traverses
$0 \to x \to 0$ for some neighbor $x \sim 0$ with $\nu_\gamma(0) = 2$ and $\nu_\gamma(x) = 1$. -/
theorem closedWalk_two_spec (q : ℕ) (γ : ClosedWalk q 2) :
    ∃ x, (SimpleGraph.regularTreeGraph (q + 1)).Adj (betheRoot q) x ∧
      visitedVertices γ = {betheRoot q, x} ∧
      occupationNum γ (betheRoot q) = 2 ∧
      occupationNum γ x = 1 := by
  obtain ⟨x, hx, rfl⟩ := closedWalk_two_decompose γ
  have hne : betheRoot q ≠ x := (betheGraph q).ne_of_adj hx
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · ext v
    dsimp only [visitedVertices, closedWalkTwoOfAdj, Walk.support]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · dsimp only [occupationNum, closedWalkTwoOfAdj, Walk.support]
    rw [count_list3, ite_one_zero_of_eq rfl, ite_one_zero_of_ne hne.symm]
  · dsimp only [occupationNum, closedWalkTwoOfAdj, Walk.support]
    rw [count_list3, ite_one_zero_of_ne hne, ite_one_zero_of_eq rfl]

/-- Depth-1 neighbor of `betheRoot q` along branch `j : Fin (q + 1)`. -/
def betheBranchVertex (q : ℕ) (j : Fin (q + 1)) : BetheVertex q :=
  SimpleGraph.RegularTreeBranch.branch j []

/-- Depth-2 vertex reached from `betheRoot q` via branch `j` and child `c`. -/
def betheChildVertex (q : ℕ) (j : Fin (q + 1)) (c : Fin q) : BetheVertex q :=
  SimpleGraph.RegularTreeBranch.branch j [c]

/-- Type-1 closed walk of length $4$: $0 \to x \to 0 \to x \to 0$ for $x \sim 0$. -/
def closedWalkFourType1OfAdj {q : ℕ} (x : BetheVertex q)
    (hx : (betheGraph q).Adj (betheRoot q) x) : ClosedWalk q 4 :=
  ⟨Walk.cons hx (Walk.cons hx.symm (Walk.cons hx (Walk.cons hx.symm Walk.nil))), rfl⟩

/-- Type-2 closed walk of length $4$: $0 \to x \to 0 \to y \to 0$ for $x, y \sim 0$. -/
def closedWalkFourType2OfAdj {q : ℕ} (x y : BetheVertex q)
    (hx : (betheGraph q).Adj (betheRoot q) x)
    (hy : (betheGraph q).Adj (betheRoot q) y) : ClosedWalk q 4 :=
  ⟨Walk.cons hx (Walk.cons hx.symm (Walk.cons hy (Walk.cons hy.symm Walk.nil))), rfl⟩

/-- Type-3 closed walk of length $4$: $0 \to x \to u \to x \to 0$ for $x \sim 0$ and $u \sim x$. -/
def closedWalkFourType3OfAdj {q : ℕ} (x u : BetheVertex q)
    (hx : (betheGraph q).Adj (betheRoot q) x)
    (hu : (betheGraph q).Adj x u) : ClosedWalk q 4 :=
  ⟨Walk.cons hx (Walk.cons hu (Walk.cons hu.symm (Walk.cons hx.symm Walk.nil))), rfl⟩

/-- Finset of Type-1 closed walks of length $4$ ($0 \to x \to 0 \to x \to 0$, $x \sim 0$). -/
def closedWalkFourType1 (q : ℕ) : Finset (ClosedWalk q 4) :=
  (Finset.univ : Finset (Fin (q + 1))).image fun j ↦
    closedWalkFourType1OfAdj (betheBranchVertex q j)
      (SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl))

/-- Finset of Type-2 closed walks of length $4$ ($0 \to x \to 0 \to y \to 0$, $x \sim 0$,
$y \sim 0$, $x \ne y$). -/
def closedWalkFourType2 (q : ℕ) : Finset (ClosedWalk q 4) :=
  ((Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter fun p ↦ p.1 ≠ p.2).image fun p ↦
    closedWalkFourType2OfAdj (betheBranchVertex q p.1) (betheBranchVertex q p.2)
      (SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl))
      (SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl))

/-- Finset of Type-3 closed walks of length $4$ ($0 \to x \to u \to x \to 0$, $x \sim 0$,
$u \sim x$, $u \ne 0$). -/
def closedWalkFourType3 (q : ℕ) : Finset (ClosedWalk q 4) :=
  (Finset.univ : Finset (Fin (q + 1) × Fin q)).image fun p ↦
    closedWalkFourType3OfAdj (betheBranchVertex q p.1) (betheChildVertex q p.1 p.2)
      (SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl))
      (SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl))

private lemma closedWalkFourType1_vert {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType1 q) :
    γ.vert 2 = betheRoot q ∧ γ.vert 1 = γ.vert 3 := by
  simp only [closedWalkFourType1, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨j, rfl⟩
  exact ⟨rfl, rfl⟩

private lemma closedWalkFourType2_vert {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType2 q) :
    γ.vert 2 = betheRoot q ∧ γ.vert 1 ≠ γ.vert 3 := by
  simp only [closedWalkFourType2, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨p, hp, rfl⟩
  exact ⟨rfl, fun h ↦ hp (SimpleGraph.RegularTreeBranch.branch.inj h).1⟩

private lemma closedWalkFourType3_vert {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType3 q) :
    γ.vert 2 ≠ betheRoot q := by
  simp only [closedWalkFourType3, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨p, rfl⟩
  intro h
  cases h

/-- Type-1 and Type-2 closed walks of length $4$ are disjoint. -/
theorem disjoint_closedWalkFourType1_type2 (q : ℕ) :
    Disjoint (closedWalkFourType1 q) (closedWalkFourType2 q) := by
  rw [Finset.disjoint_left]
  intro γ h1 h2
  exact (closedWalkFourType2_vert h2).2 (closedWalkFourType1_vert h1).2

/-- Type-1 and Type-3 closed walks of length $4$ are disjoint. -/
theorem disjoint_closedWalkFourType1_type3 (q : ℕ) :
    Disjoint (closedWalkFourType1 q) (closedWalkFourType3 q) := by
  rw [Finset.disjoint_left]
  intro γ h1 h3
  exact closedWalkFourType3_vert h3 (closedWalkFourType1_vert h1).1

/-- Type-2 and Type-3 closed walks of length $4$ are disjoint. -/
theorem disjoint_closedWalkFourType2_type3 (q : ℕ) :
    Disjoint (closedWalkFourType2 q) (closedWalkFourType3 q) := by
  rw [Finset.disjoint_left]
  intro γ h2 h3
  exact closedWalkFourType3_vert h3 (closedWalkFourType2_vert h2).1

private lemma closedWalk_four_decompose {q : ℕ} (γ : ClosedWalk q 4) :
    ∃ (x₁ x₂ x₃ : BetheVertex q) (h01 : (betheGraph q).Adj (betheRoot q) x₁)
      (h12 : (betheGraph q).Adj x₁ x₂) (h23 : (betheGraph q).Adj x₂ x₃)
      (h30 : (betheGraph q).Adj x₃ (betheRoot q)),
      γ.val = Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil))) := by
  rcases γ with ⟨p, hp⟩
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | @cons _ x₁ _ h01 p1 =>
    cases p1 with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
    | @cons _ x₂ _ h12 p2 =>
      cases p2 with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
      | @cons _ x₃ _ h23 p3 =>
        cases p3 with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at hp; omega
        | @cons _ z _ h30 p4 =>
          cases p4 with
          | cons _ _ => simp only [Walk.length_cons] at hp; omega
          | nil => exact ⟨x₁, x₂, x₃, h01, h12, h23, h30, rfl⟩

/-- Every closed walk of length $4$ belongs to Type 1, Type 2, or Type 3. -/
theorem union_closedWalkFourTypes (q : ℕ) :
    closedWalkFourType1 q ∪ closedWalkFourType2 q ∪ closedWalkFourType3 q = Finset.univ := by
  ext γ
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨x₁, x₂, x₃, h01, h12, h23, h30, hval⟩ := closedWalk_four_decompose γ
  have hx₁ : ∃ j₁ : Fin (q + 1), x₁ = betheBranchVertex q j₁ := by
    cases x₁ with
    | base => exact False.elim ((betheGraph q).ne_of_adj h01 rfl)
    | branch j₁ l₁ =>
      cases l₁ with
      | nil => exact ⟨j₁, rfl⟩
      | cons _ _ => simp [SimpleGraph.regularTreeGraph_succ] at h01
  have hx₃ : ∃ j₃ : Fin (q + 1), x₃ = betheBranchVertex q j₃ := by
    cases x₃ with
    | base => exact False.elim ((betheGraph q).ne_of_adj h30 rfl)
    | branch j₃ l₃ =>
      cases l₃ with
      | nil => exact ⟨j₃, rfl⟩
      | cons _ _ => simp [SimpleGraph.regularTreeGraph_succ] at h30
  obtain ⟨j₁, hj₁⟩ := hx₁
  obtain ⟨j₃, hj₃⟩ := hx₃
  subst hj₁
  subst hj₃
  simp only [Finset.mem_union]
  cases x₂ with
  | base =>
    left
    by_cases hj : j₁ = j₃
    · subst hj
      left
      simp only [closedWalkFourType1, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨j₁, ClosedWalk.ext hval.symm⟩
    · right
      simp only [closedWalkFourType2, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨(j₁, j₃), hj, ClosedWalk.ext hval.symm⟩
  | branch j₂ l₂ =>
    right
    cases l₂ with
    | nil =>
      have hpar := depth_parity_of_adj h12
      simp [betheBranchVertex] at hpar
    | cons c l₂' =>
      cases l₂' with
      | cons _ _ =>
        simp [betheBranchVertex, SimpleGraph.regularTreeGraph_succ] at h12
      | nil =>
        have hj₂₁ : j₂ = j₁ := by
          rcases SimpleGraph.regularTreeBranchGraph_adj.mp h12 with h1 | h1
          · exact (SimpleGraph.RegularTreeBranch.branch.inj (Option.some.inj h1)).1
          · cases h1
        have hj₂₃ : j₂ = j₃ := by
          rcases SimpleGraph.regularTreeBranchGraph_adj.mp h23 with h2 | h2
          · cases h2
          · exact (SimpleGraph.RegularTreeBranch.branch.inj (Option.some.inj h2)).1
        subst hj₂₁
        subst hj₂₃
        simp only [closedWalkFourType3, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨(j₂, c), ClosedWalk.ext hval.symm⟩

/-- Cardinality of Type-1 closed walks of length $4$: $|\Gamma_{4,1}| = q + 1$. -/
theorem card_closedWalkFourType1 (q : ℕ) : (closedWalkFourType1 q).card = q + 1 := by
  rw [closedWalkFourType1, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
    have h1 := congrArg (fun γ : ClosedWalk q 4 ↦ γ.vert 1) h
    simp only [ClosedWalk.vert, closedWalkFourType1OfAdj, betheBranchVertex] at h1
    exact (SimpleGraph.RegularTreeBranch.branch.inj h1).1), Finset.card_fin]

/-- Cardinality of Type-2 closed walks of length $4$: $|\Gamma_{4,2}| = (q + 1) q$. -/
theorem card_closedWalkFourType2 (q : ℕ) : (closedWalkFourType2 q).card = (q + 1) * q := by
  rw [closedWalkFourType2, Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
    have h1 := congrArg (fun γ : ClosedWalk q 4 ↦ γ.vert 1) h
    have h3 := congrArg (fun γ : ClosedWalk q 4 ↦ γ.vert 3) h
    simp only [ClosedWalk.vert, closedWalkFourType2OfAdj, betheBranchVertex] at h1 h3
    exact Prod.ext (SimpleGraph.RegularTreeBranch.branch.inj h1).1
      (SimpleGraph.RegularTreeBranch.branch.inj h3).1)]
  let U := (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1)))
  let D := U.filter fun p ↦ p.1 = p.2
  have heq : (U.filter fun p ↦ p.1 ≠ p.2) = U \ D := by
    ext p
    simp [U, D]
  have hsub : D ⊆ U := Finset.filter_subset _ U
  have hdiag : D.card = q + 1 := by
    calc
      D.card = (Finset.univ : Finset (Fin (q + 1))).card :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ by
            have ha2 : a.1 = a.2 := (Finset.mem_filter.mp ha).2
            have hb2 : b.1 = b.2 := (Finset.mem_filter.mp hb).2
            exact Prod.ext hab (ha2.symm.trans (hab.trans hb2)))
          (fun j _ ↦ ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      _ = q + 1 := Finset.card_fin (q + 1)
  have hU : U.card = (q + 1) * (q + 1) := by
    simp [U, Fintype.card_prod]
  change (U.filter fun p ↦ p.1 ≠ p.2).card = (q + 1) * q
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hU, hdiag]
  have hmul : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
  omega

/-- Cardinality of Type-3 closed walks of length $4$: $|\Gamma_{4,3}| = (q + 1) q$. -/
theorem card_closedWalkFourType3 (q : ℕ) : (closedWalkFourType3 q).card = (q + 1) * q := by
  rw [closedWalkFourType3, Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
    have h2 := congrArg (fun γ : ClosedWalk q 4 ↦ γ.vert 2) h
    simp only [ClosedWalk.vert, closedWalkFourType3OfAdj, betheChildVertex] at h2
    have hinj := SimpleGraph.RegularTreeBranch.branch.inj h2
    exact Prod.ext hinj.1 (List.cons.inj hinj.2).1),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Total count of closed walks of length $4$: $|\Gamma_4(0, 0)| = (q + 1) + 2(q + 1)q$. -/
theorem card_closedWalk_four (q : ℕ) :
    Fintype.card (ClosedWalk q 4) = (q + 1) + 2 * ((q + 1) * q) := by
  have hdisj123 : Disjoint (closedWalkFourType1 q ∪ closedWalkFourType2 q)
      (closedWalkFourType3 q) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_closedWalkFourType1_type3 q, disjoint_closedWalkFourType2_type3 q⟩
  rw [← Finset.card_univ, ← union_closedWalkFourTypes q,
    Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint (disjoint_closedWalkFourType1_type2 q),
    card_closedWalkFourType1, card_closedWalkFourType2, card_closedWalkFourType3]
  omega

/-- Occupation structure of Type-1 closed walks of length $4$: $0 \to x \to 0 \to x \to 0$ with
$\nu_\gamma(0) = 3$ and $\nu_\gamma(x) = 2$. -/
theorem mem_closedWalkFourType1_spec {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType1 q) :
    ∃ x, (SimpleGraph.regularTreeGraph (q + 1)).Adj (betheRoot q) x ∧
      visitedVertices γ = {betheRoot q, x} ∧
      occupationNum γ (betheRoot q) = 3 ∧
      occupationNum γ x = 2 := by
  simp only [closedWalkFourType1, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨j, rfl⟩
  have h0x : betheRoot q ≠ betheBranchVertex q j := fun h ↦ by cases h
  refine ⟨betheBranchVertex q j,
    SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl), ?_, ?_, ?_⟩
  · ext v
    dsimp only [visitedVertices, closedWalkFourType1OfAdj, Walk.support]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · dsimp only [occupationNum, closedWalkFourType1OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_eq rfl, ite_one_zero_of_ne h0x.symm]
  · dsimp only [occupationNum, closedWalkFourType1OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_ne h0x, ite_one_zero_of_eq rfl]

/-- Occupation structure of Type-2 closed walks of length $4$: $0 \to x \to 0 \to y \to 0$ with
$x \ne y$, $\nu_\gamma(0) = 3$, and $\nu_\gamma(x) = \nu_\gamma(y) = 1$. -/
theorem mem_closedWalkFourType2_spec {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType2 q) :
    ∃ x y, (SimpleGraph.regularTreeGraph (q + 1)).Adj (betheRoot q) x ∧
      (SimpleGraph.regularTreeGraph (q + 1)).Adj (betheRoot q) y ∧
      x ≠ y ∧
      visitedVertices γ = {betheRoot q, x, y} ∧
      occupationNum γ (betheRoot q) = 3 ∧
      occupationNum γ x = 1 ∧
      occupationNum γ y = 1 := by
  simp only [closedWalkFourType2, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨⟨j₁, j₂⟩, hj, rfl⟩
  have hne_xy : betheBranchVertex q j₁ ≠ betheBranchVertex q j₂ :=
    fun h ↦ hj (SimpleGraph.RegularTreeBranch.branch.inj h).1
  have h0x : betheRoot q ≠ betheBranchVertex q j₁ := fun h ↦ by cases h
  have h0y : betheRoot q ≠ betheBranchVertex q j₂ := fun h ↦ by cases h
  refine ⟨betheBranchVertex q j₁, betheBranchVertex q j₂,
    SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl),
    SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl),
    hne_xy, ?_, ?_, ?_, ?_⟩
  · ext v
    dsimp only [visitedVertices, closedWalkFourType2OfAdj, Walk.support]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · dsimp only [occupationNum, closedWalkFourType2OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_eq rfl, ite_one_zero_of_ne h0x.symm,
      ite_one_zero_of_ne h0y.symm]
  · dsimp only [occupationNum, closedWalkFourType2OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_ne h0x, ite_one_zero_of_eq rfl,
      ite_one_zero_of_ne hne_xy.symm]
  · dsimp only [occupationNum, closedWalkFourType2OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_ne h0y, ite_one_zero_of_ne hne_xy,
      ite_one_zero_of_eq rfl]

/-- Occupation structure of Type-3 closed walks of length $4$: $0 \to x \to u \to x \to 0$ with
$u \sim x$, $u \ne 0$, $\nu_\gamma(0) = \nu_\gamma(x) = 2$, and $\nu_\gamma(u) = 1$. -/
theorem mem_closedWalkFourType3_spec {q : ℕ} {γ : ClosedWalk q 4}
    (hγ : γ ∈ closedWalkFourType3 q) :
    ∃ x u, (SimpleGraph.regularTreeGraph (q + 1)).Adj (betheRoot q) x ∧
      (SimpleGraph.regularTreeGraph (q + 1)).Adj x u ∧
      u ≠ betheRoot q ∧
      visitedVertices γ = {betheRoot q, x, u} ∧
      occupationNum γ (betheRoot q) = 2 ∧
      occupationNum γ x = 2 ∧
      occupationNum γ u = 1 := by
  simp only [closedWalkFourType3, Finset.mem_image, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨⟨j, c⟩, rfl⟩
  have hu0 : betheChildVertex q j c ≠ betheRoot q := fun h ↦ by cases h
  have h0x : betheRoot q ≠ betheBranchVertex q j := fun h ↦ by cases h
  have hxu : betheBranchVertex q j ≠ betheChildVertex q j c := fun h ↦ by cases h
  refine ⟨betheBranchVertex q j, betheChildVertex q j c,
    SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl),
    SimpleGraph.regularTreeBranchGraph_adj.mpr (Or.inl rfl),
    hu0, ?_, ?_, ?_, ?_⟩
  · ext v
    dsimp only [visitedVertices, closedWalkFourType3OfAdj, Walk.support]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · dsimp only [occupationNum, closedWalkFourType3OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_eq rfl, ite_one_zero_of_ne h0x.symm,
      ite_one_zero_of_ne hu0]
  · dsimp only [occupationNum, closedWalkFourType3OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_ne h0x, ite_one_zero_of_eq rfl,
      ite_one_zero_of_ne hxu.symm]
  · dsimp only [occupationNum, closedWalkFourType3OfAdj, Walk.support]
    rw [count_list5, ite_one_zero_of_ne hu0.symm, ite_one_zero_of_ne hxu,
      ite_one_zero_of_eq rfl]

end LowLengthWalks

/-! ### Sphere and ball volume growth on $\mathbb{T}_q$ (`Remark 2.3`) -/

section VolumeGrowth

/-- Sphere $S_R = \{x \in \mathbb{T}_q : d(x, 0) = R\}$ of radius $R$ around `betheRoot q`. -/
abbrev betheSphere (q R : ℕ) : Type :=
  {x : BetheVertex q // (betheGraph q).dist x (betheRoot q) = R}

/-- Closed ball $\Lambda_R = \{x \in \mathbb{T}_q : d(x, 0) \le R\}$ of radius $R$ around
`betheRoot q`. -/
abbrev betheBall (q R : ℕ) : Type :=
  {x : BetheVertex q // (betheGraph q).dist x (betheRoot q) ≤ R}

private def betheDepth (q : ℕ) : BetheVertex q → ℕ :=
  SimpleGraph.RegularTreeBranch.depth

private lemma dist_root_eq_betheDepth (q : ℕ) (x : BetheVertex q) :
    (betheGraph q).dist x (betheRoot q) = betheDepth q x := by
  rw [(betheGraph q).dist_comm]
  exact SimpleGraph.dist_base_regularTreeBranchGraph_eq_depth x

/-- Characterization of `SimpleGraph.treeClosedBall` in terms of distance to `betheRoot q`. -/
theorem mem_treeClosedBall_iff_dist_root (q R : ℕ) (x : SimpleGraph.RegularTreeBranch q) :
    x ∈ SimpleGraph.treeClosedBall q SimpleGraph.RegularTreeBranch.base R ↔
      (betheGraph q).dist x (betheRoot q) ≤ R := by
  have h := SimpleGraph.mem_treeClosedBall_iff (k := q)
    (u := SimpleGraph.RegularTreeBranch.base) (R := R) (v := x)
  rw [(SimpleGraph.regularTreeBranchGraph q).dist_comm] at h
  exact h

/-- `Fintype` instance on `betheBall q R` via `SimpleGraph.treeClosedBall`. -/
instance instFintypeBetheBall (q R : ℕ) : Fintype (betheBall q R) :=
  Fintype.ofEquiv (SimpleGraph.treeClosedBall q SimpleGraph.RegularTreeBranch.base R)
    { toFun := fun x ↦ ⟨x.1, (mem_treeClosedBall_iff_dist_root q R x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_treeClosedBall_iff_dist_root q R x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Fintype` instance on `betheSphere q R` via `SimpleGraph.treeClosedBall`. -/
noncomputable instance instFintypeBetheSphere (q R : ℕ) : Fintype (betheSphere q R) :=
  Fintype.ofEquiv
    ((SimpleGraph.treeClosedBall q SimpleGraph.RegularTreeBranch.base R).filter fun x ↦
      (betheGraph q).dist x (betheRoot q) = R)
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr
        ⟨(mem_treeClosedBall_iff_dist_root q R x.1).mpr (le_of_eq x.2), x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def betheSphereSuccEquiv (q r : ℕ) :
    betheSphere q (r + 1) ≃ Fin (q + 1) × (Fin r → Fin q) where
  toFun := fun ⟨x, hx⟩ ↦
    have hdepth : betheDepth q x = r + 1 := (dist_root_eq_betheDepth q x).symm.trans hx
    match x, hdepth with
    | .base, hdepth => False.elim (by simp [betheDepth] at hdepth)
    | .branch j l, hdepth =>
      have hl : l.length = r := by
        simp only [betheDepth, SimpleGraph.RegularTreeBranch.depth_branch] at hdepth
        omega
      (j, fun i ↦ l[i.val]'(by omega))
  invFun := fun (j, f) ↦
    ⟨SimpleGraph.RegularTreeBranch.branch j (List.ofFn f), by
      change (SimpleGraph.regularTreeBranchGraph q).dist
        (SimpleGraph.RegularTreeBranch.branch j (List.ofFn f))
        SimpleGraph.RegularTreeBranch.base = r + 1
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_base_regularTreeBranchGraph_eq_depth,
        SimpleGraph.RegularTreeBranch.depth_branch, List.length_ofFn]⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hdepth : betheDepth q x = r + 1 := (dist_root_eq_betheDepth q x).symm.trans hx
    cases x with
    | base => simp [betheDepth] at hdepth
    | branch j l =>
      dsimp only
      apply Subtype.ext
      simp only [betheDepth, SimpleGraph.RegularTreeBranch.depth_branch] at hdepth
      refine congrArg (SimpleGraph.RegularTreeBranch.branch j) ?_
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp
  right_inv := by
    rintro ⟨j, f⟩
    ext <;> simp

/-- Sphere cardinality $|S_R| = (q + 1) q^{R - 1}$ for every $R \ge 1$. -/
theorem card_betheSphere (q R : ℕ) (hR : 1 ≤ R) :
    Fintype.card (betheSphere q R) = (q + 1) * q ^ (R - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [Fintype.card_congr (betheSphereSuccEquiv q r), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp

/-- Ball cardinality $|\Lambda_R| = 1 + \sum_{r=1}^R (q + 1) q^{r - 1}$. -/
theorem card_betheBall (q R : ℕ) :
    Fintype.card (betheBall q R) = 1 + ∑ r ∈ Finset.Icc 1 R, (q + 1) * q ^ (r - 1) := by
  have hmaps : Set.MapsTo (fun x : betheBall q R ↦
      (betheGraph q).dist x.1 (betheRoot q))
      (Finset.univ : Finset (betheBall q R)) (Finset.Icc 0 R) := by
    intro x _
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, x.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : betheBall q R ↦
      (betheGraph q).dist x.1 (betheRoot q)) hmaps
  have hIcc : Finset.Icc 0 R = insert 0 (Finset.Icc 1 R) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)] at hfib
  have h0 : ((Finset.univ : Finset (betheBall q R)).filter fun x ↦
      (betheGraph q).dist x.1 (betheRoot q) = 0).card = 1 := by
    refine Finset.card_eq_one.mpr
      ⟨⟨betheRoot q, by rw [SimpleGraph.dist_self]; exact Nat.zero_le R⟩, ?_⟩
    ext y
    rcases y with ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hdist ↦ Subtype.ext ?_, fun hy ↦ ?_⟩
    · rw [dist_root_eq_betheDepth] at hdist
      cases x with
      | base => rfl
      | branch _ _ => simp [betheDepth] at hdist
    · cases hy
      exact SimpleGraph.dist_self
  have hr : ∀ r ∈ Finset.Icc 1 R,
      ((Finset.univ : Finset (betheBall q R)).filter fun x ↦
        (betheGraph q).dist x.1 (betheRoot q) = r).card =
        (q + 1) * q ^ (r - 1) := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    rw [← card_betheSphere q r hr1, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (x : betheBall q R) (hx : x ∈ (Finset.univ : Finset (betheBall q R)).filter fun x ↦
        (betheGraph q).dist x.1 (betheRoot q) = r) ↦
        (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : betheSphere q r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (congrArg (Subtype.val : betheSphere q r → BetheVertex q) h))
      (fun y _ ↦ ⟨⟨y.1, le_of_eq_of_le y.2 (Finset.mem_Icc.mp hr_mem).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
  rw [← Finset.card_univ, hfib, h0, Finset.sum_congr rfl hr]

private lemma card_betheBall_real_eq (q R : ℕ) (hq : 2 ≤ q) :
    (Fintype.card (betheBall q R) : ℝ) =
      1 + ((q : ℝ) + 1) / ((q : ℝ) - 1) * ((q : ℝ) ^ R - 1) := by
  have hq_sub : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hgeom : (∑ r ∈ Finset.Icc 1 R, ((q : ℝ) + 1) * (q : ℝ) ^ (r - 1)) * ((q : ℝ) - 1) =
      ((q : ℝ) + 1) * ((q : ℝ) ^ R - 1) := by
    induction R with
    | zero => simp
    | succ R ih =>
      have hIcc : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [card_betheBall]
  push_cast
  have hsum : ∑ r ∈ Finset.Icc 1 R, ((q : ℝ) + 1) * (q : ℝ) ^ (r - 1) =
      ((q : ℝ) + 1) / ((q : ℝ) - 1) * ((q : ℝ) ^ R - 1) := by
    rw [div_mul_eq_mul_div, eq_div_iff hq_sub]
    exact hgeom
  linarith

/-- Boundary-to-volume ratio limit $\lim_{R \to \infty} |S_R| / |\Lambda_R| = (q - 1) / q$ for
every branching number $q \ge 2$ (`Remark 2.3`). -/
theorem tendsto_card_betheSphere_div_betheBall (q : ℕ) (hq : 2 ≤ q) :
    Filter.Tendsto
      (fun R ↦ (Fintype.card (betheSphere q R) : ℝ) / Fintype.card (betheBall q R))
      Filter.atTop (nhds (((q : ℝ) - 1) / (q : ℝ))) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_sub_ne : (q : ℝ) - 1 ≠ 0 := hq_sub_pos.ne'
  have hq_add_ne : (q : ℝ) + 1 ≠ 0 := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq_pos.le
  have hr_lt_one : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow : Tendsto (fun R : ℕ ↦ ((q : ℝ)⁻¹) ^ R) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  let c : ℝ := ((q : ℝ) + 1) / ((q : ℝ) - 1)
  have hc_ne : c ≠ 0 := div_ne_zero hq_add_ne hq_sub_ne
  have hden : Tendsto (fun R : ℕ ↦ (1 - c) * ((q : ℝ)⁻¹) ^ R + c) atTop (nhds c) := by
    simpa using ((tendsto_const_nhds.mul hpow).add tendsto_const_nhds)
  have hlim : Tendsto
      (fun R : ℕ ↦ (((q : ℝ) + 1) / (q : ℝ)) / ((1 - c) * ((q : ℝ)⁻¹) ^ R + c))
      atTop (nhds (((q : ℝ) - 1) / (q : ℝ))) := by
    have hdiv := (tendsto_const_nhds (x := ((q : ℝ) + 1) / (q : ℝ))).div hden hc_ne
    have hval : (((q : ℝ) + 1) / (q : ℝ)) / c = ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp only [c]
      field_simp
    rwa [hval] at hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hqR_ne : (q : ℝ) ^ R ≠ 0 := pow_ne_zero R hq_ne
  rw [card_betheSphere q R hR, card_betheBall_real_eq q R hq]
  have hpow_sub : ((q : ℝ) ^ (R - 1)) = (q : ℝ) ^ R * (q : ℝ)⁻¹ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hR
    simp [pow_succ, mul_assoc, mul_inv_cancel₀ hq_ne]
  push_cast
  rw [hpow_sub]
  dsimp only [c]
  have hinv_pow : ((q : ℝ)⁻¹) ^ R = ((q : ℝ) ^ R)⁻¹ := inv_pow (q : ℝ) R
  rw [hinv_pow]
  field_simp
  ring

end VolumeGrowth

end Papers.arxiv_2605_00478
