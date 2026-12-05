module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2603_08502.Defs
public import Papers.arxiv_2603_08502.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pseudo-Gorenstein$^{*}$ Cameron--Walker Graphs

This module formalizes Section 4 (`Pseudo-Gorenstein$^{*}$ Cameron--Walker Graphs`) of
Takayuki Hibi, Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"*
(`arXiv:2603.08502v1`).

A connected Cameron--Walker graph that is neither a star nor a star triangle is constructed from
a connected bipartite core on $X \sqcup Y$ ($X, Y \neq \emptyset$) by attaching $f(x) \ge 1$
pendant leaf edges to each vertex $x \in X$ and $t(y) \ge 0$ pendant triangles to each vertex
$y \in Y$. Setting
$$F := \sum_{x \in X} f(x), \qquad T := \sum_{y \in Y} t(y), \qquad
  m_0 := |\{\, y \in Y : t(y) = 0 \,\}|,$$
we prove under standard Lean axioms that:
1. The independence number is $\alpha(G) = F + T + m_0$.
2. The independence polynomial satisfies $P_G(-1) = (-1)^{|X| + T} \in \{\pm 1\}$, so
   $\mathfrak{a}(G) = 0$.
3. $G$ is pseudo-Gorenstein$^{*}$ if and only if $|X| + F + m_0$ is even.

We also instantiate the construction on concrete $K_{2,2}$-core Cameron--Walker graphs realizing
both the pseudo-Gorenstein$^{*}$ and non-pseudo-Gorenstein$^{*}$ parities.

## Main declarations

- **Construction and parameters**: `CameronWalkerVertex`, `cameronWalkerGraph`,
  `cameronWalkerGraph_def`, `decidableRel_cameronWalkerGraph`, `cameronWalkerGraph_adj_*`,
  `cwLeafCount`, `cwTriangleCount`, `cwZeroTriangleCount`, `cameronWalkerGraph_connected`.
- **Independence number**: `cameronWalkerGraph_indepNum`.
- **Independence polynomial and $\mathfrak{a}$-invariant**:
  `cameronWalkerGraph_independencePolynomial`, `cameronWalkerGraph_eval_neg_one`,
  `cameronWalkerGraph_aInvariant`.
- **Pseudo-Gorenstein$^{*}$ characterization**: `cameronWalkerGraph_isPseudoGorensteinStar_iff`.
- **Concrete witnesses**: `cwCoreK22`, `cwLeafEven`, `cwLeafOdd`, `cwTriEx`,
  `isPseudoGorensteinStar_cwWitnessEven`, `not_isPseudoGorensteinStar_cwWitnessOdd`,
  `aInvariant_cwWitnessEven_eq_zero`, `aInvariant_cwWitnessOdd_eq_zero`.

## Source correspondence

Corresponds to Section 4 (`Pseudo-Gorenstein$^{*}$ Cameron--Walker Graphs`, lines 567–659) of
`main_paper1.tex`:
- `\label{not:CW}`: `CameronWalkerVertex`, `cameronWalkerGraph`, `cwLeafCount`,
  `cwTriangleCount`, `cwZeroTriangleCount`.
- `\label{rem:CW_indep_number}`: `cameronWalkerGraph_indepNum`.
- `\label{thm:CW_a}`: `cameronWalkerGraph_independencePolynomial`,
  `cameronWalkerGraph_eval_neg_one`, `cameronWalkerGraph_aInvariant`.
- `\label{thm:CW_eval_minus_one}`: `cameronWalkerGraph_isPseudoGorensteinStar_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Cameron--Walker Graph Construction and Parameters -/

section Construction

/-- Vertex type of a Cameron--Walker graph built from a bipartite core on `X ⊕ Y` by attaching
`f x` pendant leaves to each `x : X` and `t y` pendant triangles to each `y : Y`. -/
abbrev CameronWalkerVertex (X Y : Type*) (f : X → ℕ) (t : Y → ℕ) : Type _ :=
  (X ⊕ Y) ⊕ ((x : X) × Fin (f x)) ⊕ ((y : Y) × Fin (t y) × Bool)

/-- The Cameron--Walker graph on `CameronWalkerVertex X Y f t` obtained from a bipartite core
`core` on `X ⊕ Y` by attaching `f x` pendant leaves to each `x : X` and `t y` pendant triangles
(each sharing `Sum.inl (Sum.inr y)`) to each `y : Y`. -/
@[expose] def cameronWalkerGraph {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) : SimpleGraph (CameronWalkerVertex X Y f t) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => core.Adj a b
    | Sum.inl (Sum.inl x), Sum.inr (Sum.inl ⟨x', _⟩) => x = x'
    | Sum.inr (Sum.inl ⟨x', _⟩), Sum.inl (Sum.inl x) => x = x'
    | Sum.inl (Sum.inr y), Sum.inr (Sum.inr ⟨y', _, _⟩) => y = y'
    | Sum.inr (Sum.inr ⟨y', _, _⟩), Sum.inl (Sum.inr y) => y = y'
    | Sum.inr (Sum.inr ⟨y, k, b⟩), Sum.inr (Sum.inr ⟨y', k', b'⟩) =>
        y = y' ∧ (k : ℕ) = (k' : ℕ) ∧ b ≠ b'
    | _, _ => False
  symm := ⟨by
    intro u v h
    rcases u with (x | y) | ⟨x, i⟩ | ⟨y, k, b⟩ <;>
      rcases v with (x' | y') | ⟨x', i'⟩ | ⟨y', k', b'⟩ <;>
      first | exact h | exact core.symm.symm _ _ h | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases u with (x | y) | ⟨x, i⟩ | ⟨y, k, b⟩ <;>
      first | exact core.loopless.irrefl _ h | exact h | exact h.2.2 rfl⟩

/-- Definitional unfolding of `cameronWalkerGraph`. -/
lemma cameronWalkerGraph_def {X Y : Type*} (core : SimpleGraph (X ⊕ Y)) (f : X → ℕ) (t : Y → ℕ) :
    cameronWalkerGraph core f t =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl a, Sum.inl b => core.Adj a b
          | Sum.inl (Sum.inl x), Sum.inr (Sum.inl ⟨x', _⟩) => x = x'
          | Sum.inr (Sum.inl ⟨x', _⟩), Sum.inl (Sum.inl x) => x = x'
          | Sum.inl (Sum.inr y), Sum.inr (Sum.inr ⟨y', _, _⟩) => y = y'
          | Sum.inr (Sum.inr ⟨y', _, _⟩), Sum.inl (Sum.inr y) => y = y'
          | Sum.inr (Sum.inr ⟨y, k, b⟩), Sum.inr (Sum.inr ⟨y', k', b'⟩) =>
              y = y' ∧ (k : ℕ) = (k' : ℕ) ∧ b ≠ b'
          | _, _ => False
        symm := (cameronWalkerGraph core f t).symm
        loopless := (cameronWalkerGraph core f t).loopless } := rfl

/-- Decidability of adjacency in `cameronWalkerGraph` when `core.Adj` and vertex equality on `X`
and `Y` are decidable. -/
instance decidableRel_cameronWalkerGraph {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (core : SimpleGraph (X ⊕ Y)) [DecidableRel core.Adj] (f : X → ℕ) (t : Y → ℕ) :
    DecidableRel (cameronWalkerGraph core f t).Adj
  | Sum.inl a, Sum.inl b => ‹DecidableRel core.Adj› a b
  | Sum.inl (Sum.inl x), Sum.inr (Sum.inl ⟨x', _⟩) => inferInstanceAs (Decidable (x = x'))
  | Sum.inr (Sum.inl ⟨x', _⟩), Sum.inl (Sum.inl x) => inferInstanceAs (Decidable (x = x'))
  | Sum.inl (Sum.inr y), Sum.inr (Sum.inr ⟨y', _, _⟩) => inferInstanceAs (Decidable (y = y'))
  | Sum.inr (Sum.inr ⟨y', _, _⟩), Sum.inl (Sum.inr y) => inferInstanceAs (Decidable (y = y'))
  | Sum.inr (Sum.inr ⟨y, k, b⟩), Sum.inr (Sum.inr ⟨y', k', b'⟩) =>
      inferInstanceAs (Decidable (y = y' ∧ (k : ℕ) = (k' : ℕ) ∧ b ≠ b'))
  | Sum.inl (Sum.inr _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inl _), Sum.inl (Sum.inr _) => isFalse id
  | Sum.inl (Sum.inl _), Sum.inr (Sum.inr _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inl (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isFalse id

/-- Adjacency between two core vertices in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_core_core {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (a b : X ⊕ Y) :
    (cameronWalkerGraph core f t).Adj (Sum.inl a) (Sum.inl b) ↔ core.Adj a b := Iff.rfl

/-- Adjacency between a left-core vertex and a pendant leaf in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_left_leaf {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (x : X) (p : (x' : X) × Fin (f x')) :
    (cameronWalkerGraph core f t).Adj (Sum.inl (Sum.inl x)) (Sum.inr (Sum.inl p)) ↔
      x = p.1 := Iff.rfl

/-- Adjacency between a pendant leaf and a left-core vertex in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_leaf_left {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (p : (x' : X) × Fin (f x')) (x : X) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inl p)) (Sum.inl (Sum.inl x)) ↔
      x = p.1 := Iff.rfl

/-- Non-adjacency between a right-core vertex and a pendant leaf in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_right_leaf {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (y : Y) (p : (x : X) × Fin (f x)) :
    (cameronWalkerGraph core f t).Adj (Sum.inl (Sum.inr y)) (Sum.inr (Sum.inl p)) ↔
      False := Iff.rfl

/-- Non-adjacency between a pendant leaf and a right-core vertex in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_leaf_right {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (p : (x : X) × Fin (f x)) (y : Y) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inl p)) (Sum.inl (Sum.inr y)) ↔
      False := Iff.rfl

/-- Non-adjacency between a left-core vertex and a pendant-triangle vertex in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_left_triangle {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (x : X) (q : (y : Y) × Fin (t y) × Bool) :
    (cameronWalkerGraph core f t).Adj (Sum.inl (Sum.inl x)) (Sum.inr (Sum.inr q)) ↔
      False := Iff.rfl

/-- Non-adjacency between a pendant-triangle vertex and a left-core vertex in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_triangle_left {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (q : (y : Y) × Fin (t y) × Bool) (x : X) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inr q)) (Sum.inl (Sum.inl x)) ↔
      False := Iff.rfl

/-- Adjacency between a right-core vertex and a pendant-triangle vertex in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_right_triangle {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (y : Y) (q : (y' : Y) × Fin (t y') × Bool) :
    (cameronWalkerGraph core f t).Adj (Sum.inl (Sum.inr y)) (Sum.inr (Sum.inr q)) ↔
      y = q.1 := Iff.rfl

/-- Adjacency between a pendant-triangle vertex and a right-core vertex in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_triangle_right {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (q : (y' : Y) × Fin (t y') × Bool) (y : Y) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inr q)) (Sum.inl (Sum.inr y)) ↔
      y = q.1 := Iff.rfl

/-- Non-adjacency between two pendant leaves in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_leaf_leaf {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (p p' : (x : X) × Fin (f x)) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl p')) ↔
      False := Iff.rfl

/-- Non-adjacency between a pendant leaf and a pendant-triangle vertex in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_leaf_triangle {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (p : (x : X) × Fin (f x)) (q : (y : Y) × Fin (t y) × Bool) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr q)) ↔
      False := Iff.rfl

/-- Non-adjacency between a pendant-triangle vertex and a pendant leaf in
`cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_triangle_leaf {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (q : (y : Y) × Fin (t y) × Bool) (p : (x : X) × Fin (f x)) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inl p)) ↔
      False := Iff.rfl

/-- Adjacency between two pendant-triangle vertices in `cameronWalkerGraph`. -/
@[simp, grind =]
lemma cameronWalkerGraph_adj_triangle_triangle {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (f : X → ℕ) (t : Y → ℕ) (q q' : (y : Y) × Fin (t y) × Bool) :
    (cameronWalkerGraph core f t).Adj (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inr q')) ↔
      q.1 = q'.1 ∧ (q.2.1 : ℕ) = (q'.2.1 : ℕ) ∧ q.2.2 ≠ q'.2.2 := Iff.rfl

/-- Total number $F = \sum_{x \in X} f(x)$ of pendant leaves in a Cameron--Walker graph. -/
@[expose] def cwLeafCount {X : Type*} [Fintype X] (f : X → ℕ) : ℕ := ∑ x : X, f x

/-- Definitional unfolding of `cwLeafCount`. -/
lemma cwLeafCount_def {X : Type*} [Fintype X] (f : X → ℕ) :
    cwLeafCount f = ∑ x : X, f x := rfl

/-- Total number $T = \sum_{y \in Y} t(y)$ of pendant triangles in a Cameron--Walker graph. -/
@[expose] def cwTriangleCount {Y : Type*} [Fintype Y] (t : Y → ℕ) : ℕ := ∑ y : Y, t y

/-- Definitional unfolding of `cwTriangleCount`. -/
lemma cwTriangleCount_def {Y : Type*} [Fintype Y] (t : Y → ℕ) :
    cwTriangleCount t = ∑ y : Y, t y := rfl

/-- Number $m_0 = |\{y \in Y : t(y) = 0\}|$ of right-core vertices carrying no pendant
triangles. -/
@[expose] def cwZeroTriangleCount {Y : Type*} [Fintype Y] (t : Y → ℕ) : ℕ :=
  (Finset.univ.filter fun y : Y ↦ t y = 0).card

/-- Definitional unfolding of `cwZeroTriangleCount`. -/
lemma cwZeroTriangleCount_def {Y : Type*} [Fintype Y] (t : Y → ℕ) :
    cwZeroTriangleCount t = (Finset.univ.filter fun y : Y ↦ t y = 0).card := rfl

/-- When `core` is connected, the constructed graph `cameronWalkerGraph core f t` is connected. -/
theorem cameronWalkerGraph_connected {X Y : Type*} (core : SimpleGraph (X ⊕ Y))
    (hConn : core.Connected) (f : X → ℕ) (t : Y → ℕ) :
    (cameronWalkerGraph core f t).Connected := by
  let emb : core →g cameronWalkerGraph core f t :=
    ⟨Sum.inl, fun h ↦ (cameronWalkerGraph_adj_core_core core f t _ _).mpr h⟩
  have hreach_core : ∀ a b : X ⊕ Y,
      (cameronWalkerGraph core f t).Reachable (Sum.inl a) (Sum.inl b) := fun a b ↦
    (hConn a b).map emb
  have hreach_inl : ∀ v : CameronWalkerVertex X Y f t, ∃ a : X ⊕ Y,
      (cameronWalkerGraph core f t).Reachable v (Sum.inl a) := by
    rintro (a | ⟨x, i⟩ | ⟨y, k, b⟩)
    · exact ⟨a, SimpleGraph.Reachable.refl _⟩
    · exact ⟨Sum.inl x, SimpleGraph.Adj.reachable
        ((cameronWalkerGraph_adj_leaf_left core f t ⟨x, i⟩ x).mpr rfl)⟩
    · exact ⟨Sum.inr y, SimpleGraph.Adj.reachable
        ((cameronWalkerGraph_adj_triangle_right core f t ⟨y, k, b⟩ y).mpr rfl)⟩
  obtain ⟨a₀⟩ := hConn.nonempty
  have : Nonempty (CameronWalkerVertex X Y f t) := ⟨Sum.inl a₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a, ha⟩ := hreach_inl u
  obtain ⟨b, hb⟩ := hreach_inl v
  exact ha.trans ((hreach_core a b).trans hb.symm)

end Construction

/-! ### 2. Independence Number of a Cameron--Walker Graph -/

section IndependenceNumber

private lemma indepNum_eq_of_finset_bound {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hle : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ k)
    (hex : ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = k) :
    G.indepNum = k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact hle I fun u hu v hv hadj ↦
      if huv : u = v then G.loopless.irrefl u (huv ▸ hadj) else hI.isIndepSet hu hv huv hadj
  · obtain ⟨I, hI, rfl⟩ := hex
    exact (show G.IsIndepSet (I : Set V) from fun u hu v hv _ ↦ hI u hu v hv).card_le_indepNum

private def cwBlockOf {X Y : Type*} {f : X → ℕ} {t : Y → ℕ} :
    CameronWalkerVertex X Y f t → X ⊕ Y
  | Sum.inl a => a
  | Sum.inr (Sum.inl ⟨x, _⟩) => Sum.inl x
  | Sum.inr (Sum.inr ⟨y, _, _⟩) => Sum.inr y

/-- The independence number of a Cameron--Walker graph with bipartite core on `X ⊕ Y`,
leaf counts `f x ≥ 1`, and pendant-triangle counts `t y` equals $F + T + m_0$. -/
theorem cameronWalkerGraph_indepNum {X Y : Type*} [Fintype X] [Fintype Y]
    (core : SimpleGraph (X ⊕ Y))
    (hBip : core.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (f : X → ℕ) (hf : ∀ x : X, 1 ≤ f x) (t : Y → ℕ) :
    (cameronWalkerGraph core f t).indepNum =
      cwLeafCount f + cwTriangleCount t + cwZeroTriangleCount t := by
  classical
  let G := cameronWalkerGraph core f t
  let V := CameronWalkerVertex X Y f t
  refine indepNum_eq_of_finset_bound G
    (cwLeafCount f + cwTriangleCount t + cwZeroTriangleCount t) ?_ ?_
  · intro I hI
    rw [Finset.card_eq_sum_card_fiberwise (fun v _ ↦ Finset.mem_univ (cwBlockOf v)),
      Fintype.sum_sum_type]
    have hX : ∑ x : X, (I.filter fun v ↦ cwBlockOf v = Sum.inl x).card ≤ cwLeafCount f := by
      rw [cwLeafCount_def]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : Sum.inl (Sum.inl x) ∈ I
      · have hsub : (I.filter fun v ↦ cwBlockOf v = Sum.inl x) ⊆ {Sum.inl (Sum.inl x)} := by
          intro v hv
          rw [Finset.mem_filter] at hv; rw [Finset.mem_singleton]
          rcases v with (x' | y') | ⟨x', i⟩ | ⟨y', k, b⟩
          · obtain ⟨_, h⟩ := hv; cases Sum.inl.inj h; rfl
          · simp [cwBlockOf] at hv
          · obtain ⟨hmem, h⟩ := hv
            exact (hI _ hx _ hmem (by simp [G, Sum.inl.inj h])).elim
          · simp [cwBlockOf] at hv
        exact (Finset.card_le_card hsub).trans ((Finset.card_singleton _).le.trans (hf x))
      · let Lx : Finset V :=
          (Finset.univ : Finset (Fin (f x))).image fun i ↦ Sum.inr (Sum.inl ⟨x, i⟩)
        have hsub : (I.filter fun v ↦ cwBlockOf v = Sum.inl x) ⊆ Lx := by
          intro v hv
          rw [Finset.mem_filter] at hv
          rcases v with (x' | y') | ⟨x', i⟩ | ⟨y', k, b⟩
          · exact (hx (Sum.inl.inj hv.2 ▸ hv.1)).elim
          · simp [cwBlockOf] at hv
          · cases Sum.inl.inj hv.2; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          · simp [cwBlockOf] at hv
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hY : ∑ y : Y, (I.filter fun v ↦ cwBlockOf v = Sum.inr y).card ≤
        cwTriangleCount t + cwZeroTriangleCount t := by
      rw [cwTriangleCount_def, cwZeroTriangleCount_def, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : Sum.inl (Sum.inr y) ∈ I
      · have hsub : (I.filter fun v ↦ cwBlockOf v = Sum.inr y) ⊆ {Sum.inl (Sum.inr y)} := by
          intro v hv
          rw [Finset.mem_filter] at hv; rw [Finset.mem_singleton]
          rcases v with (x' | y') | ⟨x', i⟩ | ⟨y', k, b⟩
          · simp [cwBlockOf] at hv
          · obtain ⟨_, h⟩ := hv; cases Sum.inr.inj h; rfl
          · simp [cwBlockOf] at hv
          · obtain ⟨hmem, h⟩ := hv
            exact (hI _ hy _ hmem (by simp [G, Sum.inr.inj h])).elim
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
        split_ifs with h0 <;> omega
      · let Ty : Finset V := (Finset.univ : Finset (Fin (t y))).image fun k ↦
          if Sum.inr (Sum.inr ⟨y, k, false⟩) ∈ I then Sum.inr (Sum.inr ⟨y, k, false⟩)
          else Sum.inr (Sum.inr ⟨y, k, true⟩)
        have hsub : (I.filter fun v ↦ cwBlockOf v = Sum.inr y) ⊆ Ty := by
          intro v hv
          rw [Finset.mem_filter] at hv
          rcases v with (x' | y') | ⟨x', i⟩ | ⟨y', k, b⟩
          · simp [cwBlockOf] at hv
          · exact (hy (Sum.inr.inj hv.2 ▸ hv.1)).elim
          · simp [cwBlockOf] at hv
          · cases Sum.inr.inj hv.2
            refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
            cases b
            · simp [hv.1]
            · have hff : Sum.inr (Sum.inr ⟨y, k, false⟩) ∉ I := fun hmem' ↦
                hI _ hmem' _ hv.1 (by simp [G])
              simp [hff]
        exact ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))).trans
          (Nat.le_add_right _ _)
    rw [add_assoc]; exact add_le_add hX hY
  · let I_leaves : Finset V :=
      (Finset.univ : Finset ((x : X) × Fin (f x))).image fun p ↦ Sum.inr (Sum.inl p)
    let I_tri : Finset V :=
      (Finset.univ : Finset ((y : Y) × Fin (t y))).image
        fun q ↦ Sum.inr (Sum.inr ⟨q.1, q.2, false⟩)
    let I_zero : Finset V :=
      ((Finset.univ : Finset Y).filter fun y ↦ t y = 0).image fun y ↦ Sum.inl (Sum.inr y)
    refine ⟨I_leaves ∪ (I_tri ∪ I_zero), ?_, ?_⟩
    · intro u hu v hv hadj
      simp only [I_leaves, I_tri, I_zero, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_filter, true_and] at hu hv
      rcases hu with ⟨p, rfl⟩ | ⟨⟨y, k⟩, rfl⟩ | ⟨y, hy0, rfl⟩ <;>
        rcases hv with ⟨p', rfl⟩ | ⟨⟨y', k'⟩, rfl⟩ | ⟨y', hy0', rfl⟩ <;>
        dsimp only [G] at hadj
      · simp at hadj
      · simp at hadj
      · simp at hadj
      · simp at hadj
      · simp at hadj
      · rw [cameronWalkerGraph_adj_triangle_right] at hadj
        change y' = y at hadj; cases hadj; have := k.isLt; omega
      · simp at hadj
      · rw [cameronWalkerGraph_adj_right_triangle] at hadj
        change y = y' at hadj; cases hadj; have := k'.isLt; omega
      · rw [cameronWalkerGraph_adj_core_core] at hadj
        obtain ⟨x, hx⟩ := hBip.mem_of_mem_adj' ⟨y', rfl⟩ hadj
        exact Sum.inl_ne_inr hx
    · have hdisj1 : Disjoint I_leaves (I_tri ∪ I_zero) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [I_leaves, I_tri, I_zero, Finset.mem_union, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      have hdisj2 : Disjoint I_tri I_zero := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [I_tri, I_zero, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, ← add_assoc]
      have hc1 : I_leaves.card = cwLeafCount f := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
          Finset.card_univ, Fintype.card_sigma, cwLeafCount_def]; simp
      have hc2 : I_tri.card = cwTriangleCount t := by
        rw [Finset.card_image_of_injective _ (fun ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ h ↦ by
            cases Sum.inr.inj (Sum.inr.inj h); rfl),
          Finset.card_univ, Fintype.card_sigma, cwTriangleCount_def]; simp
      have hc3 : I_zero.card = cwZeroTriangleCount t := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)),
          cwZeroTriangleCount_def]
      rw [hc1, hc2, hc3]

end IndependenceNumber

/-! ### 3. Independence Polynomial and Pseudo-Gorenstein$^{*}$ Criterion -/

section MainTheorems

private lemma sum_pow_card_finset_fin {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    ∑ L : Finset (Fin n), z ^ L.card = (1 + z) ^ n := by
  have hprod := Finset.prod_one_add (Finset.univ : Finset (Fin n)) (f := fun _ ↦ z)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.powerset_univ] at hprod
  rw [← hprod]

private abbrev validTriSubsets (m : ℕ) : Type :=
  {T : Finset (Fin m × Bool) // ∀ k : Fin m, ¬ ((k, false) ∈ T ∧ (k, true) ∈ T)}

private def validTriSubsetsEquiv (m : ℕ) : validTriSubsets m ≃ (Fin m → Option Bool) where
  toFun T k := if (k, false) ∈ T.1 then some false else if (k, true) ∈ T.1 then some true else none
  invFun g := ⟨Finset.univ.filter fun p : Fin m × Bool ↦ g p.1 = some p.2, fun k ⟨hf, ht⟩ ↦ by
    rw [Finset.mem_filter] at hf ht; cases hf.2.symm.trans ht.2⟩
  left_inv T := Subtype.ext <| Finset.ext fun ⟨k, b⟩ ↦ by
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    cases b <;> split_ifs with hf ht
    · exact iff_of_true rfl hf
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]; exact hf
    · simp only [false_iff]; exact hf
    · simp only [Option.some.injEq, Bool.false_eq_true, false_iff]
      exact fun ht ↦ T.2 k ⟨hf, ht⟩
    · exact iff_of_true rfl ht
    · simp only [false_iff]; exact ht
  right_inv g := funext fun k ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hg : g k with
    | none => simp
    | some b => cases b <;> simp

private lemma card_validTriSubsetsEquiv_symm (m : ℕ) (g : Fin m → Option Bool) :
    ((validTriSubsetsEquiv m).symm g).1.card = ∑ k : Fin m, if (g k).isSome then 1 else 0 := by
  classical
  let s : Finset (Fin m × Bool) :=
    (Finset.univ.filter fun k : Fin m ↦ (g k).isSome).image fun k ↦ (k, (g k).getD false)
  have heq : ((validTriSubsetsEquiv m).symm g).1 = s := by
    ext ⟨k, b⟩
    change (k, b) ∈ Finset.univ.filter (fun p : Fin m × Bool ↦ g p.1 = some p.2) ↔ _
    simp only [s, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h; refine ⟨k, by simp [h], ?_⟩; rw [h]; rfl
    · rintro ⟨k', hk', hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      cases hg : g k' with
      | none => simp [hg] at hk'
      | some b' => rfl
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_filter]

private lemma sum_pow_card_validTriSubsets {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    ∑ T : validTriSubsets m, z ^ T.1.card = (1 + 2 * z) ^ m := by
  let w : Option Bool → R | none => 1 | some _ => z
  have heq : ∑ T : validTriSubsets m, z ^ T.1.card =
      ∑ g : Fin m → Option Bool, ∏ k : Fin m, w (g k) := by
    refine Fintype.sum_equiv (validTriSubsetsEquiv m) _ _ fun T ↦ ?_
    conv_lhs =>
      rw [← (validTriSubsetsEquiv m).symm_apply_apply T, card_validTriSubsetsEquiv_symm,
        ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases validTriSubsetsEquiv m T k <;> simp [w]
  rw [heq, ← Fintype.prod_sum (fun (_ : Fin m) (o : Option Bool) ↦ w o)]
  simp [Fintype.sum_option, w]

/-- Exact independence-polynomial formula for a Cameron--Walker graph:
$$P_G(x) = \sum_{S \in \mathcal{I}(\mathrm{core})} x^{|S|}
  \prod_{\substack{x_i \in X \\ x_i \notin S}} (1 + x)^{f(x_i)}
  \prod_{\substack{y_j \in Y \\ y_j \notin S}} (1 + 2x)^{t(y_j)}.$$ -/
theorem cameronWalkerGraph_independencePolynomial {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (core : SimpleGraph (X ⊕ Y)) (f : X → ℕ) (t : Y → ℕ) :
    (cameronWalkerGraph core f t).independencePolynomial =
      ∑ S ∈ core.indepFinsets,
        Polynomial.X ^ S.card *
          (∏ x : X, if Sum.inl x ∈ S then 1 else (1 + Polynomial.X) ^ f x) *
          (∏ y : Y, if Sum.inr y ∈ S then 1 else (1 + 2 * Polynomial.X) ^ t y) := by
  classical
  let G := cameronWalkerGraph core f t
  let V := CameronWalkerVertex X Y f t
  let LeafChoice (S : Finset (X ⊕ Y)) (x : X) :=
    {Lx : Finset (Fin (f x)) // Sum.inl x ∈ S → Lx = ∅}
  let TriChoice (S : Finset (X ⊕ Y)) (y : Y) :=
    {Ty : Finset (Fin (t y) × Bool) //
      (Sum.inr y ∈ S → Ty = ∅) ∧ ∀ k : Fin (t y), ¬ ((k, false) ∈ Ty ∧ (k, true) ∈ Ty)}
  let SigmaIndep :=
    Σ S : core.indepFinsets, ((x : X) → LeafChoice S.1 x) × ((y : Y) → TriChoice S.1 y)
  let corePart (I : Finset V) : Finset (X ⊕ Y) := Finset.univ.filter fun a ↦ Sum.inl a ∈ I
  let leafPart (I : Finset V) (x : X) : Finset (Fin (f x)) :=
    Finset.univ.filter fun i ↦ Sum.inr (Sum.inl ⟨x, i⟩) ∈ I
  let triPart (I : Finset V) (y : Y) : Finset (Fin (t y) × Bool) :=
    Finset.univ.filter fun p ↦ Sum.inr (Sum.inr ⟨y, p.1, p.2⟩) ∈ I
  let assemble (S : Finset (X ⊕ Y)) (L : (x : X) → Finset (Fin (f x)))
      (T : (y : Y) → Finset (Fin (t y) × Bool)) : Finset V :=
    Finset.univ.filter fun v : V ↦ match v with
      | Sum.inl a => a ∈ S
      | Sum.inr (Sum.inl ⟨x, i⟩) => i ∈ L x
      | Sum.inr (Sum.inr ⟨y, k, b⟩) => (k, b) ∈ T y
  have hI_mem : ∀ I : Finset V, I ∈ G.indepFinsets ↔
      corePart I ∈ core.indepFinsets ∧
      (∀ x : X, Sum.inl x ∈ corePart I → leafPart I x = ∅) ∧
      (∀ y : Y, (Sum.inr y ∈ corePart I → triPart I y = ∅) ∧
        ∀ k : Fin (t y), ¬ ((k, false) ∈ triPart I y ∧ (k, true) ∈ triPart I y)) := by
    intro I; rw [SimpleGraph.mem_indepFinsets, SimpleGraph.mem_indepFinsets]
    constructor
    · intro hI; refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb hab hadj; rw [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        exact hI ha.2 hb.2 (fun h ↦ hab (Sum.inl.inj h)) hadj
      · intro x hx; rw [Finset.mem_filter] at hx; ext i
        simp only [leafPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hi ↦ hI hx.2 hi (by simp) rfl
      · intro y; refine ⟨fun hy ↦ ?_, fun k ⟨hf, ht⟩ ↦ ?_⟩
        · rw [Finset.mem_filter] at hy; ext ⟨k, b⟩
          simp only [triPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact fun hkb ↦ hI hy.2 hkb (by simp) rfl
        · rw [Finset.mem_filter] at hf ht
          exact hI hf.2 ht.2 (by simp) ⟨rfl, rfl, Bool.false_ne_true⟩
    · rintro ⟨hS, hL, hT⟩ u hu v hv huv hadj
      rcases u with (x | y) | ⟨x, i⟩ | ⟨y, k, b⟩ <;>
        rcases v with (x' | y') | ⟨x', i'⟩ | ⟨y', k', b'⟩ <;>
        try
          exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
            (fun h ↦ huv (congrArg Sum.inl h)) hadj
      · change x = x' at hadj; subst hadj
        have hi : i' ∈ leafPart I x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hL x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)] at hi; simp at hi
      · simp [G] at hadj
      · simp [G] at hadj
      · change y = y' at hadj; subst hadj
        have hk : (k', b') ∈ triPart I y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [(hT y).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)] at hk; simp at hk
      · change x' = x at hadj; subst hadj
        have hi : i ∈ leafPart I x' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [hL x' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)] at hi; simp at hi
      · simp [G] at hadj
      · simp [G] at hadj
      · simp [G] at hadj
      · simp [G] at hadj
      · change y' = y at hadj; subst hadj
        have hk : (k, b) ∈ triPart I y' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        rw [(hT y').1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)] at hk; simp at hk
      · simp [G] at hadj
      · simp only [G, cameronWalkerGraph_adj_triangle_triangle] at hadj
        rcases hadj with ⟨rfl, hk, hb⟩; cases Fin.ext hk
        have hu' : (k, b) ∈ triPart I y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hv' : (k, b') ∈ triPart I y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        cases b <;> cases b' <;> first | exact hb rfl | exact (hT y).2 k ⟨hu', hv'⟩ |
          exact (hT y).2 k ⟨hv', hu'⟩
  have hassemble_core : ∀ S L T, corePart (assemble S L T) = S := fun S L T ↦
    Finset.ext fun _ ↦ by simp [corePart, assemble]
  have hassemble_leaf : ∀ S L T, leafPart (assemble S L T) = L := fun S L T ↦
    funext fun _ ↦ Finset.ext fun _ ↦ by simp [leafPart, assemble]
  have hassemble_tri : ∀ S L T, triPart (assemble S L T) = T := fun S L T ↦
    funext fun _ ↦ Finset.ext fun ⟨_, _⟩ ↦ by simp [triPart, assemble]
  have mk_sigma_eq : ∀ {S₁ S₂ : core.indepFinsets} (_ : S₁ = S₂)
      {f₁ : ((x : X) → LeafChoice S₁.1 x) × ((y : Y) → TriChoice S₁.1 y)}
      {f₂ : ((x : X) → LeafChoice S₂.1 x) × ((y : Y) → TriChoice S₂.1 y)},
      (∀ x, (f₁.1 x).1 = (f₂.1 x).1) → (∀ y, (f₁.2 y).1 = (f₂.2 y).1) →
      (⟨S₁, f₁⟩ : SigmaIndep) = ⟨S₂, f₂⟩ := by
    rintro S₁ S₂ rfl ⟨L₁, T₁⟩ ⟨L₂, T₂⟩ hL hT
    congr 1; ext1
    · funext x; exact Subtype.ext (hL x)
    · funext y; exact Subtype.ext (hT y)
  let e : G.indepFinsets ≃ SigmaIndep :=
    { toFun := fun ⟨I, hI⟩ ↦ have h := (hI_mem I).mp hI
        ⟨⟨corePart I, h.1⟩, fun x ↦ ⟨leafPart I x, h.2.1 x⟩, fun y ↦ ⟨triPart I y, h.2.2 y⟩⟩
      invFun := fun ⟨⟨S, hS⟩, L, T⟩ ↦
        ⟨assemble S (fun x ↦ (L x).1) (fun y ↦ (T y).1), (hI_mem _).mpr
          ⟨by simpa [hassemble_core] using hS,
           by simpa [hassemble_core, hassemble_leaf] using fun x ↦ (L x).2,
           by simpa [hassemble_core, hassemble_tri] using fun y ↦ (T y).2⟩⟩
      left_inv := fun ⟨I, _⟩ ↦ Subtype.ext <| Finset.ext fun v ↦ by
        rcases v with a | ⟨x, i⟩ | ⟨y, k, b⟩ <;> simp [assemble, corePart, leafPart, triPart]
      right_inv := fun ⟨⟨S, _⟩, L, T⟩ ↦
        mk_sigma_eq (Subtype.ext (hassemble_core _ _ _))
          (fun x ↦ congrFun (hassemble_leaf _ _ _) x) (fun y ↦ congrFun (hassemble_tri _ _ _) y) }
  have hcard : ∀ I : Finset V,
      I.card = (corePart I).card + (∑ x : X, (leafPart I x).card) +
        (∑ y : Y, (triPart I y).card) := by
    intro I
    have hsum : I.card = ∑ v : V, if v ∈ I then 1 else 0 := by
      conv_lhs => rw [← Finset.filter_univ_mem I, Finset.card_filter]
    have hcore : (corePart I).card = (∑ x : X, if Sum.inl (Sum.inl x) ∈ I then 1 else 0) +
        (∑ y : Y, if Sum.inl (Sum.inr y) ∈ I then 1 else 0) := by
      dsimp only [corePart]; rw [Finset.card_filter, Fintype.sum_sum_type]; congr!
    have hleaf : (∑ x : X, (leafPart I x).card) =
        ∑ x : X, ∑ i : Fin (f x), if Sum.inr (Sum.inl ⟨x, i⟩) ∈ I then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by dsimp only [leafPart]; rw [Finset.card_filter]; congr!
    have htri : (∑ y : Y, (triPart I y).card) =
        ∑ y : Y, ∑ p : Fin (t y) × Bool, if Sum.inr (Sum.inr ⟨y, p⟩) ∈ I then 1 else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by dsimp only [triPart]; rw [Finset.card_filter]; congr!
    rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sigma (f :=
        fun p : (x : X) × Fin (f x) ↦ if Sum.inr (Sum.inl p) ∈ I then 1 else 0),
      Fintype.sum_sigma (f := fun q : (y : Y) × Fin (t y) × Bool ↦
        if Sum.inr (Sum.inr q) ∈ I then 1 else 0), hcore, hleaf, htri]
    ring
  rw [SimpleGraph.independencePolynomial_def, ← Finset.sum_coe_sort G.indepFinsets]
  have hsum_equiv :
      ∑ I : G.indepFinsets, (Polynomial.X : Polynomial ℤ) ^ I.1.card =
        ∑ p : SigmaIndep,
          (Polynomial.X : Polynomial ℤ) ^ p.1.1.card *
            (∏ x : X, (Polynomial.X : Polynomial ℤ) ^ (p.2.1 x).1.card) *
            (∏ y : Y, (Polynomial.X : Polynomial ℤ) ^ (p.2.2 y).1.card) :=
    Fintype.sum_equiv e _ _ fun ⟨I, _⟩ ↦ by
      rw [hcard I, pow_add, pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]; rfl
  rw [hsum_equiv, Fintype.sum_sigma, ← Finset.sum_coe_sort core.indepFinsets]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hfact :
      ∑ x : ((x : X) → LeafChoice S.1 x), ∑ y : ((y : Y) → TriChoice S.1 y),
        (Polynomial.X : Polynomial ℤ) ^ S.1.card *
          (∏ i : X, (Polynomial.X : Polynomial ℤ) ^ (x i).1.card) *
          (∏ j : Y, (Polynomial.X : Polynomial ℤ) ^ (y j).1.card) =
      (Polynomial.X : Polynomial ℤ) ^ S.1.card *
        (∑ x : ((x : X) → LeafChoice S.1 x),
          ∏ i : X, (Polynomial.X : Polynomial ℤ) ^ (x i).1.card) *
        (∑ y : ((y : Y) → TriChoice S.1 y),
          ∏ j : Y, (Polynomial.X : Polynomial ℤ) ^ (y j).1.card) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact]; congr 1
  · congr 1
    rw [← Fintype.prod_sum
      (fun (x : X) (Lx : LeafChoice S.1 x) ↦ (Polynomial.X : Polynomial ℤ) ^ Lx.1.card)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [Fintype.sum_eq_single (a := (⟨∅, fun _ ↦ rfl⟩ : LeafChoice S.1 x))
        (fun j hj ↦ (hj (Subtype.ext (j.2 hx))).elim)]; simp
    · let heqL : LeafChoice S.1 x ≃ Finset (Fin (f x)) :=
        ⟨Subtype.val, fun Lx ↦ ⟨Lx, fun h ↦ (hx h).elim⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      exact (Fintype.sum_equiv heqL _ _ fun _ ↦ rfl).trans
        (sum_pow_card_finset_fin Polynomial.X (f x))
  · rw [← Fintype.prod_sum
      (fun (y : Y) (Ty : TriChoice S.1 y) ↦ (Polynomial.X : Polynomial ℤ) ^ Ty.1.card)]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · rw [Fintype.sum_eq_single
        (a := (⟨∅, fun _ ↦ rfl, fun k ⟨h, _⟩ ↦ by simp at h⟩ : TriChoice S.1 y))
        (fun j hj ↦ (hj (Subtype.ext (j.2.1 hy))).elim)]; simp
    · let heqT : TriChoice S.1 y ≃ validTriSubsets (t y) :=
        ⟨fun ⟨Ty, hTy⟩ ↦ ⟨Ty, hTy.2⟩, fun ⟨Ty, hTy⟩ ↦ ⟨Ty, fun h ↦ (hy h).elim, hTy⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      exact (Fintype.sum_equiv heqT _ _ fun ⟨_, _⟩ ↦ rfl).trans
        (sum_pow_card_validTriSubsets Polynomial.X (t y))

private lemma exists_core_adj_of_connected_bipartite {X Y : Type*} [Nonempty X]
    (core : SimpleGraph (X ⊕ Y))
    (hBip : core.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hConn : core.Connected) (y : Y) :
    ∃ x : X, core.Adj (Sum.inl x) (Sum.inr y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨w⟩ := hConn (Sum.inl x₀) (Sum.inr y)
  cases hrev : w.reverse with
  | @cons _ _ _ hadj _ =>
    obtain ⟨x, rfl⟩ := hBip.mem_of_mem_adj' ⟨y, rfl⟩ hadj.symm
    exact ⟨x, hadj.symm⟩

/-- Evaluation of the independence polynomial of a Cameron--Walker graph at `-1`:
$$P_G(-1) = (-1)^{|X| + T}.$$ -/
theorem cameronWalkerGraph_eval_neg_one {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] (core : SimpleGraph (X ⊕ Y))
    (hBip : core.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hConn : core.Connected) (f : X → ℕ) (hf : ∀ x : X, 1 ≤ f x) (t : Y → ℕ) :
    (cameronWalkerGraph core f t).independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ (Fintype.card X + cwTriangleCount t) := by
  classical
  rw [cameronWalkerGraph_independencePolynomial, Polynomial.eval_finsetSum]
  have heval : ∀ S ∈ core.indepFinsets,
      (Polynomial.X ^ S.card *
        (∏ x : X, if Sum.inl x ∈ S then 1 else (1 + Polynomial.X) ^ f x) *
        (∏ y : Y, if Sum.inr y ∈ S then 1 else (1 + 2 * Polynomial.X) ^ t y)).eval (-1) =
      (-1 : ℤ) ^ S.card *
        (∏ x : X, if Sum.inl x ∈ S then (1 : ℤ) else (0 : ℤ) ^ f x) *
        (∏ y : Y, if Sum.inr y ∈ S then (1 : ℤ) else (-1 : ℤ) ^ t y) := fun S _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    · congr 1; refine Finset.prod_congr rfl fun x _ ↦ ?_; split_ifs <;> norm_num
    · refine Finset.prod_congr rfl fun y _ ↦ ?_; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl heval]
  let SX : Finset (X ⊕ Y) := Finset.univ.image Sum.inl
  have hSX_mem : SX ∈ core.indepFinsets := by
    rw [SimpleGraph.mem_indepFinsets]
    rintro a ha b hb _ hadj
    simp only [SX, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨x', rfl⟩
    obtain ⟨y, hy⟩ := hBip.mem_of_mem_adj ⟨x, rfl⟩ hadj
    exact Sum.inl_ne_inr hy.symm
  have hother : ∀ S ∈ core.indepFinsets, S ≠ SX →
      (-1 : ℤ) ^ S.card *
        (∏ x : X, if Sum.inl x ∈ S then (1 : ℤ) else (0 : ℤ) ^ f x) *
        (∏ y : Y, if Sum.inr y ∈ S then (1 : ℤ) else (-1 : ℤ) ^ t y) = 0 := by
    intro S hS hne
    have hcase : (∃ x : X, Sum.inl x ∉ S) ∨ (∃ y : Y, Sum.inr y ∈ S) := by
      by_contra hnot; push Not at hnot; apply hne; ext a
      rcases a with x | y <;> simp [SX, hnot.1, hnot.2]
    have kill : ∀ x : X, Sum.inl x ∉ S →
        (-1 : ℤ) ^ S.card *
          (∏ x' : X, if Sum.inl x' ∈ S then (1 : ℤ) else (0 : ℤ) ^ f x') *
          (∏ y : Y, if Sum.inr y ∈ S then (1 : ℤ) else (-1 : ℤ) ^ t y) = 0 := fun x hx ↦ by
      have hprod0 : (∏ x' : X, if Sum.inl x' ∈ S then (1 : ℤ) else (0 : ℤ) ^ f x') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by split_ifs; exact zero_pow (Nat.ne_of_gt (hf x)))
      rw [hprod0, mul_zero, zero_mul]
    rcases hcase with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact kill x hx
    · obtain ⟨x, hadj⟩ := exists_core_adj_of_connected_bipartite core hBip hConn y
      by_cases hx : Sum.inl x ∈ S
      · exact ((SimpleGraph.mem_indepFinsets core S).mp hS hx hy (by simp) hadj).elim
      · exact kill x hx
  rw [Finset.sum_eq_single SX hother (fun hnot ↦ (hnot hSX_mem).elim)]
  have hSX_card : SX.card = Fintype.card X := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  have hprodX : (∏ x : X, if Sum.inl x ∈ SX then (1 : ℤ) else (0 : ℤ) ^ f x) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by
      have : Sum.inl x ∈ SX := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      split_ifs; rfl
  have hprodY : (∏ y : Y, if Sum.inr y ∈ SX then (1 : ℤ) else (-1 : ℤ) ^ t y) =
      (-1 : ℤ) ^ cwTriangleCount t := by
    have hterm : (∏ y : Y, if Sum.inr y ∈ SX then (1 : ℤ) else (-1 : ℤ) ^ t y) =
        ∏ y : Y, (-1 : ℤ) ^ t y := Finset.prod_congr rfl fun y _ ↦ by
      have : Sum.inr y ∉ SX := by simp [SX]
      split_ifs; rfl
    rw [hterm, Finset.prod_pow_eq_pow_sum, cwTriangleCount_def]
  rw [hSX_card, hprodX, hprodY, mul_one, ← pow_add]

/-- Every connected Cameron--Walker graph (neither a star nor a star triangle) has
$\mathfrak{a}$-invariant $\mathfrak{a}(G) = 0$. -/
theorem cameronWalkerGraph_aInvariant {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] (core : SimpleGraph (X ⊕ Y))
    (hBip : core.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hConn : core.Connected) (f : X → ℕ) (hf : ∀ x : X, 1 ≤ f x) (t : Y → ℕ) :
    aInvariant (cameronWalkerGraph core f t) = 0 := by
  cases nonempty_fintype X; cases nonempty_fintype Y
  rw [aInvariant_eq_zero_iff, cameronWalkerGraph_eval_neg_one core hBip hConn f hf t]
  exact pow_ne_zero _ (by decide)

private lemma neg_one_pow_eq_iff_even_add (a b : ℕ) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b ↔ Even (a + b) := by
  have hmul : ((-1 : ℤ) ^ a = (-1 : ℤ) ^ b) ↔ (-1 : ℤ) ^ (a + b) = 1 := by
    constructor
    · intro h; rw [pow_add, h, ← pow_add, ← two_mul, pow_mul]; norm_num
    · intro h
      have h1 : (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [h1, ← mul_assoc, ← pow_add, h, one_mul]
  rw [hmul]
  rcases Nat.even_or_odd (a + b) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]; simp
  · rw [hk, pow_add, pow_mul]
    simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]

/-- A Cameron--Walker graph $G$ is pseudo-Gorenstein$^{*}$ if and only if $|X| + F + m_0$ is
even. -/
theorem cameronWalkerGraph_isPseudoGorensteinStar_iff {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] (core : SimpleGraph (X ⊕ Y))
    (hBip : core.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hConn : core.Connected) (f : X → ℕ) (hf : ∀ x : X, 1 ≤ f x) (t : Y → ℕ) :
    IsPseudoGorensteinStar (cameronWalkerGraph core f t) ↔
      Even (Fintype.card X + cwLeafCount f + cwZeroTriangleCount t) := by
  rw [isPseudoGorensteinStar_iff, cameronWalkerGraph_eval_neg_one core hBip hConn f hf t,
    cameronWalkerGraph_indepNum core hBip f hf t, neg_one_pow_eq_iff_even_add]
  have hsum : Fintype.card X + cwTriangleCount t +
      (cwLeafCount f + cwTriangleCount t + cwZeroTriangleCount t) =
      (Fintype.card X + cwLeafCount f + cwZeroTriangleCount t) + 2 * cwTriangleCount t := by ring
  rw [hsum, Nat.even_add]; simp

end MainTheorems

/-! ### 4. Concrete Non-Degenerate Cameron--Walker Witnesses -/

section Witnesses

/-- Complete bipartite core $K_{2,2}$ on `Fin 2 ⊕ Fin 2`. -/
abbrev cwCoreK22 : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  completeBipartiteGraph (Fin 2) (Fin 2)

/-- `cwCoreK22` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem cwCoreK22_isBipartiteWith :
    cwCoreK22.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_iff.mpr fun _ ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ Sum.inl_ne_inr (hx.trans hy.symm)
  mem_of_adj := by
    rintro (x | y) (x' | y') h <;> simp at h ⊢

/-- `cwCoreK22` is connected. -/
theorem cwCoreK22_connected : cwCoreK22.Connected :=
  { preconnected := by
      intro u v
      rcases u with x | y <;> rcases v with x' | y'
      · exact SimpleGraph.Walk.reachable
          (SimpleGraph.Walk.cons (by simp : cwCoreK22.Adj (Sum.inl x) (Sum.inr 0))
            (SimpleGraph.Walk.cons (by simp : cwCoreK22.Adj (Sum.inr 0) (Sum.inl x'))
              SimpleGraph.Walk.nil))
      · exact (by simp : cwCoreK22.Adj (Sum.inl x) (Sum.inr y')).reachable
      · exact (by simp : cwCoreK22.Adj (Sum.inr y) (Sum.inl x')).reachable
      · exact SimpleGraph.Walk.reachable
          (SimpleGraph.Walk.cons (by simp : cwCoreK22.Adj (Sum.inr y) (Sum.inl 0))
            (SimpleGraph.Walk.cons (by simp : cwCoreK22.Adj (Sum.inl 0) (Sum.inr y'))
              SimpleGraph.Walk.nil))
    nonempty := ⟨Sum.inl 0⟩ }

/-- Leaf-count assignment $f = (1, 2)$ ($F = 3$) on `Fin 2`. -/
@[expose] def cwLeafEven : Fin 2 → ℕ := ![1, 2]

/-- Leaf-count assignment $f = (1, 1)$ ($F = 2$) on `Fin 2`. -/
@[expose] def cwLeafOdd : Fin 2 → ℕ := ![1, 1]

/-- Pendant-triangle assignment $t = (0, 1)$ ($T = 1$, $m_0 = 1$) on `Fin 2`. -/
@[expose] def cwTriEx : Fin 2 → ℕ := ![0, 1]

private lemma cwLeafEven_pos : ∀ x : Fin 2, 1 ≤ cwLeafEven x := by
  intro x
  fin_cases x <;> decide

private lemma cwLeafOdd_pos : ∀ x : Fin 2, 1 ≤ cwLeafOdd x := by
  intro x
  fin_cases x <;> decide

/-- Witness 1 (even parity $n + F + m_0 = 2 + 3 + 1 = 6$): the Cameron--Walker graph on $K_{2,2}$
with leaf counts $(1, 2)$ and triangle counts $(0, 1)$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_cwWitnessEven :
    IsPseudoGorensteinStar (cameronWalkerGraph cwCoreK22 cwLeafEven cwTriEx) := by
  rw [cameronWalkerGraph_isPseudoGorensteinStar_iff cwCoreK22 cwCoreK22_isBipartiteWith
    cwCoreK22_connected cwLeafEven cwLeafEven_pos cwTriEx]
  decide

/-- Witness 1 has $\mathfrak{a}$-invariant $0$. -/
theorem aInvariant_cwWitnessEven_eq_zero :
    aInvariant (cameronWalkerGraph cwCoreK22 cwLeafEven cwTriEx) = 0 :=
  cameronWalkerGraph_aInvariant cwCoreK22 cwCoreK22_isBipartiteWith
    cwCoreK22_connected cwLeafEven cwLeafEven_pos cwTriEx

/-- Witness 2 (odd parity $n + F + m_0 = 2 + 2 + 1 = 5$): the Cameron--Walker graph on $K_{2,2}$
with leaf counts $(1, 1)$ and triangle counts $(0, 1)$ is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_cwWitnessOdd :
    ¬ IsPseudoGorensteinStar (cameronWalkerGraph cwCoreK22 cwLeafOdd cwTriEx) := by
  rw [cameronWalkerGraph_isPseudoGorensteinStar_iff cwCoreK22 cwCoreK22_isBipartiteWith
    cwCoreK22_connected cwLeafOdd cwLeafOdd_pos cwTriEx]
  decide

/-- Witness 2 still has $\mathfrak{a}$-invariant $0$ despite failing to be
pseudo-Gorenstein$^{*}$. -/
theorem aInvariant_cwWitnessOdd_eq_zero :
    aInvariant (cameronWalkerGraph cwCoreK22 cwLeafOdd cwTriEx) = 0 :=
  cameronWalkerGraph_aInvariant cwCoreK22 cwCoreK22_isBipartiteWith
    cwCoreK22_connected cwLeafOdd cwLeafOdd_pos cwTriEx

end Witnesses

end Papers.arxiv_2603_08502
