module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05439.GrammarBijection
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import TauCeti.Combinatorics.Quiver.PathWeight
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Automaton Walk Enumeration, Monomial Digraphs, and Weighted Generating Series

This module formalizes, under standard Lean axioms, the directed-walk generating function
framework, the `(N + 2)`-vertex grammar automaton digraph, and the monomial-weighted counting
polynomials and formal power series for rectangular tilings of an `m × n` grid from Blanco,
Dougherty-Bliss, Ter-Saakov, and Zeilberger, *In How Many Ways can a Rectangle be Rectangled?*
(`arXiv:2606.05439`).

## Main declarations

- `Papers.arxiv_2606_05439.walkCountSeries_eq_inv_apply`,
  `Papers.arxiv_2606_05439.weightedAdjMatrix`,
  `Papers.arxiv_2606_05439.weightedAdjMatrix_pow_apply`,
  `Papers.arxiv_2606_05439.weightedWalkSeries_eq_inv_apply`: general unweighted and arc-weighted
  directed walk generating series via `(1 - X • A.map C)⁻¹` over arbitrary commutative rings.
- `Papers.arxiv_2606_05439.AutomatonVertex`, `Papers.arxiv_2606_05439.automatonVertexEquivFin`,
  `Papers.arxiv_2606_05439.grammarDigraph`: the `(N + 2)`-vertex grammar digraph adjoining
  `start` and `finish` to the deductive alphabet `alefBet m` (`N = 2 · 3 ^ (m - 1)`).
- `Papers.arxiv_2606_05439.grammarWordsEquivWalks`,
  `Papers.arxiv_2606_05439.gridTilingsEquivWalks`,
  `Papers.arxiv_2606_05439.tilingCount_eq_card_walk_succ`,
  `Papers.arxiv_2606_05439.grammarDigraph_resolvent_eq_X_mul_sub_oneZ`,
  `Papers.arxiv_2606_05439.grammarDigraph_resolvent_eq_X_mul_sub_one`: exact bijection between
  `m × n` tilings (`1 ≤ m`, `1 ≤ n`) and length-`(n + 1)` walks from `start` to `finish`, together
  with the formal power series identity `((1 - X • A)⁻¹) start finish = X * (F_m(X) - 1)`.
- `Papers.arxiv_2606_05439.card_finsetWalkLength_three_grammarDigraph_three`,
  `Papers.arxiv_2606_05439.card_finsetWalkLength_four_grammarDigraph_three`,
  `Papers.arxiv_2606_05439.walkLength_three_ne_tilingCount_three_three`,
  `Papers.arxiv_2606_05439.not_nonempty_gridTilings_equiv_walkLength_three`: counterexample on
  the `3 × 3` grid (`34` walks of length `3` vs `322` rectangular tilings).
- `Papers.arxiv_2606_05439.tilePoly`, `Papers.arxiv_2606_05439.edgePoly`,
  `Papers.arxiv_2606_05439.biEdgePoly`, `Papers.arxiv_2606_05439.tileGenSeries`,
  `Papers.arxiv_2606_05439.edgeGenSeries`, `Papers.arxiv_2606_05439.biEdgeGenSeries`:
  weighted counting polynomials $a_T(m, n; t)$, $a_E(m, n; w)$, $a_{EE}(m, n; w_1, w_2)$ and their
  formal power series $F^{(T)}_m(x, t)$, $F^{(E)}_m(x, w)$, $F^{(EE)}_m(x, w_1, w_2)$, with
  unit evaluations and diagonal specialization.
- `Papers.arxiv_2606_05439.tileArcWeight`, `Papers.arxiv_2606_05439.tileWeightMatrix`,
  `Papers.arxiv_2606_05439.edgeArcWeight`, `Papers.arxiv_2606_05439.edgeWeightMatrix`,
  `Papers.arxiv_2606_05439.biEdgeArcWeight`, `Papers.arxiv_2606_05439.biEdgeWeightMatrix`,
  `Papers.arxiv_2606_05439.tileWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.edgeWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.biEdgeWeightMatrix_pow_succ`,
  `Papers.arxiv_2606_05439.tileWeightMatrix_resolvent`,
  `Papers.arxiv_2606_05439.edgeWeightMatrix_resolvent`,
  `Papers.arxiv_2606_05439.biEdgeWeightMatrix_resolvent`: monomial adjacency matrices for
  `DiGt(m)`, `DiGw(m)`, and `DiGw1w2(m)` and their matrix-power and resolvent identities.

## Source correspondence

Source file: `recto3.tex` (`arXiv:2606.05439`):
- General walk generating function `∑_{n ≥ 0} w(n) x^n = ((I - x A)⁻¹)_{1, N+2}` (`recto3.tex`,
  lines 316–320, 545–550): `walkCountSeries_eq_inv_apply`, `weightedAdjMatrix`,
  `weightedAdjMatrix_pow_apply`, `weightedWalkSeries_eq_inv_apply`.
- Automaton digraph `DiG(m)` with `START`, `alefBet m`, and `END` (`recto3.tex`, lines 309–315,
  327–329): `AutomatonVertex`, `automatonVertexEquivFin`, `grammarDigraph`,
  `grammarWordsEquivWalks`, `gridTilingsEquivWalks`, `tilingCount_eq_card_walk_succ`,
  `grammarDigraph_resolvent_eq_X_mul_sub_oneZ`, `grammarDigraph_resolvent_eq_X_mul_sub_one`.
- Weighted counting polynomials and generating functions (`recto3.tex`, lines 515–553):
  `tilePoly`, `edgePoly`, `biEdgePoly`, `tileGenSeries`, `edgeGenSeries`, `biEdgeGenSeries`,
  `tileWeightMatrix`, `edgeWeightMatrix`, `biEdgeWeightMatrix`, `tileWeightMatrix_pow_succ`,
  `edgeWeightMatrix_pow_succ`, `biEdgeWeightMatrix_pow_succ`, `tileWeightMatrix_resolvent`,
  `edgeWeightMatrix_resolvent`, `biEdgeWeightMatrix_resolvent`.

## Formalization Notes

- In `recto3.tex`, lines 313–314 (`arXiv:2606.05439`), after adjoining artificial vertices
  `START` and `END` with directed edges from `START` to starting letters and from all letters to
  `END`, the prose states that tilings of the `m × n` grid graph are in bijection with walks of
  length `n` in the directed graph. Because a legal `n`-letter word `w_0, ..., w_{n-1}` (`n ≥ 1`)
  traverses `START → w_0`, `n - 1` letter transitions, and `w_{n-1} → END`, the corresponding walk
  from `START` to `END` has length `n + 1` (`gridTilingsEquivWalks`), and the `(START, END)` entry
  of `(I - x A)⁻¹` equals `x (F_m(x) - 1)` (`grammarDigraph_resolvent_eq_X_mul_sub_one`). On the
  `3 × 3` grid (`m = 3, n = 3`), there are `34` walks of length `3` from `START` to `END` (`=
  a(3, 2)`) versus `322` rectangular tilings (`walkLength_three_ne_tilingCount_three_three`,
  `not_nonempty_gridTilings_equiv_walkLength_three`).
-/

public section

namespace Papers.arxiv_2606_05439

open Finset Function
open scoped Matrix

/-! ### Unweighted and Arc-Weighted Directed Walk Generating Series -/

section WalkGeneratingSeries

private lemma sum_finsetWalkLength_succ {W : Type*} [Fintype W] (D : Digraph W)
    [DecidableRel D.Adj] {R : Type*} [AddCommMonoid R] (k : ℕ) (u v : W)
    (g : TauCeti.ArrowWalk D.AdjHom u v → R) :
    ∑ p ∈ D.finsetWalkLength (k + 1) u v, g p =
      ∑ w : W, if hw : D.Adj w v then
        ∑ q ∈ D.finsetWalkLength k u w, g (q.cons ⟨hw⟩) else 0 := by
  classical
  rw [D.finsetWalkLength_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · exact Finset.sum_map _ _ _
    · exact Finset.sum_empty
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    split_ifs at hp₁ with hw₁
    · split_ifs at hp₂ with hw₂
      · simp only [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨q₁, _, hq₁⟩; rcases hp₂ with ⟨q₂, _, hq₂⟩
        have htl := congrArg (@Quiver.Path.toList W ⟨D.AdjHom⟩ u v) (hq₁.trans hq₂.symm)
        change w₁ :: @Quiver.Path.toList W ⟨D.AdjHom⟩ u w₁ q₁ =
          w₂ :: @Quiver.Path.toList W ⟨D.AdjHom⟩ u w₂ q₂ at htl
        exact hne (List.cons_eq_cons.mp htl).1
      · exact (Finset.notMem_empty p hp₂).elim
    · exact (Finset.notMem_empty p hp₁).elim

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any finite digraph `D` and commutative ring `R`, entry `(u, v)` of the formal power series
resolvent `(1 - X • (D.adjMatrix R).map C)⁻¹` enumerates directed walks from `u` to `v` in `D` by
length. -/
theorem walkCountSeries_eq_inv_apply (D : Digraph V) {R : Type*} [CommRing R] (u v : V) :
    ((1 - (PowerSeries.X : PowerSeries R) • (D.adjMatrix R).map PowerSeries.C)⁻¹) u v =
      PowerSeries.mk fun k ↦ (#(D.finsetWalkLength k u v) : R) := by
  ext k
  rw [coeff_inv_one_sub_X_smul_map_C, PowerSeries.coeff_mk,
    D.adjMatrix_pow_apply_eq_card_finsetWalkLength]

/-- The weighted adjacency matrix of a digraph `D` with decidable adjacency and arc-weight function
`wt : ∀ {u v : V}, D.AdjHom u v → R`, assigning `wt ⟨h⟩` when `h : D.Adj u v` and `0` otherwise. -/
def weightedAdjMatrix {W : Type*} (D : Digraph W) [DecidableRel D.Adj] {R : Type*} [Zero R]
    (wt : ∀ {u v : W}, D.AdjHom u v → R) : Matrix W W R :=
  fun u v ↦ if h : D.Adj u v then wt ⟨h⟩ else 0

/-- Definitional unfolding of `weightedAdjMatrix`. -/
theorem weightedAdjMatrix_def {W : Type*} (D : Digraph W) [DecidableRel D.Adj] {R : Type*} [Zero R]
    (wt : ∀ {u v : W}, D.AdjHom u v → R) :
    weightedAdjMatrix D wt = fun u v ↦ if h : D.Adj u v then wt ⟨h⟩ else 0 := by rfl

@[simp] theorem weightedAdjMatrix_apply {W : Type*} (D : Digraph W) [DecidableRel D.Adj]
    {R : Type*} [Zero R] (wt : ∀ {u v : W}, D.AdjHom u v → R) (u v : W) :
    weightedAdjMatrix D wt u v = if h : D.Adj u v then wt ⟨h⟩ else 0 := by rfl

/-- Evaluating `weightedAdjMatrix` on an existing arc `h : D.Adj u v` yields `wt ⟨h⟩`. -/
theorem weightedAdjMatrix_apply_of_adj {W : Type*} {D : Digraph W} [DecidableRel D.Adj]
    {R : Type*} [Zero R] (wt : ∀ {u v : W}, D.AdjHom u v → R) {u v : W} (h : D.Adj u v) :
    weightedAdjMatrix D wt u v = wt ⟨h⟩ := by simp [h]

/-- Evaluating `weightedAdjMatrix` on a non-arc `h : ¬ D.Adj u v` yields `0`. -/
theorem weightedAdjMatrix_apply_of_not_adj {W : Type*} {D : Digraph W} [DecidableRel D.Adj]
    {R : Type*} [Zero R] (wt : ∀ {u v : W}, D.AdjHom u v → R) {u v : W} (h : ¬ D.Adj u v) :
    weightedAdjMatrix D wt u v = 0 := by simp [h]

/-- Constant unit arc weights recover the unweighted `(0, 1)`-adjacency matrix `D.adjMatrix R`. -/
@[simp] theorem weightedAdjMatrix_const_one {W : Type*} (D : Digraph W) [DecidableRel D.Adj]
    (R : Type*) [Zero R] [One R] :
    weightedAdjMatrix D (fun _ ↦ (1 : R)) = D.adjMatrix R := by
  ext u v; simp [weightedAdjMatrix_apply, Digraph.adjMatrix_apply]

/-- Mapping a zero-preserving function across `weightedAdjMatrix D wt` pushes the arc weights
forward. -/
theorem map_weightedAdjMatrix {W : Type*} (D : Digraph W) [DecidableRel D.Adj]
    {R S : Type*} [Zero R] [Zero S] (wt : ∀ {u v : W}, D.AdjHom u v → R) (f : R → S)
    (hf0 : f 0 = 0) :
    (weightedAdjMatrix D wt).map f = weightedAdjMatrix D (fun e ↦ f (wt e)) := by
  ext u v; rw [Matrix.map_apply, weightedAdjMatrix_apply, weightedAdjMatrix_apply]
  split_ifs with h <;> [rfl; exact hf0]

/-- Over any semiring `R`, the `(u, v)` entry of `weightedAdjMatrix D wt ^ k` equals the sum of
multiplicative path weights `Quiver.Path.weight wt p` over all length-`k` directed walks `p` from
`u` to `v` in `D`. -/
theorem weightedAdjMatrix_pow_apply (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Semiring R]
    (wt : ∀ {u v : V}, D.AdjHom u v → R) (k : ℕ) (u v : V) :
    (weightedAdjMatrix D wt ^ k) u v =
      ∑ p ∈ D.finsetWalkLength k u v, @Quiver.Path.weight V ⟨D.AdjHom⟩ R _ wt u v p := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.one_apply_eq, D.finsetWalkLength_zero_self, Finset.sum_singleton]
      exact (@Quiver.Path.weight_nil V ⟨D.AdjHom⟩ R _ wt u).symm
    · rw [Matrix.one_apply_ne huv, D.finsetWalkLength_zero_of_ne huv, Finset.sum_empty]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, sum_finsetWalkLength_succ]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih u w, weightedAdjMatrix_apply]
    split_ifs with hw
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦
        (@Quiver.Path.weight_cons V ⟨D.AdjHom⟩ R _ wt u w v p ⟨hw⟩).symm
    · rw [mul_zero]

/-- Over any commutative ring `R`, entry `(u, v)` of the formal power series resolvent
`(1 - X • (weightedAdjMatrix D wt).map C)⁻¹` has `k`-th coefficient equal to the sum of
multiplicative path weights over all length-`k` directed walks from `u` to `v` in `D`. -/
theorem weightedWalkSeries_eq_inv_apply (D : Digraph V) [DecidableRel D.Adj] {R : Type*}
    [CommRing R] (wt : ∀ {u v : V}, D.AdjHom u v → R) (u v : V) :
    ((1 - (PowerSeries.X : PowerSeries R) • (weightedAdjMatrix D wt).map PowerSeries.C)⁻¹) u v =
      PowerSeries.mk fun k ↦
        ∑ p ∈ D.finsetWalkLength k u v, @Quiver.Path.weight V ⟨D.AdjHom⟩ R _ wt u v p := by
  ext k; rw [coeff_inv_one_sub_X_smul_map_C, PowerSeries.coeff_mk, weightedAdjMatrix_pow_apply]

end WalkGeneratingSeries

/-! ### Grammar Automaton Digraph `grammarDigraph m` and Walk-Length Bijection -/

section GrammarDigraph

/-- Vertices of the `(N + 2)`-state grammar automaton digraph for grid height `m`: an initial
vertex `start`, one vertex `letter L` for each cross-section letter `L` in `alefBet m`, and a
terminal vertex `finish`. -/
inductive AutomatonVertex (m : ℕ) : Type
  | start : AutomatonVertex m
  | letter (L : {L : Letter m // L ∈ alefBet m}) : AutomatonVertex m
  | finish : AutomatonVertex m
  deriving DecidableEq

/-- Decomposition equivalence splitting `AutomatonVertex m` into `start`, `alefBet m`, and
`finish`. -/
def automatonVertexEquivSum (m : ℕ) :
    AutomatonVertex m ≃ Unit ⊕ {L : Letter m // L ∈ alefBet m} ⊕ Unit where
  toFun
    | .start => Sum.inl ()
    | .letter L => Sum.inr (Sum.inl L)
    | .finish => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .start
    | Sum.inr (Sum.inl L) => .letter L
    | Sum.inr (Sum.inr ()) => .finish
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | L | ⟨⟩ <;> rfl

/-- Computable finite-type instance on `AutomatonVertex m`. -/
instance instFintypeAutomatonVertex (m : ℕ) : Fintype (AutomatonVertex m) :=
  Fintype.ofEquiv (Unit ⊕ {L : Letter m // L ∈ alefBet m} ⊕ Unit) (automatonVertexEquivSum m).symm

/-- The number of vertices in `AutomatonVertex m` is `#(alefBet m) + 2`. -/
@[simp] theorem card_automatonVertex (m : ℕ) :
    Fintype.card (AutomatonVertex m) = #(alefBet m) + 2 := by
  rw [Fintype.card_congr (automatonVertexEquivSum m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_coe]; omega

/-- For `1 ≤ m`, `AutomatonVertex m` has cardinality `2 * 3 ^ (m - 1) + 2`. -/
theorem card_automatonVertex_eq {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (AutomatonVertex m) = 2 * 3 ^ (m - 1) + 2 := by
  rw [card_automatonVertex, card_alefBet hm]

/-- Explicit numbering equivalence `AutomatonVertex m ≃ Fin (#(alefBet m) + 2)` sending `start` to
`0` and `finish` to `Fin.last (#(alefBet m) + 1)`. -/
noncomputable def automatonVertexEquivFin (m : ℕ) :
    AutomatonVertex m ≃ Fin (#(alefBet m) + 2) :=
  let eL : {L : Letter m // L ∈ alefBet m} ≃ Fin #(alefBet m) :=
    (Fintype.equivFin {L : Letter m // L ∈ alefBet m}).trans (finCongr (Fintype.card_coe _))
  { toFun := fun v ↦ match v with
      | .start => ⟨0, by omega⟩
      | .letter L => ⟨(eL L).val + 1, by have := (eL L).isLt; omega⟩
      | .finish => Fin.last (#(alefBet m) + 1)
    invFun := fun i ↦
      if h0 : i.val = 0 then .start
      else if h1 : i.val ≤ #(alefBet m) then .letter (eL.symm ⟨i.val - 1, by omega⟩)
      else .finish
    left_inv := fun v ↦ by
      cases v with
      | start => simp
      | letter L =>
        have hlt := (eL L).isLt
        have hne : (eL L).val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hle : (eL L).val + 1 ≤ #(alefBet m) := by omega
        simp only [hne, ↓reduceDIte, hle, Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
      | finish =>
        have hne : (#(alefBet m) + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
        have hgt : ¬ (#(alefBet m) + 1 ≤ #(alefBet m)) := by omega
        simp only [Fin.val_last, hne, ↓reduceDIte, hgt]
    right_inv := fun i ↦ by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
      · by_cases h1 : i.val ≤ #(alefBet m)
        · simp only [h0, ↓reduceDIte, h1, Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)
        · simp only [h0, ↓reduceDIte, h1]
          exact Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega) }

@[simp] theorem automatonVertexEquivFin_start (m : ℕ) :
    automatonVertexEquivFin m .start = ⟨0, by omega⟩ := by rfl

@[simp] theorem automatonVertexEquivFin_finish (m : ℕ) :
    automatonVertexEquivFin m .finish = Fin.last (#(alefBet m) + 1) := by rfl

/-- The directed graph `grammarDigraph m` on `AutomatonVertex m`: arcs go from `start` to starting
letters, between letters in `alefBet m` according to `followers`, and from every letter in
`alefBet m` to `finish`. -/
def grammarDigraph (m : ℕ) : Digraph (AutomatonVertex m) where
  Adj
    | .start, .letter L => L.1 ∈ startingLetters m
    | .letter L₁, .letter L₂ => L₂.1 ∈ followers L₁.1
    | .letter _, .finish => True
    | _, _ => False

/-- Computable decidability of adjacency in `grammarDigraph m`. -/
instance instDecidableRelGrammarDigraphAdj (m : ℕ) : DecidableRel (grammarDigraph m).Adj
  | .start, .start => isFalse (by exact not_false)
  | .start, .letter L => inferInstanceAs (Decidable (L.1 ∈ startingLetters m))
  | .start, .finish => isFalse (by exact not_false)
  | .letter _, .start => isFalse (by exact not_false)
  | .letter L₁, .letter L₂ => inferInstanceAs (Decidable (L₂.1 ∈ followers L₁.1))
  | .letter _, .finish => isTrue (by trivial)
  | .finish, .start => isFalse (by exact not_false)
  | .finish, .letter _ => isFalse (by exact not_false)
  | .finish, .finish => isFalse (by exact not_false)

@[simp, grind =] theorem grammarDigraph_adj_start_letter {m : ℕ}
    (L : {L : Letter m // L ∈ alefBet m}) :
    (grammarDigraph m).Adj .start (.letter L) ↔ L.1 ∈ startingLetters m := by rfl

@[simp, grind =] theorem grammarDigraph_adj_letter_letter {m : ℕ}
    (L₁ L₂ : {L : Letter m // L ∈ alefBet m}) :
    (grammarDigraph m).Adj (.letter L₁) (.letter L₂) ↔ L₂.1 ∈ followers L₁.1 := by rfl

@[simp] theorem grammarDigraph_adj_letter_finish {m : ℕ} (L : {L : Letter m // L ∈ alefBet m}) :
    (grammarDigraph m).Adj (.letter L) .finish := by trivial

@[simp] theorem not_grammarDigraph_adj_start_right {m : ℕ} (u : AutomatonVertex m) :
    ¬ (grammarDigraph m).Adj u .start := by cases u <;> exact not_false

@[simp] theorem not_grammarDigraph_adj_finish_left {m : ℕ} (v : AutomatonVertex m) :
    ¬ (grammarDigraph m).Adj .finish v := by cases v <;> exact not_false

@[simp] theorem not_grammarDigraph_adj_start_finish (m : ℕ) :
    ¬ (grammarDigraph m).Adj .start .finish := by exact not_false

private lemma arrowWalk_cons_cases {m : ℕ} {s t : AutomatonVertex m} {k : ℕ}
    (p : TauCeti.ArrowWalk (grammarDigraph m).AdjHom s t) (hp : p.length = k + 1) :
    ∃ (u : AutomatonVertex m) (q : TauCeti.ArrowWalk (grammarDigraph m).AdjHom s u)
      (e : (grammarDigraph m).AdjHom u t), p = q.cons e ∧ q.length = k := by
  cases p with
  | nil => exact absurd hp.symm (Nat.succ_ne_zero k)
  | cons q e => rename_i u; exact ⟨u, q, e, rfl, Nat.succ.inj hp⟩

private lemma arrowWalk_length_one_cases {m : ℕ} {t : AutomatonVertex m}
    (p : TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start t) (hp : p.length = 1) :
    ∃ e : (grammarDigraph m).AdjHom .start t,
      p = (TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) .start).cons e := by
  obtain ⟨_, q₀, e, rfl, hq₀⟩ := arrowWalk_cons_cases p hp
  cases q₀ with
  | nil => exact ⟨e, rfl⟩
  | cons _ _ => exact absurd hq₀ (Nat.succ_ne_zero _)

private lemma no_pos_walk_to_start {m : ℕ} {u : AutomatonVertex m}
    (p : TauCeti.ArrowWalk (grammarDigraph m).AdjHom u .start) (hp : 0 < p.length) : False := by
  obtain ⟨w, _, e, _, _⟩ :=
    arrowWalk_cons_cases p (Nat.exists_eq_succ_of_ne_zero hp.ne').choose_spec
  exact not_grammarDigraph_adj_start_right w e.down

/-- The finset of length-`0` walks from `start` to `finish` in `grammarDigraph m` is empty. -/
@[simp] theorem finsetWalkLength_zero_start_finish (m : ℕ) :
    (grammarDigraph m).finsetWalkLength 0 .start .finish = ∅ :=
  (grammarDigraph m).finsetWalkLength_zero_of_ne fun h ↦ nomatch h

/-- There are `0` walks of length `0` from `start` to `finish` in `grammarDigraph m`. -/
theorem card_finsetWalkLength_zero_start_finish (m : ℕ) :
    #((grammarDigraph m).finsetWalkLength 0 .start .finish) = 0 := by
  rw [finsetWalkLength_zero_start_finish, Finset.card_empty]

/-- The finset of length-`1` walks from `start` to `finish` in `grammarDigraph m` is empty. -/
@[simp] theorem finsetWalkLength_one_start_finish (m : ℕ) :
    (grammarDigraph m).finsetWalkLength 1 .start .finish = ∅ := by
  ext p; rw [Digraph.mem_finsetWalkLength_iff]
  simp only [Finset.notMem_empty, iff_false]
  intro hlen
  obtain ⟨e, _⟩ := arrowWalk_length_one_cases p hlen
  exact not_grammarDigraph_adj_start_finish m e.down

/-- There are `0` walks of length `1` from `start` to `finish` in `grammarDigraph m`. -/
theorem card_finsetWalkLength_one_start_finish (m : ℕ) :
    #((grammarDigraph m).finsetWalkLength 1 .start .finish) = 0 := by
  rw [finsetWalkLength_one_start_finish, Finset.card_empty]

private def prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m} (hw : IsGrammarWord w) :
    (j : ℕ) → (hj : j < n) →
      TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start
        (.letter ⟨w ⟨j, hj⟩,
          mem_alefBet_of_mem_grammarWords hm (mem_grammarWords_iff.mpr hw) ⟨j, hj⟩⟩)
  | 0, hj =>
      (TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) AutomatonVertex.start).cons
        ⟨by exact hw.1 hj⟩
  | j + 1, hj =>
      (prefixWalk hm hw j (Nat.lt_of_succ_lt hj)).cons
        ⟨by exact hw.2 ⟨j, Nat.lt_of_succ_lt hj⟩ hj⟩

private lemma prefixWalk_zero {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) (hj : 0 < n) :
    prefixWalk hm hw 0 hj =
      (TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) AutomatonVertex.start).cons
        ⟨by exact hw.1 hj⟩ := rfl

private lemma prefixWalk_succ {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) (j : ℕ) (hj : j + 1 < n) :
    prefixWalk hm hw (j + 1) hj =
      (prefixWalk hm hw j (Nat.lt_of_succ_lt hj)).cons
        ⟨by exact hw.2 ⟨j, Nat.lt_of_succ_lt hj⟩ hj⟩ := rfl

private lemma length_prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) :
    ∀ (j : ℕ) (hj : j < n), (prefixWalk hm hw j hj).length = j + 1
  | 0, _ => by rw [prefixWalk_zero]; rfl
  | j + 1, hj => by
      rw [prefixWalk_succ]
      exact congrArg Nat.succ (length_prefixWalk hm hw j (Nat.lt_of_succ_lt hj))

private def walkOfGrammarWordAux {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin n → Letter m)
    (hw : IsGrammarWord w) :
    TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start .finish :=
  (prefixWalk hm hw (n - 1) (by omega)).cons
    (⟨by trivial⟩ : (grammarDigraph m).AdjHom _ .finish)

private lemma length_walkOfGrammarWordAux {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : Fin n → Letter m) (hw : IsGrammarWord w) :
    (walkOfGrammarWordAux hm hn w hw).length = n + 1 := by
  change (prefixWalk hm hw (n - 1) (by omega)).length + 1 = n + 1
  rw [length_prefixWalk]; omega

private def vertexLetter? {m : ℕ} : AutomatonVertex m → Option (Letter m)
  | .letter L => some L.1
  | _ => none

private def walkLetters {m : ℕ} {u v : AutomatonVertex m}
    (p : TauCeti.ArrowWalk (grammarDigraph m).AdjHom u v) : List (Letter m) :=
  p.vertices.filterMap vertexLetter?

private lemma walkLetters_nil_start (m : ℕ) :
    walkLetters (TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) .start) = [] := rfl

private lemma walkLetters_cons_letter {m : ℕ} {u w : AutomatonVertex m}
    {L : {L : Letter m // L ∈ alefBet m}}
    (q : TauCeti.ArrowWalk (grammarDigraph m).AdjHom u w)
    (e : (grammarDigraph m).AdjHom w (.letter L)) :
    walkLetters (q.cons e) = walkLetters q ++ [L.1] := by
  rw [walkLetters, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.filterMap_append]
  rfl

private lemma walkLetters_cons_finish {m : ℕ} {u w : AutomatonVertex m}
    (q : TauCeti.ArrowWalk (grammarDigraph m).AdjHom u w)
    (e : (grammarDigraph m).AdjHom w .finish) :
    walkLetters (q.cons e) = walkLetters q := by
  rw [walkLetters, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.filterMap_append]
  exact List.append_nil _

private lemma length_walkLetters_prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) :
    ∀ (j : ℕ) (hj : j < n), (walkLetters (prefixWalk hm hw j hj)).length = j + 1
  | 0, _ => by rw [prefixWalk_zero, walkLetters_cons_letter, walkLetters_nil_start]; rfl
  | j + 1, hj => by
      rw [prefixWalk_succ, walkLetters_cons_letter, List.length_append,
        length_walkLetters_prefixWalk hm hw j (Nat.lt_of_succ_lt hj)]; rfl

private lemma getElem_walkLetters_prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) :
    ∀ (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < (walkLetters (prefixWalk hm hw j hj)).length),
      (walkLetters (prefixWalk hm hw j hj))[i] =
        w ⟨i, by rw [length_walkLetters_prefixWalk] at hi; omega⟩
  | 0, hj, i, hi => by
      have hlen0 := length_walkLetters_prefixWalk hm hw 0 hj
      have hi0 : i = 0 := by omega
      subst hi0
      simp [prefixWalk_zero, walkLetters_cons_letter, walkLetters_nil_start]
  | j + 1, hj, i, hi => by
      have hlen := length_walkLetters_prefixWalk hm hw j (Nat.lt_of_succ_lt hj)
      have hi' : i < j + 2 := by rw [length_walkLetters_prefixWalk] at hi; exact hi
      have hstep : walkLetters (prefixWalk hm hw (j + 1) hj) =
          walkLetters (prefixWalk hm hw j (Nat.lt_of_succ_lt hj)) ++ [w ⟨j + 1, hj⟩] := by
        rw [prefixWalk_succ, walkLetters_cons_letter]
      have hib : i < (walkLetters (prefixWalk hm hw j (Nat.lt_of_succ_lt hj)) ++
          [w ⟨j + 1, hj⟩]).length := by rw [List.length_append, hlen]; exact hi'
      have hget : (walkLetters (prefixWalk hm hw (j + 1) hj))[i]'hi =
          (walkLetters (prefixWalk hm hw j (Nat.lt_of_succ_lt hj)) ++
            [w ⟨j + 1, hj⟩])[i]'hib := by simp only [hstep]
      rw [hget]
      by_cases hlt : i < (walkLetters (prefixWalk hm hw j (Nat.lt_of_succ_lt hj))).length
      · rw [List.getElem_append_left hlt]
        exact getElem_walkLetters_prefixWalk hm hw j (Nat.lt_of_succ_lt hj) i hlt
      · have hieq : i = j + 1 := by omega
        subst hieq
        rw [List.getElem_append_right (by omega)]
        have hidx : j + 1 - (walkLetters (prefixWalk hm hw j (Nat.lt_of_succ_lt hj))).length = 0 :=
          by omega
        simp [hidx]

private lemma walk_to_letter_props {m : ℕ} :
    ∀ (k : ℕ) (L : {L : Letter m // L ∈ alefBet m})
      (q : TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start (.letter L)),
      q.length = k + 1 →
      ∃ hlen : (walkLetters q).length = k + 1,
        (walkLetters q)[k]'(by omega) = L.1 ∧
        (walkLetters q)[0]'(by omega) ∈ startingLetters m ∧
        ∀ (i : ℕ) (hi : i + 1 < k + 1),
          (walkLetters q)[i + 1]'(by omega) ∈ followers ((walkLetters q)[i]'(by omega))
  | 0, L, q, hq => by
      obtain ⟨e, rfl⟩ := arrowWalk_length_one_cases q hq
      have hwl :
          walkLetters ((TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) .start).cons e) =
            [L.1] := by
        rw [walkLetters_cons_letter, walkLetters_nil_start]; rfl
      refine ⟨by rw [hwl]; rfl, by simp [hwl], ?_, fun i hi ↦ absurd hi (by omega)⟩
      simpa [hwl] using e.down
  | k + 1, L, q, hq => by
      obtain ⟨u, q', e, rfl, hq'⟩ := arrowWalk_cons_cases q hq
      cases u with
      | start => exact (no_pos_walk_to_start q' (by omega)).elim
      | finish => exact (not_grammarDigraph_adj_finish_left _ e.down).elim
      | letter L' =>
        obtain ⟨hlen', hlast', h0', hfol'⟩ := walk_to_letter_props k L' q' hq'
        have hwl := walkLetters_cons_letter q' e
        have hlen : (walkLetters (q'.cons e)).length = k + 1 + 1 := by
          rw [hwl, List.length_append, hlen']; rfl
        refine ⟨hlen, ?_, ?_, ?_⟩
        · simp only [hwl]; rw [List.getElem_append_right (by omega)]; simp [hlen']
        · simp only [hwl]; rw [List.getElem_append_left (by omega)]; exact h0'
        · intro i hi
          simp only [hwl]
          by_cases hik : i + 1 < k + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact hfol' i hik
          · have hieq : i = k := by omega
            subst hieq
            have h1 : (walkLetters q' ++ [L.1])[i + 1]'(by simp [hlen']) = L.1 := by
              rw [List.getElem_append_right (by omega)]; simp [hlen']
            have h2 : (walkLetters q' ++ [L.1])[i]'(by simp [hlen']) = L'.1 := by
              rw [List.getElem_append_left (by omega)]; exact hlast'
            rw [h1, h2]
            exact e.down

private lemma vertices_eq_prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) :
    ∀ (j : ℕ) (hj : j < n) (L : {L : Letter m // L ∈ alefBet m})
      (q : TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start (.letter L)),
      q.length = j + 1 →
      (∀ (i : ℕ) (hi : i ≤ j) (hilen : i < (walkLetters q).length),
        (walkLetters q)[i]'hilen = w ⟨i, by omega⟩) →
      L.1 = w ⟨j, hj⟩ ∧ q.vertices = (prefixWalk hm hw j hj).vertices
  | 0, hj, L, q, hq, hmatch => by
      obtain ⟨e, rfl⟩ := arrowWalk_length_one_cases q hq
      have hwl :
          walkLetters ((TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom) .start).cons e) =
            [L.1] := by
        rw [walkLetters_cons_letter, walkLetters_nil_start]; rfl
      have h0lt :
          0 < (walkLetters ((TauCeti.ArrowWalk.nil (Q := (grammarDigraph m).AdjHom)
            .start).cons e)).length := by simp [hwl]
      have hL : L.1 = w ⟨0, hj⟩ := by simpa [hwl] using hmatch 0 le_rfl h0lt
      have hsub : L = ⟨w ⟨0, hj⟩,
          mem_alefBet_of_mem_grammarWords hm (mem_grammarWords_iff.mpr hw) ⟨0, hj⟩⟩ :=
        Subtype.ext hL
      refine ⟨hL, ?_⟩
      rw [prefixWalk_zero]
      change [AutomatonVertex.start, AutomatonVertex.letter L] =
        [AutomatonVertex.start, AutomatonVertex.letter _]
      rw [hsub]
  | j + 1, hj, L, q, hq, hmatch => by
      obtain ⟨u, q', e, rfl, hq'⟩ := arrowWalk_cons_cases q hq
      cases u with
      | start => exact (no_pos_walk_to_start q' (by omega)).elim
      | finish => exact (not_grammarDigraph_adj_finish_left _ e.down).elim
      | letter L' =>
        obtain ⟨hlen', _, _, _⟩ := walk_to_letter_props j L' q' hq'
        have hwl := walkLetters_cons_letter q' e
        have hmatch' : ∀ (i : ℕ) (hi : i ≤ j) (hilen : i < (walkLetters q').length),
            (walkLetters q')[i]'hilen = w ⟨i, by omega⟩ := by
          intro i hi hilen
          have htot : i < (walkLetters (q'.cons e)).length := by simp [hwl]; omega
          have hm_i := hmatch i (by omega) htot
          simp only [hwl] at hm_i
          rwa [List.getElem_append_left hilen] at hm_i
        obtain ⟨_, hverts'⟩ :=
          vertices_eq_prefixWalk hm hw j (Nat.lt_of_succ_lt hj) L' q' hq' hmatch'
        have htot_last : j + 1 < (walkLetters (q'.cons e)).length := by simp [hwl, hlen']
        have hL : L.1 = w ⟨j + 1, hj⟩ := by
          have hm_last := hmatch (j + 1) le_rfl htot_last
          simp only [hwl] at hm_last
          rw [List.getElem_append_right (by omega)] at hm_last
          simpa [hlen'] using hm_last
        have hsub : L = ⟨w ⟨j + 1, hj⟩,
            mem_alefBet_of_mem_grammarWords hm (mem_grammarWords_iff.mpr hw) ⟨j + 1, hj⟩⟩ :=
          Subtype.ext hL
        refine ⟨hL, ?_⟩
        rw [TauCeti.ArrowWalk.vertices_cons, hverts', prefixWalk_succ,
          TauCeti.ArrowWalk.vertices_cons, hsub]

private lemma walk_to_finish_props {m n : ℕ} (hn : 1 ≤ n)
    (p : TauCeti.ArrowWalk (grammarDigraph m).AdjHom .start .finish) (hp : p.length = n + 1) :
    ∃ hlen : (walkLetters p).length = n,
      IsGrammarWord (fun k : Fin n ↦ (walkLetters p)[k.val]'(by omega)) := by
  obtain ⟨u, q, e, rfl, hq⟩ := arrowWalk_cons_cases p hp
  cases u with
  | start => exact (not_grammarDigraph_adj_start_finish m e.down).elim
  | finish => exact (not_grammarDigraph_adj_finish_left _ e.down).elim
  | letter L =>
    obtain ⟨hlen, _, h0, hfol⟩ := walk_to_letter_props (n - 1) L q (by omega)
    have hlen_p : (walkLetters (q.cons e)).length = n := by rw [walkLetters_cons_finish]; omega
    refine ⟨hlen_p, ?_⟩
    rw [isGrammarWord_def]; simp only [walkLetters_cons_finish]
    exact ⟨fun _ ↦ h0, fun k hk ↦ hfol k.val (by omega)⟩

/-- Explicit bijection between legal length-`n` grammar words `grammarWords m n` and directed walks
of length `n + 1` from `start` to `finish` in `grammarDigraph m` (`1 ≤ m`, `1 ≤ n`). -/
noncomputable def grammarWordsEquivWalks {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    grammarWords m n ≃ (grammarDigraph m).finsetWalkLength (n + 1) .start .finish where
  toFun w :=
    ⟨walkOfGrammarWordAux hm hn w.1 (mem_grammarWords_iff.mp w.2),
      Digraph.mem_finsetWalkLength_iff.mpr
        (length_walkOfGrammarWordAux hm hn w.1 (mem_grammarWords_iff.mp w.2))⟩
  invFun p :=
    let hp := Digraph.mem_finsetWalkLength_iff.mp p.2
    let hprops := walk_to_finish_props hn p.1 hp
    ⟨fun k : Fin n ↦ (walkLetters p.1)[k.val]'(by have := hprops.1; omega),
      mem_grammarWords_iff.mpr hprops.2⟩
  left_inv w := by
    apply Subtype.ext; funext k
    have hw := mem_grammarWords_iff.mp w.2
    have hlen_p : (walkLetters (walkOfGrammarWordAux hm hn w.1 hw)).length = n := by
      rw [walkOfGrammarWordAux, walkLetters_cons_finish, length_walkLetters_prefixWalk]; omega
    have hk_lt : k.val < (walkLetters (prefixWalk hm hw (n - 1) (by omega))).length := by
      rw [length_walkLetters_prefixWalk]; have := k.isLt; omega
    have heq :
        (walkLetters (walkOfGrammarWordAux hm hn w.1 hw))[k.val]'(by rw [hlen_p]; exact k.isLt) =
          (walkLetters (prefixWalk hm hw (n - 1) (by omega)))[k.val]'hk_lt := by
      simp only [walkOfGrammarWordAux, walkLetters_cons_finish]
    exact heq.trans (getElem_walkLetters_prefixWalk hm hw (n - 1) (by omega) k.val hk_lt)
  right_inv p := by
    apply Subtype.ext; apply TauCeti.ArrowWalk.vertices_injective
    rcases p with ⟨p, hp_mem⟩
    have hp := Digraph.mem_finsetWalkLength_iff.mp hp_mem
    have hprops := walk_to_finish_props hn p hp
    let w : Fin n → Letter m := fun k ↦ (walkLetters p)[k.val]'(by have := hprops.1; omega)
    have hw : IsGrammarWord w := hprops.2
    change (walkOfGrammarWordAux hm hn w hw).vertices = p.vertices
    obtain ⟨u, q, e, rfl, hq₀⟩ := arrowWalk_cons_cases p hp
    cases u with
    | start => exact (not_grammarDigraph_adj_start_finish m e.down).elim
    | finish => exact (not_grammarDigraph_adj_finish_left _ e.down).elim
    | letter L =>
      have hmatch : ∀ (i : ℕ) (hi : i ≤ n - 1) (hilen : i < (walkLetters q).length),
          (walkLetters q)[i]'hilen = w ⟨i, by omega⟩ := by
        intro i hi hilen; dsimp only [w]; simp only [walkLetters_cons_finish]
      obtain ⟨_, hverts⟩ := vertices_eq_prefixWalk hm hw (n - 1) (by omega) L q (by omega) hmatch
      rw [walkOfGrammarWordAux, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, hverts]

/-- Composed bijection between `m × n` rectangular grid tilings `gridTilings m n` and directed
walks of length `n + 1` from `start` to `finish` in `grammarDigraph m` (`1 ≤ m`, `1 ≤ n`). -/
noncomputable def gridTilingsEquivWalks {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gridTilings m n ≃ (grammarDigraph m).finsetWalkLength (n + 1) .start .finish :=
  (gridTilingsEquivGrammarWords hm n).trans (grammarWordsEquivWalks hm hn)

/-- For `1 ≤ m` and `1 ≤ n`, the number `tilingCount m n` of rectangular tilings of the `m × n`
grid equals the number of directed walks of length `n + 1` from `start` to `finish` in
`grammarDigraph m`. -/
theorem tilingCount_eq_card_walk_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tilingCount m n = #((grammarDigraph m).finsetWalkLength (n + 1) .start .finish) := by
  rw [tilingCount_eq_card_grammarWords hm n, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (grammarWordsEquivWalks hm hn)

/-- Over `ℤ` (`1 ≤ m`), the `(start, finish)` entry of the formal power series resolvent of
`(grammarDigraph m).adjMatrix ℤ` equals `X * (tilingSeriesZ m - 1)`. -/
theorem grammarDigraph_resolvent_eq_X_mul_sub_oneZ {m : ℕ} (hm : 1 ≤ m) :
    ((1 - (PowerSeries.X : PowerSeries ℤ) • ((grammarDigraph m).adjMatrix ℤ).map PowerSeries.C)⁻¹)
        .start .finish =
      PowerSeries.X * (tilingSeriesZ m - 1) := by
  rw [walkCountSeries_eq_inv_apply]; ext k; rw [PowerSeries.coeff_mk]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_tilingSeriesZ]
    cases k with
    | zero => simp [tilingCount_zero_right]
    | succ n => rw [← tilingCount_eq_card_walk_succ hm (Nat.succ_pos n)]; simp

/-- Over `ℚ` (`1 ≤ m`), the `(start, finish)` entry of the formal power series resolvent of
`(grammarDigraph m).adjMatrix ℚ` equals `X * (tilingSeries m - 1)`. -/
theorem grammarDigraph_resolvent_eq_X_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((1 - (PowerSeries.X : PowerSeries ℚ) • ((grammarDigraph m).adjMatrix ℚ).map PowerSeries.C)⁻¹)
        .start .finish =
      PowerSeries.X * (tilingSeries m - 1) := by
  rw [walkCountSeries_eq_inv_apply]; ext k; rw [PowerSeries.coeff_mk]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_tilingSeries]
    cases k with
    | zero => simp [tilingCount_zero_right]
    | succ n => rw [← tilingCount_eq_card_walk_succ hm (Nat.succ_pos n)]; simp

/-- Reindexing `(grammarDigraph m).adjMatrix ℚ` along `automatonVertexEquivFin m` onto
`Fin (#(alefBet m) + 2)` places `X * (tilingSeries m - 1)` at entry
`(0, Fin.last (#(alefBet m) + 1))`. -/
theorem grammarDigraph_resolvent_fin_apply {m : ℕ} (hm : 1 ≤ m) :
    let A := ((grammarDigraph m).adjMatrix ℚ).reindex
      (automatonVertexEquivFin m) (automatonVertexEquivFin m)
    ((1 - (PowerSeries.X : PowerSeries ℚ) • A.map PowerSeries.C)⁻¹)
        ⟨0, by omega⟩ (Fin.last (#(alefBet m) + 1)) =
      PowerSeries.X * (tilingSeries m - 1) := by
  intro A; rw [← grammarDigraph_resolvent_eq_X_mul_sub_one hm]; ext k
  rw [coeff_inv_one_sub_X_smul_map_C, coeff_inv_one_sub_X_smul_map_C]
  have hre : A = Matrix.reindexRingEquiv ℚ (automatonVertexEquivFin m)
      ((grammarDigraph m).adjMatrix ℚ) := rfl
  rw [hre, ← map_pow]
  change ((grammarDigraph m).adjMatrix ℚ ^ k)
      ((automatonVertexEquivFin m).symm ⟨0, by omega⟩)
      ((automatonVertexEquivFin m).symm (Fin.last (#(alefBet m) + 1))) =
    ((grammarDigraph m).adjMatrix ℚ ^ k) .start .finish
  have hs : (automatonVertexEquivFin m).symm ⟨0, by omega⟩ = .start := by
    rw [← automatonVertexEquivFin_start m, Equiv.symm_apply_apply]
  have hf : (automatonVertexEquivFin m).symm (Fin.last (#(alefBet m) + 1)) = .finish := by
    rw [← automatonVertexEquivFin_finish m, Equiv.symm_apply_apply]
  rw [hs, hf]

/-! ### Counterexample on the `3 × 3` Grid (`34` Length-`3` Walks vs `322` Tilings) -/

private lemma card_grammarWords_succ {m n : ℕ} (hn : 1 ≤ n) :
    #(grammarWords m (n + 1)) =
      ∑ w ∈ grammarWords m n, #(followers (w ⟨n - 1, by omega⟩)) := by
  have hbij : #(grammarWords m (n + 1)) =
      #((grammarWords m n).sigma fun w ↦ followers (w ⟨n - 1, by omega⟩)) := by
    refine Finset.card_bij
      (fun u _ ↦ ⟨fun k : Fin n ↦ u k.castSucc, u (Fin.last n)⟩)
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
    · have hu' := mem_grammarWords_iff.mp hu
      rw [Finset.mem_sigma, mem_grammarWords_iff]
      refine ⟨⟨fun _ ↦ hu'.1 (by omega), fun k hk ↦ ?_⟩, ?_⟩
      · exact hu'.2 k.castSucc (by rw [Fin.val_castSucc]; omega)
      · have hstep := hu'.2 ⟨n - 1, by omega⟩ (by dsimp; omega)
        have hlast : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
        have hprev : (⟨n - 1, by omega⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
          Fin.ext rfl
        rwa [hlast, ← hprev] at hstep
    · rcases Sigma.mk.inj_iff.mp hEq with ⟨hinit, hlast⟩
      funext j
      exact Fin.lastCases (eq_of_heq hlast) (fun k ↦ congrFun hinit k) j
    · rcases p with ⟨w, L⟩
      rw [Finset.mem_sigma, mem_grammarWords_iff] at hp
      rcases hp with ⟨hw, hL⟩
      let u : Fin (n + 1) → Letter m := Fin.lastCases L w
      have hu_cast : ∀ j : Fin n, u j.castSucc = w j := fun j ↦ by simp [u]
      have hu_last : u (Fin.last n) = L := by simp [u]
      refine ⟨u, mem_grammarWords_iff.mpr ?_, Sigma.ext (funext hu_cast) (heq_of_eq hu_last)⟩
      rw [isGrammarWord_def]
      refine ⟨fun _ ↦ ?_, fun k hk ↦ ?_⟩
      · have h0 : u ⟨0, Nat.succ_pos n⟩ = w ⟨0, by omega⟩ :=
          (congrArg u (Fin.ext rfl :
            (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc)).trans
            (hu_cast _)
        rw [h0]; exact hw.1 (by omega)
      · by_cases hkn : k.val + 1 < n
        · have hk1 : u k = w ⟨k.val, by omega⟩ :=
            (congrArg u (Fin.ext rfl : k = (⟨k.val, by omega⟩ : Fin n).castSucc)).trans (hu_cast _)
          have hk2 : u ⟨k.val + 1, hk⟩ = w ⟨k.val + 1, hkn⟩ :=
            (congrArg u (Fin.ext rfl :
              (⟨k.val + 1, hk⟩ : Fin (n + 1)) = (⟨k.val + 1, hkn⟩ : Fin n).castSucc)).trans
              (hu_cast _)
          rw [hk1, hk2]; exact hw.2 ⟨k.val, by omega⟩ hkn
        · have hk1 : u k = w ⟨n - 1, by omega⟩ :=
            (congrArg u (Fin.ext (by dsimp; omega) :
              k = (⟨n - 1, by omega⟩ : Fin n).castSucc)).trans (hu_cast _)
          have hk2 : u ⟨k.val + 1, hk⟩ = L :=
            (congrArg u (Fin.ext (by dsimp; omega) :
              (⟨k.val + 1, hk⟩ : Fin (n + 1)) = Fin.last n)).trans hu_last
          rw [hk1, hk2]; exact hL
  rw [hbij, Finset.card_sigma]

private lemma card_grammarWords_one_sum (m : ℕ) (f : Letter m → ℕ) :
    ∑ w ∈ grammarWords m 1, f (w ⟨0, Nat.zero_lt_one⟩) = ∑ L₀ ∈ startingLetters m, f L₀ := by
  refine Finset.sum_bij (fun w _ ↦ w ⟨0, Nat.zero_lt_one⟩)
    (fun w hw ↦ (mem_grammarWords_iff.mp hw).1 Nat.zero_lt_one)
    (fun w₁ _ w₂ _ hEq ↦ funext fun k ↦ (Fin.ext (by omega) : k = ⟨0, Nat.zero_lt_one⟩) ▸ hEq)
    (fun L₀ hL₀ ↦ ⟨fun _ ↦ L₀,
      mem_grammarWords_iff.mpr ⟨fun _ ↦ hL₀, fun _ hk ↦ absurd hk (by omega)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_grammarWords_two_sum (m : ℕ) (f : Letter m → ℕ) :
    ∑ w ∈ grammarWords m 2, f (w ⟨1, by decide⟩) =
      ∑ L₀ ∈ startingLetters m, ∑ L₁ ∈ followers L₀, f L₁ := by
  have hbij : ∑ w ∈ grammarWords m 2, f (w ⟨1, by decide⟩) =
      ∑ p ∈ (startingLetters m).sigma followers, f p.2 := by
    refine Finset.sum_bij (fun w _ ↦ ⟨w 0, w 1⟩)
      (fun w hw ↦ Finset.mem_sigma.mpr
        ⟨(mem_grammarWords_iff.mp hw).1 (by decide),
         (mem_grammarWords_iff.mp hw).2 0 (by decide)⟩)
      (fun w₁ _ w₂ _ hEq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Sigma.mk.inj_iff.mp hEq with ⟨h0, h1⟩
      have h1' : w₁ 1 = w₂ 1 := eq_of_heq h1
      funext ⟨k, hk⟩; rcases k with _ | _ | k <;> [exact h0; exact h1'; omega]
    · rcases p with ⟨L₀, L₁⟩; rw [Finset.mem_sigma] at hp
      refine ⟨fun k ↦ if k.val = 0 then L₀ else L₁,
        mem_grammarWords_iff.mpr ⟨fun _ ↦ hp.1, fun ⟨k, _⟩ hk2 ↦ ?_⟩, rfl⟩
      rcases k with _ | k <;> [exact hp.2; (dsimp at hk2; omega)]
  rw [hbij, Finset.sum_sigma]

private def horizFollowerCount3 (H : Finset (Fin 4)) : ℕ :=
  if H = {0, 3} then 5 else if H = {0, 1, 3} then 8 else if H = {0, 2, 3} then 8 else 13

private lemma horiz3_cases :
    ∀ H : Finset (Fin 4), (0 : Fin 4) ∈ H → (3 : Fin 4) ∈ H →
      H = {0, 3} ∨ H = {0, 1, 3} ∨ H = {0, 2, 3} ∨ H = {0, 1, 2, 3} := by decide

private lemma card_followers_eq_horizFollowerCount3 {L : Letter 3} (hL : L ∈ alefBet 3) :
    #(followers L) = horizFollowerCount3 L.horiz := by
  rw [followers_eq_of_horiz_eq (L₁ := L) (L₂ := ⟨∅, L.horiz⟩) rfl]
  rcases (mem_alefBet_iff (by decide : 1 ≤ 3)).mp hL with ⟨h0, h3, _⟩
  rcases horiz3_cases L.horiz h0 h3 with hH | hH | hH | hH <;> rw [hH] <;> decide

private def start3Letters : Finset (Letter 3) :=
  {⟨{0, 1, 2}, {0, 3}⟩, ⟨{0, 1, 2}, {0, 1, 3}⟩, ⟨{0, 1, 2}, {0, 2, 3}⟩,
   ⟨{0, 1, 2}, {0, 1, 2, 3}⟩}

private lemma startingLetters_three_eq : startingLetters 3 = start3Letters := by decide

private lemma tilingCount_three_two_aux : tilingCount 3 2 = 34 := by
  rw [tilingCount_eq_card_grammarWords (by decide : 1 ≤ 3) 2, card_grammarWords_succ (le_refl 1),
    card_grammarWords_one_sum 3 (fun L ↦ #(followers L)), startingLetters_three_eq]
  have hexpand : start3Letters =
      insert (⟨{0, 1, 2}, {0, 3}⟩ : Letter 3)
        (insert ⟨{0, 1, 2}, {0, 1, 3}⟩
          (insert ⟨{0, 1, 2}, {0, 2, 3}⟩ {⟨{0, 1, 2}, {0, 1, 2, 3}⟩})) := rfl
  rw [hexpand, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; decide

/-- In `grammarDigraph 3`, there are `34` directed walks of length `3` from `start` to `finish`. -/
theorem card_finsetWalkLength_three_grammarDigraph_three :
    #((grammarDigraph 3).finsetWalkLength 3 .start .finish) = 34 := by
  rw [← tilingCount_eq_card_walk_succ (by decide : 1 ≤ 3) (by decide : 1 ≤ 2),
    tilingCount_three_two_aux]

private def followerTwoStep3 (L₀ : Letter 3) : ℕ :=
  5 * #((followers L₀).filter fun L₁ ↦ L₁.horiz = {0, 3}) +
    8 * #((followers L₀).filter fun L₁ ↦ L₁.horiz = {0, 1, 3}) +
    8 * #((followers L₀).filter fun L₁ ↦ L₁.horiz = {0, 2, 3}) +
    13 * #((followers L₀).filter fun L₁ ↦ L₁.horiz = {0, 1, 2, 3})

private lemma sum_followers_eq_followerTwoStep3 {L₀ : Letter 3} (hL₀ : L₀ ∈ alefBet 3) :
    ∑ L₁ ∈ followers L₀, #(followers L₁) = followerTwoStep3 L₀ := by
  have hpoint : ∀ L₁ ∈ followers L₀, #(followers L₁) =
      5 * (if L₁.horiz = {0, 3} then 1 else 0) +
      8 * (if L₁.horiz = {0, 1, 3} then 1 else 0) +
      8 * (if L₁.horiz = {0, 2, 3} then 1 else 0) +
      13 * (if L₁.horiz = {0, 1, 2, 3} then 1 else 0) := by
    intro L₁ hL₁
    have hL₁_ab := followers_subset_alefBet (by decide : 1 ≤ 3) hL₀ hL₁
    rw [card_followers_eq_horizFollowerCount3 hL₁_ab]
    rcases (mem_alefBet_iff (by decide : 1 ≤ 3)).mp hL₁_ab with ⟨h0, h3, _⟩
    rcases horiz3_cases L₁.horiz h0 h3 with hH | hH | hH | hH <;> rw [hH] <;> decide
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, followerTwoStep3]

private lemma tilingCount_three_three_aux : tilingCount 3 3 = 322 := by
  rw [tilingCount_eq_card_grammarWords (by decide : 1 ≤ 3) 3,
    card_grammarWords_succ (by decide : 1 ≤ 2),
    card_grammarWords_two_sum 3 (fun L ↦ #(followers L))]
  have hstep : ∑ L₀ ∈ startingLetters 3, ∑ L₁ ∈ followers L₀, #(followers L₁) =
      ∑ L₀ ∈ start3Letters, followerTwoStep3 L₀ := by
    rw [startingLetters_three_eq]
    exact Finset.sum_congr rfl fun L₀ hL₀ ↦
      sum_followers_eq_followerTwoStep3
        (startingLetters_subset_alefBet 3 (startingLetters_three_eq.symm ▸ hL₀))
  have hexpand : start3Letters =
      insert (⟨{0, 1, 2}, {0, 3}⟩ : Letter 3)
        (insert ⟨{0, 1, 2}, {0, 1, 3}⟩
          (insert ⟨{0, 1, 2}, {0, 2, 3}⟩ {⟨{0, 1, 2}, {0, 1, 2, 3}⟩})) := rfl
  rw [hstep, hexpand, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; decide

/-- In `grammarDigraph 3`, there are `322` directed walks of length `4` from `start` to `finish`. -/
theorem card_finsetWalkLength_four_grammarDigraph_three :
    #((grammarDigraph 3).finsetWalkLength 4 .start .finish) = 322 := by
  rw [← tilingCount_eq_card_walk_succ (by decide : 1 ≤ 3) (by decide : 1 ≤ 3),
    tilingCount_three_three_aux]

/-- On the `3 × 3` grid, the number of length-`3` walks from `start` to `finish` in
`grammarDigraph 3` (`34`) does not equal `tilingCount 3 3` (`322`). -/
theorem walkLength_three_ne_tilingCount_three_three :
    #((grammarDigraph 3).finsetWalkLength 3 .start .finish) ≠ tilingCount 3 3 := by
  rw [card_finsetWalkLength_three_grammarDigraph_three, tilingCount_three_three_aux]; decide

/-- There is no bijection between `gridTilings 3 3` and walks of length `3` from `start` to
`finish` in `grammarDigraph 3`. -/
theorem not_nonempty_gridTilings_equiv_walkLength_three :
    ¬ Nonempty (gridTilings 3 3 ≃ (grammarDigraph 3).finsetWalkLength 3 .start .finish) := by
  rintro ⟨e⟩
  have hcard : #(gridTilings 3 3) = #((grammarDigraph 3).finsetWalkLength 3 .start .finish) := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr e
  rw [card_gridTilings] at hcard
  exact walkLength_three_ne_tilingCount_three_three hcard.symm

end GrammarDigraph

/-! ### Weighted Counting Polynomials, Generating Series, and Monomial Digraphs -/

section WeightedCounting

/-- The tile-counting polynomial `a_T(m, n; X) = ∑ P ∈ gridTilings m n, X ^ numTiles P`. -/
noncomputable def tilePoly (m n : ℕ) : Polynomial ℤ :=
  ∑ P ∈ gridTilings m n, Polynomial.X ^ numTiles P

/-- Definitional unfolding of `tilePoly`. -/
theorem tilePoly_def (m n : ℕ) :
    tilePoly m n = ∑ P ∈ gridTilings m n, Polynomial.X ^ numTiles P := by rfl

/-- The participating-edge polynomial
`a_E(m, n; X) = ∑ P ∈ gridTilings m n, X ^ numGridEdges m n P`. -/
noncomputable def edgePoly (m n : ℕ) : Polynomial ℤ :=
  ∑ P ∈ gridTilings m n, Polynomial.X ^ numGridEdges m n P

/-- Definitional unfolding of `edgePoly`. -/
theorem edgePoly_def (m n : ℕ) :
    edgePoly m n = ∑ P ∈ gridTilings m n, Polynomial.X ^ numGridEdges m n P := by rfl

/-- The bivariate horizontal/vertical participating-edge polynomial
`∑ P ∈ gridTilings m n, X_0 ^ numHorizGridEdges m n P * X_1 ^ numVertGridEdges m n P`. -/
noncomputable def biEdgePoly (m n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ P ∈ gridTilings m n,
    MvPolynomial.X 0 ^ numHorizGridEdges m n P * MvPolynomial.X 1 ^ numVertGridEdges m n P

/-- Definitional unfolding of `biEdgePoly`. -/
theorem biEdgePoly_def (m n : ℕ) :
    biEdgePoly m n = ∑ P ∈ gridTilings m n,
      MvPolynomial.X 0 ^ numHorizGridEdges m n P * MvPolynomial.X 1 ^ numVertGridEdges m n P := by
  rfl

/-- Formal power series `F^{(T)}_m(x, t) = ∑_{n ≥ 0} tilePoly m n · x^n` over `Polynomial ℤ`. -/
noncomputable def tileGenSeries (m : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ tilePoly m n

/-- Definitional unfolding of `tileGenSeries`. -/
theorem tileGenSeries_def (m : ℕ) : tileGenSeries m = PowerSeries.mk fun n ↦ tilePoly m n := by rfl

@[simp] theorem coeff_tileGenSeries (m n : ℕ) :
    PowerSeries.coeff n (tileGenSeries m) = tilePoly m n := by
  rw [tileGenSeries_def, PowerSeries.coeff_mk]

/-- Formal power series `F^{(E)}_m(x, w) = ∑_{n ≥ 0} edgePoly m n · x^n` over `Polynomial ℤ`. -/
noncomputable def edgeGenSeries (m : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ edgePoly m n

/-- Definitional unfolding of `edgeGenSeries`. -/
theorem edgeGenSeries_def (m : ℕ) : edgeGenSeries m = PowerSeries.mk fun n ↦ edgePoly m n := by rfl

@[simp] theorem coeff_edgeGenSeries (m n : ℕ) :
    PowerSeries.coeff n (edgeGenSeries m) = edgePoly m n := by
  rw [edgeGenSeries_def, PowerSeries.coeff_mk]

/-- Formal power series `F^{(EE)}_m(x, w_1, w_2) = ∑_{n ≥ 0} biEdgePoly m n · x^n` over
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def biEdgeGenSeries (m : ℕ) : PowerSeries (MvPolynomial (Fin 2) ℤ) :=
  PowerSeries.mk fun n ↦ biEdgePoly m n

/-- Definitional unfolding of `biEdgeGenSeries`. -/
theorem biEdgeGenSeries_def (m : ℕ) :
    biEdgeGenSeries m = PowerSeries.mk fun n ↦ biEdgePoly m n := by rfl

@[simp] theorem coeff_biEdgeGenSeries (m n : ℕ) :
    PowerSeries.coeff n (biEdgeGenSeries m) = biEdgePoly m n := by
  rw [biEdgeGenSeries_def, PowerSeries.coeff_mk]

private lemma numTiles_eq_zero_of_zero_right (m : ℕ)
    (P : Finpartition (Combinatorics.Grid.rectBoard m 0)) : numTiles P = 0 := by
  have hle := numTiles_le_mul P; omega

private lemma numHorizGridEdges_zero_right (m : ℕ)
    (P : Finpartition (Combinatorics.Grid.rectBoard m 0)) : numHorizGridEdges m 0 P = 0 := by
  have hp : P.parts = ∅ := Finset.card_eq_zero.mp
    ((numTiles_def P).symm.trans (numTiles_eq_zero_of_zero_right m P))
  rw [numHorizGridEdges_def, tilingHorizEdges_def, hp, Finset.biUnion_empty, Finset.card_empty]

private lemma numVertGridEdges_zero_right (m : ℕ)
    (P : Finpartition (Combinatorics.Grid.rectBoard m 0)) : numVertGridEdges m 0 P = 0 := by
  have hp : P.parts = ∅ := Finset.card_eq_zero.mp
    ((numTiles_def P).symm.trans (numTiles_eq_zero_of_zero_right m P))
  rw [numVertGridEdges_def, tilingVertEdges_def, hp, Finset.biUnion_empty, Finset.card_empty]

private lemma numGridEdges_zero_right (m : ℕ)
    (P : Finpartition (Combinatorics.Grid.rectBoard m 0)) : numGridEdges m 0 P = 0 := by
  rw [numGridEdges_eq_add, numHorizGridEdges_zero_right, numVertGridEdges_zero_right]

/-- Base value at width `n = 0`: `tilePoly m 0 = 1`. -/
@[simp] theorem tilePoly_zero_right (m : ℕ) : tilePoly m 0 = 1 := by
  rw [tilePoly_def, Finset.sum_congr rfl fun P _ ↦ by rw [numTiles_eq_zero_of_zero_right, pow_zero]]
  simp [card_gridTilings, tilingCount_zero_right]

/-- Base value at width `n = 0`: `edgePoly m 0 = 1`. -/
@[simp] theorem edgePoly_zero_right (m : ℕ) : edgePoly m 0 = 1 := by
  rw [edgePoly_def, Finset.sum_congr rfl fun P _ ↦ by rw [numGridEdges_zero_right, pow_zero]]
  simp [card_gridTilings, tilingCount_zero_right]

/-- Base value at width `n = 0`: `biEdgePoly m 0 = 1`. -/
@[simp] theorem biEdgePoly_zero_right (m : ℕ) : biEdgePoly m 0 = 1 := by
  rw [biEdgePoly_def, Finset.sum_congr rfl fun P _ ↦ by
    rw [numHorizGridEdges_zero_right, numVertGridEdges_zero_right, pow_zero, pow_zero, one_mul]]
  simp [card_gridTilings, tilingCount_zero_right]

/-- Specializing `tilePoly m n` at `X = 1` recovers `(tilingCount m n : ℤ)`. -/
@[simp] theorem eval_one_tilePoly (m n : ℕ) : (tilePoly m n).eval 1 = (tilingCount m n : ℤ) := by
  rw [tilePoly_def, ← Polynomial.eval₂_id, Polynomial.eval₂_finsetSum]; simp [card_gridTilings]

/-- Specializing `edgePoly m n` at `X = 1` recovers `(tilingCount m n : ℤ)`. -/
@[simp] theorem eval_one_edgePoly (m n : ℕ) : (edgePoly m n).eval 1 = (tilingCount m n : ℤ) := by
  rw [edgePoly_def, ← Polynomial.eval₂_id, Polynomial.eval₂_finsetSum]; simp [card_gridTilings]

/-- Specializing `biEdgePoly m n` at `(X_0, X_1) = (1, 1)` recovers `(tilingCount m n : ℤ)`. -/
@[simp] theorem eval_ones_biEdgePoly (m n : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (biEdgePoly m n) = (tilingCount m n : ℤ) := by
  rw [biEdgePoly_def, map_sum]; simp [card_gridTilings]

/-- Diagonal specialization `X_0 ↦ X, X_1 ↦ X` maps `biEdgePoly m n` onto `edgePoly m n`. -/
theorem eval₂_biEdgePoly_diag (m n : ℕ) :
    MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X) (biEdgePoly m n) = edgePoly m n := by
  rw [← MvPolynomial.coe_eval₂Hom, biEdgePoly_def, edgePoly_def, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', ← pow_add, ← numGridEdges_eq_add]

/-- The degree of `tilePoly m n` is bounded above by `m * n`. -/
theorem natDegree_tilePoly_le (m n : ℕ) : (tilePoly m n).natDegree ≤ m * n := by
  rw [tilePoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ ↦ ?_
  rw [Polynomial.natDegree_X_pow]; exact numTiles_le_mul P

/-- The degree of `edgePoly m n` is bounded above by `2 * m * n + m + n`. -/
theorem natDegree_edgePoly_le (m n : ℕ) : (edgePoly m n).natDegree ≤ 2 * m * n + m + n := by
  rw [edgePoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ ↦ ?_
  rw [Polynomial.natDegree_X_pow]; exact numGridEdges_le P

/-! ### Monomial Arc Weights and Weight Matrices (`DiGt`, `DiGw`, `DiGw1w2`) -/

/-- Monomial arc weight on `grammarDigraph m` tracking newly initiated tile top-left corners:
entering `letter L` multiplies by `X ^ L.1.cornerCount`, and entering `finish` multiplies by `1`. -/
noncomputable def tileArcWeight {m : ℕ} {u v : AutomatonVertex m}
    (_ : (grammarDigraph m).AdjHom u v) : Polynomial ℤ :=
  match v with
  | .letter L => Polynomial.X ^ L.1.cornerCount
  | .start => 1
  | .finish => 1

@[simp] theorem tileArcWeight_letter {m : ℕ} {u : AutomatonVertex m}
    {L : {L : Letter m // L ∈ alefBet m}} (e : (grammarDigraph m).AdjHom u (.letter L)) :
    tileArcWeight e = Polynomial.X ^ L.1.cornerCount := by rfl

@[simp] theorem tileArcWeight_finish {m : ℕ} {u : AutomatonVertex m}
    (e : (grammarDigraph m).AdjHom u .finish) : tileArcWeight e = 1 := by rfl

/-- The monomial adjacency matrix of `DiGt(m)` over `Polynomial ℤ`. -/
noncomputable def tileWeightMatrix (m : ℕ) :
    Matrix (AutomatonVertex m) (AutomatonVertex m) (Polynomial ℤ) :=
  weightedAdjMatrix (grammarDigraph m) tileArcWeight

/-- Definitional unfolding of `tileWeightMatrix`. -/
theorem tileWeightMatrix_def (m : ℕ) :
    tileWeightMatrix m = weightedAdjMatrix (grammarDigraph m) tileArcWeight := by rfl

/-- Monomial arc weight on `grammarDigraph m` tracking total participating grid-edges: entering
`letter L` multiplies by `X ^ (L.1.horizCount + L.1.vertCount)`, and entering `finish` multiplies
by `X ^ m` for the `m` mandatory right-border vertical segments. -/
noncomputable def edgeArcWeight {m : ℕ} {u v : AutomatonVertex m}
    (_ : (grammarDigraph m).AdjHom u v) : Polynomial ℤ :=
  match v with
  | .letter L => Polynomial.X ^ (L.1.horizCount + L.1.vertCount)
  | .finish => Polynomial.X ^ m
  | .start => 1

@[simp] theorem edgeArcWeight_letter {m : ℕ} {u : AutomatonVertex m}
    {L : {L : Letter m // L ∈ alefBet m}} (e : (grammarDigraph m).AdjHom u (.letter L)) :
    edgeArcWeight e = Polynomial.X ^ (L.1.horizCount + L.1.vertCount) := by rfl

@[simp] theorem edgeArcWeight_finish {m : ℕ} {u : AutomatonVertex m}
    (e : (grammarDigraph m).AdjHom u .finish) : edgeArcWeight e = Polynomial.X ^ m := by rfl

/-- The monomial adjacency matrix of `DiGw(m)` over `Polynomial ℤ`. -/
noncomputable def edgeWeightMatrix (m : ℕ) :
    Matrix (AutomatonVertex m) (AutomatonVertex m) (Polynomial ℤ) :=
  weightedAdjMatrix (grammarDigraph m) edgeArcWeight

/-- Definitional unfolding of `edgeWeightMatrix`. -/
theorem edgeWeightMatrix_def (m : ℕ) :
    edgeWeightMatrix m = weightedAdjMatrix (grammarDigraph m) edgeArcWeight := by rfl

/-- Bivariate monomial arc weight on `grammarDigraph m` separately tracking horizontal (`X_0`) and
vertical (`X_1`) participating grid-edges: entering `letter L` multiplies by
`X_0 ^ L.1.horizCount * X_1 ^ L.1.vertCount`, and entering `finish` multiplies by `X_1 ^ m`. -/
noncomputable def biEdgeArcWeight {m : ℕ} {u v : AutomatonVertex m}
    (_ : (grammarDigraph m).AdjHom u v) : MvPolynomial (Fin 2) ℤ :=
  match v with
  | .letter L => MvPolynomial.X 0 ^ L.1.horizCount * MvPolynomial.X 1 ^ L.1.vertCount
  | .finish => MvPolynomial.X 1 ^ m
  | .start => 1

@[simp] theorem biEdgeArcWeight_letter {m : ℕ} {u : AutomatonVertex m}
    {L : {L : Letter m // L ∈ alefBet m}} (e : (grammarDigraph m).AdjHom u (.letter L)) :
    biEdgeArcWeight e = MvPolynomial.X 0 ^ L.1.horizCount * MvPolynomial.X 1 ^ L.1.vertCount := by
  rfl

@[simp] theorem biEdgeArcWeight_finish {m : ℕ} {u : AutomatonVertex m}
    (e : (grammarDigraph m).AdjHom u .finish) :
    biEdgeArcWeight e = MvPolynomial.X 1 ^ m := by rfl

/-- The bivariate monomial adjacency matrix of `DiGw1w2(m)` over `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def biEdgeWeightMatrix (m : ℕ) :
    Matrix (AutomatonVertex m) (AutomatonVertex m) (MvPolynomial (Fin 2) ℤ) :=
  weightedAdjMatrix (grammarDigraph m) biEdgeArcWeight

/-- Definitional unfolding of `biEdgeWeightMatrix`. -/
theorem biEdgeWeightMatrix_def (m : ℕ) :
    biEdgeWeightMatrix m = weightedAdjMatrix (grammarDigraph m) biEdgeArcWeight := by rfl

/-- Diagonal specialization `X_0 ↦ X, X_1 ↦ X` entrywise sends `biEdgeWeightMatrix m` to
`edgeWeightMatrix m`. -/
theorem map_eval₂_biEdgeWeightMatrix_diag (m : ℕ) :
    (biEdgeWeightMatrix m).map (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X)) =
      edgeWeightMatrix m := by
  rw [biEdgeWeightMatrix_def, edgeWeightMatrix_def,
    map_weightedAdjMatrix _ _ _ (MvPolynomial.eval₂_zero Polynomial.C (fun _ ↦ Polynomial.X))]
  ext u v; simp only [weightedAdjMatrix_apply]
  split_ifs with h
  · cases v with
    | start => exact (not_grammarDigraph_adj_start_right u h).elim
    | letter L =>
      simp only [biEdgeArcWeight_letter, edgeArcWeight_letter, ← MvPolynomial.coe_eval₂Hom,
        map_mul, map_pow, MvPolynomial.eval₂Hom_X', ← pow_add]
    | finish =>
      simp only [biEdgeArcWeight_finish, edgeArcWeight_finish, ← MvPolynomial.coe_eval₂Hom,
        map_pow, MvPolynomial.eval₂Hom_X']
  · rfl

private lemma weight_prefixWalk {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) {M : Type*} [CommMonoid M]
    (wt : ∀ {u v : AutomatonVertex m}, (grammarDigraph m).AdjHom u v → M)
    (f : Letter m → M)
    (hlet : ∀ {u : AutomatonVertex m} {L : {L : Letter m // L ∈ alefBet m}}
      (e : (grammarDigraph m).AdjHom u (.letter L)), wt e = f L.1) :
    ∀ (j : ℕ) (hj : j < n),
      @Quiver.Path.weight _ ⟨(grammarDigraph m).AdjHom⟩ M _ wt _ _ (prefixWalk hm hw j hj) =
        ∏ i ∈ Finset.Iic (⟨j, hj⟩ : Fin n), f (w i)
  | 0, hj => by
      have hIic : Finset.Iic (⟨0, hj⟩ : Fin n) = {⟨0, hj⟩} := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hIic, Finset.prod_singleton, prefixWalk_zero,
        @Quiver.Path.weight_cons _ ⟨(grammarDigraph m).AdjHom⟩,
        @Quiver.Path.weight_nil _ ⟨(grammarDigraph m).AdjHom⟩, one_mul, hlet]
  | j + 1, hj => by
      have hsplit : Finset.Iic (⟨j + 1, hj⟩ : Fin n) =
          insert (⟨j + 1, hj⟩ : Fin n) (Finset.Iic ⟨j, Nat.lt_of_succ_lt hj⟩) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
      have hnotMem : (⟨j + 1, hj⟩ : Fin n) ∉ Finset.Iic (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) := by
        simp only [Finset.mem_Iic, Fin.le_def]; omega
      rw [hsplit, Finset.prod_insert hnotMem, mul_comm, prefixWalk_succ,
        @Quiver.Path.weight_cons _ ⟨(grammarDigraph m).AdjHom⟩,
        weight_prefixWalk hm hw wt f hlet j (Nat.lt_of_succ_lt hj), hlet]

private lemma weight_grammarWordsEquivWalks {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {M : Type*} [CommMonoid M]
    (wt : ∀ {u v : AutomatonVertex m}, (grammarDigraph m).AdjHom u v → M)
    (f : Letter m → M) (cEnd : M)
    (hlet : ∀ {u : AutomatonVertex m} {L : {L : Letter m // L ∈ alefBet m}}
      (e : (grammarDigraph m).AdjHom u (.letter L)), wt e = f L.1)
    (hfin : ∀ {u : AutomatonVertex m} (e : (grammarDigraph m).AdjHom u .finish), wt e = cEnd)
    (w : grammarWords m n) :
    @Quiver.Path.weight _ ⟨(grammarDigraph m).AdjHom⟩ M _ wt _ _
        (grammarWordsEquivWalks hm hn w).1 =
      (∏ k : Fin n, f (w.1 k)) * cEnd := by
  have hw := mem_grammarWords_iff.mp w.2
  change @Quiver.Path.weight _ ⟨(grammarDigraph m).AdjHom⟩ M _ wt _ _
    (walkOfGrammarWordAux hm hn w.1 hw) = _
  rw [walkOfGrammarWordAux, @Quiver.Path.weight_cons _ ⟨(grammarDigraph m).AdjHom⟩, hfin,
    weight_prefixWalk hm hw wt f hlet (n - 1) (by omega)]
  have hIic : Finset.Iic (⟨n - 1, by omega⟩ : Fin n) = Finset.univ := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    have := k.isLt; omega
  rw [hIic]

private lemma weightedAdjMatrix_pow_succ_eq_sum_gridTilings {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {R : Type*} [CommSemiring R]
    (wt : ∀ {u v : AutomatonVertex m}, (grammarDigraph m).AdjHom u v → R)
    (f : Letter m → R) (cEnd : R)
    (hlet : ∀ {u : AutomatonVertex m} {L : {L : Letter m // L ∈ alefBet m}}
      (e : (grammarDigraph m).AdjHom u (.letter L)), wt e = f L.1)
    (hfin : ∀ {u : AutomatonVertex m} (e : (grammarDigraph m).AdjHom u .finish), wt e = cEnd) :
    (weightedAdjMatrix (grammarDigraph m) wt ^ (n + 1)) .start .finish =
      ∑ P ∈ gridTilings m n, (∏ k : Fin n, f (tilingWord m n P k)) * cEnd := by
  rw [weightedAdjMatrix_pow_apply, ← Finset.sum_coe_sort,
    ← Equiv.sum_comp (gridTilingsEquivWalks hm hn), ← Finset.sum_coe_sort (gridTilings m n)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  change @Quiver.Path.weight _ ⟨(grammarDigraph m).AdjHom⟩ R _ wt _ _
    (grammarWordsEquivWalks hm hn (gridTilingsEquivGrammarWords hm n P)).1 = _
  rw [weight_grammarWordsEquivWalks hm hn wt f cEnd hlet hfin,
    gridTilingsEquivGrammarWords_apply_coe]

private lemma weightedAdjMatrix_grammarDigraph_resolvent {m : ℕ} {R : Type*} [CommRing R]
    (wt : ∀ {u v : AutomatonVertex m}, (grammarDigraph m).AdjHom u v → R)
    (poly : ℕ → R) (hzero : poly 0 = 1)
    (hpow : ∀ n : ℕ, 1 ≤ n →
      (weightedAdjMatrix (grammarDigraph m) wt ^ (n + 1)) .start .finish = poly n) :
    ((1 - (PowerSeries.X : PowerSeries R) •
        (weightedAdjMatrix (grammarDigraph m) wt).map PowerSeries.C)⁻¹) .start .finish =
      PowerSeries.X * (PowerSeries.mk poly - 1) := by
  ext k; rw [coeff_inv_one_sub_X_smul_map_C]
  cases k with
  | zero =>
    rw [weightedAdjMatrix_pow_apply, finsetWalkLength_zero_start_finish, Finset.sum_empty]; simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_mk]
    cases k with
    | zero =>
      rw [weightedAdjMatrix_pow_apply, finsetWalkLength_one_start_finish, Finset.sum_empty, hzero]
      simp
    | succ n => rw [hpow (n + 1) (Nat.succ_pos n)]; simp

/-- For all `1 ≤ m` and `1 ≤ n`, entry `(start, finish)` of `tileWeightMatrix m ^ (n + 1)` equals
the tile-counting polynomial `tilePoly m n`. -/
theorem tileWeightMatrix_pow_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tileWeightMatrix m ^ (n + 1)) .start .finish = tilePoly m n := by
  rw [tileWeightMatrix_def,
    weightedAdjMatrix_pow_succ_eq_sum_gridTilings hm hn tileArcWeight
      (fun L ↦ Polynomial.X ^ L.cornerCount) 1
      (fun e ↦ tileArcWeight_letter e) (fun e ↦ tileArcWeight_finish e),
    tilePoly_def]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [mul_one, Finset.prod_pow_eq_pow_sum, ← numTiles_eq_sum_cornerCount hP]

/-- For all `1 ≤ m` and `1 ≤ n`, entry `(start, finish)` of `edgeWeightMatrix m ^ (n + 1)` equals
the participating-edge polynomial `edgePoly m n`. -/
theorem edgeWeightMatrix_pow_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (edgeWeightMatrix m ^ (n + 1)) .start .finish = edgePoly m n := by
  rw [edgeWeightMatrix_def,
    weightedAdjMatrix_pow_succ_eq_sum_gridTilings hm hn edgeArcWeight
      (fun L ↦ Polynomial.X ^ (L.horizCount + L.vertCount)) (Polynomial.X ^ m)
      (fun e ↦ edgeArcWeight_letter e) (fun e ↦ edgeArcWeight_finish e),
    edgePoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm, ← numGridEdges_eq_add_sum hn P]

/-- For all `1 ≤ m` and `1 ≤ n`, entry `(start, finish)` of `biEdgeWeightMatrix m ^ (n + 1)` equals
the bivariate horizontal/vertical participating-edge polynomial `biEdgePoly m n`. -/
theorem biEdgeWeightMatrix_pow_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (biEdgeWeightMatrix m ^ (n + 1)) .start .finish = biEdgePoly m n := by
  rw [biEdgeWeightMatrix_def,
    weightedAdjMatrix_pow_succ_eq_sum_gridTilings hm hn biEdgeArcWeight
      (fun L ↦ MvPolynomial.X 0 ^ L.horizCount * MvPolynomial.X 1 ^ L.vertCount)
      (MvPolynomial.X 1 ^ m)
      (fun e ↦ biEdgeArcWeight_letter e) (fun e ↦ biEdgeArcWeight_finish e),
    biEdgePoly_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← pow_add, add_comm _ m, ← numHorizGridEdges_eq_sum_horizCount m n P,
    ← numVertGridEdges_eq_add_sum_vertCount hn P]

/-- Formal power series resolvent identity for `tileWeightMatrix m` (`1 ≤ m`): entry
`(start, finish)` of `(1 - X • (tileWeightMatrix m).map C)⁻¹` equals `X * (tileGenSeries m - 1)`. -/
theorem tileWeightMatrix_resolvent {m : ℕ} (hm : 1 ≤ m) :
    ((1 - (PowerSeries.X : PowerSeries (Polynomial ℤ)) •
        (tileWeightMatrix m).map PowerSeries.C)⁻¹) .start .finish =
      PowerSeries.X * (tileGenSeries m - 1) := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (weightedAdjMatrix (grammarDigraph m) tileArcWeight ^ (n + 1)) .start .finish =
        tilePoly m n := fun _ hn ↦ by
    rw [← tileWeightMatrix_def]; exact tileWeightMatrix_pow_succ hm hn
  rw [tileWeightMatrix_def, tileGenSeries_def]
  exact weightedAdjMatrix_grammarDigraph_resolvent tileArcWeight (tilePoly m)
    (tilePoly_zero_right m) hpow

/-- Formal power series resolvent identity for `edgeWeightMatrix m` (`1 ≤ m`): entry
`(start, finish)` of `(1 - X • (edgeWeightMatrix m).map C)⁻¹` equals `X * (edgeGenSeries m - 1)`. -/
theorem edgeWeightMatrix_resolvent {m : ℕ} (hm : 1 ≤ m) :
    ((1 - (PowerSeries.X : PowerSeries (Polynomial ℤ)) •
        (edgeWeightMatrix m).map PowerSeries.C)⁻¹) .start .finish =
      PowerSeries.X * (edgeGenSeries m - 1) := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (weightedAdjMatrix (grammarDigraph m) edgeArcWeight ^ (n + 1)) .start .finish =
        edgePoly m n := fun _ hn ↦ by
    rw [← edgeWeightMatrix_def]; exact edgeWeightMatrix_pow_succ hm hn
  rw [edgeWeightMatrix_def, edgeGenSeries_def]
  exact weightedAdjMatrix_grammarDigraph_resolvent edgeArcWeight (edgePoly m)
    (edgePoly_zero_right m) hpow

/-- Formal power series resolvent identity for `biEdgeWeightMatrix m` (`1 ≤ m`): entry
`(start, finish)` of `(1 - X • (biEdgeWeightMatrix m).map C)⁻¹` equals
`X * (biEdgeGenSeries m - 1)`. -/
theorem biEdgeWeightMatrix_resolvent {m : ℕ} (hm : 1 ≤ m) :
    ((1 - (PowerSeries.X : PowerSeries (MvPolynomial (Fin 2) ℤ)) •
        (biEdgeWeightMatrix m).map PowerSeries.C)⁻¹) .start .finish =
      PowerSeries.X * (biEdgeGenSeries m - 1) := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (weightedAdjMatrix (grammarDigraph m) biEdgeArcWeight ^ (n + 1)) .start .finish =
        biEdgePoly m n := fun _ hn ↦ by
    rw [← biEdgeWeightMatrix_def]; exact biEdgeWeightMatrix_pow_succ hm hn
  rw [biEdgeWeightMatrix_def, biEdgeGenSeries_def]
  exact weightedAdjMatrix_grammarDigraph_resolvent biEdgeArcWeight (biEdgePoly m)
    (biEdgePoly_zero_right m) hpow

private lemma gridTilings_one_one :
    gridTilings 1 1 = {singleRectTiling (le_refl 1) (le_refl 1)} := by
  have hcard : #(gridTilings 1 1) = 1 := by
    rw [card_gridTilings, tilingCount_one_left (le_refl 1)]; rfl
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hcard
  have hmem := singleRectTiling_mem_gridTilings (le_refl 1) (le_refl 1)
  exact hP.trans (congrArg singleton (Finset.mem_singleton.mp (hP ▸ hmem)).symm)

/-- Concrete `1 × 1` benchmark: `tilePoly 1 1 = X`. -/
theorem tilePoly_one_one : tilePoly 1 1 = Polynomial.X := by
  rw [tilePoly_def, gridTilings_one_one, Finset.sum_singleton,
    numTiles_singleRectTiling (le_refl 1) (le_refl 1), pow_one]

/-- Concrete `1 × 1` benchmark: `edgePoly 1 1 = X ^ 4`. -/
theorem edgePoly_one_one : edgePoly 1 1 = Polynomial.X ^ 4 := by
  rw [edgePoly_def, gridTilings_one_one, Finset.sum_singleton,
    numGridEdges_singleRectTiling (le_refl 1) (le_refl 1)]

/-- Concrete `1 × 1` benchmark: `biEdgePoly 1 1 = X_0 ^ 2 * X_1 ^ 2`. -/
theorem biEdgePoly_one_one :
    biEdgePoly 1 1 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := by
  rw [biEdgePoly_def, gridTilings_one_one, Finset.sum_singleton,
    numHorizGridEdges_singleRectTiling (le_refl 1) (le_refl 1),
    numVertGridEdges_singleRectTiling (le_refl 1) (le_refl 1)]

end WeightedCounting

end Papers.arxiv_2606_05439
