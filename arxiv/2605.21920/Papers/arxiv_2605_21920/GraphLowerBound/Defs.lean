module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.UpperBounds

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 1): Bipartite Graph Family `B_q` and `G_{p, q}`

This module defines the bipartite graph family `B_q` and its disjoint-union family
`G_{p, q} = p B_q` from Section 4 of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover:
Structures and Algorithm"* (`arXiv:2605.21920`), and establishes their basic combinatorial
invariants, Proposition 4.1 (`lem:vertex-cover`), Observation 4.2 (`lem:subgraph`), and
isolated-vertex invariance for minimum sum set cover.

## Main definitions

- `Papers.«arxiv-2605.21920».geomSum`: the geometric sum `∑_{k=0}^q n^k`.
- `Papers.«arxiv-2605.21920».BVertex`: vertex type of `B_q` indexed by base-`n` tuples.
- `Papers.«arxiv-2605.21920».BGraph`: the bipartite graph `B_q` with parameter `n`.
- `Papers.«arxiv-2605.21920».disjointCopies`: the disjoint union `G_{p, q} = p B_q`.

## Main results

- `Papers.«arxiv-2605.21920».BGraph_isBipartite`,
  `Papers.«arxiv-2605.21920».disjointCopies_isBipartite`.
- `Papers.«arxiv-2605.21920».BGraph_tau`,
  `Papers.«arxiv-2605.21920».BGraph_vertexCover_not_superset_leftSet`
  (Proposition 4.1 / `lem:vertex-cover`).
- `Papers.«arxiv-2605.21920».deleteTopLayerIso` (Observation 4.2 / `lem:subgraph`).
- `Papers.«arxiv-2605.21920».minSumCost_eq_of_edgeBij`,
  `Papers.«arxiv-2605.21920».tauPlus_eq_of_edgeBij`: invariance of `minSumCost` and `tauPlus`
  under adding or removing isolated vertices.
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section GeomSum

/-- Geometric sum `∑_{k=0}^{q} n^k = (n^{q+1} - 1) / (n - 1)` for `n ≥ 2`. -/
def geomSum (n q : ℕ) : ℕ :=
  ∑ k : Fin (q + 1), n ^ k.1

theorem geomSum_zero (n : ℕ) : geomSum n 0 = 1 := by
  simp [geomSum]

theorem geomSum_succ (n q : ℕ) : geomSum n (q + 1) = geomSum n q + n ^ (q + 1) := by
  unfold geomSum
  rw [Fin.sum_univ_castSucc]
  rfl

theorem geomSum_succ_shift (n q : ℕ) : geomSum n (q + 1) = 1 + n * geomSum n q := by
  unfold geomSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]

theorem geomSum_pos (n q : ℕ) : 0 < geomSum n q := by
  cases q with
  | zero => rw [geomSum_zero]; omega
  | succ q => rw [geomSum_succ_shift]; omega

theorem geomSum_mul_sub_one (n q : ℕ) (hn : 1 ≤ n) :
    (n - 1) * geomSum n q + 1 = n ^ (q + 1) := by
  induction q with
  | zero =>
    rw [geomSum_zero, pow_one, mul_one]
    omega
  | succ q ih =>
    have hmul : n ^ (q + 1) + (n - 1) * n ^ (q + 1) = n ^ (q + 1) * n := by
      have h1 : 1 + (n - 1) = n := by omega
      calc n ^ (q + 1) + (n - 1) * n ^ (q + 1)
          = (1 + (n - 1)) * n ^ (q + 1) := by ring
        _ = n * n ^ (q + 1) := by rw [h1]
        _ = n ^ (q + 1) * n := mul_comm _ _
    rw [geomSum_succ, mul_add, add_right_comm, ih, hmul, ← pow_succ]

theorem geomSum_ge_add_pow (n q : ℕ) (hq : 1 ≤ q) :
    n ^ q + n ^ (q - 1) ≤ geomSum n q := by
  cases q with
  | zero => omega
  | succ q' =>
    cases q' with
    | zero =>
      rw [geomSum_succ, geomSum_zero]
      simp
    | succ q'' =>
      rw [geomSum_succ, geomSum_succ]
      simp only [Nat.add_sub_cancel]
      omega

theorem geomSum_gt_add_pow (n q : ℕ) (hq : 2 ≤ q) :
    n ^ q + n ^ (q - 1) < geomSum n q := by
  cases q with
  | zero => omega
  | succ q' =>
    cases q' with
    | zero => omega
    | succ q'' =>
      rw [geomSum_succ, geomSum_succ]
      have hpos := geomSum_pos n q''
      simp only [Nat.add_sub_cancel]
      omega

theorem geomSum_lt_two_mul_pow (n q : ℕ) (hn : 2 ≤ n) :
    geomSum n q < 2 * n ^ q := by
  have h1 := geomSum_mul_sub_one n q (by omega)
  have hpow : n ^ (q + 1) = n * n ^ q := by rw [pow_succ, mul_comm]
  have h2 : n ≤ 2 * (n - 1) := by omega
  have h3 : n * n ^ q ≤ (n - 1) * (2 * n ^ q) := by
    calc n * n ^ q ≤ (2 * (n - 1)) * n ^ q := Nat.mul_le_mul_right _ h2
      _ = (n - 1) * (2 * n ^ q) := by ring
  have h4 : (n - 1) * geomSum n q < (n - 1) * (2 * n ^ q) := by omega
  exact Nat.lt_of_mul_lt_mul_left h4

end GeomSum

section BGraphConstruction

/-- Vertex type of the bipartite graph `B_q` with parameter `n`:
- `left x b` indexes the `2 n^q` vertices of `L`,
- `right0 x b` indexes the `2 n^q` vertices of `R_0`,
- `rightPos i y` indexes the `n^q` vertices of `R_{i + 1}` for `i : Fin q`. -/
inductive BVertex (n q : ℕ) : Type
  | left (x : Fin q → Fin n) (b : Fin 2)
  | right0 (x : Fin q → Fin n) (b : Fin 2)
  | rightPos (i : Fin q) (y : Fin q → Fin n)
  deriving DecidableEq

/-- Explicit equivalence between `BVertex n q` and a sum of finite product types. -/
def BVertex.equivSum (n q : ℕ) :
    BVertex n q ≃
      ((Fin q → Fin n) × Fin 2) ⊕ (((Fin q → Fin n) × Fin 2) ⊕ (Fin q × (Fin q → Fin n))) where
  toFun
    | .left x b => Sum.inl (x, b)
    | .right0 x b => Sum.inr (Sum.inl (x, b))
    | .rightPos i y => Sum.inr (Sum.inr (i, y))
  invFun
    | Sum.inl (x, b) => .left x b
    | Sum.inr (Sum.inl (x, b)) => .right0 x b
    | Sum.inr (Sum.inr (i, y)) => .rightPos i y
  left_inv := by rintro (⟨x, b⟩ | ⟨x, b⟩ | ⟨i, y⟩) <;> rfl
  right_inv := by rintro (⟨x, b⟩ | (⟨x, b⟩ | ⟨i, y⟩)) <;> rfl

instance instFintypeBVertex (n q : ℕ) : Fintype (BVertex n q) :=
  Fintype.ofEquiv _ (BVertex.equivSum n q).symm

theorem BVertex_card (n q : ℕ) : Fintype.card (BVertex n q) = (q + 4) * n ^ q := by
  rw [Fintype.card_congr (BVertex.equivSum n q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  ring

/-- Predicate identifying the left part `L` of `B_q`. -/
abbrev BVertex.isLeft {n q : ℕ} : BVertex n q → Prop
  | .left _ _ => True
  | _ => False

instance instDecidablePredBVertexIsLeft {n q : ℕ} : DecidablePred (@BVertex.isLeft n q) :=
  fun v => match v with
    | .left _ _ => isTrue trivial
    | .right0 _ _ => isFalse id
    | .rightPos _ _ => isFalse id

/-- Predicate identifying the matching right part `R_0` of `B_q`. -/
abbrev BVertex.isRight0 {n q : ℕ} : BVertex n q → Prop
  | .right0 _ _ => True
  | _ => False

/-- Predicate identifying the top right layer `R_q` of `B_q`. -/
abbrev BVertex.isRightTop {n q : ℕ} : BVertex n q → Prop
  | .rightPos i _ => i.1 + 1 = q
  | _ => False

instance instDecidablePredBVertexIsRightTop {n q : ℕ} :
    DecidablePred (@BVertex.isRightTop n q) :=
  fun v => match v with
    | .left _ _ => isFalse id
    | .right0 _ _ => isFalse id
    | .rightPos i _ => inferInstanceAs (Decidable (i.1 + 1 = q))

/-- Every left vertex satisfies `isLeft`. -/
theorem BVertex.isLeft_left {n q : ℕ} (x : Fin q → Fin n) (b : Fin 2) :
    (BVertex.left x b).isLeft := trivial

/-- No top-layer right vertex lies in the left part `L`. -/
theorem BVertex.not_isLeft_of_isRightTop {n q : ℕ} {v : BVertex n q} (h : v.isRightTop) :
    ¬ v.isLeft := by
  cases v with
  | left _ _ => exact h.elim
  | right0 _ _ => exact id
  | rightPos _ _ => exact id

/-- A vertex in `R_q` (`i = q - 1`) satisfies `isRightTop` when `1 ≤ q`. -/
theorem BVertex.isRightTop_rightPos_top {n q : ℕ} (hq : 1 ≤ q) (y : Fin q → Fin n) :
    (BVertex.rightPos ⟨q - 1, by omega⟩ y).isRightTop := by
  dsimp only [BVertex.isRightTop]; omega

/-- The left vertex set `L` of `B_q`. -/
def leftSet (n q : ℕ) : Set (BVertex n q) := { v | v.isLeft }

/-- The matching right vertex set `R_0` of `B_q`. -/
def right0Set (n q : ℕ) : Set (BVertex n q) := { v | v.isRight0 }

/-- The top right layer `R_q` of `B_q`. -/
def topSet (n q : ℕ) : Set (BVertex n q) := { v | v.isRightTop }

theorem mem_leftSet_iff {n q : ℕ} {v : BVertex n q} : v ∈ leftSet n q ↔ v.isLeft := by rfl

theorem mem_topSet_iff {n q : ℕ} {v : BVertex n q} : v ∈ topSet n q ↔ v.isRightTop := by rfl

theorem leftSet_ncard (n q : ℕ) : (leftSet n q).ncard = 2 * n ^ q := by
  have himg : (fun p : (Fin q → Fin n) × Fin 2 => BVertex.left p.1 p.2) '' Set.univ =
      leftSet n q := by
    ext v
    cases v with
    | left x b =>
      simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists, leftSet, Set.mem_ofPred_eq,
        BVertex.isLeft, iff_true]
      exact ⟨x, b, rfl⟩
    | right0 x b =>
      simp [leftSet, BVertex.isLeft]
    | rightPos i y =>
      simp [leftSet, BVertex.isLeft]
  rw [← himg, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    ring
  · rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
    cases h
    rfl

theorem topSet_ncard (n q : ℕ) (hq : 1 ≤ q) : (topSet n q).ncard = n ^ q := by
  let topIdx : Fin q := ⟨q - 1, by omega⟩
  have himg : (fun y : Fin q → Fin n => BVertex.rightPos topIdx y) '' Set.univ =
      topSet n q := by
    ext v
    cases v with
    | left x b => simp [topSet, BVertex.isRightTop]
    | right0 x b => simp [topSet, BVertex.isRightTop]
    | rightPos i y =>
      simp only [Set.mem_image, Set.mem_univ, true_and, topSet, Set.mem_ofPred_eq,
        BVertex.isRightTop]
      constructor
      · rintro ⟨y', hy'⟩
        cases hy'
        dsimp [topIdx]; omega
      · intro hi
        refine ⟨y, ?_⟩
        have hidx : topIdx = i := Fin.ext (by dsimp [topIdx]; omega)
        rw [hidx]
  rw [← himg, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  · intro y₁ y₂ h
    cases h
    rfl

/-- Directed adjacency from `L` to `R` in `B_q`:
- `left x b` is adjacent to `right0 y b'` iff `(x, b) = (y, b')`,
- `left x b` is adjacent to `rightPos i y` iff `x` and `y` agree on the first `q - (i + 1)`
  coordinates. -/
abbrev BAdjLR {n q : ℕ} : BVertex n q → BVertex n q → Prop
  | .left x b, .right0 y b' => x = y ∧ b = b'
  | .left x _, .rightPos i y => ∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j
  | _, _ => False

instance instDecidableRelBAdjLR {n q : ℕ} : DecidableRel (@BAdjLR n q) := fun u v =>
  match u, v with
  | .left x b, .right0 y b' => inferInstanceAs (Decidable (x = y ∧ b = b'))
  | .left x _, .rightPos i y =>
    inferInstanceAs (Decidable (∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j))
  | .left _ _, .left _ _ => isFalse id
  | .right0 _ _, _ => isFalse id
  | .rightPos _ _, _ => isFalse id

/-- The bipartite graph `B_q` with parameter `n` from Section 4 (`main.tex:541-557`). -/
def BGraph (n q : ℕ) : SimpleGraph (BVertex n q) where
  Adj u v := BAdjLR u v ∨ BAdjLR v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by cases v <;> simp [BAdjLR] at h⟩

instance instDecidableRelBGraphAdj (n q : ℕ) : DecidableRel (BGraph n q).Adj :=
  fun u v => inferInstanceAs (Decidable (BAdjLR u v ∨ BAdjLR v u))

theorem BGraph_adj_iff {n q : ℕ} {u v : BVertex n q} :
    (BGraph n q).Adj u v ↔ BAdjLR u v ∨ BAdjLR v u := by rfl

theorem BGraph_adj_left_right0 {n q : ℕ} (x y : Fin q → Fin n) (b b' : Fin 2) :
    (BGraph n q).Adj (.left x b) (.right0 y b') ↔ x = y ∧ b = b' := by
  simp [BGraph_adj_iff, BAdjLR]

theorem BGraph_adj_left_rightPos {n q : ℕ} (x y : Fin q → Fin n) (b : Fin 2) (i : Fin q) :
    (BGraph n q).Adj (.left x b) (.rightPos i y) ↔
      ∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j := by
  simp [BGraph_adj_iff, BAdjLR]

theorem BGraph_adj_left_top {n q : ℕ} (hq : 1 ≤ q) (x y : Fin q → Fin n) (b : Fin 2) :
    (BGraph n q).Adj (.left x b) (.rightPos ⟨q - 1, by omega⟩ y) := by
  rw [BGraph_adj_left_rightPos]
  intro j hj
  dsimp only at hj
  omega

theorem BGraph_not_adj_left_left {n q : ℕ} (x y : Fin q → Fin n) (b b' : Fin 2) :
    ¬ (BGraph n q).Adj (.left x b) (.left y b') := by
  simp [BGraph_adj_iff, BAdjLR]

/-- No two vertices in the left part `L` are adjacent in `B_q`. -/
theorem BGraph_not_adj_of_isLeft {n q : ℕ} {u v : BVertex n q}
    (hu : u.isLeft) (hv : v.isLeft) : ¬ (BGraph n q).Adj u v := by
  cases u <;> cases v <;> simp [BVertex.isLeft, BGraph_adj_iff, BAdjLR] at hu hv ⊢

theorem BGraph_not_adj_right_right {n q : ℕ} {u v : BVertex n q}
    (hu : ¬ u.isLeft) (hv : ¬ v.isLeft) : ¬ (BGraph n q).Adj u v := by
  cases u <;> cases v <;> simp [BVertex.isLeft, BGraph_adj_iff, BAdjLR] at hu hv ⊢

/-- `B_q` is bipartite with bipartition `(L, R)`. -/
theorem BGraph_isBipartite (n q : ℕ) : (BGraph n q).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.isLeft then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  cases u <;> cases v <;> simp [BGraph_adj_iff, BAdjLR, BVertex.isLeft] at huv ⊢

/-- Number of `q`-tuples over `Fin n` matching a fixed tuple `x` on the first `q - (i + 1)`
coordinates equals `n ^ (i + 1)`. -/
private theorem card_prefix_agree (n q : ℕ) (i : Fin q) (x : Fin q → Fin n) :
    (Finset.univ.filter (fun y : Fin q → Fin n =>
      ∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j)).card = n ^ (i.1 + 1) := by
  let S := Finset.univ.filter (fun y : Fin q → Fin n =>
    ∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j)
  let e : { y : Fin q → Fin n // y ∈ S } ≃ (Fin (i.1 + 1) → Fin n) :=
    { toFun := fun y k => y.1 ⟨q - (i.1 + 1) + k.1, by have := i.2; have := k.2; omega⟩
      invFun := fun f =>
        ⟨fun j =>
          if hj : j.1 + (i.1 + 1) < q then x j
          else f ⟨j.1 - (q - (i.1 + 1)), by have := j.2; have := i.2; omega⟩,
         by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          simp [hj]⟩
      left_inv := fun y => by
        apply Subtype.ext
        funext j
        by_cases hj : j.1 + (i.1 + 1) < q
        · simp only [hj, ↓reduceDIte]
          exact (Finset.mem_filter.mp y.2).2 j hj
        · simp only [hj, ↓reduceDIte]
          exact congrArg y.1 (Fin.ext (by dsimp only; have := i.2; have := j.2; omega))
      right_inv := fun f => by
        funext k
        have hnot : ¬ (q - (i.1 + 1) + k.1 + (i.1 + 1) < q) := by
          have := i.2; have := k.2; omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp
        have := i.2; have := k.2; omega }
  have hcard : S.card = Fintype.card { y : Fin q → Fin n // y ∈ S } :=
    (Fintype.card_coe S).symm
  rw [hcard, Fintype.card_congr e]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]

/-- Degree of every vertex in `L` equals `geomSum n q` (`main.tex:551`). -/
theorem BGraph_degree_left (n q : ℕ) (x : Fin q → Fin n) (b : Fin 2) :
    (BGraph n q).degree (.left x b) = geomSum n q := by
  classical
  rw [SimpleGraph.degree]
  let nbr0 : Finset (BVertex n q) := {.right0 x b}
  let nbrPos : Fin q → Finset (BVertex n q) := fun i =>
    (Finset.univ.filter (fun y : Fin q → Fin n =>
      ∀ j : Fin q, j.1 + (i.1 + 1) < q → x j = y j)).image (BVertex.rightPos i)
  have hsplit : (BGraph n q).neighborFinset (.left x b) =
      nbr0 ∪ Finset.univ.biUnion nbrPos := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, nbr0, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and, nbrPos, Finset.mem_image, Finset.mem_filter]
    cases v with
    | left y b' =>
      simp [BGraph_adj_iff, BAdjLR]
    | right0 y b' =>
      rw [BGraph_adj_left_right0]
      constructor
      · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
      · rintro (h | ⟨_, _, -, h⟩)
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
    | rightPos i y =>
      rw [BGraph_adj_left_rightPos]
      constructor
      · intro h; exact Or.inr ⟨i, y, h, rfl⟩
      · rintro (h | ⟨i', y', h', heq⟩)
        · cases h
        · cases heq; exact h'
  have hdisj0 : Disjoint nbr0 (Finset.univ.biUnion nbrPos) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
    rintro ⟨i, -, hi⟩
    rcases Finset.mem_image.mp hi with ⟨y, -, h⟩
    cases h
  rw [hsplit, Finset.card_union_of_disjoint hdisj0, Finset.card_singleton, Finset.card_biUnion]
  · have hterm : ∀ i : Fin q, (nbrPos i).card = n ^ (i.1 + 1) := fun i => by
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by cases h; rfl)]
      exact card_prefix_agree n q i x
    simp only [hterm]
    unfold geomSum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨y₁, -, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨y₂, -, h⟩
    cases h
    exact hij rfl

/-- Degree of every vertex in `R_0` equals `1` (`main.tex:553`). -/
theorem BGraph_degree_right0 (n q : ℕ) (x : Fin q → Fin n) (b : Fin 2) :
    (BGraph n q).degree (.right0 x b) = 1 := by
  rw [SimpleGraph.degree]
  have heq : (BGraph n q).neighborFinset (.right0 x b) = {.left x b} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases v with
    | left y b' =>
      rw [SimpleGraph.adj_comm, BGraph_adj_left_right0]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
    | right0 y b' => simp [BGraph_adj_iff, BAdjLR]
    | rightPos i y => simp [BGraph_adj_iff, BAdjLR]
  rw [heq, Finset.card_singleton]

/-- Degree of every vertex in `R_{i + 1}` equals `2 n^{i + 1}` (`main.tex:555`). -/
theorem BGraph_degree_rightPos (n q : ℕ) (i : Fin q) (y : Fin q → Fin n) :
    (BGraph n q).degree (.rightPos i y) = 2 * n ^ (i.1 + 1) := by
  classical
  rw [SimpleGraph.degree]
  let S := Finset.univ.filter (fun x : Fin q → Fin n =>
    ∀ j : Fin q, j.1 + (i.1 + 1) < q → y j = x j)
  have heq : (BGraph n q).neighborFinset (.rightPos i y) =
      (S ×ˢ (Finset.univ : Finset (Fin 2))).image (fun p => BVertex.left p.1 p.2) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.exists, S, Finset.mem_filter, true_and]
    cases v with
    | left x b =>
      rw [SimpleGraph.adj_comm, BGraph_adj_left_rightPos]
      constructor
      · intro h; exact ⟨x, b, fun j hj => (h j hj).symm, rfl⟩
      · rintro ⟨x', b', h', heq⟩
        cases heq
        exact fun j hj => (h' j hj).symm
    | right0 x b => simp [BGraph_adj_iff, BAdjLR]
    | rightPos j z => simp [BGraph_adj_iff, BAdjLR]
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_prefix_agree n q i y]
    ring
  · rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
    cases h; rfl

/-- Degree of every vertex in the top layer `R_q` equals `2 n^q`. -/
theorem BGraph_degree_top (n q : ℕ) (hq : 1 ≤ q) (y : Fin q → Fin n) :
    (BGraph n q).degree (.rightPos ⟨q - 1, by omega⟩ y) = 2 * n ^ q := by
  rw [BGraph_degree_rightPos]
  congr 2
  dsimp only
  omega

/-- For `2 ≤ n`, the maximum degree of `B_q` is at most `2 n^q`. -/
theorem BGraph_degree_le_top (n q : ℕ) (hn : 2 ≤ n) (v : BVertex n q) :
    (BGraph n q).degree v ≤ 2 * n ^ q := by
  cases v with
  | left x b =>
    rw [BGraph_degree_left]
    exact le_of_lt (geomSum_lt_two_mul_pow n q hn)
  | right0 x b =>
    rw [BGraph_degree_right0]
    have hpow : 1 ≤ n ^ q := Nat.one_le_pow q n (by omega)
    omega
  | rightPos i y =>
    rw [BGraph_degree_rightPos]
    have hpow : n ^ (i.1 + 1) ≤ n ^ q := Nat.pow_le_pow_right (by omega) i.2
    omega

/-- Number of edges of `B_q` equals `2 n^q * geomSum n q` (`main.tex:547`). -/
theorem BGraph_edgeFinset_card (n q : ℕ) :
    (BGraph n q).edgeFinset.card = 2 * n ^ q * geomSum n q := by
  classical
  let L : Finset (BVertex n q) := Finset.univ.filter (fun v => v.isLeft)
  let pairs : Finset (BVertex n q × BVertex n q) :=
    L.biUnion fun u => ((BGraph n q).neighborFinset u).image fun w => (u, w)
  have hbij : (BGraph n q).edgeFinset = pairs.image (fun p => s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, pairs, Finset.mem_biUnion, L,
        Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Prod.exists]
      constructor
      · intro huv
        by_cases hu : u.isLeft
        · exact ⟨u, v, ⟨u, hu, v, huv, rfl⟩, rfl⟩
        · have hv : v.isLeft := by
            by_contra hv'
            exact BGraph_not_adj_right_right hu hv' huv
          exact ⟨v, u, ⟨v, hv, u, huv.symm, rfl⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, ⟨u', -, w', huw', heq⟩, hsym⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have : s(u', w') ∈ (BGraph n q).edgeSet := huw'
        rwa [hsym] at this
  have hinj : Set.InjOn (fun p : BVertex n q × BVertex n q => s(p.1, p.2)) (pairs : Set _) := by
    rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 hsym
    simp only [Finset.mem_coe, pairs, Finset.mem_biUnion, L, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, SimpleGraph.mem_neighborFinset] at h1 h2
    rcases h1 with ⟨u₁', hu₁', w₁', hadj₁', heq1⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨u₂', hu₂', w₂', hadj₂', heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    have hw₁ : ¬ w₁'.isLeft := by
      cases u₁' <;> cases w₁' <;> simp [BVertex.isLeft, BGraph_adj_iff, BAdjLR] at hu₁' hadj₁' ⊢
    have hw₂ : ¬ w₂'.isLeft := by
      cases u₂' <;> cases w₂' <;> simp [BVertex.isLeft, BGraph_adj_iff, BAdjLR] at hu₂' hadj₂' ⊢
    dsimp only at hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu₁' hw₂
  rw [hbij, Finset.card_image_of_injOn hinj]
  have hdisj : (L : Set (BVertex n q)).PairwiseDisjoint
      (fun u => ((BGraph n q).neighborFinset u).image fun w => (u, w)) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨w₁, -, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨w₂, -, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  rw [Finset.card_biUnion (fun u₁ h1 u₂ h2 hne => hdisj h1 h2 hne)]
  have hcard_u : ∀ u ∈ L,
      (((BGraph n q).neighborFinset u).image fun w => (u, w)).card = geomSum n q := by
    intro u hu
    rw [Finset.card_image_of_injective _ (fun w₁ w₂ h => congrArg Prod.snd h)]
    have huL : u.isLeft := (Finset.mem_filter.mp hu).2
    cases u with
    | left x b => exact BGraph_degree_left n q x b
    | right0 _ _ => cases huL
    | rightPos _ _ => cases huL
  rw [Finset.sum_congr rfl hcard_u, Finset.sum_const, smul_eq_mul]
  have hLcard : L.card = 2 * n ^ q := by
    rw [← Set.ncard_coe_finset]
    convert leftSet_ncard n q
    ext v; simp [L, leftSet]
  rw [hLcard]

/-- `L` is a vertex cover of `B_q`. -/
theorem BGraph_isVertexCover_leftSet (n q : ℕ) : (BGraph n q).IsVertexCover (leftSet n q) := by
  intro u v huv
  by_contra hnot
  push Not at hnot
  exact BGraph_not_adj_right_right hnot.1 hnot.2 huv

/-- **Proposition 4.1 (`lem:vertex-cover`, part 1)**: `τ(B_q) = 2 n^q`. -/
theorem BGraph_tau (n q : ℕ) : tau (BGraph n q).toHypergraph = 2 * n ^ q := by
  classical
  have hV := toHypergraph_finite_vertexSet (BGraph n q)
  have hne := toHypergraph_hasNonemptyEdges (BGraph n q)
  apply le_antisymm
  · have hle := tau_le_ncard_of_isVertexCover hV hne
      ((toHypergraph_isVertexCover_iff (BGraph n q) (leftSet n q)).mpr
        (BGraph_isVertexCover_leftSet n q)) (Set.toFinite _)
    rwa [leftSet_ncard] at hle
  · obtain ⟨C, -, hCf, hCcov, hCcard⟩ := exists_min_isVertexCover hV hne
    have hCG : (BGraph n q).IsVertexCover C :=
      (toHypergraph_isVertexCover_iff (BGraph n q) C).mp hCcov
    -- Use the induced matching `left x b ↔ right0 x b` of size `2 n^q`.
    let pick : (Fin q → Fin n) × Fin 2 → BVertex n q := fun p =>
      if BVertex.left p.1 p.2 ∈ C then BVertex.left p.1 p.2 else BVertex.right0 p.1 p.2
    have hpick_mem : ∀ p, pick p ∈ C := fun p => by
      dsimp only [pick]
      split_ifs with h
      · exact h
      · exact (hCG ((BGraph_adj_left_right0 p.1 p.1 p.2 p.2).mpr ⟨rfl, rfl⟩)).resolve_left h
    have hpick_inj : Function.Injective pick := by
      rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ heq
      dsimp only [pick] at heq
      split_ifs at heq <;> cases heq <;> rfl
    have hsub : Set.range pick ⊆ C := by
      rintro _ ⟨p, rfl⟩; exact hpick_mem p
    have hle := Set.ncard_le_ncard hsub hCf
    rw [Set.ncard_range_of_injective hpick_inj, Nat.card_eq_fintype_card] at hle
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ] at hle
    omega

/-- **Proposition 4.1 (`lem:vertex-cover`, part 2)**: any vertex cover `C` of `B_q` (`1 ≤ q`) that
does not contain all of `L` has cardinality at least `3 n^q`. -/
theorem BGraph_vertexCover_not_superset_leftSet (n q : ℕ) (hq : 1 ≤ q)
    {C : Set (BVertex n q)} (hC : (BGraph n q).IsVertexCover C) (hnot : ¬ leftSet n q ⊆ C) :
    3 * n ^ q ≤ C.ncard := by
  classical
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨u, huL, huC⟩
  cases u with
  | right0 _ _ => cases huL
  | rightPos _ _ => cases huL
  | left x₀ b₀ =>
    -- Every vertex in `R_q` is adjacent to `u ∉ C`, so `topSet ⊆ C`.
    have htop_sub : topSet n q ⊆ C := by
      intro w hw
      cases w with
      | left _ _ => cases hw
      | right0 _ _ => cases hw
      | rightPos i y =>
        have hi : i = ⟨q - 1, by omega⟩ := Fin.ext (by
          have : i.1 + 1 = q := hw
          dsimp; omega)
        subst hi
        exact (hC (BGraph_adj_left_top hq x₀ y b₀)).resolve_left huC
    -- Matching picks one vertex per `(x, b)` from `left ∪ right0`, disjoint from `topSet`.
    let pick : (Fin q → Fin n) × Fin 2 → BVertex n q := fun p =>
      if BVertex.left p.1 p.2 ∈ C then BVertex.left p.1 p.2 else BVertex.right0 p.1 p.2
    have hpick_sub : Set.range pick ⊆ C := by
      rintro _ ⟨p, rfl⟩
      dsimp only [pick]
      split_ifs with h
      · exact h
      · exact (hC ((BGraph_adj_left_right0 p.1 p.1 p.2 p.2).mpr ⟨rfl, rfl⟩)).resolve_left h
    have hpick_inj : Function.Injective pick := by
      rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ heq
      dsimp only [pick] at heq
      split_ifs at heq <;> cases heq <;> rfl
    have hdisj : Disjoint (Set.range pick) (topSet n q) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ htop
      dsimp only [pick] at htop
      split_ifs at htop <;> cases htop
    have hunion_sub : Set.range pick ∪ topSet n q ⊆ C := Set.union_subset hpick_sub htop_sub
    have hle := Set.ncard_le_ncard hunion_sub (Set.toFinite C)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_range_of_injective hpick_inj, topSet_ncard n q hq, Nat.card_eq_fintype_card] at hle
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ] at hle
    linarith

/-- The disjoint union `G_{p, q} = p B_q` of `p` copies of `B_q` (`main.tex:584`). -/
def disjointCopies (n p q : ℕ) : SimpleGraph (Fin p × BVertex n q) where
  Adj u v := u.1 = v.1 ∧ (BGraph n q).Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => (BGraph n q).loopless.irrefl u.2 h.2⟩

instance instDecidableRelDisjointCopiesAdj (n p q : ℕ) :
    DecidableRel (disjointCopies n p q).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = v.1 ∧ (BGraph n q).Adj u.2 v.2))

theorem disjointCopies_adj_iff {n p q : ℕ} {u v : Fin p × BVertex n q} :
    (disjointCopies n p q).Adj u v ↔ u.1 = v.1 ∧ (BGraph n q).Adj u.2 v.2 := by rfl

theorem disjointCopies_isBipartite (n p q : ℕ) : (disjointCopies n p q).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun u => if u.2.isLeft then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  rcases huv with ⟨-, h⟩
  cases hu : u.2 <;> cases hv : v.2 <;>
    simp [hu, hv, BGraph_adj_iff, BAdjLR, BVertex.isLeft] at h ⊢

theorem disjointCopies_card (n p q : ℕ) :
    Fintype.card (Fin p × BVertex n q) = p * ((q + 4) * n ^ q) := by
  rw [Fintype.card_prod, Fintype.card_fin, BVertex_card]

theorem disjointCopies_degree (n p q : ℕ) (c : Fin p) (v : BVertex n q) :
    (disjointCopies n p q).degree (c, v) = (BGraph n q).degree v := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  have himg : (disjointCopies n p q).neighborFinset (c, v) =
      ((BGraph n q).neighborFinset v).image (fun w => (c, w)) := by
    ext ⟨c', w⟩
    simp only [SimpleGraph.mem_neighborFinset, disjointCopies_adj_iff, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hadj⟩; exact ⟨w, hadj, rfl, rfl⟩
    · rintro ⟨w', hadj, rfl, rfl⟩; exact ⟨rfl, hadj⟩
  rw [himg, Finset.card_image_of_injective _ (fun w₁ w₂ h => congrArg Prod.snd h)]

theorem disjointCopies_edgeFinset_card (n p q : ℕ) :
    (disjointCopies n p q).edgeFinset.card = 2 * p * n ^ q * geomSum n q := by
  classical
  let perCopy : Fin p → Finset (Sym2 (Fin p × BVertex n q)) := fun c =>
    (BGraph n q).edgeFinset.image (Sym2.map (fun v => (c, v)))
  have hbij : (disjointCopies n p q).edgeFinset = Finset.univ.biUnion perCopy := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        perCopy, Finset.mem_image]
      constructor
      · rintro ⟨hc, hadj⟩
        rcases u with ⟨cu, vu⟩
        rcases v with ⟨cv, vv⟩
        dsimp only at hc hadj
        subst hc
        exact ⟨cu, s(vu, vv), hadj, rfl⟩
      · rintro ⟨c, e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          change s((c, a), (c, b)) = s(u, v) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, he'⟩
          · exact ⟨rfl, he'.symm⟩
  rw [hbij, Finset.card_biUnion]
  · have hcard : ∀ c : Fin p, (perCopy c).card = 2 * n ^ q * geomSum n q := fun c => by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (fun _ _ h => congrArg Prod.snd h))]
      exact BGraph_edgeFinset_card n q
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e₁, -, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e₂, -, heq⟩
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s((c₂, a₂), (c₂, b₂)) = s((c₁, a₁), (c₁, b₁)) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, -⟩ | ⟨h, -⟩
        · exact hne (congrArg Prod.fst h).symm
        · exact hne (congrArg Prod.fst h).symm

/-- `disjointCopies n 1 q` is isomorphic to `BGraph n q`. -/
def disjointCopiesOneIso (n q : ℕ) : disjointCopies n 1 q ≃g BGraph n q where
  toFun u := u.2
  invFun v := (0, v)
  left_inv := by rintro ⟨c, v⟩; exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨c₁, v₁⟩ ⟨c₂, v₂⟩
    simp [disjointCopies_adj_iff, Subsingleton.elim c₁ c₂]

/-- **Observation 4.2 (`lem:subgraph`, `main.tex:574-576`)**: deleting the top layer `R_{q+1}` from
`B_{q+1}` yields a graph isomorphic to `n B_q = G_{n, q}`. -/
def deleteTopLayerIso (n q : ℕ) :
    (BGraph n (q + 1)).induce (topSet n (q + 1))ᶜ ≃g disjointCopies n n q where
  toFun := fun ⟨v, hv⟩ =>
    match v with
    | .left x b => (x 0, .left (Fin.tail x) b)
    | .right0 x b => (x 0, .right0 (Fin.tail x) b)
    | .rightPos i y =>
      (y 0, .rightPos ⟨i.1, by
        have hne : i.1 + 1 ≠ q + 1 := hv
        have := i.2; omega⟩ (Fin.tail y))
  invFun := fun ⟨c, w⟩ =>
    match w with
    | .left x b => ⟨.left (Fin.cons c x) b, fun h => h⟩
    | .right0 x b => ⟨.right0 (Fin.cons c x) b, fun h => h⟩
    | .rightPos i y =>
      ⟨.rightPos i.castSucc (Fin.cons c y), fun h => by
        have : i.1 + 1 = q + 1 := h
        have := i.2; omega⟩
  left_inv := by
    rintro ⟨v, hv⟩
    cases v with
    | left x b =>
      apply Subtype.ext; dsimp; rw [Fin.cons_self_tail]
    | right0 x b =>
      apply Subtype.ext; dsimp; rw [Fin.cons_self_tail]
    | rightPos i y =>
      apply Subtype.ext; dsimp
      congr 1
      rw [Fin.cons_self_tail]
  right_inv := by
    rintro ⟨c, w⟩
    cases w with
    | left x b =>
      simp [Fin.cons_zero, Fin.tail_cons]
    | right0 x b =>
      simp [Fin.cons_zero, Fin.tail_cons]
    | rightPos i y =>
      simp [Fin.cons_zero, Fin.tail_cons]
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    cases u with
    | left x b =>
      cases v with
      | left y b' => simp [BGraph_adj_iff, BAdjLR, disjointCopies_adj_iff]
      | right0 y b' =>
        change (x 0 = y 0 ∧ (BGraph n q).Adj (.left (Fin.tail x) b) (.right0 (Fin.tail y) b')) ↔
          (BGraph n (q + 1)).Adj (.left x b) (.right0 y b')
        rw [BGraph_adj_left_right0, BGraph_adj_left_right0]
        constructor
        · rintro ⟨h0, htail, rfl⟩
          refine ⟨?_, rfl⟩
          funext j
          cases j using Fin.cases with
          | zero => exact h0
          | succ j' => exact congrFun htail j'
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
      | rightPos i y =>
        have hi_lt : i.1 < q := by
          have hne : i.1 + 1 ≠ q + 1 := hv
          have := i.2; omega
        change (x 0 = y 0 ∧
            (BGraph n q).Adj (.left (Fin.tail x) b) (.rightPos ⟨i.1, hi_lt⟩ (Fin.tail y))) ↔
          (BGraph n (q + 1)).Adj (.left x b) (.rightPos i y)
        rw [BGraph_adj_left_rightPos, BGraph_adj_left_rightPos]
        constructor
        · rintro ⟨h0, htail⟩ j hj
          cases j using Fin.cases with
          | zero => exact h0
          | succ j' =>
            have hj' : j'.1 + (i.1 + 1) < q := by dsimp at hj; omega
            exact htail j' hj'
        · intro h
          refine ⟨h 0 (by dsimp; omega), fun j' hj' => ?_⟩
          exact h j'.succ (by dsimp at hj' ⊢; omega)
    | right0 x b =>
      cases v with
      | left y b' =>
        change (x 0 = y 0 ∧ (BGraph n q).Adj (.right0 (Fin.tail x) b) (.left (Fin.tail y) b')) ↔
          (BGraph n (q + 1)).Adj (.right0 x b) (.left y b')
        rw [SimpleGraph.adj_comm, BGraph_adj_left_right0, SimpleGraph.adj_comm,
          BGraph_adj_left_right0]
        constructor
        · rintro ⟨h0, htail, rfl⟩
          refine ⟨?_, rfl⟩
          funext j
          cases j using Fin.cases with
          | zero => exact h0.symm
          | succ j' => exact congrFun htail j'
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
      | right0 y b' => simp [BGraph_adj_iff, BAdjLR, disjointCopies_adj_iff]
      | rightPos i y => simp [BGraph_adj_iff, BAdjLR, disjointCopies_adj_iff]
    | rightPos i x =>
      cases v with
      | left y b' =>
        have hi_lt : i.1 < q := by
          have hne : i.1 + 1 ≠ q + 1 := hu
          have := i.2; omega
        change (x 0 = y 0 ∧
            (BGraph n q).Adj (.rightPos ⟨i.1, hi_lt⟩ (Fin.tail x)) (.left (Fin.tail y) b')) ↔
          (BGraph n (q + 1)).Adj (.rightPos i x) (.left y b')
        rw [SimpleGraph.adj_comm, BGraph_adj_left_rightPos, SimpleGraph.adj_comm,
          BGraph_adj_left_rightPos]
        constructor
        · rintro ⟨h0, htail⟩ j hj
          cases j using Fin.cases with
          | zero => exact h0.symm
          | succ j' =>
            have hj' : j'.1 + (i.1 + 1) < q := by dsimp at hj; omega
            exact htail j' hj'
        · intro h
          refine ⟨(h 0 (by dsimp; omega)).symm, fun j' hj' => ?_⟩
          exact h j'.succ (by dsimp at hj' ⊢; omega)
      | right0 y b' => simp [BGraph_adj_iff, BAdjLR, disjointCopies_adj_iff]
      | rightPos j y => simp [BGraph_adj_iff, BAdjLR, disjointCopies_adj_iff]

end BGraphConstruction

section IsolatedVertexInvariance

variable {V W : Type*}

/-- An embedding of hypergraph `H₁` into `H₂` that maps `E(H₁)` bijectively onto `E(H₂)`, so every
vertex of `H₂` outside the image is isolated. -/
structure EdgeBijectiveEmbedding (H₁ : Hypergraph V) (H₂ : Hypergraph W) where
  /-- Injection on vertices. -/
  toFun : ↥V(H₁) ↪ ↥V(H₂)
  /-- Forward edge preservation. -/
  map_edge : ∀ e ∈ E(H₁),
    (Subtype.val '' (toFun '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' e))) ∈ E(H₂)
  /-- Every edge of `H₂` comes from an edge of `H₁`. -/
  surj_edge : ∀ e' ∈ E(H₂), ∃ e ∈ E(H₁),
    (Subtype.val '' (toFun '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' e))) = e'

namespace EdgeBijectiveEmbedding

/-- Forward action on subsets of `V`. -/
def mapSet {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : EdgeBijectiveEmbedding H₁ H₂)
    (s : Set V) : Set W :=
  Subtype.val '' (φ.toFun '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' s))

theorem mem_mapSet_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : EdgeBijectiveEmbedding H₁ H₂)
    {s : Set V} {w : W} :
    w ∈ φ.mapSet s ↔ ∃ v : ↥V(H₁), (v : V) ∈ s ∧ (φ.toFun v : W) = w := by
  simp only [mapSet, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨φ.toFun v, ⟨v, hv, rfl⟩, rfl⟩

theorem mapSet_injOn_edgeSet {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) : Set.InjOn φ.mapSet E(H₁) := by
  intro e₁ h1 e₂ h2 heq
  ext x
  constructor
  · intro hx
    have hxV := H₁.subset_vertexSet_of_mem_edgeSet h1 hx
    have hmem : (φ.toFun ⟨x, hxV⟩ : W) ∈ φ.mapSet e₁ :=
      φ.mem_mapSet_iff.mpr ⟨⟨x, hxV⟩, hx, rfl⟩
    rw [heq, φ.mem_mapSet_iff] at hmem
    rcases hmem with ⟨v, hv, hveq⟩
    have hv' : v = ⟨x, hxV⟩ := φ.toFun.injective (Subtype.ext hveq)
    rw [hv'] at hv
    exact hv
  · intro hx
    have hxV := H₁.subset_vertexSet_of_mem_edgeSet h2 hx
    have hmem : (φ.toFun ⟨x, hxV⟩ : W) ∈ φ.mapSet e₂ :=
      φ.mem_mapSet_iff.mpr ⟨⟨x, hxV⟩, hx, rfl⟩
    rw [← heq, φ.mem_mapSet_iff] at hmem
    rcases hmem with ⟨v, hv, hveq⟩
    have hv' : v = ⟨x, hxV⟩ := φ.toFun.injective (Subtype.ext hveq)
    rw [hv'] at hv
    exact hv

theorem finite_vertexSet_left {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) : V(H₁).Finite := by
  have : Finite ↥V(H₂) := hV₂.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective φ.toFun φ.toFun.injective)

theorem hasNonemptyEdges_right {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hne₁ : H₁.HasNonemptyEdges) : H₂.HasNonemptyEdges := by
  intro e' he'
  obtain ⟨e, he, hmap⟩ := φ.surj_edge e' he'
  obtain ⟨x, hx⟩ := hne₁ e he
  have hxV := H₁.subset_vertexSet_of_mem_edgeSet he hx
  exact ⟨φ.toFun ⟨x, hxV⟩, hmap ▸ φ.mem_mapSet_iff.mpr ⟨⟨x, hxV⟩, hx, rfl⟩⟩

theorem size_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : EdgeBijectiveEmbedding H₁ H₂) :
    H₁.size = H₂.size := by
  rw [Hypergraph.size_def, Hypergraph.size_def]
  have himg : φ.mapSet '' E(H₁) = E(H₂) := by
    ext e'
    constructor
    · rintro ⟨e, he, rfl⟩; exact φ.map_edge e he
    · intro he'; exact φ.surj_edge e' he'
  rw [← himg]
  exact Set.ncard_congr (fun e _ => φ.mapSet e) (fun e he => Set.mem_image_of_mem _ he)
    (fun _ _ h1 h2 heq => φ.mapSet_injOn_edgeSet h1 h2 heq)
    (fun e' he' => by rcases he' with ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩)

/-- Extend a vertex ordering `σ` of `H₁` to `H₂` by placing all isolated vertices outside the
image of `φ` at the end. -/
noncomputable def extendOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (σ : VertexOrdering H₁) :
    VertexOrdering H₂ := by
  classical
  have hF₂ : Fintype ↥V(H₂) := hV₂.fintype
  have hF₁ : Fintype ↥V(H₁) := (φ.finite_vertexSet_left hV₂).fintype
  have hord₁ : H₁.order = Fintype.card ↥V(H₁) := by
    rw [Hypergraph.order_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hord₂ : H₂.order = Fintype.card ↥V(H₂) := by
    rw [Hypergraph.order_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let rest : Finset ↥V(H₂) := Finset.univ.filter (fun w => w ∉ Set.range φ.toFun)
  have hcard_rest : Fintype.card ↥V(H₁) + rest.card = Fintype.card ↥V(H₂) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥V(H₂)))
      (p := fun w => w ∈ Set.range φ.toFun)
    have hrange_card : (Finset.univ.filter (fun w => w ∈ Set.range φ.toFun)).card =
        Fintype.card ↥V(H₁) := by
      have heq : Finset.univ.filter (fun w => w ∈ Set.range φ.toFun) =
          Finset.univ.image φ.toFun := by
        ext w; simp
      rw [heq, Finset.card_image_of_injective _ φ.toFun.injective, Finset.card_univ]
    rw [hrange_card, Finset.card_univ] at hpart
    exact hpart
  let eqRest : { w : ↥V(H₂) // w ∈ rest } ≃ Fin rest.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe rest))
  let eqDom : ↥V(H₂) ≃ ↥V(H₁) ⊕ { w : ↥V(H₂) // w ∈ rest } :=
    { toFun := fun w =>
        if h : w ∈ Set.range φ.toFun then Sum.inl (Classical.choose h)
        else Sum.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      invFun := fun s => match s with | Sum.inl v => φ.toFun v | Sum.inr w => w.1
      left_inv := fun w => by
        by_cases h : w ∈ Set.range φ.toFun
        · simp only [h, ↓reduceDIte]; exact Classical.choose_spec h
        · simp [h]
      right_inv := fun s => by
        rcases s with v | ⟨w, hw⟩
        · have h : φ.toFun v ∈ Set.range φ.toFun := ⟨v, rfl⟩
          simp only [h, ↓reduceDIte]
          exact congrArg Sum.inl (φ.toFun.injective (Classical.choose_spec h))
        · have h : w ∉ Set.range φ.toFun := (Finset.mem_filter.mp hw).2
          simp [h] }
  let eqPos : Fin H₁.order ⊕ Fin rest.card ≃ Fin H₂.order :=
    finSumFinEquiv.trans (finCongr (by omega))
  exact (eqDom.trans (Equiv.sumCongr σ eqRest)).trans eqPos

theorem extendOrdering_apply_val {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (σ : VertexOrdering H₁)
    (v : ↥V(H₁)) :
    (φ.extendOrdering hV₂ σ (φ.toFun v)).1 = (σ v).1 := by
  classical
  simp only [extendOrdering, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
    finCongr_apply, Fin.val_cast]
  have h : φ.toFun v ∈ Set.range φ.toFun := ⟨v, rfl⟩
  simp only [h, ↓reduceDIte, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd]
  have hch : Classical.choose h = v := φ.toFun.injective (Classical.choose_spec h)
  rw [hch]

theorem edgeCoverPos_extendOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (σ : VertexOrdering H₁) {e : Set V} (he : e ∈ E(H₁)) :
    edgeCoverPos H₂ (φ.extendOrdering hV₂ σ) (φ.mapSet e) = edgeCoverPos H₁ σ e := by
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  apply le_antisymm
  · obtain ⟨v, hv, hpos⟩ := exists_mem_edgeCoverPos_eq hne₁ σ he
    have hle := edgeCoverPos_le_of_mem (φ.extendOrdering hV₂ σ) (v := φ.toFun v)
      (φ.mem_mapSet_iff.mpr ⟨v, hv, rfl⟩)
    rw [φ.extendOrdering_apply_val hV₂ σ v] at hle
    omega
  · obtain ⟨w, hw, hpos⟩ := exists_mem_edgeCoverPos_eq hne₂ (φ.extendOrdering hV₂ σ)
      (φ.map_edge e he)
    change (w : W) ∈ φ.mapSet e at hw
    change edgeCoverPos H₂ (φ.extendOrdering hV₂ σ) (φ.mapSet e) = _ at hpos
    rcases φ.mem_mapSet_iff.mp hw with ⟨v, hv, hveq⟩
    have hw' : w = φ.toFun v := Subtype.ext hveq.symm
    have hle := edgeCoverPos_le_of_mem σ (v := v) hv
    rw [hw', φ.extendOrdering_apply_val hV₂ σ v] at hpos
    omega

theorem sumCoverCost_extendOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (σ : VertexOrdering H₁) :
    sumCoverCost H₂ (φ.extendOrdering hV₂ σ) = sumCoverCost H₁ σ := by
  classical
  have hV₁ := φ.finite_vertexSet_left hV₂
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  rw [sumCoverCost_eq_sum_edgeCoverPos hV₁ hne₁ σ,
    sumCoverCost_eq_sum_edgeCoverPos hV₂ hne₂ (φ.extendOrdering hV₂ σ)]
  have hE₁ := H₁.finite_edgeSet_of_finite_vertexSet hV₁
  have hE₂ := H₂.finite_edgeSet_of_finite_vertexSet hV₂
  refine Finset.sum_bij (fun e' _ => Classical.choose (φ.surj_edge e' (hE₂.mem_toFinset.mp ‹_›)))
    ?_ ?_ ?_ ?_
  · intro e' he'
    exact hE₁.mem_toFinset.mpr (Classical.choose_spec (φ.surj_edge e' (hE₂.mem_toFinset.mp he'))).1
  · intro e₁ h1 e₂ h2 heq
    have hs1 := (Classical.choose_spec (φ.surj_edge e₁ (hE₂.mem_toFinset.mp h1))).2
    have hs2 := (Classical.choose_spec (φ.surj_edge e₂ (hE₂.mem_toFinset.mp h2))).2
    change φ.mapSet _ = e₁ at hs1
    change φ.mapSet _ = e₂ at hs2
    rw [← hs1, ← hs2, heq]
  · intro e he
    have he₁ : e ∈ E(H₁) := hE₁.mem_toFinset.mp he
    refine ⟨φ.mapSet e, hE₂.mem_toFinset.mpr (φ.map_edge e he₁), ?_⟩
    have hs := Classical.choose_spec (φ.surj_edge (φ.mapSet e) (φ.map_edge e he₁))
    exact φ.mapSet_injOn_edgeSet hs.1 he₁ hs.2
  · intro e' he'
    have hs := Classical.choose_spec (φ.surj_edge e' (hE₂.mem_toFinset.mp he'))
    have hmap : φ.mapSet (Classical.choose (φ.surj_edge e' (hE₂.mem_toFinset.mp he'))) = e' := hs.2
    conv_lhs => rw [← hmap]
    exact φ.edgeCoverPos_extendOrdering hV₂ hne₁ σ hs.1

theorem coverSize_extendOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (σ : VertexOrdering H₁) :
    coverSize H₂ (φ.extendOrdering hV₂ σ) = coverSize H₁ σ := by
  have hV₁ := φ.finite_vertexSet_left hV₂
  apply le_antisymm
  · refine coverSize_le_of_forall (φ.extendOrdering hV₂ σ) fun e' he' => ?_
    obtain ⟨e, he, hmap⟩ := φ.surj_edge e' he'
    change φ.mapSet e = e' at hmap
    rw [← hmap, φ.edgeCoverPos_extendOrdering hV₂ hne₁ σ he]
    exact edgeCoverPos_le_coverSize hV₁ σ he
  · refine coverSize_le_of_forall σ fun e he => ?_
    rw [← φ.edgeCoverPos_extendOrdering hV₂ hne₁ σ he]
    exact edgeCoverPos_le_coverSize hV₂ (φ.extendOrdering hV₂ σ) (φ.map_edge e he)

private noncomputable def imgPosFinset {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (τ : VertexOrdering H₂) :
    Finset (Fin H₂.order) :=
  @Finset.image ↥V(H₁) (Fin H₂.order) _ (fun v => τ (φ.toFun v))
    (@Finset.univ ↥V(H₁) (φ.finite_vertexSet_left hV₂).fintype)

private theorem imgPosFinset_card {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (τ : VertexOrdering H₂) :
    (φ.imgPosFinset hV₂ τ).card = H₁.order := by
  let _ : Fintype ↥V(H₁) := (φ.finite_vertexSet_left hV₂).fintype
  have hord₁ : H₁.order = Fintype.card ↥V(H₁) := by
    rw [Hypergraph.order_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  dsimp only [imgPosFinset]
  rw [Finset.card_image_of_injective Finset.univ (fun _ _ h => φ.toFun.injective (τ.injective h)),
    Finset.card_univ, hord₁]

/-- Compress a vertex ordering `τ` of `H₂` onto `H₁` by preserving relative order of vertices in
the image of `φ`. -/
noncomputable def restrictOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (τ : VertexOrdering H₂) :
    VertexOrdering H₁ := by
  let : Fintype ↥V(H₁) := (φ.finite_vertexSet_left hV₂).fintype
  have hord₁ : H₁.order = Fintype.card ↥V(H₁) := by
    rw [Hypergraph.order_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let ordIso : Fin H₁.order ≃o φ.imgPosFinset hV₂ τ :=
    Finset.orderIsoOfFin (φ.imgPosFinset hV₂ τ) (φ.imgPosFinset_card hV₂ τ)
  let f : ↥V(H₁) → Fin H₁.order := fun v =>
    ordIso.symm ⟨τ (φ.toFun v), Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hfinj : Function.Injective f := by
    intro v₁ v₂ h
    have h1 := congrArg (fun x => (ordIso x : Fin H₂.order)) h
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact φ.toFun.injective (τ.injective h1)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hord₁]⟩
  exact Equiv.ofBijective f hfbij

theorem restrictOrdering_le_val {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (τ : VertexOrdering H₂)
    (v : ↥V(H₁)) :
    (φ.restrictOrdering hV₂ τ v).1 ≤ (τ (φ.toFun v)).1 := by
  let _ : Fintype ↥V(H₁) := (φ.finite_vertexSet_left hV₂).fintype
  let emb : Fin H₁.order ↪o Fin H₂.order :=
    (Finset.orderIsoOfFin (φ.imgPosFinset hV₂ τ) (φ.imgPosFinset_card hV₂ τ)).toOrderEmbedding.trans
      (OrderEmbedding.subtype _)
  have hmono : ∀ k : Fin H₁.order, k.1 ≤ (emb k).1 := by
    intro k
    induction hk : k.1 generalizing k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < H₁.order := by have := k.2; omega
      have hlt : (⟨m, hm⟩ : Fin H₁.order) < k := Fin.lt_def.mpr (by dsimp; omega)
      have hlt' : emb ⟨m, hm⟩ < emb k := emb.strictMono hlt
      have hih := ih ⟨m, hm⟩ rfl
      have hnat : (emb ⟨m, hm⟩).1 < (emb k).1 := hlt'
      omega
  have heq : emb (φ.restrictOrdering hV₂ τ v) = τ (φ.toFun v) := by
    dsimp only [emb, restrictOrdering, Equiv.ofBijective_apply, RelEmbedding.trans_apply,
      OrderEmbedding.subtype_apply, OrderIso.coe_toOrderEmbedding]
    exact congrArg Subtype.val
      ((Finset.orderIsoOfFin (φ.imgPosFinset hV₂ τ) (φ.imgPosFinset_card hV₂ τ)).apply_symm_apply
        ⟨τ (φ.toFun v), Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
  rw [← heq]
  exact hmono _

theorem edgeCoverPos_restrictOrdering_le {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (τ : VertexOrdering H₂) {e : Set V} (he : e ∈ E(H₁)) :
    edgeCoverPos H₁ (φ.restrictOrdering hV₂ τ) e ≤ edgeCoverPos H₂ τ (φ.mapSet e) := by
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  obtain ⟨w, hw, hpos⟩ := exists_mem_edgeCoverPos_eq hne₂ τ (φ.map_edge e he)
  change (w : W) ∈ φ.mapSet e at hw
  change edgeCoverPos H₂ τ (φ.mapSet e) = (τ w).1 + 1 at hpos
  rcases φ.mem_mapSet_iff.mp hw with ⟨v, hv, hveq⟩
  have hw' : w = φ.toFun v := Subtype.ext hveq.symm
  have hle1 := edgeCoverPos_le_of_mem (φ.restrictOrdering hV₂ τ) hv
  have hle2 := φ.restrictOrdering_le_val hV₂ τ v
  rw [← hw'] at hle2
  omega

theorem sumCoverCost_restrictOrdering_le {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (τ : VertexOrdering H₂) :
    sumCoverCost H₁ (φ.restrictOrdering hV₂ τ) ≤ sumCoverCost H₂ τ := by
  classical
  have hV₁ := φ.finite_vertexSet_left hV₂
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  rw [sumCoverCost_eq_sum_edgeCoverPos hV₁ hne₁, sumCoverCost_eq_sum_edgeCoverPos hV₂ hne₂]
  have hE₁ := H₁.finite_edgeSet_of_finite_vertexSet hV₁
  have hE₂ := H₂.finite_edgeSet_of_finite_vertexSet hV₂
  have hsum_eq : ∑ e' ∈ hE₂.toFinset, edgeCoverPos H₂ τ e' =
      ∑ e ∈ hE₁.toFinset, edgeCoverPos H₂ τ (φ.mapSet e) := by
    symm
    refine Finset.sum_bij (fun e _ => φ.mapSet e) ?_ ?_ ?_ ?_
    · intro e he; exact hE₂.mem_toFinset.mpr (φ.map_edge e (hE₁.mem_toFinset.mp he))
    · intro e₁ h1 e₂ h2 heq
      exact φ.mapSet_injOn_edgeSet (hE₁.mem_toFinset.mp h1) (hE₁.mem_toFinset.mp h2) heq
    · intro e' he'
      obtain ⟨e, he, hmap⟩ := φ.surj_edge e' (hE₂.mem_toFinset.mp he')
      exact ⟨e, hE₁.mem_toFinset.mpr he, hmap⟩
    · intro _ _; rfl
  rw [hsum_eq]
  exact Finset.sum_le_sum fun e he =>
    φ.edgeCoverPos_restrictOrdering_le hV₂ hne₁ τ (hE₁.mem_toFinset.mp he)

theorem edgeCoverPos_restrictOrdering_eq_of_sumCoverCost_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges)
    (τ : VertexOrdering H₂)
    (heq : sumCoverCost H₁ (φ.restrictOrdering hV₂ τ) = sumCoverCost H₂ τ) :
    ∀ e ∈ E(H₁), edgeCoverPos H₁ (φ.restrictOrdering hV₂ τ) e = edgeCoverPos H₂ τ (φ.mapSet e) := by
  classical
  have hV₁ := φ.finite_vertexSet_left hV₂
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  have hE₁ := H₁.finite_edgeSet_of_finite_vertexSet hV₁
  have hE₂ := H₂.finite_edgeSet_of_finite_vertexSet hV₂
  rw [sumCoverCost_eq_sum_edgeCoverPos hV₁ hne₁,
    sumCoverCost_eq_sum_edgeCoverPos hV₂ hne₂] at heq
  have hsum_eq : ∑ e' ∈ hE₂.toFinset, edgeCoverPos H₂ τ e' =
      ∑ e ∈ hE₁.toFinset, edgeCoverPos H₂ τ (φ.mapSet e) := by
    symm
    refine Finset.sum_bij (fun e _ => φ.mapSet e) ?_ ?_ ?_ ?_
    · intro e he; exact hE₂.mem_toFinset.mpr (φ.map_edge e (hE₁.mem_toFinset.mp he))
    · intro e₁ h1 e₂ h2 h
      exact φ.mapSet_injOn_edgeSet (hE₁.mem_toFinset.mp h1) (hE₁.mem_toFinset.mp h2) h
    · intro e' he'
      obtain ⟨e, he, hmap⟩ := φ.surj_edge e' (hE₂.mem_toFinset.mp he')
      exact ⟨e, hE₁.mem_toFinset.mpr he, hmap⟩
    · intro _ _; rfl
  rw [hsum_eq] at heq
  have hall := (Finset.sum_eq_sum_iff_of_le (fun e he =>
    φ.edgeCoverPos_restrictOrdering_le hV₂ hne₁ τ (hE₁.mem_toFinset.mp he))).mp heq
  intro e he
  exact hall e (hE₁.mem_toFinset.mpr he)

/-- Invariance of `minSumCost` under an edge-bijective embedding (adding/removing isolated
vertices). -/
theorem minSumCost_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges) :
    minSumCost H₁ = minSumCost H₂ := by
  have hV₁ := φ.finite_vertexSet_left hV₂
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := exists_isMinSumSetCover hV₂
    calc minSumCost H₁
        ≤ sumCoverCost H₁ (φ.restrictOrdering hV₂ τ) := minSumCost_le H₁ _
      _ ≤ sumCoverCost H₂ τ := φ.sumCoverCost_restrictOrdering_le hV₂ hne₁ τ
      _ = minSumCost H₂ := isMinSumSetCover_iff_eq_minSumCost.mp hτ
  · obtain ⟨σ, hσ⟩ := exists_isMinSumSetCover hV₁
    calc minSumCost H₂
        ≤ sumCoverCost H₂ (φ.extendOrdering hV₂ σ) := minSumCost_le H₂ _
      _ = sumCoverCost H₁ σ := φ.sumCoverCost_extendOrdering hV₂ hne₁ σ
      _ = minSumCost H₁ := isMinSumSetCover_iff_eq_minSumCost.mp hσ

/-- Invariance of `tauPlus` under an edge-bijective embedding (adding/removing isolated
vertices). -/
theorem tauPlus_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : EdgeBijectiveEmbedding H₁ H₂) (hV₂ : V(H₂).Finite) (hne₁ : H₁.HasNonemptyEdges) :
    tauPlus H₁ = tauPlus H₂ := by
  have hV₁ := φ.finite_vertexSet_left hV₂
  have hne₂ := φ.hasNonemptyEdges_right hne₁
  have hmin := φ.minSumCost_eq hV₂ hne₁
  apply le_antisymm
  · obtain ⟨σ, hσ, hσ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV₁ hne₁
    have hopt₂ : IsMinSumSetCover H₂ (φ.extendOrdering hV₂ σ) := by
      rw [isMinSumSetCover_iff_eq_minSumCost, φ.sumCoverCost_extendOrdering hV₂ hne₁ σ, ← hmin]
      exact isMinSumSetCover_iff_eq_minSumCost.mp hσ
    calc tauPlus H₁
        = coverSize H₁ σ := hσ_size.symm
      _ = coverSize H₂ (φ.extendOrdering hV₂ σ) := (φ.coverSize_extendOrdering hV₂ hne₁ σ).symm
      _ ≤ tauPlus H₂ := coverSize_le_tauPlus hne₂ hopt₂
  · obtain ⟨τ, hτ, hτ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV₂ hne₂
    have hcost_le := φ.sumCoverCost_restrictOrdering_le hV₂ hne₁ τ
    have hcost_ge : minSumCost H₁ ≤ sumCoverCost H₁ (φ.restrictOrdering hV₂ τ) :=
      minSumCost_le H₁ _
    have hcost_τ : sumCoverCost H₂ τ = minSumCost H₂ := isMinSumSetCover_iff_eq_minSumCost.mp hτ
    have hcost_eq : sumCoverCost H₁ (φ.restrictOrdering hV₂ τ) = sumCoverCost H₂ τ := by omega
    have hopt₁ : IsMinSumSetCover H₁ (φ.restrictOrdering hV₂ τ) := by
      rw [isMinSumSetCover_iff_eq_minSumCost]; omega
    have hpos_eq := φ.edgeCoverPos_restrictOrdering_eq_of_sumCoverCost_eq hV₂ hne₁ τ hcost_eq
    have hcs_le : coverSize H₂ τ ≤ coverSize H₁ (φ.restrictOrdering hV₂ τ) :=
      coverSize_le_of_forall τ fun e' he' => by
        obtain ⟨e, he, hmap⟩ := φ.surj_edge e' he'
        change φ.mapSet e = e' at hmap
        rw [← hmap, ← hpos_eq e he]
        exact edgeCoverPos_le_coverSize hV₁ (φ.restrictOrdering hV₂ τ) he
    calc tauPlus H₂
        = coverSize H₂ τ := hτ_size.symm
      _ ≤ coverSize H₁ (φ.restrictOrdering hV₂ τ) := hcs_le
      _ ≤ tauPlus H₁ := coverSize_le_tauPlus hne₁ hopt₁

end EdgeBijectiveEmbedding

/-- Deleting `R_{q+1}^c` for `c ∈ A` (`|A| = a`) and `L^c` for `c ∉ A` from `G_{p, q+1}` yields a
hypergraph with an edge-bijective embedding from `G_{a * n, q}`. -/
noncomputable def deleteCopiesPrefixEmbedding (n p q : ℕ) (A : Finset (Fin p)) :
    EdgeBijectiveEmbedding (disjointCopies n (A.card * n) q).toHypergraph
      (deleteVertices (disjointCopies n p (q + 1)).toHypergraph
        { u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) }) := by
  classical
  let S : Set (Fin p × BVertex n (q + 1)) :=
    { u | (u.1 ∈ A ∧ u.2.isRightTop) ∨ (u.1 ∉ A ∧ u.2.isLeft) }
  let eA : Fin A.card ≃ { c : Fin p // c ∈ A } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let iso := deleteTopLayerIso n q
  let f : (Fin (A.card * n) × BVertex n q) → (Fin p × BVertex n (q + 1)) := fun p' =>
    let ij := finProdFinEquiv.symm p'.1
    let c := (eA ij.1).1
    let w := (iso.symm (ij.2, p'.2)).1
    (c, w)
  have hf_mem : ∀ p', f p' ∈ V(deleteVertices (disjointCopies n p (q + 1)).toHypergraph S) := by
    intro p'
    refine ⟨trivial, ?_⟩
    dsimp only [f, S]
    have hnotTop : ¬ ((iso.symm ((finProdFinEquiv.symm p'.1).2, p'.2)).1).isRightTop :=
      (iso.symm ((finProdFinEquiv.symm p'.1).2, p'.2)).2
    have hcA : (eA (finProdFinEquiv.symm p'.1).1).1 ∈ A := (eA _).2
    rintro (⟨-, htop⟩ | ⟨hnotA, -⟩)
    · exact hnotTop htop
    · exact hnotA hcA
  have hf_inj : Function.Injective f := by
    intro x y heq
    have h1 : (eA (finProdFinEquiv.symm x.1).1).1 = (eA (finProdFinEquiv.symm y.1).1).1 :=
      congrArg Prod.fst heq
    have hi : (finProdFinEquiv.symm x.1).1 = (finProdFinEquiv.symm y.1).1 :=
      eA.injective (Subtype.ext h1)
    have h2 : (iso.symm ((finProdFinEquiv.symm x.1).2, x.2)).1 =
        (iso.symm ((finProdFinEquiv.symm y.1).2, y.2)).1 := congrArg Prod.snd heq
    have hjv := iso.symm.injective (Subtype.ext h2)
    have hj := congrArg Prod.fst hjv
    have hv := congrArg Prod.snd hjv
    have hk : x.1 = y.1 := finProdFinEquiv.symm.injective (Prod.ext hi hj)
    exact Prod.ext hk hv
  have hf_adj : ∀ x y, (disjointCopies n (A.card * n) q).Adj x y ↔
      (disjointCopies n p (q + 1)).Adj (f x) (f y) := by
    intro x y
    rw [disjointCopies_adj_iff, disjointCopies_adj_iff]
    constructor
    · rintro ⟨hk, hadj⟩
      have hfst : (f x).1 = (f y).1 := by dsimp only [f]; rw [hk]
      refine ⟨hfst, ?_⟩
      have hrel : (disjointCopies n n q).Adj ((finProdFinEquiv.symm x.1).2, x.2)
          ((finProdFinEquiv.symm y.1).2, y.2) := by
        rw [disjointCopies_adj_iff, hk]; exact ⟨rfl, hadj⟩
      exact iso.symm.map_rel_iff.mpr hrel
    · rintro ⟨hc, hadj⟩
      have hi : (finProdFinEquiv.symm x.1).1 = (finProdFinEquiv.symm y.1).1 :=
        eA.injective (Subtype.ext hc)
      have hrel := iso.symm.map_rel_iff.mp hadj
      rw [disjointCopies_adj_iff] at hrel
      exact ⟨finProdFinEquiv.symm.injective (Prod.ext hi hrel.1), hrel.2⟩
  let emb : ↥V((disjointCopies n (A.card * n) q).toHypergraph) ↪
      ↥V(deleteVertices (disjointCopies n p (q + 1)).toHypergraph S) :=
    ⟨fun v => ⟨f v.1, hf_mem v.1⟩, fun x y h =>
      Subtype.ext (hf_inj (show f x.1 = f y.1 from congrArg Subtype.val h))⟩
  refine
    { toFun := emb
      map_edge := ?_
      surj_edge := ?_ }
  · rintro _ ⟨u, v, huv, rfl⟩
    rw [mem_deleteVertices_edgeSet_iff]
    have hmap : Subtype.val '' (emb '' (Subtype.val ⁻¹' ({u, v} : Set _))) = {f u, f v} := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
        · left; exact congrArg f hx
        · right; exact congrArg f hx
      · rintro (rfl | rfl)
        · exact ⟨⟨f u, hf_mem u⟩, ⟨⟨u, trivial⟩, Or.inl rfl, rfl⟩, rfl⟩
        · exact ⟨⟨f v, hf_mem v⟩, ⟨⟨v, trivial⟩, Or.inr rfl, rfl⟩, rfl⟩
    rw [hmap]
    refine ⟨⟨f u, f v, (hf_adj u v).mp huv, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z (rfl | rfl) hz
    · exact (hf_mem u).2 hz
    · exact (hf_mem v).2 hz
  · rintro e' he'
    rw [mem_deleteVertices_edgeSet_iff] at he'
    rcases he' with ⟨⟨u, v, huv, rfl⟩, hdisj⟩
    have huS : u ∉ S := Set.disjoint_left.mp hdisj (Set.mem_insert u {v})
    have hvS : v ∉ S := Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem u rfl)
    rcases huv with ⟨hc_eq, hadj⟩
    have hcA : u.1 ∈ A := by
      by_contra hnotA
      have huL : ¬ u.2.isLeft := fun h => huS (Or.inr ⟨hnotA, h⟩)
      have hvL : ¬ v.2.isLeft := fun h => hvS (Or.inr ⟨hc_eq ▸ hnotA, h⟩)
      exact BGraph_not_adj_right_right huL hvL hadj
    have huTop : ¬ u.2.isRightTop := fun h => huS (Or.inl ⟨hcA, h⟩)
    have hvTop : ¬ v.2.isRightTop := fun h => hvS (Or.inl ⟨hc_eq ▸ hcA, h⟩)
    let i : Fin A.card := eA.symm ⟨u.1, hcA⟩
    let pu := iso ⟨u.2, huTop⟩
    let pv := iso ⟨v.2, hvTop⟩
    let x : Fin (A.card * n) × BVertex n q := (finProdFinEquiv (i, pu.1), pu.2)
    let y : Fin (A.card * n) × BVertex n q := (finProdFinEquiv (i, pv.1), pv.2)
    have hfx : f x = u := by
      apply Prod.ext
      · dsimp only [f, x, i]; simp
      · dsimp only [f, x, pu]; simp
    have hfy : f y = v := by
      apply Prod.ext
      · dsimp only [f, y, i]; simp [hc_eq]
      · dsimp only [f, y, pv]; simp
    have hxy : (disjointCopies n (A.card * n) q).Adj x y := by
      rw [hf_adj, hfx, hfy, disjointCopies_adj_iff]
      exact ⟨hc_eq, hadj⟩
    refine ⟨{x, y}, ⟨x, y, hxy, rfl⟩, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨w, hw | hw, rfl⟩, rfl⟩
      · left; exact (congrArg f hw).trans hfx
      · right; exact (congrArg f hw).trans hfy
    · rintro (rfl | rfl)
      · exact ⟨⟨f x, hf_mem x⟩, ⟨⟨x, trivial⟩, Or.inl rfl, rfl⟩, hfx⟩
      · exact ⟨⟨f y, hf_mem y⟩, ⟨⟨y, trivial⟩, Or.inr rfl, rfl⟩, hfy⟩

end IsolatedVertexInvariance

end Papers.arxiv_2605_21920
