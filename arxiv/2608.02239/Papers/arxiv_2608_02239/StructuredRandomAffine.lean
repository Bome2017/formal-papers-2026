module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_02239.AffineGeometry
public import Papers.arxiv_2608_02239.Defs

import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Random Affine Construction for the Modular Chromatic Index

This module formalizes the structured random affine construction over `Fin m → ZMod 3` and the
asymptotic lower bound
$$\Delta(G_k) = \chi'_k(G_k) \ge \frac{3}{2} k - C (k \log k)^{1/3}$$
(with explicit constant `C = 10` for all sufficiently large `k`) from Sections 1 and 2 of
Xiao-Chuan Liu, Boyan Xu, and Xu Yang, *Linear Lower Bounds for the Modular Chromatic Index*
(`arXiv:2608.02239v1`, `modk723.tex`).

## Main declarations

- **Affine-complement blowup bipartite graph**:
  - `SimpleGraph.affineComplementBlowupGraph`, `SimpleGraph.affineComplementBlowupGraph_def`,
    `SimpleGraph.instDecidableRelAffineComplementBlowupGraphAdj`,
    `SimpleGraph.affineComplementBlowupGraph_adj_inl_inl`,
    `SimpleGraph.affineComplementBlowupGraph_adj_inl_inr`,
    `SimpleGraph.affineComplementBlowupGraph_adj_inr_inl`,
    `SimpleGraph.affineComplementBlowupGraph_adj_inr_inr`,
    `SimpleGraph.isBipartiteWith_affineComplementBlowupGraph`,
    `SimpleGraph.isBipartite_affineComplementBlowupGraph`,
    `SimpleGraph.card_rightPart_affineComplementBlowupGraph`,
    `SimpleGraph.degree_affineComplementBlowupGraph_inl`,
    `SimpleGraph.degree_affineComplementBlowupGraph_inr`,
    `SimpleGraph.card_commonNeighbors_affineComplementBlowupGraph_same`,
    `SimpleGraph.card_commonNeighbors_affineComplementBlowupGraph_ne`.
- **Deterministic regime (`r ≤ s`)**:
  - `SimpleGraph.exists_bipartite_modChromaticIndex_affine_case_le`.
- **Probabilistic regime (`r > s`)**:
  - `SimpleGraph.exists_subset_and_bernoulli_weights_affine`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_affine_case_gt`.
- **Scale selection and main structured random affine theorems**:
  - `SimpleGraph.exists_bipartite_modChromaticIndex_ge_three_halves_sub_ten_rpow`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_ge_three_halves_sub_rpow`,
    `SimpleGraph.le_extremalModChromaticIndex_three_halves_sub_rpow`.

## Source correspondence

- `modk723.tex`, proof of Theorem 1.4
  (lines 672–689 and 744–758): `affineComplementBlowupGraph` and its degree and common-neighbor
  formulas.
- `modk723.tex`, Case 1 (lines 665–720):
  `exists_bipartite_modChromaticIndex_affine_case_le`.
- `modk723.tex`, Case 2 (lines 726–935):
  `exists_subset_and_bernoulli_weights_affine` and
  `exists_bipartite_modChromaticIndex_affine_case_gt`.
- `modk723.tex`, Theorem 1.4
  (lines 77, 189–205, 593–626, 930–940):
  `exists_bipartite_modChromaticIndex_ge_three_halves_sub_ten_rpow`,
  `exists_bipartite_modChromaticIndex_ge_three_halves_sub_rpow`, and
  `le_extremalModChromaticIndex_three_halves_sub_rpow`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2608_02239

/-! ### 1. Affine-complement blowup bipartite graph -/

section BlowupGraph

/-- The bipartite blowup graph over `Fin m → ZMod 3` and its affine-hyperplane complements
`f3HyperplaneComplements m`: each left vertex `Sum.inl ⟨B, i⟩` (`i : Fin (multX B)`)
is adjacent to each right vertex `Sum.inr ⟨u, j⟩` (`j : Fin (multW u)`) precisely when `u ∈ B.1`. -/
def affineComplementBlowupGraph (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    SimpleGraph
      ((Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
        (Σ u : Fin m → ZMod 3, Fin (multW u))) where
  Adj
    | Sum.inl x, Sum.inr w => w.1 ∈ x.1.1
    | Sum.inr w, Sum.inl x => w.1 ∈ x.1.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (x₁ | w₁) (x₂ | w₂) h <;> exact h⟩
  loopless := ⟨by rintro (x | w) h <;> exact h⟩

/-- Definitional expansion of `SimpleGraph.affineComplementBlowupGraph` adjacency. -/
lemma affineComplementBlowupGraph_def (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (a b : (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
      (Σ u : Fin m → ZMod 3, Fin (multW u))) :
    (affineComplementBlowupGraph m multX multW).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inr w => w.1 ∈ x.1.1
      | Sum.inr w, Sum.inl x => w.1 ∈ x.1.1
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  cases a <;> cases b <;> rfl

/-- Computable decidability of adjacency in `SimpleGraph.affineComplementBlowupGraph`. -/
instance instDecidableRelAffineComplementBlowupGraphAdj (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    DecidableRel (affineComplementBlowupGraph m multX multW).Adj
  | Sum.inl x, Sum.inr w => inferInstanceAs (Decidable (w.1 ∈ x.1.1))
  | Sum.inr w, Sum.inl x => inferInstanceAs (Decidable (w.1 ∈ x.1.1))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

/-- Left-part vertices in `SimpleGraph.affineComplementBlowupGraph` are non-adjacent. -/
@[simp, grind =]
theorem affineComplementBlowupGraph_adj_inl_inl (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (x y : Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) :
    (affineComplementBlowupGraph m multX multW).Adj (Sum.inl x) (Sum.inl y) ↔ False :=
  Iff.rfl

/-- Adjacency between a left vertex and a right vertex in
`SimpleGraph.affineComplementBlowupGraph`. -/
@[simp, grind =]
theorem affineComplementBlowupGraph_adj_inl_inr (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (x : Σ B : ↥(f3HyperplaneComplements m), Fin (multX B))
    (w : Σ u : Fin m → ZMod 3, Fin (multW u)) :
    (affineComplementBlowupGraph m multX multW).Adj (Sum.inl x) (Sum.inr w) ↔ w.1 ∈ x.1.1 :=
  Iff.rfl

/-- Adjacency between a right vertex and a left vertex in
`SimpleGraph.affineComplementBlowupGraph`. -/
@[simp, grind =]
theorem affineComplementBlowupGraph_adj_inr_inl (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (w : Σ u : Fin m → ZMod 3, Fin (multW u))
    (x : Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) :
    (affineComplementBlowupGraph m multX multW).Adj (Sum.inr w) (Sum.inl x) ↔ w.1 ∈ x.1.1 :=
  Iff.rfl

/-- Right-part vertices in `SimpleGraph.affineComplementBlowupGraph` are non-adjacent. -/
@[simp, grind =]
theorem affineComplementBlowupGraph_adj_inr_inr (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (w₁ w₂ : Σ u : Fin m → ZMod 3, Fin (multW u)) :
    (affineComplementBlowupGraph m multX multW).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ False :=
  Iff.rfl

/-- `affineComplementBlowupGraph m multX multW` is explicitly bipartite between `Set.range Sum.inl`
and `Set.range Sum.inr`. -/
theorem isBipartiteWith_affineComplementBlowupGraph (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    (affineComplementBlowupGraph m multX multW).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨w, hw⟩
    cases hw
  mem_of_adj := by
    rintro (x₁ | w₁) (x₂ | w₂) hadj
    · simp at hadj
    · exact Or.inl ⟨⟨x₁, rfl⟩, ⟨w₂, rfl⟩⟩
    · exact Or.inr ⟨⟨w₁, rfl⟩, ⟨x₂, rfl⟩⟩
    · simp at hadj

/-- `affineComplementBlowupGraph m multX multW` is bipartite. -/
theorem isBipartite_affineComplementBlowupGraph (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    (affineComplementBlowupGraph m multX multW).IsBipartite :=
  (isBipartiteWith_affineComplementBlowupGraph m multX multW).isBipartite

/-- The right part `Finset.univ.map Function.Embedding.inr` of `affineComplementBlowupGraph` has
cardinality `∑ u : Fin m → ZMod 3, multW u`. -/
theorem card_rightPart_affineComplementBlowupGraph (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    ((Finset.univ : Finset (Σ u : Fin m → ZMod 3, Fin (multW u))).map
      (Function.Embedding.inr :
        (Σ u : Fin m → ZMod 3, Fin (multW u)) ↪
          (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
            (Σ u : Fin m → ZMod 3, Fin (multW u)))).card =
      ∑ u : Fin m → ZMod 3, multW u := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  simp

/-- Each left vertex `Sum.inl ⟨B, i⟩` in `affineComplementBlowupGraph` has degree
`∑ u ∈ B.1, multW u`. -/
theorem degree_affineComplementBlowupGraph_inl (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (B : ↥(f3HyperplaneComplements m)) (i : Fin (multX B)) :
    (affineComplementBlowupGraph m multX multW).degree (Sum.inl ⟨B, i⟩) =
      ∑ u ∈ B.1, multW u := by
  let G := affineComplementBlowupGraph m multX multW
  let S : Finset (Σ u : Fin m → ZMod 3, Fin (multW u)) :=
    B.1.sigma (fun u ↦ (Finset.univ : Finset (Fin (multW u))))
  have hnb : G.neighborFinset (Sum.inl ⟨B, i⟩) = S.map Function.Embedding.inr := by
    ext (x | ⟨u, j⟩) <;> simp [G, S]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_sigma]
  simp

/-- Each right vertex `Sum.inr ⟨u, j⟩` in `affineComplementBlowupGraph` has degree
`∑ B : ↥(f3HyperplaneComplements m) with u ∈ B.1, multX B`. -/
theorem degree_affineComplementBlowupGraph_inr (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (u : Fin m → ZMod 3) (j : Fin (multW u)) :
    (affineComplementBlowupGraph m multX multW).degree (Sum.inr ⟨u, j⟩) =
      ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
        (fun B ↦ u ∈ B.1), multX B := by
  let G := affineComplementBlowupGraph m multX multW
  let Bfilt : Finset ↥(f3HyperplaneComplements m) :=
    Finset.univ.filter (fun B ↦ u ∈ B.1)
  let S : Finset (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) :=
    Bfilt.sigma (fun B ↦ (Finset.univ : Finset (Fin (multX B))))
  have hnb : G.neighborFinset (Sum.inr ⟨u, j⟩) = S.map Function.Embedding.inl := by
    ext (⟨B, i⟩ | w) <;> simp [G, S, Bfilt]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_sigma]
  simp [Bfilt]

/-- Two right vertices in `affineComplementBlowupGraph` with underlying points `u` and `v` have
`∑ B with u ∈ B.1 ∧ v ∈ B.1, multX B` common neighbors in the left part. -/
theorem card_commonNeighbors_affineComplementBlowupGraph_ne (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (u v : Fin m → ZMod 3) (j₁ : Fin (multW u)) (j₂ : Fin (multW v)) :
    let G := affineComplementBlowupGraph m multX multW
    let X : Finset ((Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
        (Σ w : Fin m → ZMod 3, Fin (multW w))) :=
      Finset.univ.map Function.Embedding.inl
    (G.neighborFinset (Sum.inr ⟨u, j₁⟩) ∩ G.neighborFinset (Sum.inr ⟨v, j₂⟩) ∩ X).card =
      ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
        (fun B ↦ u ∈ B.1 ∧ v ∈ B.1), multX B := by
  dsimp only
  let G := affineComplementBlowupGraph m multX multW
  let X : Finset ((Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
      (Σ w : Fin m → ZMod 3, Fin (multW w))) :=
    Finset.univ.map Function.Embedding.inl
  let Bfilt : Finset ↥(f3HyperplaneComplements m) :=
    Finset.univ.filter (fun B ↦ u ∈ B.1 ∧ v ∈ B.1)
  let S : Finset (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) :=
    Bfilt.sigma (fun B ↦ (Finset.univ : Finset (Fin (multX B))))
  have hset : G.neighborFinset (Sum.inr ⟨u, j₁⟩) ∩ G.neighborFinset (Sum.inr ⟨v, j₂⟩) ∩ X =
      S.map Function.Embedding.inl := by
    ext (⟨B, i⟩ | w) <;> simp [G, X, S, Bfilt]
  rw [hset, Finset.card_map, Finset.card_sigma]
  simp [Bfilt]

/-- Two right vertices in `affineComplementBlowupGraph` with the same underlying point `u` have
`∑ B with u ∈ B.1, multX B` common neighbors in the left part. -/
theorem card_commonNeighbors_affineComplementBlowupGraph_same (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ)
    (u : Fin m → ZMod 3) (j₁ j₂ : Fin (multW u)) :
    let G := affineComplementBlowupGraph m multX multW
    let X : Finset ((Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
        (Σ v : Fin m → ZMod 3, Fin (multW v))) :=
      Finset.univ.map Function.Embedding.inl
    (G.neighborFinset (Sum.inr ⟨u, j₁⟩) ∩ G.neighborFinset (Sum.inr ⟨u, j₂⟩) ∩ X).card =
      ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
        (fun B ↦ u ∈ B.1), multX B := by
  simpa using card_commonNeighbors_affineComplementBlowupGraph_ne m multX multW u u j₁ j₂

end BlowupGraph

/-! ### 2. Combinatorial and analytic helper lemmas -/

section Helpers

private lemma isBipartiteWith_finset_blowup (m : ℕ)
    (multX : ↥(f3HyperplaneComplements m) → ℕ)
    (multW : (Fin m → ZMod 3) → ℕ) :
    let V := (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
      (Σ u : Fin m → ZMod 3, Fin (multW u))
    (affineComplementBlowupGraph m multX multW).IsBipartiteWith
      (((Finset.univ.map Function.Embedding.inl : Finset V) : Set V))
      (((Finset.univ.map Function.Embedding.inr : Finset V) : Set V)) := by
  intro V
  have hraw := isBipartiteWith_affineComplementBlowupGraph m multX multW
  have hX : ((Finset.univ.map Function.Embedding.inl : Finset V) : Set V) = Set.range Sum.inl := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
    exact Iff.rfl
  have hW : ((Finset.univ.map Function.Embedding.inr : Finset V) : Set V) = Set.range Sum.inr := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
    exact Iff.rfl
  rwa [hX, hW]

private lemma card_f3_space (m : ℕ) :
    (Finset.univ : Finset (Fin m → ZMod 3)).card = 3 ^ m := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma three_pow_eq_three_mul {m : ℕ} (hm : 1 ≤ m) :
    3 ^ m = 3 * 3 ^ (m - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']

private lemma card_filter_coe_f3HyperplaneComplements (m : ℕ)
    (P : Finset (Fin m → ZMod 3) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
      (fun B ↦ P B.1)).card =
      ((f3HyperplaneComplements m).filter P).card := by
  refine Finset.card_bij (fun B _ ↦ B.1) (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun B hB ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨B.2, (Finset.mem_filter.mp hB).2⟩
  · rcases Finset.mem_filter.mp hB with ⟨hBmem, hP⟩
    exact ⟨⟨B, hBmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩

private lemma card_filter_mem_coe_f3HyperplaneComplements {m : ℕ} (u : Fin m → ZMod 3) :
    ((Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
      (fun B ↦ u ∈ B.1)).card = 3 ^ m - 1 :=
  (card_filter_coe_f3HyperplaneComplements m (fun B ↦ u ∈ B)).trans
    (card_filter_mem_f3HyperplaneComplements u)

private lemma card_filter_pair_mem_coe_f3HyperplaneComplements {m : ℕ} {u v : Fin m → ZMod 3}
    (huv : u ≠ v) :
    ((Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
      (fun B ↦ u ∈ B.1 ∧ v ∈ B.1)).card = 2 * 3 ^ (m - 1) - 1 :=
  (card_filter_coe_f3HyperplaneComplements m (fun B ↦ u ∈ B ∧ v ∈ B)).trans
    (card_filter_pair_mem_f3HyperplaneComplements huv)

private lemma exp_bound_of_conc_two_thirds {a s : ℝ} (ha : 0 < a)
    (hconc : 9 * a * Real.log a ≤ s ^ 2) :
    Real.exp (-2 * s ^ 2 / (3 * a)) ≤ (a ^ 6)⁻¹ := by
  have h1 : -2 * s ^ 2 / (3 * a) ≤ -((6 : ℕ) * Real.log a) := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  exact (Real.exp_le_exp.mpr h1).trans_eq
    (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log ha])

private lemma exp_bound_of_conc_one {a s : ℝ} (ha : 0 < a)
    (hconc : 9 * a * Real.log a ≤ s ^ 2) :
    Real.exp (-s ^ 2 / a) ≤ (a ^ 9)⁻¹ := by
  have h1 : -s ^ 2 / a ≤ -((9 : ℕ) * Real.log a) := by
    rw [div_le_iff₀ ha]; push_cast; linarith
  exact (Real.exp_le_exp.mpr h1).trans_eq
    (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log ha])

private lemma le_of_cube_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  linarith [pow_lt_pow_left₀ hlt hy (by norm_num : 3 ≠ 0)]

private lemma eq_of_cube_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 = y ^ 3) : x = y :=
  le_antisymm (le_of_cube_le hy h.le) (le_of_cube_le hx h.symm.le)

private lemma subgaussian_quarter_sum_tail {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X : ι → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hsubG : ∀ i : ι, ProbabilityTheory.HasSubgaussianMGF (X i) ((1 / 2 : NNReal) ^ 2) μ)
    {S : Finset ι} (hS_pos : 0 < S.card) {M ε : ℝ} (hS_le : (S.card : ℝ) ≤ M) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ S, X i ω} ≤ Real.exp (-2 * ε ^ 2 / M) := by
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep (s := S) (c := fun _ ↦ (1 / 2 : NNReal) ^ 2) (fun i _ ↦ hsubG i) hε
  have hdenom : (2 : ℝ) * (((∑ _i ∈ S, ((1 / 2 : NNReal) ^ 2 : NNReal)) : NNReal) : ℝ) =
      (S.card : ℝ) / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  refine hhoeff.trans ?_
  rw [hdenom, Real.exp_le_exp]
  have hSp : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hdiv : 2 * ε ^ 2 / M ≤ 2 * ε ^ 2 / (S.card : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hSp hS_le
  linarith [show -ε ^ 2 / ((S.card : ℝ) / 2) = -(2 * ε ^ 2 / (S.card : ℝ)) by ring,
    show -2 * ε ^ 2 / M = -(2 * ε ^ 2 / M) by ring]

end Helpers

/-! ### 3. Deterministic regime (`r ≤ s`) -/

section DeterministicCase1

/-- Deterministic affine blowup construction when the remainder satisfies `r ≤ s`: for `m ≥ 2`
(with `a = 3 ^ (m - 1)`), `s ≥ 2`, `r ≤ s`, `k = 2 * a * s + r`, `ℓ = s / 2`, and
`n = 3 * a * s + r - ℓ`, there exists a finite simple bipartite graph `G` with `G.maxDegree = n`,
`G.modChromaticIndex k = n`, and `(3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ≤ (s : ℝ)`. -/
theorem exists_bipartite_modChromaticIndex_affine_case_le {m s r : ℕ}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (hrs : r ≤ s) :
    let a := 3 ^ (m - 1)
    let k := 2 * a * s + r
    let ℓ := s / 2
    let n := 3 * a * s + r - ℓ
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.maxDegree = n ∧ modChromaticIndex G k = n ∧
        (3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ≤ (s : ℝ) := by
  intro a k ℓ n
  have ha : 3 ≤ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3m : 3 ^ m = 3 * a := three_pow_eq_three_mul (by omega)
  have hℓ_le : ℓ ≤ s := Nat.div_le_self s 2
  have has_ge : 6 ≤ a * s := by nlinarith
  have h2as : 2 * a * s = 2 * (a * s) := by ring
  have h3as : 3 * a * s = 3 * (a * s) := by ring
  have h4as : 4 * a * s = 4 * (a * s) := by ring
  let z : Fin m → ZMod 3 := 0
  let multX : ↥(f3HyperplaneComplements m) → ℕ := fun _ ↦ s
  let multW : (Fin m → ZMod 3) → ℕ := fun u ↦ if u = z then s + r - ℓ else s
  let F := affineComplementBlowupGraph m multX multW
  let V := (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
    (Σ u : Fin m → ZMod 3, Fin (multW u))
  let X : Finset V := Finset.univ.map Function.Embedding.inl
  let W : Finset V := Finset.univ.map Function.Embedding.inr
  have hBip : F.IsBipartiteWith (X : Set V) (W : Set V) :=
    isBipartiteWith_finset_blowup m multX multW
  have hW_card : W.card = n := by
    rw [card_rightPart_affineComplementBlowupGraph]
    have hsum : ∑ u : Fin m → ZMod 3, multW u =
        (s + r - ℓ) + ∑ u ∈ (Finset.univ : Finset (Fin m → ZMod 3)).erase z, s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      congr 1
      · simp [multW]
      · exact Finset.sum_congr rfl fun u hu ↦ by simp [multW, Finset.ne_of_mem_erase hu]
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z),
      card_f3_space, h3m]
    have hmul : (3 * a - 1) * s = 3 * (a * s) - s := by rw [Nat.sub_mul, one_mul, h3as]
    have hs_le : s ≤ 3 * (a * s) := by nlinarith
    dsimp only [n]
    omega
  have hs_le_as : s ≤ a * s := Nat.le_mul_of_pos_left s (by omega)
  have hk2 : 2 ≤ k := by dsimp only [k]; rw [h2as]; omega
  have hkn : k + 1 ≤ n := by dsimp only [k, n]; rw [h2as, h3as]; omega
  have hn2k : n ≤ 2 * k := by dsimp only [k, n]; rw [h2as, h3as]; omega
  have hX_deg : ∀ x ∈ X, F.degree x ≤ k := by
    intro x hx
    obtain ⟨⟨B, i⟩, _, rfl⟩ := Finset.mem_map.mp hx
    rw [Function.Embedding.inl_apply, degree_affineComplementBlowupGraph_inl]
    have hBcard : B.1.card = 2 * a := card_of_mem_f3HyperplaneComplements B.2
    by_cases hzB : z ∈ B.1
    · have hsum : ∑ u ∈ B.1, multW u = (s + r - ℓ) + ∑ u ∈ B.1.erase z, s := by
        rw [← Finset.add_sum_erase _ _ hzB]
        congr 1
        · simp [multW]
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [multW, Finset.ne_of_mem_erase hu]
      rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hzB, hBcard]
      have hmul : (2 * a - 1) * s = 2 * (a * s) - s := by rw [Nat.sub_mul, one_mul, h2as]
      have hs_le : s ≤ 2 * (a * s) := by nlinarith
      dsimp only [k]
      omega
    · have hsum : ∑ u ∈ B.1, multW u = ∑ _u ∈ B.1, s :=
        Finset.sum_congr rfl fun u hu ↦ by
          have huz : u ≠ z := fun h ↦ hzB (h ▸ hu)
          simp [multW, huz]
      rw [hsum, Finset.sum_const, smul_eq_mul, hBcard]
      dsimp only [k]
      omega
  have hW_deg : ∀ w ∈ W, F.degree w ≤ n := by
    intro w hw
    obtain ⟨⟨u, j⟩, _, rfl⟩ := Finset.mem_map.mp hw
    rw [Function.Embedding.inr_apply, degree_affineComplementBlowupGraph_inr, Finset.sum_const,
      smul_eq_mul, card_filter_mem_coe_f3HyperplaneComplements, h3m]
    have hmul : (3 * a - 1) * s = 3 * (a * s) - s := by rw [Nat.sub_mul, one_mul, h3as]
    have hs_le : s ≤ 3 * (a * s) := by nlinarith
    dsimp only [n]
    omega
  have h_codeg : ∀ u' ∈ W, ∀ v' ∈ W, u' ≠ v' →
      2 * (n - k) - 1 ≤ (F.neighborFinset u' ∩ F.neighborFinset v' ∩ X).card := by
    intro u' hu' v' hv' _
    obtain ⟨⟨u, j₁⟩, _, rfl⟩ := Finset.mem_map.mp hu'
    obtain ⟨⟨v, j₂⟩, _, rfl⟩ := Finset.mem_map.mp hv'
    rw [Function.Embedding.inr_apply, Function.Embedding.inr_apply]
    have htarget : 2 * (n - k) - 1 ≤ (2 * a - 1) * s := by
      have hmul : (2 * a - 1) * s = 2 * (a * s) - s := by rw [Nat.sub_mul, one_mul, h2as]
      have hs_le : s ≤ 2 * (a * s) := by nlinarith
      dsimp only [k, n, ℓ]
      omega
    by_cases huv : u = v
    · subst huv
      rw [card_commonNeighbors_affineComplementBlowupGraph_same, Finset.sum_const, smul_eq_mul,
        card_filter_mem_coe_f3HyperplaneComplements, h3m]
      exact htarget.trans (Nat.mul_le_mul_right s (by omega))
    · rw [card_commonNeighbors_affineComplementBlowupGraph_ne, Finset.sum_const, smul_eq_mul,
        card_filter_pair_mem_coe_f3HyperplaneComplements huv]
      exact htarget
  obtain ⟨U, hFin, G, hDec, hGBip, _, hGΔ, hGχ⟩ :=
    exists_pendantExtension_maxDegree_eq_modChromaticIndex hk2 hkn hn2k hBip hW_card hX_deg hW_deg
      h_codeg
  refine ⟨U, hFin, G, hDec, hGBip, hGΔ, hGχ, ?_⟩
  have hn_cast : (n : ℝ) = 3 * (a : ℝ) * (s : ℝ) + (r : ℝ) - (ℓ : ℝ) := by
    dsimp only [n]
    rw [Nat.cast_sub (by omega : ℓ ≤ 3 * a * s + r)]
    push_cast; ring
  have hk_cast : (k : ℝ) = 2 * (a : ℝ) * (s : ℝ) + (r : ℝ) := by dsimp only [k]; push_cast; ring
  have h2ℓ_le : (2 : ℝ) * (ℓ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 * ℓ ≤ s)
  have hrs_cast : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  linarith

end DeterministicCase1

/-! ### 4. Probabilistic regime (`r > s`) -/

section ProbabilisticCase2

private lemma exists_good_subset_Q {m s t : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (ht1 : 1 ≤ t) (ht_ub : t ≤ 2 * 3 ^ (m - 1) - s - 1)
    (hconc : (9 : ℝ) * (3 ^ (m - 1) : ℝ) * Real.log (3 ^ (m - 1) : ℝ) ≤ (s : ℝ) ^ 2) :
    let d := t / 2
    ∃ Q : Finset (Fin m → ZMod 3), Q.card = t + d ∧
      ∀ B ∈ f3HyperplaneComplements m, (B ∩ Q).card ≤ s + t := by
  intro d
  set a : ℕ := 3 ^ (m - 1)
  have ha : 3 ≤ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hconc_a : (9 : ℝ) * (a : ℝ) * Real.log (a : ℝ) ≤ (s : ℝ) ^ 2 := by simpa [a] using hconc
  have h3m : 3 ^ m = 3 * a := three_pow_eq_three_mul (by omega)
  set P : Finset (Fin m → ZMod 3) := Finset.univ
  have hPcard : P.card = 3 * a := by rw [card_f3_space, h3m]
  have hq_pos : 0 < t + d := by omega
  have hq_le : t + d ≤ P.card := by rw [hPcard]; omega
  set Ω := P.powersetCard (t + d)
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hq_le)
  have hbad_B : ∀ B ∈ f3HyperplaneComplements m,
      ((Ω.filter (fun Q ↦ s + t < (B ∩ Q).card)).card : ℝ) / (Ω.card : ℝ) ≤
        Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
    intro B hB
    have hBcard : B.card = 2 * a := card_of_mem_f3HyperplaneComplements hB
    have hmean : (∑ Q ∈ Ω, ((Q ∩ B).card : ℝ)) / (Ω.card : ℝ) =
        ((t + d : ℕ) : ℝ) * (B.card : ℝ) / (P.card : ℝ) := by
      have hsum : (∑ Q ∈ Ω, ((Q ∩ B).card : ℝ)) =
          (B.card : ℝ) * ((P.card - 1).choose (t + d - 1) : ℝ) := by
        exact_mod_cast ProbabilityTheory.sum_card_inter_powersetCard (Finset.subset_univ B) hq_pos
      have hchoose : (P.card : ℝ) * ((P.card - 1).choose (t + d - 1) : ℝ) =
          (P.card.choose (t + d) : ℝ) * ((t + d : ℕ) : ℝ) := by
        have h := Nat.add_one_mul_choose_eq (P.card - 1) (t + d - 1)
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hq_pos] at h
        exact_mod_cast h
      have hP_ne : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hch_ne : (P.card.choose (t + d) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos hq_le)).ne'
      rw [hsum, Finset.card_powersetCard, div_eq_div_iff hch_ne hP_ne]
      linear_combination (B.card : ℝ) * hchoose
    have hmean_le : (∑ Q ∈ Ω, ((Q ∩ B).card : ℝ)) / (Ω.card : ℝ) ≤ (t : ℝ) := by
      rw [hmean, hBcard, hPcard]; push_cast; rw [div_le_iff₀ (by positivity)]
      have hd_le : (2 : ℝ) * (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ t)
      nlinarith
    have hsub : Ω.filter (fun Q ↦ s + t < (B ∩ Q).card) ⊆
        Ω.filter (fun Q ↦ (s : ℝ) ≤ ((Q ∩ B).card : ℝ) -
          (∑ Q' ∈ Ω, ((Q' ∩ B).card : ℝ)) / (Ω.card : ℝ)) := fun Q hQ ↦ by
      rcases Finset.mem_filter.mp hQ with ⟨hQΩ, hgt⟩
      have hgt_r : (s : ℝ) + (t : ℝ) + 1 ≤ ((Q ∩ B).card : ℝ) := by
        rw [Finset.inter_comm]; exact_mod_cast hgt
      exact Finset.mem_filter.mpr ⟨hQΩ, by linarith⟩
    have haz := ProbabilityTheory.powersetCard_azuma_hoeffding_upper hq_pos hq_le zero_lt_one
      (ProbabilityTheory.isSwapLipschitz_card_inter P B (t + d)) (Nat.cast_nonneg s)
    have htd_le_3a : ((t + d : ℕ) : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast (by omega : t + d ≤ 3 * a)
    have hexp_le : Real.exp (-2 * (s : ℝ) ^ 2 / (((t + d : ℕ) : ℝ) * 1 ^ 2)) ≤
        Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
      rw [one_pow, mul_one, Real.exp_le_exp]
      have hdiv : 2 * (s : ℝ) ^ 2 / (3 * (a : ℝ)) ≤ 2 * (s : ℝ) ^ 2 / ((t + d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hq_pos) htd_le_3a
      linarith [show -2 * (s : ℝ) ^ 2 / ((t + d : ℕ) : ℝ) =
          -(2 * (s : ℝ) ^ 2 / ((t + d : ℕ) : ℝ)) by ring,
        show -2 * (s : ℝ) ^ 2 / (3 * (a : ℝ)) = -(2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) by ring]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hΩ_pos.le).trans
      (haz.trans hexp_le)
  have hunion_card :
      ((Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
        s + t < (B ∩ Q).card)).card : ℝ) / (Ω.card : ℝ) ≤
      ((f3HyperplaneComplements m).card : ℝ) *
        Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
    have hsub : Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
        s + t < (B ∩ Q).card) ⊆
        (f3HyperplaneComplements m).biUnion
          (fun B ↦ Ω.filter (fun Q ↦ s + t < (B ∩ Q).card)) := fun Q hQ ↦ by
      rcases Finset.mem_filter.mp hQ with ⟨hQΩ, B, hB, hgt⟩
      exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨hQΩ, hgt⟩⟩
    have hle1 : ((Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
        s + t < (B ∩ Q).card)).card : ℝ) ≤
        ∑ B ∈ f3HyperplaneComplements m,
          ((Ω.filter (fun Q ↦ s + t < (B ∩ Q).card)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
            s + t < (B ∩ Q).card)).card : ℝ) / (Ω.card : ℝ)
        ≤ (∑ B ∈ f3HyperplaneComplements m,
            ((Ω.filter (fun Q ↦ s + t < (B ∩ Q).card)).card : ℝ)) / (Ω.card : ℝ) :=
          div_le_div_of_nonneg_right hle1 hΩ_pos.le
      _ = ∑ B ∈ f3HyperplaneComplements m,
            ((Ω.filter (fun Q ↦ s + t < (B ∩ Q).card)).card : ℝ) / (Ω.card : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _B ∈ f3HyperplaneComplements m,
            Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) :=
          Finset.sum_le_sum fun B hB ↦ hbad_B B hB
      _ = ((f3HyperplaneComplements m).card : ℝ) *
            Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlt1 : ((f3HyperplaneComplements m).card : ℝ) *
      Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) < 1 := by
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hB_le : ((f3HyperplaneComplements m).card : ℝ) ≤
        (9 / 2 : ℝ) * (a : ℝ) := by
      have h2 := two_mul_card_f3HyperplaneComplements m
      rw [h3m] at h2
      have h2r : (2 : ℝ) * ((f3HyperplaneComplements m).card : ℝ) ≤
          (9 : ℝ) * (a : ℝ) := by
        exact_mod_cast (by omega : 2 * (f3HyperplaneComplements m).card ≤ 9 * a)
      linarith
    have hmul := mul_le_mul hB_le (exp_bound_of_conc_two_thirds ha_pos hconc_a)
      (Real.exp_pos _).le (by positivity)
    have hpow : (a : ℝ) * ((a : ℝ) ^ 6)⁻¹ = ((a : ℝ) ^ 5)⁻¹ := by field_simp [ha_pos.ne']
    have ha5 : (243 : ℝ) ≤ (a : ℝ) ^ 5 := by
      calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
        _ ≤ (a : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) ha3 5
    have hfin : (9 / 2 : ℝ) * ((a : ℝ) ^ 5)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    calc ((f3HyperplaneComplements m).card : ℝ) *
          Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ)))
        ≤ (9 / 2 : ℝ) * ((a : ℝ) * ((a : ℝ) ^ 6)⁻¹) := by linarith
      _ = (9 / 2 : ℝ) * ((a : ℝ) ^ 5)⁻¹ := by rw [hpow]
      _ < 1 := hfin
  have hlt_card :
      (Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
        s + t < (B ∩ Q).card)).card < Ω.card := by
    exact_mod_cast (div_lt_one hΩ_pos).mp (hunion_card.trans_lt hlt1)
  have hne : (Ω.filter (fun Q ↦ ∀ B ∈ f3HyperplaneComplements m,
      (B ∩ Q).card ≤ s + t)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcompl : Ω.filter (fun Q ↦ ∃ B ∈ f3HyperplaneComplements m,
        s + t < (B ∩ Q).card) = Ω := by
      ext Q
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hQΩ
      by_contra hnot
      push Not at hnot
      have hmem : Q ∈ Ω.filter (fun Q ↦ ∀ B ∈ f3HyperplaneComplements m,
          (B ∩ Q).card ≤ s + t) := Finset.mem_filter.mpr ⟨hQΩ, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty Q hmem
    rw [hcompl] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨Q, hQ⟩ := hne
  rcases Finset.mem_filter.mp hQ with ⟨hQΩ, hQgood⟩
  exact ⟨Q, (Finset.mem_powersetCard.mp hQΩ).2, hQgood⟩

private lemma exists_good_bernoulli_eta {m s t : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s)
    (ht1 : 1 ≤ t) (ht_ub : t ≤ 2 * 3 ^ (m - 1) - s - 1)
    (hconc : (9 : ℝ) * (3 ^ (m - 1) : ℝ) * Real.log (3 ^ (m - 1) : ℝ) ≤ (s : ℝ) ^ 2) :
    let d := t / 2
    ∃ η : ↥(f3HyperplaneComplements m) → Bool,
      (∀ u : Fin m → ZMod 3,
        ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
          (fun B ↦ u ∈ B.1), (if η B then 1 else 0) ≤ s + t + d) ∧
      (∀ u v : Fin m → ZMod 3, u ≠ v →
        (2 * (d : ℤ) - (s : ℤ) - 1) ≤
          (∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
            (fun B ↦ u ∈ B.1 ∧ v ∈ B.1), (if η B then (1 : ℕ) else 0) : ℤ)) := by
  intro d
  set a : ℕ := 3 ^ (m - 1)
  have ha : 3 ≤ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hconc_a : (9 : ℝ) * (a : ℝ) * Real.log (a : ℝ) ≤ (s : ℝ) ^ 2 := by simpa [a] using hconc
  have h3m : 3 ^ m = 3 * a := three_pow_eq_three_mul (by omega)
  let pVal : ℝ := (t : ℝ) / (2 * (a : ℝ))
  have hp0 : 0 ≤ pVal := by positivity
  have hp1 : pVal ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : t ≤ 2 * a))
  let pI : unitInterval := ⟨pVal, ⟨hp0, hp1⟩⟩
  let ι := ↥(f3HyperplaneComplements m)
  let ν : ι → MeasureTheory.Measure Bool :=
    fun _ ↦ ProbabilityTheory.bernoulliMeasure true false pI
  let μ : MeasureTheory.Measure (ι → Bool) := MeasureTheory.Measure.pi ν
  have : ∀ i : ι, MeasureTheory.IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  let X_coord : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_meas : Measurable X_coord := measurable_of_finite X_coord
  let Z : ι → (ι → Bool) → ℝ := fun i ω ↦ X_coord (ω i) - pVal
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi (μ := ν) (X := fun _ b ↦ X_coord b - pVal)
      (fun _ ↦ (hX_meas.sub_const pVal).aemeasurable)
  have hZ_subG : ∀ i : ι, ProbabilityTheory.HasSubgaussianMGF (Z i) ((1 / 2 : NNReal) ^ 2) μ := by
    intro i
    have hmean_i : ∫ ω, X_coord (ω i) ∂μ = pVal := by
      rw [MeasureTheory.integral_comp_eval (μ := ν) (i := i) hX_meas.aestronglyMeasurable,
        ProbabilityTheory.integral_bernoulliMeasure]
      simp [X_coord, pI]
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
      (X := fun ω ↦ X_coord (ω i)) (a := 0) (b := 1)
      ((hX_meas.comp (measurable_pi_apply i)).aemeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp [X_coord])
    rw [hmean_i] at hsub
    have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = ((1 / 2 : NNReal) ^ 2) := by ext; norm_num
    simpa [Z, hc] using hsub
  have hZ_neg_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ -Z i ω) μ :=
    hZ_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  -- Upper tail bound for each vertex u ∈ P
  have hY_tail : ∀ u : Fin m → ZMod 3,
      μ.real {ω : ι → Bool |
        s + t + d < ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ u ∈ B.1),
          if ω B then (1 : ℕ) else 0} ≤
        Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
    intro u
    let Su : Finset ι := Finset.univ.filter (fun B ↦ u ∈ B.1)
    have hSu_card : Su.card = 3 * a - 1 := by
      rw [card_filter_mem_coe_f3HyperplaneComplements, h3m]
    have hsub : {ω : ι → Bool | s + t + d < ∑ B ∈ Su, if ω B then (1 : ℕ) else 0} ⊆
        {ω : ι → Bool | (s : ℝ) ≤ ∑ B ∈ Su, Z B ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hgt : (s : ℝ) + (t : ℝ) + (d : ℝ) + 1 ≤ ∑ B ∈ Su, X_coord (ω B) := by
        have hcast : ((s + t + d + 1 : ℕ) : ℝ) ≤
            ((∑ B ∈ Su, if ω B then (1 : ℕ) else 0 : ℕ) : ℝ) := by exact_mod_cast hω
        have hsum_eq : ((∑ B ∈ Su, if ω B then (1 : ℕ) else 0 : ℕ) : ℝ) =
            ∑ B ∈ Su, X_coord (ω B) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun B _ ↦ by cases ω B <;> simp [X_coord]
        rw [hsum_eq] at hcast; push_cast at hcast; linarith
      have hZsum : ∑ B ∈ Su, Z B ω = (∑ B ∈ Su, X_coord (ω B)) - (Su.card : ℝ) * pVal := by
        simp [Z, Finset.sum_sub_distrib]
      have hmean_u : (Su.card : ℝ) * pVal ≤ (3 / 2 : ℝ) * (t : ℝ) := by
        rw [hSu_card]
        have hSu_le : ((3 * a - 1 : ℕ) : ℝ) ≤ 3 * (a : ℝ) := by
          exact_mod_cast Nat.sub_le (3 * a) 1
        have h3p : (3 * (a : ℝ)) * pVal = (3 / 2 : ℝ) * (t : ℝ) := by dsimp only [pVal]; field_simp
        nlinarith [mul_le_mul_of_nonneg_right hSu_le hp0]
      have hd_ge : (t : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast (by omega : t ≤ 2 * d + 1)
      linarith
    exact (MeasureTheory.measureReal_mono hsub).trans
      (subgaussian_quarter_sum_tail hZ_indep hZ_subG
        (by rw [hSu_card]; omega)
        (by rw [hSu_card]; exact_mod_cast Nat.sub_le (3 * a) 1) (Nat.cast_nonneg s))
  -- Lower tail bound for each distinct pair u ≠ v
  have hZ_tail : ∀ u v : Fin m → ZMod 3, u ≠ v →
      μ.real {ω : ι → Bool |
        (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ u ∈ B.1 ∧ v ∈ B.1),
          (if ω B then (1 : ℕ) else 0) : ℤ) < 2 * (d : ℤ) - (s : ℤ) - 1} ≤
        Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) := by
    intro u v huv
    let Suv : Finset ι := Finset.univ.filter (fun B ↦ u ∈ B.1 ∧ v ∈ B.1)
    have hSuv_card : Suv.card = 2 * a - 1 := card_filter_pair_mem_coe_f3HyperplaneComplements huv
    by_cases hL : 2 * (d : ℤ) - (s : ℤ) - 1 ≤ 0
    · have hemp : {ω : ι → Bool |
          (∑ B ∈ Suv, (if ω B then (1 : ℕ) else 0) : ℤ) < 2 * (d : ℤ) - (s : ℤ) - 1} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hL.trans (Finset.sum_nonneg fun B _ ↦ by cases ω B <;> norm_num)
      rw [hemp, MeasureTheory.measureReal_empty]
      exact (Real.exp_pos _).le
    · push Not at hL
      have hsub : {ω : ι → Bool |
          (∑ B ∈ Suv, (if ω B then (1 : ℕ) else 0) : ℤ) < 2 * (d : ℤ) - (s : ℤ) - 1} ⊆
          {ω : ι → Bool | (s : ℝ) ≤ ∑ B ∈ Suv, -Z B ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hlt_int : (∑ B ∈ Suv, (if ω B then (1 : ℕ) else 0) : ℤ) ≤
            2 * (d : ℤ) - (s : ℤ) - 2 := by omega
        have hlt_r : ∑ B ∈ Suv, X_coord (ω B) ≤ 2 * (d : ℝ) - (s : ℝ) - 2 := by
          have hsum_eq : ((∑ B ∈ Suv, if ω B then (1 : ℤ) else 0 : ℤ) : ℝ) =
              ∑ B ∈ Suv, X_coord (ω B) := by
            rw [Int.cast_sum]; exact Finset.sum_congr rfl fun B _ ↦ by cases ω B <;> simp [X_coord]
          rw [← hsum_eq]
          have hcast : ((∑ B ∈ Suv, if ω B then (1 : ℤ) else 0 : ℤ) : ℝ) ≤
              ((2 * (d : ℤ) - (s : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast hlt_int
          push_cast at hcast; linarith
        have hZsum : ∑ B ∈ Suv, -Z B ω =
            (Suv.card : ℝ) * pVal - ∑ B ∈ Suv, X_coord (ω B) := by simp [Z, Finset.sum_sub_distrib]
        have hmean_uv : (t : ℝ) - 1 ≤ (Suv.card : ℝ) * pVal := by
          rw [hSuv_card, Nat.cast_sub (by omega)]
          push_cast
          have hmul : (2 * (a : ℝ) - 1) * pVal = (t : ℝ) - pVal := by dsimp only [pVal]; field_simp
          linarith [hp1]
        have hd_le : 2 * (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ t)
        linarith
      have htail := subgaussian_quarter_sum_tail hZ_neg_indep (fun i ↦ (hZ_subG i).neg)
        (by rw [hSuv_card]; omega) (M := 2 * (a : ℝ))
        (by
          rw [hSuv_card]
          exact_mod_cast Nat.sub_le (2 * a) 1)
        (Nat.cast_nonneg s)
      have heq : -2 * (s : ℝ) ^ 2 / (2 * (a : ℝ)) = -(s : ℝ) ^ 2 / (a : ℝ) := by ring
      rw [heq] at htail
      exact (MeasureTheory.measureReal_mono hsub).trans htail
  -- Union bound over all bad events for η
  let E_Y : Set (ι → Bool) :=
    ⋃ u ∈ (Finset.univ : Finset (Fin m → ZMod 3)),
      {ω : ι → Bool | s + t + d < ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ u ∈ B.1),
        if ω B then (1 : ℕ) else 0}
  let pairs : Finset ((Fin m → ZMod 3) × (Fin m → ZMod 3)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 ≠ p.2)
  let E_Z : Set (ι → Bool) :=
    ⋃ p ∈ pairs,
      {ω : ι → Bool |
        (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ p.1 ∈ B.1 ∧ p.2 ∈ B.1),
          (if ω B then (1 : ℕ) else 0) : ℤ) < 2 * (d : ℤ) - (s : ℤ) - 1}
  have hEY : μ.real E_Y ≤ (3 * (a : ℝ)) * Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
    calc μ.real E_Y
        ≤ ∑ u ∈ (Finset.univ : Finset (Fin m → ZMod 3)),
            μ.real {ω : ι → Bool |
              s + t + d < ∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ u ∈ B.1),
                if ω B then (1 : ℕ) else 0} := MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin m → ZMod 3)),
            Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := Finset.sum_le_sum fun u _ ↦ hY_tail u
      _ = (3 * (a : ℝ)) * Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_f3_space, h3m]; push_cast; ring
  have hEZ : μ.real E_Z ≤ (9 * (a : ℝ) ^ 2) * Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) := by
    have hpairs_le : (pairs.card : ℝ) ≤ 9 * (a : ℝ) ^ 2 := by
      have hnat : pairs.card ≤ (3 * a) * (3 * a) :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, card_f3_space, h3m])
      have hcast : (pairs.card : ℝ) ≤ ((3 * a * (3 * a) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    calc μ.real E_Z
        ≤ ∑ p ∈ pairs,
            μ.real {ω : ι → Bool |
              (∑ B ∈ (Finset.univ : Finset ι).filter (fun B ↦ p.1 ∈ B.1 ∧ p.2 ∈ B.1),
                (if ω B then (1 : ℕ) else 0) : ℤ) < 2 * (d : ℤ) - (s : ℤ) - 1} :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ pairs, Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ hZ_tail p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (pairs.card : ℝ) * Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (a : ℝ) ^ 2) * Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hpairs_le (Real.exp_pos _).le
  have hlt1 : μ.real (E_Y ∪ E_Z) < 1 := by
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hterm1 : (3 * (a : ℝ)) * Real.exp (-2 * (s : ℝ) ^ 2 / (3 * (a : ℝ))) ≤ 3 / 243 := by
      have hmul := mul_le_mul_of_nonneg_left (exp_bound_of_conc_two_thirds ha_pos hconc_a)
        (by positivity : (0 : ℝ) ≤ 3 * (a : ℝ))
      have hpow : (3 * (a : ℝ)) * ((a : ℝ) ^ 6)⁻¹ = 3 / (a : ℝ) ^ 5 := by field_simp [ha_pos.ne']
      have ha5 : (243 : ℝ) ≤ (a : ℝ) ^ 5 := by
        calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
          _ ≤ (a : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) ha3 5
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) ha5]
    have hterm2 : (9 * (a : ℝ) ^ 2) * Real.exp (-(s : ℝ) ^ 2 / (a : ℝ)) ≤ 9 / 2187 := by
      have hmul := mul_le_mul_of_nonneg_left (exp_bound_of_conc_one ha_pos hconc_a)
        (by positivity : (0 : ℝ) ≤ 9 * (a : ℝ) ^ 2)
      have hpow : (9 * (a : ℝ) ^ 2) * ((a : ℝ) ^ 9)⁻¹ = 9 / (a : ℝ) ^ 7 := by
        field_simp [ha_pos.ne']
      have ha7 : (2187 : ℝ) ≤ (a : ℝ) ^ 7 := by
        calc (2187 : ℝ) = (3 : ℝ) ^ 7 := by norm_num
          _ ≤ (a : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) ha3 7
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9) (by norm_num) ha7]
    linarith [MeasureTheory.measureReal_union_le (μ := μ) E_Y E_Z]
  have hex : ∃ ω : ι → Bool, ω ∉ E_Y ∪ E_Z := by
    by_contra hall
    push Not at hall
    rw [Set.eq_univ_iff_forall.mpr hall, MeasureTheory.probReal_univ] at hlt1
    exact lt_irrefl _ hlt1
  obtain ⟨η, hη⟩ := hex
  refine ⟨η, fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · have hnot : η ∉ E_Y := fun h ↦ hη (Or.inl h)
    simp only [E_Y, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq,
      not_exists, not_lt] at hnot
    exact hnot u
  · have hnot : η ∉ E_Z := fun h ↦ hη (Or.inr h)
    simp only [E_Z, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hnot (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u,
      Finset.mem_univ v⟩, huv⟩)

/-- Existence of a subset `Q ⊆ Fin m → ZMod 3` of size `t + t / 2` and `{0, 1}`-valued weights
`η : ↥(f3HyperplaneComplements m) → Bool` simultaneously satisfying the left-degree, right-degree,
and distinct-pair codegree bounds when `9 * a * log a ≤ s ^ 2` (`a = 3 ^ (m - 1)`). -/
theorem exists_subset_and_bernoulli_weights_affine {m s t : ℕ}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (ht1 : 1 ≤ t) (ht_ub : t ≤ 2 * 3 ^ (m - 1) - s - 1)
    (hconc : (9 : ℝ) * (3 ^ (m - 1) : ℝ) * Real.log (3 ^ (m - 1) : ℝ) ≤ (s : ℝ) ^ 2) :
    let a := 3 ^ (m - 1)
    let d := t / 2
    let k := 2 * a * s + s + t
    let n := 3 * a * s + t + d
    ∃ (Q : Finset (Fin m → ZMod 3)) (η : ↥(f3HyperplaneComplements m) → Bool),
      Q.card = t + d ∧
      (∀ B ∈ f3HyperplaneComplements m, (B ∩ Q).card ≤ s + t) ∧
      (∀ u : Fin m → ZMod 3,
        ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
          (fun B ↦ u ∈ B.1), (if η B then 1 else 0) ≤ s + t + d) ∧
      (∀ u v : Fin m → ZMod 3, u ≠ v →
        ((2 * (n - k) - 1 : ℤ) - (s * (2 * a - 1) : ℤ)) ≤
          (∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
            (fun B ↦ u ∈ B.1 ∧ v ∈ B.1), (if η B then (1 : ℕ) else 0) : ℤ)) := by
  intro a d k n
  obtain ⟨Q, hQcard, hQgood⟩ := exists_good_subset_Q hm hs ht1 ht_ub hconc
  obtain ⟨η, hηY, hηZ⟩ := exists_good_bernoulli_eta hm hs ht1 ht_ub hconc
  refine ⟨Q, η, hQcard, hQgood, hηY, fun u v huv ↦ ?_⟩
  have heq : (2 * ((n : ℤ) - (k : ℤ)) - 1) - (s : ℤ) * (2 * (a : ℤ) - 1) =
      2 * (d : ℤ) - (s : ℤ) - 1 := by
    dsimp only [k, n]; push_cast; ring
  rw [heq]
  exact hηZ u v huv

/-- Probabilistic affine blowup construction when the remainder satisfies `r > s`: for `m ≥ 2`
(with `a = 3 ^ (m - 1)`), `s ≥ 2`, `1 ≤ t ≤ 2 * a - s - 1`, `d = t / 2`, `k = 2 * a * s + s + t`,
`n = 3 * a * s + t + d`, and `9 * a * log a ≤ s ^ 2`, there exists a finite simple bipartite graph
`G` with `G.maxDegree = n`, `G.modChromaticIndex k = n`, and
`(3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ≤ (3 / 2 : ℝ) * (s : ℝ) + 1 / 2`. -/
theorem exists_bipartite_modChromaticIndex_affine_case_gt {m s t : ℕ}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (ht1 : 1 ≤ t) (ht_ub : t ≤ 2 * 3 ^ (m - 1) - s - 1)
    (hconc : (9 : ℝ) * (3 ^ (m - 1) : ℝ) * Real.log (3 ^ (m - 1) : ℝ) ≤ (s : ℝ) ^ 2) :
    let a := 3 ^ (m - 1)
    let d := t / 2
    let k := 2 * a * s + s + t
    let n := 3 * a * s + t + d
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.maxDegree = n ∧ modChromaticIndex G k = n ∧
        (3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ≤ (3 / 2 : ℝ) * (s : ℝ) + 1 / 2 := by
  intro a d k n
  have ha : 3 ≤ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hts : t + s + 1 ≤ 2 * a := by dsimp only [a]; omega
  have h2d : 2 * d ≤ t := by omega
  have h3m : 3 ^ m = 3 * a := three_pow_eq_three_mul (by omega)
  obtain ⟨Q, η, hQcard, hQgood, hηY, hηZ⟩ :=
    exists_subset_and_bernoulli_weights_affine hm hs ht1 ht_ub hconc
  let multW : (Fin m → ZMod 3) → ℕ := fun u ↦ if u ∈ Q then s + 1 else s
  let multX : ↥(f3HyperplaneComplements m) → ℕ :=
    fun B ↦ s + if η B then 1 else 0
  let F := affineComplementBlowupGraph m multX multW
  let V := (Σ B : ↥(f3HyperplaneComplements m), Fin (multX B)) ⊕
    (Σ u : Fin m → ZMod 3, Fin (multW u))
  let X : Finset V := Finset.univ.map Function.Embedding.inl
  let W : Finset V := Finset.univ.map Function.Embedding.inr
  have hBip : F.IsBipartiteWith (X : Set V) (W : Set V) :=
    isBipartiteWith_finset_blowup m multX multW
  have hW_card : W.card = n := by
    rw [card_rightPart_affineComplementBlowupGraph]
    have hsplit : ∑ u : Fin m → ZMod 3, multW u =
        (∑ _u : Fin m → ZMod 3, s) + ∑ u : Fin m → ZMod 3, if u ∈ Q then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ Q <;> simp [multW, hu]
    rw [hsplit, Finset.sum_const, smul_eq_mul, card_f3_space, h3m, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, hQcard]
    dsimp only [n]; ring
  have hk2 : 2 ≤ k := by dsimp only [k]; nlinarith
  have hkn : k + 1 ≤ n := by dsimp only [k, n]; nlinarith
  have hn2k : n ≤ 2 * k := by dsimp only [k, n]; nlinarith
  have hX_deg : ∀ x ∈ X, F.degree x ≤ k := by
    intro x hx
    obtain ⟨⟨B, i⟩, _, rfl⟩ := Finset.mem_map.mp hx
    rw [Function.Embedding.inl_apply, degree_affineComplementBlowupGraph_inl]
    have hsplit : ∑ u ∈ B.1, multW u =
        (∑ _u ∈ B.1, s) + ∑ u ∈ B.1, if u ∈ Q then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ Q <;> simp [multW, hu]
    rw [hsplit, Finset.sum_const, smul_eq_mul,
      card_of_mem_f3HyperplaneComplements B.2, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Nat.cast_id]
    have hBQ := hQgood B.1 B.2
    have h2a_eq : 2 * 3 ^ (m - 1) = 2 * a := rfl
    rw [h2a_eq]
    dsimp only [k]
    linarith
  have hW_deg : ∀ w ∈ W, F.degree w ≤ n := by
    intro w hw
    obtain ⟨⟨u, j⟩, _, rfl⟩ := Finset.mem_map.mp hw
    rw [Function.Embedding.inr_apply, degree_affineComplementBlowupGraph_inr,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      card_filter_mem_coe_f3HyperplaneComplements, h3m]
    have hY := hηY u
    have hmul : (3 * a - 1) * s + s = 3 * a * s := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    dsimp only [n, d] at hY ⊢
    linarith
  have h_codeg : ∀ u' ∈ W, ∀ v' ∈ W, u' ≠ v' →
      2 * (n - k) - 1 ≤ (F.neighborFinset u' ∩ F.neighborFinset v' ∩ X).card := by
    intro u' hu' v' hv' _
    obtain ⟨⟨u, j₁⟩, _, rfl⟩ := Finset.mem_map.mp hu'
    obtain ⟨⟨v, j₂⟩, _, rfl⟩ := Finset.mem_map.mp hv'
    rw [Function.Embedding.inr_apply, Function.Embedding.inr_apply]
    by_cases huv : u = v
    · subst huv
      rw [card_commonNeighbors_affineComplementBlowupGraph_same, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, card_filter_mem_coe_f3HyperplaneComplements, h3m]
      have hbase : 2 * (n - k) - 1 ≤ (3 * a - 1) * s := by
        have hnk : n - k + k = n := Nat.sub_add_cancel (by omega)
        have hmul : (3 * a - 1) * s + s = 3 * a * s := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        have hle_sum : 2 * (n - k) ≤ (3 * a - 1) * s + 1 := by
          dsimp only [k, n] at hnk; nlinarith
        omega
      exact hbase.trans (Nat.le_add_right _ _)
    · rw [card_commonNeighbors_affineComplementBlowupGraph_ne, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, card_filter_pair_mem_coe_f3HyperplaneComplements huv]
      have hZ := hηZ u v huv
      have h2a_eq : 2 * 3 ^ (m - 1) = 2 * a := rfl
      rw [h2a_eq, Nat.mul_comm (2 * a - 1) s]
      set S_nat : ℕ :=
        ∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
          (fun B ↦ u ∈ B.1 ∧ v ∈ B.1), if η B then 1 else 0
      have hZ_cast : (2 * ((n : ℤ) - (k : ℤ)) - 1) - (s : ℤ) * (2 * (a : ℤ) - 1) ≤ (S_nat : ℤ) := by
        have hrhs :
            (∑ B ∈ (Finset.univ : Finset ↥(f3HyperplaneComplements m)).filter
              (fun B ↦ u ∈ B.1 ∧ v ∈ B.1), (if η B then (1 : ℕ) else 0 : ℤ)) = (S_nat : ℤ) := by
          dsimp only [S_nat]
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun B _ ↦ by cases η B <;> rfl
        rw [← hrhs]
        exact hZ
      have ho : (s : ℤ) * (2 * (a : ℤ) - 1) = ((s * (2 * a - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      have h2as : 2 * a * s = 2 * (a * s) := by ring
      have h3as : 3 * a * s = 3 * (a * s) := by ring
      have hmul_s : s * (2 * a - 1) = 2 * (a * s) - s := by
        rw [Nat.mul_sub, mul_one, show s * (2 * a) = 2 * (a * s) by ring]
      have hs_le : s ≤ 2 * (a * s) := by nlinarith
      rw [ho] at hZ_cast
      dsimp only [k, n] at hZ_cast ⊢
      rw [h2as, h3as, hmul_s] at hZ_cast ⊢
      omega
  obtain ⟨U, hFin, G, hDec, hGBip, _, hGΔ, hGχ⟩ :=
    exists_pendantExtension_maxDegree_eq_modChromaticIndex hk2 hkn hn2k hBip hW_card hX_deg hW_deg
      h_codeg
  refine ⟨U, hFin, G, hDec, hGBip, hGΔ, hGχ, ?_⟩
  have hk_cast : (k : ℝ) = 2 * (a : ℝ) * (s : ℝ) + (s : ℝ) + (t : ℝ) := by
    dsimp only [k]; push_cast; ring
  have hn_cast : (n : ℝ) = 3 * (a : ℝ) * (s : ℝ) + (t : ℝ) + (d : ℝ) := by
    dsimp only [n]; push_cast; ring
  have hd_ge : (t : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast (by omega : t ≤ 2 * d + 1)
  linarith

end ProbabilisticCase2

/-! ### 5. Scale selection and main structured random affine theorems -/

section MainTheorems

private lemma log_le_rpow_sixth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 6)
  linarith

private lemma scale_params_bounds {k : ℕ} (hk : 10 ^ 12 ≤ k) :
    let T : ℝ := ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ)
    let A : ℝ := ((k : ℝ) ^ 2 / (64 * Real.log (k : ℝ))) ^ (1 / 3 : ℝ)
    (0 < Real.log (k : ℝ)) ∧ (10000 ≤ T) ∧ (3 ≤ A) ∧ (A ≤ (k : ℝ)) ∧
      ((k : ℝ) = 4 * A * T) ∧ (A * Real.log (k : ℝ) = (1 / 4 : ℝ) * T ^ 2) := by
  intro T A
  have hk_r : (10 ^ 12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge_1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have he_le : Real.exp 1 ≤ (k : ℝ) := Real.exp_one_lt_three.le.trans (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le
  have hlog_pos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hlog_ub : Real.log (k : ℝ) ≤ 6 * (k : ℝ) ^ (1 / 6 : ℝ) := log_le_rpow_sixth (by linarith)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (mul_pos hk_pos hlog_pos) _
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hk_pos) (by positivity)) _
  have hT3 : T ^ 3 = (k : ℝ) * Real.log (k : ℝ) := by
    rw [← Real.rpow_natCast T 3, ← Real.rpow_mul (mul_pos hk_pos hlog_pos).le]; norm_num
  have hA3 : A ^ 3 = (k : ℝ) ^ 2 / (64 * Real.log (k : ℝ)) := by
    rw [← Real.rpow_natCast A 3,
      ← Real.rpow_mul (div_pos (sq_pos_of_pos hk_pos) (by positivity)).le]; norm_num
  have hk_eq_4AT : (k : ℝ) = 4 * A * T := by
    refine (eq_of_cube_eq (by positivity) hk_pos.le ?_).symm
    calc (4 * A * T) ^ 3 = 64 * A ^ 3 * T ^ 3 := by ring
      _ = 64 * ((k : ℝ) ^ 2 / (64 * Real.log (k : ℝ))) * ((k : ℝ) * Real.log (k : ℝ)) := by
          rw [hA3, hT3]
      _ = (k : ℝ) ^ 3 := by field_simp [hlog_pos.ne']
  have hT_ge_10000 : (10000 : ℝ) ≤ T := by
    refine le_of_cube_le hT_pos.le ?_
    rw [hT3]
    calc (10000 : ℝ) ^ 3 ≤ (k : ℝ) * 1 := by norm_num; linarith
      _ ≤ (k : ℝ) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hlog_ge_1 hk_pos.le
  have hA_ge_3 : (3 : ℝ) ≤ A := by
    refine le_of_cube_le hA_pos.le ?_
    rw [hA3, le_div_iff₀ (by positivity)]
    have hk_1_6_le_k : (k : ℝ) ^ (1 / 6 : ℝ) ≤ (k : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
    nlinarith
  have hA_le_k : A ≤ (k : ℝ) := by
    refine le_of_cube_le hk_pos.le ?_
    rw [hA3, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (k : ℝ) * (64 * Real.log (k : ℝ)) := by nlinarith
    calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) * (64 * Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (k : ℝ) ^ 3 * (64 * Real.log (k : ℝ)) := by ring
  have hA_log : A * Real.log (k : ℝ) = (1 / 4 : ℝ) * T ^ 2 := by
    have h4 : 4 * A * Real.log (k : ℝ) = T ^ 2 := by
      refine eq_of_cube_eq (by positivity) (by positivity) ?_
      calc (4 * A * Real.log (k : ℝ)) ^ 3
          = 64 * A ^ 3 * (Real.log (k : ℝ)) ^ 3 := by ring
        _ = 64 * ((k : ℝ) ^ 2 / (64 * Real.log (k : ℝ))) * (Real.log (k : ℝ)) ^ 3 := by rw [hA3]
        _ = ((k : ℝ) * Real.log (k : ℝ)) ^ 2 := by field_simp [hlog_pos.ne']
        _ = (T ^ 3) ^ 2 := by rw [hT3]
        _ = (T ^ 2) ^ 3 := by ring
    linarith
  exact ⟨hlog_pos, hT_ge_10000, hA_ge_3, hA_le_k, hk_eq_4AT, hA_log⟩

/-- Sharp structured random affine lower bound with explicit constant `10`: there exists an
explicit threshold `k₀ ≥ 2` such that for every integer `k ≥ k₀`, there exists a finite simple
bipartite graph `G` satisfying `G.maxDegree = G.modChromaticIndex k` and
`(3 / 2 : ℝ) * (k : ℝ) - 10 * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ) ≤
  (G.modChromaticIndex k : ℝ)`. -/
theorem exists_bipartite_modChromaticIndex_ge_three_halves_sub_ten_rpow :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree = modChromaticIndex G k ∧
          (3 / 2 : ℝ) * (k : ℝ) - 10 * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ) ≤
            (modChromaticIndex G k : ℝ) := by
  refine ⟨10 ^ 12, by norm_num, fun k hk ↦ ?_⟩
  set T : ℝ := ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ)
  set A : ℝ := ((k : ℝ) ^ 2 / (64 * Real.log (k : ℝ))) ^ (1 / 3 : ℝ)
  obtain ⟨_, hT_ge_10000, hA_ge_3, hA_le_k, hk_eq_4AT, hA_log⟩ := scale_params_bounds hk
  have hA_pos : 0 < A := by linarith
  have hT_pos : 0 < T := by linarith
  let fA : ℕ := Nat.floor A
  have hfA_ge_3 : 3 ≤ fA := Nat.le_floor hA_ge_3
  let j : ℕ := Nat.log 3 fA
  have hj_ge_1 : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using hfA_ge_3)
  let m : ℕ := j + 1
  have hm : 2 ≤ m := by omega
  let a : ℕ := 3 ^ (m - 1)
  have ha_eq : a = 3 ^ j := by dsimp only [a, m]; simp
  have ha_le_fA : a ≤ fA := by rw [ha_eq]; exact Nat.pow_log_le_self 3 (by omega)
  have hfA_lt_3a : fA < 3 * a := by
    rw [ha_eq, show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    exact Nat.lt_pow_succ_log_self (by decide) fA
  have ha_le_A : (a : ℝ) ≤ A := (Nat.cast_le.mpr ha_le_fA).trans (Nat.floor_le hA_pos.le)
  have hA_lt_3a : A < 3 * (a : ℝ) := by
    have h1 : A < (fA : ℝ) + 1 := Nat.lt_floor_add_one A
    have h2 : (fA : ℝ) + 1 ≤ 3 * (a : ℝ) := by exact_mod_cast (by omega : fA + 1 ≤ 3 * a)
    exact h1.trans_le h2
  have ha_ge_3 : 3 ≤ a := by
    rw [ha_eq]
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj_ge_1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  let s : ℕ := k / (2 * a)
  let r : ℕ := k % (2 * a)
  have hk_div : k = 2 * a * s + r := (Nat.div_add_mod k (2 * a)).symm
  have hr_lt : r < 2 * a := Nat.mod_lt k (by omega)
  have hs_lower : 2 * T - 1 ≤ (s : ℝ) := by
    have h1 : (2 * (a : ℝ)) * (2 * T) ≤ (k : ℝ) := by
      rw [hk_eq_4AT]; linarith [mul_le_mul_of_nonneg_right ha_le_A hT_pos.le]
    have h2 : (k : ℝ) < (2 * (a : ℝ)) * ((s : ℝ) + 1) := by
      exact_mod_cast (show k < 2 * a * (s + 1) by rw [Nat.mul_add, mul_one]; omega)
    linarith [lt_of_mul_lt_mul_left (h1.trans_lt h2) (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))]
  have hs_upper : (s : ℝ) < 6 * T := by
    have h1 : (2 * (a : ℝ)) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * a * s ≤ k by omega)
    have h2 : (k : ℝ) < (2 * (a : ℝ)) * (6 * T) := by
      rw [hk_eq_4AT]; linarith [mul_lt_mul_of_pos_right hA_lt_3a hT_pos]
    exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))
  have hs_ge_2 : 2 ≤ s := by exact_mod_cast (show (2 : ℝ) ≤ (s : ℝ) by linarith)
  have hconc : (9 : ℝ) * (3 ^ (m - 1) : ℝ) * Real.log (3 ^ (m - 1) : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hlog_a_le : Real.log (a : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log ha_pos (ha_le_A.trans hA_le_k)
    have h1 : (9 : ℝ) * (a : ℝ) * Real.log (a : ℝ) ≤ (9 / 4 : ℝ) * T ^ 2 := by
      have hmul : (a : ℝ) * Real.log (a : ℝ) ≤ A * Real.log (k : ℝ) :=
        mul_le_mul ha_le_A hlog_a_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a)))
          hA_pos.le
      linarith
    have h2 : (9 / 4 : ℝ) * T ^ 2 ≤ (s : ℝ) ^ 2 := by
      have hsq : ((3 / 2 : ℝ) * T) ^ 2 ≤ (s : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith : (3 / 2 : ℝ) * T ≤ (s : ℝ)) 2
      linarith
    have hconc_a := h1.trans h2
    simpa [a] using hconc_a
  by_cases hrs : r ≤ s
  · obtain ⟨V, hFin, G, hDec, hBip, hΔ, hχ, herr⟩ :=
      exists_bipartite_modChromaticIndex_affine_case_le hm hs_ge_2 hrs
    rw [← hk_div] at hχ herr
    exact ⟨V, hFin, G, hDec, hBip, hΔ.trans hχ.symm, by rw [hχ]; linarith⟩
  · push Not at hrs
    let t : ℕ := r - s
    have hk_eq : k = 2 * a * s + s + t := by omega
    obtain ⟨V, hFin, G, hDec, hBip, hΔ, hχ, herr⟩ :=
      exists_bipartite_modChromaticIndex_affine_case_gt hm hs_ge_2 (t := t) (by omega)
        (by omega) hconc
    rw [← hk_eq] at hχ herr
    exact ⟨V, hFin, G, hDec, hBip, hΔ.trans hχ.symm, by rw [hχ]; linarith⟩

/-- **Structured Random Affine Construction**: there exist absolute constants `C > 0` and `k₀ ≥ 2`
such that for every integer `k ≥ k₀`, there exists a finite simple bipartite graph `G` satisfying
`G.maxDegree = G.modChromaticIndex k` and
`(3 / 2 : ℝ) * (k : ℝ) - C * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ) ≤
  (G.modChromaticIndex k : ℝ)`. -/
theorem exists_bipartite_modChromaticIndex_ge_three_halves_sub_rpow :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree = modChromaticIndex G k ∧
          (3 / 2 : ℝ) * (k : ℝ) - C * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ) ≤
            (modChromaticIndex G k : ℝ) := by
  obtain ⟨k₀, hk₀, h⟩ := exists_bipartite_modChromaticIndex_ge_three_halves_sub_ten_rpow
  exact ⟨10, by norm_num, k₀, hk₀, h⟩

/-- **Asymptotic extremal mod `k` chromatic index lower bound**: there exist constants `C > 0` and
`k₀ ≥ 2` such that for every integer `k ≥ k₀`,
`ENNReal.ofReal ((3 / 2 : ℝ) * (k : ℝ) - C * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ)) ≤
  (extremalModChromaticIndex k : ℝ≥0∞)`. -/
theorem le_extremalModChromaticIndex_three_halves_sub_rpow :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ENNReal.ofReal
          ((3 / 2 : ℝ) * (k : ℝ) - C * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ)) ≤
        (extremalModChromaticIndex k : ℝ≥0∞) := by
  obtain ⟨C, hC, k₀, hk₀, h⟩ := exists_bipartite_modChromaticIndex_ge_three_halves_sub_rpow
  refine ⟨C, hC, k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨V, hFin, G, _, _, _, hlb⟩ := h k hk
  have h1 : ENNReal.ofReal
      ((3 / 2 : ℝ) * (k : ℝ) - C * ((k : ℝ) * Real.log (k : ℝ)) ^ (1 / 3 : ℝ)) ≤
      (modChromaticIndex G k : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal hlb).trans_eq (ENNReal.ofReal_natCast _)
  have h2 : (modChromaticIndex G k : ℝ≥0∞) ≤ (extremalModChromaticIndex k : ℝ≥0∞) := by
    exact_mod_cast le_extremalModChromaticIndex G k
  exact h1.trans h2

end MainTheorems

end Papers.arxiv_2608_02239
