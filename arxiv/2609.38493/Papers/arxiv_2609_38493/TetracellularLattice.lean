module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Dunkelberg, "One and Seven-Eighths
   Divisibility Problems of Propp", arXiv:2609.38493, https://arxiv.org/abs/2609.38493. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.WeightedMatching.Basic
public import PaperLib.Combinatorics.WeightedMatching.Spider
public import PaperLib.Combinatorics.WeightedMatching.Tetracellular
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2609_38493.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tetracellular Divisibility and the 3D Regular Tetrahedral Lattice

This module formalizes Section 4 of Dunkelberg's *One and Seven-Eighths Divisibility Problems of
Propp* (`arXiv:2609.38493`), establishing the tetrahedral spider lemma, power-of-three
divisibility for tetracellular graphs, and `3`-divisibility for finite whole-tetrahedron
subgraphs of the 3D regular tetrahedral lattice $L$:

## Main declarations

1. **Tetrahedral spider lemma**:
   - `tetrahedral_spider_lemma`, `tetrahedral_spider_lemma_inv`: six-weight `K_4` spider
     replacement scaling `matchingGenFun` by `1 / (a * c + b * d + e * f)`.
   - `tetrahedralSpiderLocalReplace`, `tetrahedral_spider_lemma_local`,
     `tetrahedral_spider_lemma_local_inv`: local-configuration isomorphism version for any finite
     weighted graph containing an embedded weighted `K_4` attached to four outer vertices.
2. **Tetracellular graphs and Theorem `\label{tetra}`**:
   - `IsTetracellularGraph`, `isTetracellularGraph_def`, `isTetracellularGraph_iff`,
     `isTetracellularGraph_of_decomposition`: edge-disjoint `K_4`-cover predicate.
   - `tetracellular_pow_three_dvd`, `tetracellular_pow_three_dvd_even`,
     `tetracellular_three_dvd`: `3 ^ ((Fintype.card V - 2 * #cells) / 2) ∣ G.perfectMatchingCount`
     when `2 * #cells < Fintype.card V`.
3. **3D regular tetrahedral lattice $L$ and Section 4 Corollary**:
   - `tetrahedralLattice_collinear_vsub`, `tetrahedralLattice_two_cells_at_vertex`: collinearity
     of opposing cell edges in `EuclideanSpace ℝ (Fin 3)` and exact `2`-cell incidence at each
     vertex of $L$.
   - `LatticeTetraVertex`, `latticeTetraSubgraph`, `latticeTetraCells`,
     `latticeTetraSubgraph_isTetracellular`: finite whole-cell subgraphs of $L$ and their
     tetracellular decomposition.
   - `two_mul_card_lt_card_latticeTetraVertex`: strict inequality `2 * #cells < V` for every
     nonempty finite cell collection via coordinate-sum maximization and double counting.
   - `latticeTetraSubgraph_pow_three_dvd`, `latticeTetraSubgraph_three_dvd`,
     `latticeInducedSubgraph_three_dvd`: `3`-divisibility for both finite cell-collection
     subgraphs and induced whole-tetrahedron subgraphs of $L$.
   - Concrete witnesses on 1 cell (`{Sum.inl (0, 0, 0)}`, `4` vertices, `3` matchings) and 2
     touching cells (`{Sum.inl (0, 0, 0), Sum.inr (0, 0, 0)}`, `7` vertices, `0` matchings).

## Source correspondence

- `arXiv:2609.38493`, Section 4:
  - Lemma `\label{tetraspider}` (lines 362–382): `tetrahedral_spider_lemma`,
    `tetrahedral_spider_lemma_inv`, `tetrahedralSpiderLocalReplace`,
    `tetrahedral_spider_lemma_local`, `tetrahedral_spider_lemma_local_inv`.
  - Definition (lines 386–388): `IsTetracellularGraph`, `isTetracellularGraph_def`,
    `isTetracellularGraph_iff`.
  - Theorem `\label{tetra}` (lines 390–418): `tetracellular_pow_three_dvd`,
    `tetracellular_pow_three_dvd_even`, `tetracellular_three_dvd`.
  - Lattice $L$ properties (lines 428–433): `tetrahedralLattice_collinear_vsub`,
    `tetrahedralLattice_two_cells_at_vertex`.
  - Corollary (lines 440–453): `two_mul_card_lt_card_latticeTetraVertex`,
    `latticeTetraSubgraph_pow_three_dvd`, `latticeTetraSubgraph_three_dvd`,
    `latticeInducedSubgraph_three_dvd`.

## Formalization Notes

- Section 4 (`oneandseveneights.tex`, line 452): the proof of the lattice corollary writes that
  $\mathrm{M}(G)$ is divisible by $3^{V - 2C}$, omitting the `/ 2` in the exponent from Theorem
  `\label{tetra}` ($3^{(V - 2C)/2} \mid \mathrm{M}(G)$). The counterexample
  `latticeTetraSubgraph_oneCell_not_nine_dvd` shows that on a single cell (`V = 4`, `C = 1`),
  `M(G) = 3` is not divisible by `3 ^ (4 - 2) = 9` (while `3 ^ ((4 - 2) / 2) = 3` divides it).
-/

public section

open Finset

namespace Papers.arxiv_2609_38493

private lemma dite_eq_left_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : P) : dite P t e = t h := by
  split_ifs
  rfl

private lemma dite_eq_right_of {P : Prop} [Decidable P] {α : Sort*}
    {t : P → α} {e : ¬P → α} (h : ¬P) : dite P t e = e h := by
  split_ifs
  rfl

/-! ### 1. Lemma `\label{tetraspider}`: Tetrahedral Spider Lemma -/

section TetrahedralSpider

/-- **Tetrahedral Spider Lemma**: replacing a weighted `K_4` with opposite
pair weights `(a, c)`, `(b, d)`, `(e, f)` attached by unit-weight matching edges to four outer
vertices (with no inner-to-rest edges, while pre-existing outer edges are preserved additively)
by adding a reweighted `K_4` on the outer vertices scales `matchingGenFun` by `1 / Δ`,
equivalently `w.matchingGenFun = Δ * (tetraSpiderReplace ... w).matchingGenFun` where
`Δ = a * c + b * d + e * f ≠ 0`. -/
theorem tetrahedral_spider_lemma {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0)
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4,
      w.weight (.inl i) (.inl j) =
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f).weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := a * c + b * d + e * f
    w.matchingGenFun =
      Δ * (WeightedGraph.EdgeWeight.tetraSpiderReplace
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f) Δ w).matchingGenFun :=
  WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six a b c d e f hΔ w hKK hKN hKW

/-- Inverse-factor form of `tetrahedral_spider_lemma`:
`(tetraSpiderReplace (tetraWeight a b c d e f) Δ w).matchingGenFun = (1 / Δ) * w.matchingGenFun`. -/
theorem tetrahedral_spider_lemma_inv {W R : Type*} [Field R] [Fintype W] [DecidableEq W]
    (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0)
    (w : WeightedGraph.EdgeWeight (Fin 4 ⊕ Fin 4 ⊕ W) R)
    (hKK : ∀ i j : Fin 4,
      w.weight (.inl i) (.inl j) =
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f).weight i j)
    (hKN : ∀ i j : Fin 4, w.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0)
    (hKW : ∀ (i : Fin 4) (x : W), w.weight (.inl i) (.inr (.inr x)) = 0) :
    let Δ := a * c + b * d + e * f
    (WeightedGraph.EdgeWeight.tetraSpiderReplace
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f) Δ w).matchingGenFun =
      (1 / Δ) * w.matchingGenFun :=
  WeightedGraph.EdgeWeight.tetrahedralSpider_matchingGenFun_six_inv a b c d e f hΔ w hKK hKN hKW

/-- Local tetrahedral spider replacement in an arbitrary finite weighted graph `w` on `V`:
removes the four inner vertices `Set.range inner` and adds opposite-pair weights
`wK (oppFin4 i j) / Δ` to pre-existing weights among the four outer vertices `Set.range outer`. -/
@[expose] noncomputable def tetrahedralSpiderLocalReplace {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (wK : WeightedGraph.EdgeWeight (Fin 4) R) (Δ : R)
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V) :
    WeightedGraph.EdgeWeight {v : V // ∀ i : Fin 4, v ≠ inner i} R where
  weight u v := by
    classical
    exact w.weight u.1 v.1 +
      if h : (∃ i : Fin 4, u.1 = outer i) ∧ (∃ j : Fin 4, v.1 = outer j) then
        wK.weight (WeightedGraph.EdgeWeight.oppFin4 h.1.choose h.2.choose).1
          (WeightedGraph.EdgeWeight.oppFin4 h.1.choose h.2.choose).2 / Δ
      else 0
  symm u v := by
    classical
    rw [w.weight_symm u.1 v.1]
    congr 1
    by_cases h1 : (∃ i : Fin 4, u.1 = outer i) ∧ (∃ j : Fin 4, v.1 = outer j)
    · have h2 : (∃ i : Fin 4, v.1 = outer i) ∧ (∃ j : Fin 4, u.1 = outer j) := ⟨h1.2, h1.1⟩
      rw [dite_eq_left_of h1, dite_eq_left_of h2]
      have hi : h1.1.choose = h2.2.choose :=
        outer.injective (h1.1.choose_spec.symm.trans h2.2.choose_spec)
      have hj : h1.2.choose = h2.1.choose :=
        outer.injective (h1.2.choose_spec.symm.trans h2.1.choose_spec)
      rw [hi, hj, WeightedGraph.EdgeWeight.oppFin4_symm]
    · have h2 : ¬ ((∃ i : Fin 4, v.1 = outer i) ∧ (∃ j : Fin 4, u.1 = outer j)) :=
        fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
      rw [dite_eq_right_of h1, dite_eq_right_of h2]
  diag v := by
    classical
    rw [w.diag v.1, zero_add]
    by_cases h : (∃ i : Fin 4, v.1 = outer i) ∧ (∃ j : Fin 4, v.1 = outer j)
    · rw [dite_eq_left_of h]
      have hij : h.1.choose = h.2.choose :=
        outer.injective (h.1.choose_spec.symm.trans h.2.choose_spec)
      rw [hij, WeightedGraph.EdgeWeight.oppFin4_self, wK.weight_diag, zero_div]
    · rw [dite_eq_right_of h]

/-- Weight of `tetrahedralSpiderLocalReplace` between two outer vertices `outer i` and
`outer j`. -/
theorem tetrahedralSpiderLocalReplace_weight_outer {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (wK : WeightedGraph.EdgeWeight (Fin 4) R) (Δ : R)
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V)
    {u v : {v : V // ∀ i : Fin 4, v ≠ inner i}} {i j : Fin 4}
    (hi : u.1 = outer i) (hj : v.1 = outer j) :
    (tetrahedralSpiderLocalReplace w wK Δ inner outer).weight u v =
      w.weight u.1 v.1 +
        wK.weight (WeightedGraph.EdgeWeight.oppFin4 i j).1
          (WeightedGraph.EdgeWeight.oppFin4 i j).2 / Δ := by
  classical
  have hex : (∃ a : Fin 4, u.1 = outer a) ∧ (∃ b : Fin 4, v.1 = outer b) := ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  change w.weight u.1 v.1 + dite _ _ _ = _
  rw [dite_eq_left_of hex]
  have ha : hex.1.choose = i := outer.injective (hex.1.choose_spec.symm.trans hi)
  have hb : hex.2.choose = j := outer.injective (hex.2.choose_spec.symm.trans hj)
  rw [ha, hb]

/-- Weight of `tetrahedralSpiderLocalReplace` when at least one endpoint is not in `Set.range
outer`. -/
theorem tetrahedralSpiderLocalReplace_weight_not_outer {V R : Type*} [Field R]
    (w : WeightedGraph.EdgeWeight V R) (wK : WeightedGraph.EdgeWeight (Fin 4) R) (Δ : R)
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V)
    {u v : {v : V // ∀ i : Fin 4, v ≠ inner i}}
    (hnot : ¬ ((∃ i : Fin 4, u.1 = outer i) ∧ (∃ j : Fin 4, v.1 = outer j))) :
    (tetrahedralSpiderLocalReplace w wK Δ inner outer).weight u v = w.weight u.1 v.1 := by
  classical
  change w.weight u.1 v.1 + dite _ _ _ = _
  rw [dite_eq_right_of hnot, add_zero]

private noncomputable def localTetraFullEquiv {V : Type*}
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j) :
    Fin 4 ⊕ Fin 4 ⊕ {v : V // (∀ i : Fin 4, v ≠ inner i) ∧ (∀ j : Fin 4, v ≠ outer j)} ≃
      V where
  toFun
    | .inl i => inner i
    | .inr (.inl j) => outer j
    | .inr (.inr x) => x.1
  invFun v := by
    classical
    exact if hi : ∃ i : Fin 4, v = inner i then .inl hi.choose
    else if hj : ∃ j : Fin 4, v = outer j then .inr (.inl hj.choose)
    else .inr (.inr ⟨v, fun i heq ↦ hi ⟨i, heq⟩, fun j heq ↦ hj ⟨j, heq⟩⟩)
  left_inv x := by
    classical
    rcases x with i | (j | x)
    · have hi : ∃ k : Fin 4, inner i = inner k := ⟨i, rfl⟩
      dsimp only
      rw [dite_eq_left_of hi]
      exact congrArg Sum.inl (inner.injective hi.choose_spec.symm)
    · have hni : ¬ ∃ i : Fin 4, outer j = inner i := by
        rintro ⟨i, hi⟩
        exact hdisj i j hi.symm
      have hj : ∃ k : Fin 4, outer j = outer k := ⟨j, rfl⟩
      dsimp only
      rw [dite_eq_right_of hni, dite_eq_left_of hj]
      exact congrArg (Sum.inr ∘ Sum.inl) (outer.injective hj.choose_spec.symm)
    · have hni : ¬ ∃ i : Fin 4, x.1 = inner i := fun ⟨i, hi⟩ ↦ x.2.1 i hi
      have hnj : ¬ ∃ j : Fin 4, x.1 = outer j := fun ⟨j, hj⟩ ↦ x.2.2 j hj
      dsimp only
      rw [dite_eq_right_of hni, dite_eq_right_of hnj]
  right_inv v := by
    classical
    dsimp only
    split_ifs with hi hj
    · exact hi.choose_spec.symm
    · exact hj.choose_spec.symm
    · rfl

private noncomputable def localTetraRemEquiv {V : Type*}
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j) :
    Fin 4 ⊕ {v : V // (∀ i : Fin 4, v ≠ inner i) ∧ (∀ j : Fin 4, v ≠ outer j)} ≃
      {v : V // ∀ i : Fin 4, v ≠ inner i} where
  toFun
    | .inl j => ⟨outer j, fun i heq ↦ hdisj i j heq.symm⟩
    | .inr x => ⟨x.1, x.2.1⟩
  invFun v := by
    classical
    exact if hj : ∃ j : Fin 4, v.1 = outer j then .inl hj.choose
    else .inr ⟨v.1, v.2, fun j heq ↦ hj ⟨j, heq⟩⟩
  left_inv x := by
    classical
    rcases x with j | x
    · have hj : ∃ k : Fin 4, outer j = outer k := ⟨j, rfl⟩
      dsimp only
      rw [dite_eq_left_of hj]
      exact congrArg Sum.inl (outer.injective hj.choose_spec.symm)
    · have hnj : ¬ ∃ j : Fin 4, x.1 = outer j := fun ⟨j, hj⟩ ↦ x.2.2 j hj
      dsimp only
      rw [dite_eq_right_of hnj]
  right_inv v := by
    classical
    dsimp only
    split_ifs with hj
    · exact Subtype.ext hj.choose_spec.symm
    · rfl

/-- Local-configuration isomorphism form of Lemma `\label{tetraspider}` for an arbitrary finite
weighted graph `w` on `V` containing an embedded weighted `K_4` (`inner`) connected by unit-weight
matching edges to four outer vertices (`outer`). -/
theorem tetrahedral_spider_lemma_local {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0)
    (w : WeightedGraph.EdgeWeight V R)
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j)
    (hKK : ∀ i j : Fin 4,
      w.weight (inner i) (inner j) =
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f).weight i j)
    (hKext : ∀ (i : Fin 4) (v : V), (∀ k : Fin 4, v ≠ inner k) →
      w.weight (inner i) v = if v = outer i then 1 else 0) :
    let Δ := a * c + b * d + e * f
    w.matchingGenFun =
      Δ * (tetrahedralSpiderLocalReplace w
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f) Δ inner outer).matchingGenFun := by
  classical
  intro Δ
  let wK := WeightedGraph.EdgeWeight.tetraWeight a b c d e f
  let eFull := localTetraFullEquiv inner outer hdisj
  let eRem := localTetraRemEquiv inner outer hdisj
  let w0 := w.comap eFull
  have hKK0 : ∀ i j : Fin 4, w0.weight (.inl i) (.inl j) = wK.weight i j := hKK
  have hKN0 : ∀ i j : Fin 4, w0.weight (.inl i) (.inr (.inl j)) = if i = j then 1 else 0 := by
    intro i j
    change w.weight (inner i) (outer j) = if i = j then 1 else 0
    rw [hKext i (outer j) (fun k heq ↦ hdisj k j heq.symm)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : outer j ≠ outer i := fun h ↦ hij (outer.injective h).symm
      simp [hij, hne]
  have hKW0 : ∀ (i : Fin 4)
      (x : {v : V // (∀ k : Fin 4, v ≠ inner k) ∧ (∀ j : Fin 4, v ≠ outer j)}),
      w0.weight (.inl i) (.inr (.inr x)) = 0 := by
    intro i x
    change w.weight (inner i) x.1 = 0
    rw [hKext i x.1 x.2.1]
    simp [x.2.2 i]
  have hrep : (tetrahedralSpiderLocalReplace w wK Δ inner outer).comap eRem =
      WeightedGraph.EdgeWeight.tetraSpiderReplace wK Δ w0 := by
    ext u v
    rcases u with i | x <;> rcases v with j | y
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inl_inl,
        tetrahedralSpiderLocalReplace_weight_outer (hi := rfl) (hj := rfl)]
      rfl
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inl_inr,
        tetrahedralSpiderLocalReplace_weight_not_outer]
      · rfl
      · exact fun ⟨_, k, hk⟩ ↦ y.2.2 k hk
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inr_inl,
        tetrahedralSpiderLocalReplace_weight_not_outer]
      · rfl
      · exact fun ⟨⟨k, hk⟩, _⟩ ↦ x.2.2 k hk
    · rw [WeightedGraph.EdgeWeight.comap_weight,
        WeightedGraph.EdgeWeight.tetraSpiderReplace_weight_inr_inr,
        tetrahedralSpiderLocalReplace_weight_not_outer]
      · rfl
      · exact fun ⟨⟨k, hk⟩, _⟩ ↦ x.2.2 k hk
  have hw_eq : w.matchingGenFun = w0.matchingGenFun := by
    simpa only [Equiv.symm_symm] using
      (WeightedGraph.EdgeWeight.matchingGenFun_congr eFull.symm w).symm
  have hrep_eq : (tetrahedralSpiderLocalReplace w wK Δ inner outer).matchingGenFun =
      (WeightedGraph.EdgeWeight.tetraSpiderReplace wK Δ w0).matchingGenFun := by
    rw [← hrep]
    simpa only [Equiv.symm_symm] using
      (WeightedGraph.EdgeWeight.matchingGenFun_congr eRem.symm
        (tetrahedralSpiderLocalReplace w wK Δ inner outer)).symm
  rw [hw_eq, hrep_eq]
  exact tetrahedral_spider_lemma a b c d e f hΔ w0 hKK0 hKN0 hKW0

/-- Inverse-factor local-configuration form of Lemma `\label{tetraspider}`. -/
theorem tetrahedral_spider_lemma_local_inv {V R : Type*} [Field R] [Fintype V] [DecidableEq V]
    (a b c d e f : R) (hΔ : a * c + b * d + e * f ≠ 0)
    (w : WeightedGraph.EdgeWeight V R)
    (inner : Fin 4 ↪ V) (outer : Fin 4 ↪ V) (hdisj : ∀ i j, inner i ≠ outer j)
    (hKK : ∀ i j : Fin 4,
      w.weight (inner i) (inner j) =
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f).weight i j)
    (hKext : ∀ (i : Fin 4) (v : V), (∀ k : Fin 4, v ≠ inner k) →
      w.weight (inner i) v = if v = outer i then 1 else 0) :
    let Δ := a * c + b * d + e * f
    (tetrahedralSpiderLocalReplace w
        (WeightedGraph.EdgeWeight.tetraWeight a b c d e f) Δ inner outer).matchingGenFun =
      (1 / Δ) * w.matchingGenFun := by
  intro Δ
  have h := tetrahedral_spider_lemma_local a b c d e f hΔ w inner outer hdisj hKK hKext
  dsimp only at h
  rw [h, ← mul_assoc, one_div_mul_cancel hΔ, one_mul]

end TetrahedralSpider

/-! ### 2. Tetracellular Graphs and Theorem `\label{tetra}` -/

section TetracellularTheorem

/-- A graph `G` is **tetracellular** if there exists a finite collection `cells` of `4`-cliques
covering the edges of `G` such that every edge of `G` lies in a unique cell in `cells`
(Section 4, lines 386–388). -/
@[expose] def IsTetracellularGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ cells : Finset (Finset V), G.IsTetracellularDecomposition cells

/-- Unfolding characterization of `IsTetracellularGraph`. -/
theorem isTetracellularGraph_def {V : Type*} (G : SimpleGraph V) :
    IsTetracellularGraph G =
      ∃ cells : Finset (Finset V), G.IsTetracellularDecomposition cells :=
  rfl

/-- Logical equivalence characterization of `IsTetracellularGraph`. -/
@[simp, grind =]
theorem isTetracellularGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsTetracellularGraph G ↔
      ∃ cells : Finset (Finset V), G.IsTetracellularDecomposition cells :=
  Iff.rfl

/-- Every graph admitting an explicit `SimpleGraph.IsTetracellularDecomposition` satisfies
`IsTetracellularGraph`. -/
theorem isTetracellularGraph_of_decomposition {V : Type*} {G : SimpleGraph V}
    {cells : Finset (Finset V)} (h : G.IsTetracellularDecomposition cells) :
    IsTetracellularGraph G :=
  ⟨cells, h⟩

/-- **Theorem `\label{tetra}`**: if `G` is a finite tetracellular graph on `V` with cell
decomposition `cells` satisfying `2 * #cells < Fintype.card V`, then
`3 ^ ((Fintype.card V - 2 * #cells) / 2)` divides `G.perfectMatchingCount`. -/
theorem tetracellular_pow_three_dvd {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cells : Finset (Finset V)) (hcells : G.IsTetracellularDecomposition cells)
    (hlt : 2 * #cells < Fintype.card V) :
    3 ^ ((Fintype.card V - 2 * #cells) / 2) ∣ G.perfectMatchingCount :=
  SimpleGraph.pow_three_dvd_perfectMatchingCount_of_tetracellular G cells hcells hlt.le

/-- Exact-half-exponent form of Theorem `\label{tetra}` when `Fintype.card V` is even. -/
theorem tetracellular_pow_three_dvd_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cells : Finset (Finset V)) (hcells : G.IsTetracellularDecomposition cells)
    (hlt : 2 * #cells < Fintype.card V) (heven : Even (Fintype.card V)) :
    ∃ k : ℕ, 2 * k = Fintype.card V - 2 * #cells ∧ 3 ^ k ∣ G.perfectMatchingCount := by
  refine ⟨(Fintype.card V - 2 * #cells) / 2, ?_,
    tetracellular_pow_three_dvd G cells hcells hlt⟩
  rcases heven with ⟨m, hm⟩
  omega

/-- Any finite tetracellular graph with `2 * #cells < Fintype.card V` has perfect matching count
divisible by `3`. -/
theorem tetracellular_three_dvd {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cells : Finset (Finset V)) (hcells : G.IsTetracellularDecomposition cells)
    (hlt : 2 * #cells < Fintype.card V) :
    3 ∣ G.perfectMatchingCount := by
  rcases Nat.even_or_odd (Fintype.card V) with ⟨m, hm⟩ | hodd
  · have hpos : 1 ≤ (Fintype.card V - 2 * #cells) / 2 := by omega
    have hpow : 3 ∣ 3 ^ ((Fintype.card V - 2 * #cells) / 2) :=
      ⟨3 ^ ((Fintype.card V - 2 * #cells) / 2 - 1), by
        rw [← pow_succ', Nat.sub_add_cancel hpos]⟩
    exact hpow.trans (tetracellular_pow_three_dvd G cells hcells hlt)
  · rw [SimpleGraph.perfectMatchingCount_of_odd G hodd]
    exact dvd_zero 3

end TetracellularTheorem

/-! ### 3. 3D Regular Tetrahedral Lattice $L$ and Section 4 Corollary -/

section TetrahedralLattice

/-- Collinearity condition (b) of the 3D regular tetrahedral lattice $L$ in
`EuclideanSpace ℝ (Fin 3)`: at every vertex `v` where upward cell `Sum.inl c₁` and downward cell
`Sum.inr c₂` meet, the displacement vectors from `v` to corresponding vertices are negatives. -/
theorem tetrahedralLattice_collinear_vsub (v : TetrahedralLatticeVertex)
    (c₁ c₂ : ℤ × ℤ × ℤ) (h₁ : v ∈ latticeCellFinset (Sum.inl c₁))
    (h₂ : v ∈ latticeCellFinset (Sum.inr c₂)) (i : Fin 4) :
    tetrahedralLatticeToR3 (latticeCellVerts (Sum.inr c₂) i) -ᵥ tetrahedralLatticeToR3 v =
      -(tetrahedralLatticeToR3 (latticeCellVerts (Sum.inl c₁) i) -ᵥ
        tetrahedralLatticeToR3 v) := by
  have hcol := collinear_at_vertex v c₁ c₂ h₁ h₂ i
  ext r
  have hr := congrFun hcol r
  change (latticeCellVerts (Sum.inr c₂) i).1 r +
    (latticeCellVerts (Sum.inl c₁) i).1 r = 2 * v.1 r at hr
  simp only [PiLp.sub_apply, vsub_eq_sub, PiLp.neg_apply, tetrahedralLatticeToR3_apply]
  have hrR : ((latticeCellVerts (Sum.inr c₂) i).1 r : ℝ) +
      ((latticeCellVerts (Sum.inl c₁) i).1 r : ℝ) = 2 * (v.1 r : ℝ) := by
    exact_mod_cast hr
  linarith

/-- Incidence condition (a) of the 3D regular tetrahedral lattice $L$: every lattice vertex `v`
belongs to exactly two tetrahedral cells — one upward cell `Sum.inl c₁` and one downward cell
`Sum.inr c₂`. -/
theorem tetrahedralLattice_two_cells_at_vertex (v : TetrahedralLatticeVertex) :
    ∃ c₁ c₂ : ℤ × ℤ × ℤ, Sum.inl c₁ ≠ Sum.inr c₂ ∧
      ∀ c : LatticeCellId, v ∈ latticeCellFinset c ↔ c = Sum.inl c₁ ∨ c = Sum.inr c₂ := by
  obtain ⟨⟨c₁, hc₁, hu₁⟩, ⟨c₂, hc₂, hu₂⟩⟩ := exists_unique_up_and_down_cell v
  refine ⟨c₁, c₂, Sum.inl_ne_inr, fun c ↦ ?_⟩
  constructor
  · intro hc
    rcases c with d | d
    · exact Or.inl (congrArg Sum.inl (hu₁ d hc))
    · exact Or.inr (congrArg Sum.inr (hu₂ d hc))
  · rintro (rfl | rfl)
    · exact hc₁
    · exact hc₂

/-- Vertex subtype spanned by a finite collection `cells : Finset LatticeCellId` of whole
regular tetrahedral cells in $L$. -/
abbrev LatticeTetraVertex (cells : Finset LatticeCellId) : Type :=
  {v : TetrahedralLatticeVertex // ∃ c ∈ cells, v ∈ latticeCellFinset c}

/-- Fintype instance for `LatticeTetraVertex cells`. -/
instance instFintypeLatticeTetraVertex (cells : Finset LatticeCellId) :
    Fintype (LatticeTetraVertex cells) :=
  Fintype.ofEquiv (↥(cells.biUnion latticeCellFinset))
    { toFun := fun v ↦ ⟨v.1, Finset.mem_biUnion.mp v.2⟩
      invFun := fun v ↦ ⟨v.1, Finset.mem_biUnion.mpr v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `LatticeTetraVertex cells` equals `#(cells.biUnion latticeCellFinset)`. -/
theorem card_latticeTetraVertex (cells : Finset LatticeCellId) :
    Fintype.card (LatticeTetraVertex cells) = #(cells.biUnion latticeCellFinset) := by
  let e : LatticeTetraVertex cells ≃ ↥(cells.biUnion latticeCellFinset) :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_biUnion.mpr v.2⟩
      invFun := fun v ↦ ⟨v.1, Finset.mem_biUnion.mp v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- The finite subgraph of $L$ formed by the whole tetrahedral cells in `cells`: two distinct
vertices in `LatticeTetraVertex cells` are adjacent iff they belong to a common cell `c ∈ cells`. -/
@[expose] def latticeTetraSubgraph (cells : Finset LatticeCellId) :
    SimpleGraph (LatticeTetraVertex cells) where
  Adj u v := u ≠ v ∧ ∃ c ∈ cells, u.1 ∈ latticeCellFinset c ∧ v.1 ∈ latticeCellFinset c
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hc ↦ ⟨hc.1, hc.2.2, hc.2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `latticeTetraSubgraph`. -/
@[simp, grind =]
theorem latticeTetraSubgraph_adj (cells : Finset LatticeCellId)
    (u v : LatticeTetraVertex cells) :
    (latticeTetraSubgraph cells).Adj u v ↔
      u ≠ v ∧ ∃ c ∈ cells, u.1 ∈ latticeCellFinset c ∧ v.1 ∈ latticeCellFinset c :=
  Iff.rfl

/-- Decidable adjacency instance for `latticeTetraSubgraph`. -/
instance instDecidableRelLatticeTetraSubgraphAdj (cells : Finset LatticeCellId) :
    DecidableRel (latticeTetraSubgraph cells).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ∃ c ∈ cells, u.1 ∈ latticeCellFinset c ∧ v.1 ∈ latticeCellFinset c)
    (latticeTetraSubgraph_adj cells u v).symm

/-- The `4`-element vertex finset in `LatticeTetraVertex cells` corresponding to cell `c`. -/
@[expose] def latticeTetraCell (cells : Finset LatticeCellId) (c : LatticeCellId) :
    Finset (LatticeTetraVertex cells) :=
  Finset.univ.filter fun v ↦ v.1 ∈ latticeCellFinset c

/-- Membership characterization for `latticeTetraCell`. -/
@[simp, grind =]
theorem mem_latticeTetraCell (cells : Finset LatticeCellId) (c : LatticeCellId)
    (v : LatticeTetraVertex cells) :
    v ∈ latticeTetraCell cells c ↔ v.1 ∈ latticeCellFinset c := by
  simp only [latticeTetraCell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For every `c ∈ cells`, `latticeTetraCell cells c` has cardinality `4`. -/
theorem card_latticeTetraCell {cells : Finset LatticeCellId} {c : LatticeCellId}
    (hc : c ∈ cells) : #(latticeTetraCell cells c) = 4 := by
  rw [← latticeCellFinset_card c]
  refine Finset.card_bij (fun v _ ↦ v.1) (fun _ hv ↦ (mem_latticeTetraCell cells c _).mp hv)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  exact ⟨⟨w, c, hc, hw⟩, (mem_latticeTetraCell cells c _).mpr hw, rfl⟩

/-- The collection of `4`-clique cells `latticeTetraCell cells c` for `c ∈ cells`. -/
@[expose] def latticeTetraCells (cells : Finset LatticeCellId) :
    Finset (Finset (LatticeTetraVertex cells)) :=
  cells.image (latticeTetraCell cells)

/-- Membership characterization for `latticeTetraCells`. -/
@[simp, grind =]
theorem mem_latticeTetraCells (cells : Finset LatticeCellId)
    (T : Finset (LatticeTetraVertex cells)) :
    T ∈ latticeTetraCells cells ↔ ∃ c ∈ cells, latticeTetraCell cells c = T :=
  Finset.mem_image

private lemma latticeCellFinset_eq_inj {c₁ c₂ : LatticeCellId}
    (h : latticeCellFinset c₁ = latticeCellFinset c₂) : c₁ = c₂ := by
  have h0 : latticeCellVerts c₁ 0 ∈ latticeCellFinset c₂ :=
    h ▸ (mem_latticeCellFinset c₁ _).mpr ⟨0, rfl⟩
  have h1 : latticeCellVerts c₁ 1 ∈ latticeCellFinset c₂ :=
    h ▸ (mem_latticeCellFinset c₁ _).mpr ⟨1, rfl⟩
  have hne : latticeCellVerts c₁ 0 ≠ latticeCellVerts c₁ 1 :=
    fun heq ↦ absurd (latticeCellVerts_injective c₁ heq) (by decide)
  have hadj : tetrahedralLatticeGraph.Adj (latticeCellVerts c₁ 0) (latticeCellVerts c₁ 1) :=
    (tetrahedralLatticeGraph_adj _ _).mpr
      ⟨hne, c₁, (mem_latticeCellFinset c₁ _).mpr ⟨0, rfl⟩,
        (mem_latticeCellFinset c₁ _).mpr ⟨1, rfl⟩⟩
  exact (tetrahedralLatticeGraph_cell_unique hadj).unique
    ⟨(mem_latticeCellFinset c₁ _).mpr ⟨0, rfl⟩, (mem_latticeCellFinset c₁ _).mpr ⟨1, rfl⟩⟩
    ⟨h0, h1⟩

private lemma latticeTetraCell_injOn (cells : Finset LatticeCellId) :
    Set.InjOn (latticeTetraCell cells) (cells : Set LatticeCellId) := by
  intro c₁ hc₁ c₂ hc₂ h
  refine latticeCellFinset_eq_inj (Finset.ext fun v ↦ ?_)
  constructor
  · intro hv
    have hv' : (⟨v, c₁, hc₁, hv⟩ : LatticeTetraVertex cells) ∈ latticeTetraCell cells c₁ :=
      (mem_latticeTetraCell cells c₁ _).mpr hv
    rw [h] at hv'
    exact (mem_latticeTetraCell cells c₂ _).mp hv'
  · intro hv
    have hv' : (⟨v, c₂, hc₂, hv⟩ : LatticeTetraVertex cells) ∈ latticeTetraCell cells c₂ :=
      (mem_latticeTetraCell cells c₂ _).mpr hv
    rw [← h] at hv'
    exact (mem_latticeTetraCell cells c₁ _).mp hv'

/-- The number of cells in `latticeTetraCells cells` equals `#cells`. -/
theorem card_latticeTetraCells (cells : Finset LatticeCellId) :
    #(latticeTetraCells cells) = #cells :=
  Finset.card_image_of_injOn (latticeTetraCell_injOn cells)

/-- Every finite cell-collection subgraph `latticeTetraSubgraph cells` admits the tetracellular
decomposition `latticeTetraCells cells`. -/
theorem latticeTetraSubgraph_isTetracellular (cells : Finset LatticeCellId) :
    (latticeTetraSubgraph cells).IsTetracellularDecomposition (latticeTetraCells cells) := by
  rw [SimpleGraph.isTetracellularDecomposition_def]
  refine ⟨?_, ?_, ?_⟩
  · intro T hT u hu v hv huv
    obtain ⟨c, hc, rfl⟩ := (mem_latticeTetraCells cells T).mp hT
    exact (latticeTetraSubgraph_adj cells u v).mpr
      ⟨huv, c, hc, (mem_latticeTetraCell cells c u).mp hu,
        (mem_latticeTetraCell cells c v).mp hv⟩
  · intro T hT
    obtain ⟨c, hc, rfl⟩ := (mem_latticeTetraCells cells T).mp hT
    exact card_latticeTetraCell hc
  · intro u v huv
    obtain ⟨hne, c, hc, hu, hv⟩ := (latticeTetraSubgraph_adj cells u v).mp huv
    refine ⟨latticeTetraCell cells c,
      ⟨(mem_latticeTetraCells cells _).mpr ⟨c, hc, rfl⟩,
        (mem_latticeTetraCell cells c u).mpr hu,
        (mem_latticeTetraCell cells c v).mpr hv⟩, ?_⟩
    rintro T ⟨hT, huT, hvT⟩
    obtain ⟨c', _, rfl⟩ := (mem_latticeTetraCells cells T).mp hT
    have hadj : tetrahedralLatticeGraph.Adj u.1 v.1 :=
      (tetrahedralLatticeGraph_adj u.1 v.1).mpr ⟨fun h ↦ hne (Subtype.ext h), c, hu, hv⟩
    have hc_eq : c' = c := (tetrahedralLatticeGraph_cell_unique hadj).unique
      ⟨(mem_latticeTetraCell cells c' u).mp huT, (mem_latticeTetraCell cells c' v).mp hvT⟩
      ⟨hu, hv⟩
    rw [hc_eq]

private def latticeCoordSum (v : TetrahedralLatticeVertex) : ℤ :=
  v.1 0 + v.1 1 + v.1 2

private lemma latticeCoordSum_inl (a b d : ℤ) (i : Fin 4) :
    latticeCoordSum (latticeCellVerts (Sum.inl (a, b, d)) i) =
      4 * (a + b + d) + (if i = 0 then 0 else 2) := by
  dsimp [latticeCoordSum]
  fin_cases i <;> simp only [latticeCellVerts_inl_coord] <;>
    first | (rw [ite_eq_left (by decide)]; ring) | (rw [ite_eq_right (by decide)]; ring)

private lemma latticeCoordSum_inr (a b d : ℤ) (i : Fin 4) :
    latticeCoordSum (latticeCellVerts (Sum.inr (a, b, d)) i) =
      4 * (a + b + d) - (if i = 0 then 0 else 2) := by
  dsimp [latticeCoordSum]
  fin_cases i <;> simp only [latticeCellVerts_inr_coord] <;>
    first | (rw [ite_eq_left (by decide)]; ring) | (rw [ite_eq_right (by decide)]; ring)

/-- **Strict sparsity bound for finite subgraphs of $L$**: every nonempty finite collection `cells`
of tetrahedral cells satisfies `2 * #cells < Fintype.card (LatticeTetraVertex cells)`. -/
theorem two_mul_card_lt_card_latticeTetraVertex {cells : Finset LatticeCellId}
    (hne : cells.Nonempty) :
    2 * #cells < Fintype.card (LatticeTetraVertex cells) := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hv_ne : (Finset.univ : Finset (LatticeTetraVertex cells)).Nonempty :=
    ⟨⟨latticeCellVerts c₀ 0, c₀, hc₀, (mem_latticeCellFinset c₀ _).mpr ⟨0, rfl⟩⟩, Finset.mem_univ _⟩
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ
    (fun v : LatticeTetraVertex cells ↦ latticeCoordSum v.1) hv_ne
  let cellDeg : LatticeTetraVertex cells → ℕ :=
    fun v ↦ #(cells.filter fun c ↦ v.1 ∈ latticeCellFinset c)
  have hdeg_le_two : ∀ v : LatticeTetraVertex cells, cellDeg v ≤ 2 := by
    intro v
    obtain ⟨a₁, a₂, _, ha⟩ := tetrahedralLattice_two_cells_at_vertex v.1
    have hsub : (cells.filter fun c ↦ v.1 ∈ latticeCellFinset c) ⊆ {Sum.inl a₁, Sum.inr a₂} := by
      intro c hc
      have hvmem := (Finset.mem_filter.mp hc).2
      rcases (ha c).mp hvmem with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hvmax_deg_lt : cellDeg vmax < 2 := by
    by_contra hnot
    have hge : 2 ≤ cellDeg vmax := by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < cellDeg vmax)
    have hmem₁ := Finset.mem_filter.mp hc₁
    have hmem₂ := Finset.mem_filter.mp hc₂
    obtain ⟨a₁, a₂, _, ha⟩ := tetrahedralLattice_two_cells_at_vertex vmax.1
    have hboth : Sum.inl a₁ ∈ cells ∧ Sum.inr a₂ ∈ cells := by
      rcases (ha c₁).mp hmem₁.2 with rfl | rfl <;>
        rcases (ha c₂).mp hmem₂.2 with rfl | rfl
      · exact absurd rfl hcne
      · exact ⟨hmem₁.1, hmem₂.1⟩
      · exact ⟨hmem₂.1, hmem₁.1⟩
      · exact absurd rfl hcne
    have hv_inl := (ha (Sum.inl a₁)).mpr (Or.inl rfl)
    have hv_inr := (ha (Sum.inr a₂)).mpr (Or.inr rfl)
    obtain ⟨i, hi⟩ := (mem_latticeCellFinset (Sum.inl a₁) vmax.1).mp hv_inl
    obtain ⟨j, hj⟩ := (mem_latticeCellFinset (Sum.inr a₂) vmax.1).mp hv_inr
    let u1 : LatticeTetraVertex cells :=
      ⟨latticeCellVerts (Sum.inl a₁) 1, Sum.inl a₁, hboth.1,
        (mem_latticeCellFinset _ _).mpr ⟨1, rfl⟩⟩
    let u0 : LatticeTetraVertex cells :=
      ⟨latticeCellVerts (Sum.inr a₂) 0, Sum.inr a₂, hboth.2,
        (mem_latticeCellFinset _ _).mpr ⟨0, rfl⟩⟩
    have hle1 : latticeCoordSum u1.1 ≤ latticeCoordSum vmax.1 := hvmax u1 (Finset.mem_univ u1)
    have hle0 : latticeCoordSum u0.1 ≤ latticeCoordSum vmax.1 := hvmax u0 (Finset.mem_univ u0)
    rcases a₁ with ⟨x₁, y₁, z₁⟩
    rcases a₂ with ⟨x₂, y₂, z₂⟩
    have hs1 : latticeCoordSum vmax.1 = 4 * (x₁ + y₁ + z₁) + 2 := by
      have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        have heq1 := latticeCoordSum_inl x₁ y₁ z₁ 1
        have heq0 := latticeCoordSum_inl x₁ y₁ z₁ 0
        dsimp only [u1] at hle1
        rw [← hi, heq0, heq1] at hle1
        omega
      rw [← hi, latticeCoordSum_inl, ite_eq_right hi0]
    have hs0 : latticeCoordSum vmax.1 = 4 * (x₂ + y₂ + z₂) := by
      have hj0 : j = 0 := by
        by_contra hjne
        have heq0 := latticeCoordSum_inr x₂ y₂ z₂ 0
        have heqj := latticeCoordSum_inr x₂ y₂ z₂ j
        dsimp only [u0] at hle0
        rw [← hj, heqj, heq0] at hle0
        rw [ite_eq_right hjne] at hle0
        omega
      subst hj0
      rw [← hj, latticeCoordSum_inr]
      simp
    omega
  have hdouble : 4 * #cells = ∑ v : LatticeTetraVertex cells, cellDeg v := by
    have hsum_cells : 4 * #cells = ∑ c ∈ cells, #(latticeTetraCell cells c) := by
      rw [Finset.sum_congr rfl (fun c hc ↦ card_latticeTetraCell hc), Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [hsum_cells]
    simp_rw [latticeTetraCell, cellDeg, Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum_lt : ∑ v : LatticeTetraVertex cells, cellDeg v <
      ∑ _v : LatticeTetraVertex cells, 2 :=
    Finset.sum_lt_sum (fun v _ ↦ hdeg_le_two v) ⟨vmax, Finset.mem_univ vmax, hvmax_deg_lt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_lt
  omega

/-- Sharper Section 4 Corollary for finite whole-cell subgraphs of $L$:
`3 ^ ((V - 2 * C) / 2)` divides `(latticeTetraSubgraph cells).perfectMatchingCount` whenever
`cells` is nonempty. -/
theorem latticeTetraSubgraph_pow_three_dvd {cells : Finset LatticeCellId}
    (hne : cells.Nonempty) :
    3 ^ ((Fintype.card (LatticeTetraVertex cells) - 2 * #cells) / 2) ∣
      (latticeTetraSubgraph cells).perfectMatchingCount := by
  have hdvd := tetracellular_pow_three_dvd (latticeTetraSubgraph cells) (latticeTetraCells cells)
    (latticeTetraSubgraph_isTetracellular cells)
    (by rw [card_latticeTetraCells]; exact two_mul_card_lt_card_latticeTetraVertex hne)
  rwa [card_latticeTetraCells] at hdvd

/-- **Section 4 Corollary (form (a))**: every nonempty finite subgraph `latticeTetraSubgraph cells`
of $L$ composed of whole tetrahedral cells has perfect matching count divisible by `3`. -/
theorem latticeTetraSubgraph_three_dvd {cells : Finset LatticeCellId} (hne : cells.Nonempty) :
    3 ∣ (latticeTetraSubgraph cells).perfectMatchingCount := by
  have hdvd := tetracellular_three_dvd (latticeTetraSubgraph cells) (latticeTetraCells cells)
    (latticeTetraSubgraph_isTetracellular cells)
    (by rw [card_latticeTetraCells]; exact two_mul_card_lt_card_latticeTetraVertex hne)
  exact hdvd

private lemma iso_perfectMatchingCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.perfectMatchingCount = H.perfectMatchingCount := by
  rw [SimpleGraph.perfectMatchingCount_def, SimpleGraph.perfectMatchingCount_def,
    Fintype.card_congr e.toEquiv]
  split_ifs
  · exact e.edgeMatchingCount_eq _
  · rfl

private noncomputable def latticeInducedCells (S : Finset TetrahedralLatticeVertex) :
    Finset LatticeCellId := by
  classical
  exact (S.biUnion fun v ↦
    {Sum.inl (exists_unique_up_and_down_cell v).1.choose,
     Sum.inr (exists_unique_up_and_down_cell v).2.choose}).filter
    fun c ↦ latticeCellFinset c ⊆ S

private lemma mem_latticeInducedCells_iff (S : Finset TetrahedralLatticeVertex)
    (c : LatticeCellId) :
    c ∈ latticeInducedCells S ↔ latticeCellFinset c ⊆ S := by
  classical
  simp only [latticeInducedCells, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, and_iff_right_iff_imp]
  intro hsub
  have hv0 : latticeCellVerts c 0 ∈ S := hsub ((mem_latticeCellFinset c _).mpr ⟨0, rfl⟩)
  refine ⟨latticeCellVerts c 0, hv0, ?_⟩
  have hmem : latticeCellVerts c 0 ∈ latticeCellFinset c := (mem_latticeCellFinset c _).mpr ⟨0, rfl⟩
  rcases c with a₁ | a₂
  · exact Or.inl (congrArg Sum.inl ((exists_unique_up_and_down_cell _).1.unique hmem
      (exists_unique_up_and_down_cell _).1.choose_spec.1))
  · exact Or.inr (congrArg Sum.inr ((exists_unique_up_and_down_cell _).2.unique hmem
      (exists_unique_up_and_down_cell _).2.choose_spec.1))

/-- **Section 4 Corollary (form (b))**: for any nonempty finite vertex subset
`S : Finset TetrahedralLatticeVertex` whose induced subgraph in `tetrahedralLatticeGraph` contains
only whole tetrahedral cells, `3` divides the perfect matching count of
`tetrahedralLatticeGraph.induce (S : Set TetrahedralLatticeVertex)`. -/
theorem latticeInducedSubgraph_three_dvd {S : Finset TetrahedralLatticeVertex}
    (hne : S.Nonempty)
    (hwhole : ∀ u ∈ S, ∀ v ∈ S, tetrahedralLatticeGraph.Adj u v →
      ∃ c : LatticeCellId, u ∈ latticeCellFinset c ∧ v ∈ latticeCellFinset c ∧
        (latticeCellFinset c : Set TetrahedralLatticeVertex) ⊆ S) :
    3 ∣
      (tetrahedralLatticeGraph.induce (S : Set TetrahedralLatticeVertex)).perfectMatchingCount := by
  classical
  let G := tetrahedralLatticeGraph.induce (S : Set TetrahedralLatticeVertex)
  by_cases hisol : ∃ w : (S : Set TetrahedralLatticeVertex),
      ∀ u : (S : Set TetrahedralLatticeVertex), ¬ G.Adj w u
  · obtain ⟨w, hw⟩ := hisol
    have hgen : (G.toEdgeWeight ℕ).matchingGenFun = 0 :=
      WeightedGraph.matchingGenFun_eq_zero_of_isolated (G.toEdgeWeight ℕ) w fun u ↦ by
        simp [hw u]
    rw [SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount, Nat.cast_id] at hgen
    rw [hgen]
    exact dvd_zero 3
  · push Not at hisol
    let cells := latticeInducedCells S
    have hmem_cells : ∀ u : (S : Set TetrahedralLatticeVertex),
        ∃ c ∈ cells, u.1 ∈ latticeCellFinset c := by
      intro u
      obtain ⟨v, hv⟩ := hisol u
      obtain ⟨c, huc, _, hsub⟩ := hwhole u.1 u.2 v.1 v.2 hv
      exact ⟨c, (mem_latticeInducedCells_iff S c).mpr hsub, huc⟩
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨c₀, hc₀, _⟩ := hmem_cells ⟨w₀, hw₀⟩
    let e : (S : Set TetrahedralLatticeVertex) ≃ LatticeTetraVertex cells :=
      { toFun := fun u ↦ ⟨u.1, hmem_cells u⟩
        invFun := fun u ↦ ⟨u.1, by
          obtain ⟨c, hc, huc⟩ := u.2
          exact (mem_latticeInducedCells_iff S c).mp hc huc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let iso : G ≃g latticeTetraSubgraph cells := ⟨e, by
      intro u v
      simp only [G, SimpleGraph.induce_adj, tetrahedralLatticeGraph_adj,
        latticeTetraSubgraph_adj, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hne_uv, c, _, huc, hvc⟩
        exact ⟨fun h ↦ hne_uv (Subtype.ext h), c, huc, hvc⟩
      · rintro ⟨hne_uv, c, huc, hvc⟩
        have hadj : tetrahedralLatticeGraph.Adj u.1 v.1 :=
          (tetrahedralLatticeGraph_adj u.1 v.1).mpr ⟨hne_uv, c, huc, hvc⟩
        obtain ⟨c', huc', hvc', hsub'⟩ := hwhole u.1 u.2 v.1 v.2 hadj
        exact ⟨fun h ↦ hne_uv (congrArg (fun p : LatticeTetraVertex cells ↦ p.1) h), c',
          (mem_latticeInducedCells_iff S c').mpr hsub', huc', hvc'⟩⟩
    rw [iso_perfectMatchingCount_eq iso]
    exact latticeTetraSubgraph_three_dvd ⟨c₀, hc₀⟩

end TetrahedralLattice

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 1-cell witness: `LatticeTetraVertex {Sum.inl (0, 0, 0)}` has `4` vertices. -/
theorem latticeTetraVertex_oneCell_card :
    Fintype.card (LatticeTetraVertex {Sum.inl (0, 0, 0)}) = 4 := by
  rw [card_latticeTetraVertex, Finset.singleton_biUnion, latticeCellFinset_card]

private noncomputable def isoOneCellTopFinFour :
    latticeTetraSubgraph {Sum.inl (0, 0, 0)} ≃g (⊤ : SimpleGraph (Fin 4)) := by
  classical
  let e : LatticeTetraVertex {Sum.inl (0, 0, 0)} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq latticeTetraVertex_oneCell_card
  refine ⟨e, fun {u v} ↦ ?_⟩
  simp only [latticeTetraSubgraph_adj, Finset.mem_singleton, exists_eq_left, SimpleGraph.top_adj,
    ne_eq, e.injective.eq_iff]
  constructor
  · intro hne
    obtain ⟨c₁, hc₁, hu⟩ := u.2
    obtain ⟨c₂, hc₂, hv⟩ := v.2
    rw [Finset.mem_singleton.mp hc₁] at hu
    rw [Finset.mem_singleton.mp hc₂] at hv
    exact ⟨hne, hu, hv⟩
  · exact fun ⟨hne, _⟩ ↦ hne

/-- Concrete 1-cell matching count witness: a single tetrahedral cell in $L$ is isomorphic to
`K_4`, so `(latticeTetraSubgraph {Sum.inl (0, 0, 0)}).perfectMatchingCount = 3`. -/
theorem latticeTetraSubgraph_oneCell_perfectMatchingCount :
    (latticeTetraSubgraph {Sum.inl (0, 0, 0)}).perfectMatchingCount = 3 := by
  rw [iso_perfectMatchingCount_eq isoOneCellTopFinFour,
    SimpleGraph.perfectMatchingCount_of_even _ ⟨2, by simp⟩]
  simpa using SimpleGraph.edgeMatchingCount_two_top_fin_four

/-- Concrete 1-cell divisibility witness from `latticeTetraSubgraph_three_dvd`. -/
theorem latticeTetraSubgraph_oneCell_three_dvd :
    3 ∣ (latticeTetraSubgraph {Sum.inl (0, 0, 0)}).perfectMatchingCount :=
  latticeTetraSubgraph_three_dvd ⟨Sum.inl (0, 0, 0), Finset.mem_singleton_self _⟩

/-- Concrete induced-subgraph witness for `latticeInducedSubgraph_three_dvd` on a single cell. -/
theorem latticeInducedSubgraph_oneCell_three_dvd :
    3 ∣ (tetrahedralLatticeGraph.induce
      (latticeCellFinset (Sum.inl (0, 0, 0)) :
        Set TetrahedralLatticeVertex)).perfectMatchingCount := by
  refine latticeInducedSubgraph_three_dvd ?_ ?_
  · exact ⟨latticeCellVerts (Sum.inl (0, 0, 0)) 0, (mem_latticeCellFinset _ _).mpr ⟨0, rfl⟩⟩
  · intro u hu v hv hadj
    obtain ⟨c, huc, hvc⟩ := (tetrahedralLatticeGraph_adj u v).mp hadj |>.2
    have heq : c = Sum.inl (0, 0, 0) :=
      (tetrahedralLatticeGraph_cell_unique hadj).unique ⟨huc, hvc⟩ ⟨hu, hv⟩
    subst heq
    exact ⟨Sum.inl (0, 0, 0), hu, hv, Subset.rfl⟩

/-- Concrete 2-touching-cell witness: `{Sum.inl (0, 0, 0), Sum.inr (0, 0, 0)}` spans `7`
vertices (sharing only the origin `(0, 0, 0)`). -/
theorem latticeTetraVertex_twoTouchingCells_card :
    Fintype.card (LatticeTetraVertex {Sum.inl (0, 0, 0), Sum.inr (0, 0, 0)}) = 7 := by
  rw [card_latticeTetraVertex, Finset.biUnion_insert, Finset.singleton_biUnion]
  have hinter : latticeCellFinset (Sum.inl (0, 0, 0)) ∩ latticeCellFinset (Sum.inr (0, 0, 0)) =
      {latticeCellVerts (Sum.inl (0, 0, 0)) 0} := by
    ext w
    rw [Finset.mem_inter, Finset.mem_singleton, mem_latticeCellFinset, mem_latticeCellFinset]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      have hsum : latticeCoordSum (latticeCellVerts (Sum.inl (0, 0, 0)) i) =
          latticeCoordSum (latticeCellVerts (Sum.inr (0, 0, 0)) j) :=
        congrArg latticeCoordSum hj.symm
      rw [latticeCoordSum_inl, latticeCoordSum_inr] at hsum
      have hi : i = 0 := by
        by_contra hne
        rw [ite_eq_right hne] at hsum
        split_ifs at hsum <;> omega
      subst hi
      rfl
    · rintro rfl
      refine ⟨⟨0, rfl⟩, ⟨0, Subtype.ext (funext fun r ↦ ?_)⟩⟩
      fin_cases r <;>
        simp [latticeCellVerts_inl_coord, latticeCellVerts_inr_coord]
  have hsum := Finset.card_union_add_card_inter
    (latticeCellFinset (Sum.inl (0, 0, 0))) (latticeCellFinset (Sum.inr (0, 0, 0)))
  rw [hinter, Finset.card_singleton, latticeCellFinset_card, latticeCellFinset_card] at hsum
  omega

/-- Concrete 2-touching-cell matching count witness: `7` vertices is odd, so
`(latticeTetraSubgraph {Sum.inl (0, 0, 0), Sum.inr (0, 0, 0)}).perfectMatchingCount = 0`. -/
theorem latticeTetraSubgraph_twoTouchingCells_perfectMatchingCount :
    (latticeTetraSubgraph {Sum.inl (0, 0, 0), Sum.inr (0, 0, 0)}).perfectMatchingCount = 0 := by
  apply SimpleGraph.perfectMatchingCount_of_odd
  rw [latticeTetraVertex_twoTouchingCells_card]
  exact ⟨3, by decide⟩

/-- Concrete counterexample to the intermediate claim `3 ^ (V - 2C) ∣ M(G)` at line 452 of
`oneandseveneights.tex` (a typographical omission of `/ 2` in the exponent from Theorem
`\label{tetra}`): on the single-tetrahedron subgraph `{Sum.inl (0, 0, 0)}` (`V = 4`, `C = 1`),
`M(G) = 3` is divisible by `3 ^ ((4 - 2 * 1) / 2) = 3` (`latticeTetraSubgraph_oneCell_three_dvd`)
but not by `3 ^ (4 - 2 * 1) = 9`. -/
theorem latticeTetraSubgraph_oneCell_not_nine_dvd :
    ¬ 3 ^ (Fintype.card (LatticeTetraVertex {Sum.inl (0, 0, 0)}) -
      2 * ({Sum.inl (0, 0, 0)} : Finset LatticeCellId).card) ∣
      (latticeTetraSubgraph {Sum.inl (0, 0, 0)}).perfectMatchingCount := by
  rw [latticeTetraVertex_oneCell_card, Finset.card_singleton,
    latticeTetraSubgraph_oneCell_perfectMatchingCount]
  norm_num

end Witnesses

end Papers.arxiv_2609_38493
