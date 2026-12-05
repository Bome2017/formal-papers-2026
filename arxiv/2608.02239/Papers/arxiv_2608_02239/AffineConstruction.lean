module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Papers.arxiv_2608_02239.AffineGeometry
public import Papers.arxiv_2608_02239.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine-Hyperplane Construction, Open Questions, and Universal Slope Lower Bound

This module formalizes the explicit affine-hyperplane bipartite graph construction $G_m$ over
$\mathbb{F}_3^m$, its exact degree, common-neighbor, and mod-$k_m$ chromatic-index evaluations
($\Delta(G_m) = \chi'_{k_m}(G_m) = 3^m = \frac{3}{2} k_m$ for $k_m = 2 \cdot 3^{m - 1}$), the two
open upper-bound questions from the introduction, and the universal asymptotic slope lower bound
$\alpha \ge 3 / 2$ for estimates of the form $\chi'_k \le \alpha k + o(k)$, from Sections 1 and 2
of Xiao-Chuan Liu, Boyan Xu, and Xu Yang, *Linear Lower Bounds for the Modular Chromatic Index*
(`arXiv:2608.02239v1`, `modk723.tex`).

## Main declarations

- **Affine-hyperplane bipartite graph construction**:
  - `SimpleGraph.instDecidableEqF3AffineHyperplanesElem`.
  - `SimpleGraph.affineHyperplaneCoreGraph`, `SimpleGraph.affineHyperplaneCoreGraph_def`,
    `SimpleGraph.instDecidableRelAffineHyperplaneCoreGraphAdj`,
    `SimpleGraph.affineHyperplaneCoreGraph_adj_inl_inl`,
    `SimpleGraph.affineHyperplaneCoreGraph_adj_inl_inr`,
    `SimpleGraph.affineHyperplaneCoreGraph_adj_inr_inl`,
    `SimpleGraph.affineHyperplaneCoreGraph_adj_inr_inr`,
    `SimpleGraph.affineHyperplaneCoreGraph_adj_inl_inr_iff_mem_complement`.
  - `SimpleGraph.isBipartiteWith_affineHyperplaneCoreGraph`,
    `SimpleGraph.isBipartite_affineHyperplaneCoreGraph`,
    `SimpleGraph.degree_affineHyperplaneCoreGraph_inl`,
    `SimpleGraph.degree_affineHyperplaneCoreGraph_inr`,
    `SimpleGraph.card_commonNeighbors_affineHyperplaneCoreGraph`.
  - `SimpleGraph.affineHyperplanePendantCount`, `SimpleGraph.affineHyperplanePendantCount_def`,
    `SimpleGraph.affineHyperplanePendantCount_inl`, `SimpleGraph.affineHyperplanePendantCount_inr`.
  - `SimpleGraph.affineHyperplaneModGraph`, `SimpleGraph.affineHyperplaneModGraph_def`,
    `SimpleGraph.instDecidableRelAffineHyperplaneModGraphAdj`,
    `SimpleGraph.affineHyperplaneModGraph_adj_inl_inl`,
    `SimpleGraph.affineHyperplaneModGraph_adj_inl_inr`,
    `SimpleGraph.affineHyperplaneModGraph_adj_inr_inl`,
    `SimpleGraph.affineHyperplaneModGraph_adj_inr_inr`,
    `SimpleGraph.isPendantExtensionOn_affineHyperplaneModGraph`.
  - `SimpleGraph.isBipartiteWith_affineHyperplaneModGraph`,
    `SimpleGraph.isBipartite_affineHyperplaneModGraph`,
    `SimpleGraph.degree_affineHyperplaneModGraph_inl_inl`,
    `SimpleGraph.card_neighborFinset_affineHyperplaneModGraph_inter_partX`,
    `SimpleGraph.degree_affineHyperplaneModGraph_inl_inr`,
    `SimpleGraph.degree_affineHyperplaneModGraph_inr`,
    `SimpleGraph.maxDegree_affineHyperplaneModGraph`,
    `SimpleGraph.card_commonNeighbors_affineHyperplaneModGraph`,
    `SimpleGraph.card_commonNeighbors_affineHyperplaneModGraph_eq_two_mul_add_one`.
- **Main affine-hyperplane theorem and extremal consequences**:
  - `SimpleGraph.modChromaticIndex_affineHyperplaneModGraph`,
    `SimpleGraph.two_mul_modChromaticIndex_affineHyperplaneModGraph`,
    `SimpleGraph.cast_modChromaticIndex_affineHyperplaneModGraph`,
    `SimpleGraph.exists_bipartite_affineHyperplane_modChromaticIndex`,
    `SimpleGraph.pow_three_le_extremalModChromaticIndex`,
    `SimpleGraph.modChromaticIndex_affineHyperplaneModGraph_two`,
    `SimpleGraph.nine_le_extremalModChromaticIndex_six`.
- **Open upper-bound questions and universal asymptotic slope lower bound**:
  - `SimpleGraph.SmallModChromaticIndexQuestion`, `SimpleGraph.smallModChromaticIndexQuestion_def`,
    `SimpleGraph.smallModChromaticIndexQuestion_iff`,
    `SimpleGraph.extremalModChromaticIndex_six_eq_nine_iff_le`.
  - `SimpleGraph.ThreeHalvesSubsequenceQuestion`, `SimpleGraph.threeHalvesSubsequenceQuestion_def`,
    `SimpleGraph.threeHalvesSubsequenceQuestion_iff`.
  - `SimpleGraph.three_halves_le_of_tendsto_div_zero_upper_bound`,
    `SimpleGraph.three_halves_le_of_asymptotic_upper_bound`.

## Source correspondence

- `modk723.tex`, Theorem 1.3 (lines 165–183, equation (1.1) on line 178, and proof with equation
  (2.2) on lines 413–506): `affineHyperplaneCoreGraph`, `affineHyperplaneModGraph`,
  `isBipartiteWith_affineHyperplaneModGraph`, `isBipartite_affineHyperplaneModGraph`,
  `degree_affineHyperplaneModGraph_inl_inl`,
  `card_neighborFinset_affineHyperplaneModGraph_inter_partX`,
  `degree_affineHyperplaneModGraph_inl_inr`, `degree_affineHyperplaneModGraph_inr`,
  `maxDegree_affineHyperplaneModGraph`, `card_commonNeighbors_affineHyperplaneModGraph`,
  `card_commonNeighbors_affineHyperplaneModGraph_eq_two_mul_add_one`,
  `modChromaticIndex_affineHyperplaneModGraph`,
  `two_mul_modChromaticIndex_affineHyperplaneModGraph`,
  `cast_modChromaticIndex_affineHyperplaneModGraph`,
  `exists_bipartite_affineHyperplane_modChromaticIndex`,
  `pow_three_le_extremalModChromaticIndex`, `modChromaticIndex_affineHyperplaneModGraph_two`, and
  `nine_le_extremalModChromaticIndex_six`.
- `modk723.tex`, Section 1, Open problems (lines 209–232): `SmallModChromaticIndexQuestion`,
  `extremalModChromaticIndex_six_eq_nine_iff_le`, `ThreeHalvesSubsequenceQuestion`,
  `three_halves_le_of_tendsto_div_zero_upper_bound`, and
  `three_halves_le_of_asymptotic_upper_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2608_02239

open Finset SimpleGraph
open scoped ENNReal Asymptotics

/-! ### 1. Explicit affine-hyperplane bipartite graph construction -/

section AffineHyperplaneGraph

/-- Decidability of equality on the subtype `↥(AffineSubspace.f3AffineHyperplanes m)` via the
injectivity of complementation in `Fin m → ZMod 3`. -/
noncomputable instance instDecidableEqF3AffineHyperplanesElem (m : ℕ) :
    DecidableEq ↥(f3AffineHyperplanes m) :=
  ((f3HyperplaneComplement_injective m).comp Subtype.val_injective).decidableEq

/-- The core bipartite incidence graph on
`↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)` in which each affine hyperplane vertex
`Sum.inl H` ($x_H \in X$) is adjacent to each point vertex `Sum.inr w` ($w \in W$) if and only if
`w ∉ (H.1 : Set (Fin m → ZMod 3))`. -/
def affineHyperplaneCoreGraph (m : ℕ) :
    SimpleGraph (↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) where
  Adj
    | Sum.inl H, Sum.inr w => w ∉ (H.1 : Set (Fin m → ZMod 3))
    | Sum.inr w, Sum.inl H => w ∉ (H.1 : Set (Fin m → ZMod 3))
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (H₁ | w₁) (H₂ | w₂) h <;> exact h⟩
  loopless := ⟨by
    rintro (H | w) h <;> exact h⟩

/-- Definitional expansion of `SimpleGraph.affineHyperplaneCoreGraph` adjacency. -/
lemma affineHyperplaneCoreGraph_def (m : ℕ)
    (u v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) :
    (affineHyperplaneCoreGraph m).Adj u v ↔
      match u, v with
      | Sum.inl H, Sum.inr w => w ∉ (H.1 : Set (Fin m → ZMod 3))
      | Sum.inr w, Sum.inl H => w ∉ (H.1 : Set (Fin m → ZMod 3))
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  cases u <;> cases v <;> rfl

/-- Decidability of adjacency in `SimpleGraph.affineHyperplaneCoreGraph`. -/
noncomputable instance instDecidableRelAffineHyperplaneCoreGraphAdj (m : ℕ) :
    DecidableRel (affineHyperplaneCoreGraph m).Adj
  | Sum.inl H, Sum.inr w => inferInstanceAs (Decidable (w ∉ (H.1 : Set (Fin m → ZMod 3))))
  | Sum.inr w, Sum.inl H => inferInstanceAs (Decidable (w ∉ (H.1 : Set (Fin m → ZMod 3))))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp, grind =]
theorem affineHyperplaneCoreGraph_adj_inl_inl (m : ℕ)
    (H H' : ↥(f3AffineHyperplanes m)) :
    (affineHyperplaneCoreGraph m).Adj (Sum.inl H) (Sum.inl H') ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem affineHyperplaneCoreGraph_adj_inl_inr (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) (w : Fin m → ZMod 3) :
    (affineHyperplaneCoreGraph m).Adj (Sum.inl H) (Sum.inr w) ↔
      w ∉ (H.1 : Set (Fin m → ZMod 3)) :=
  Iff.rfl

@[simp, grind =]
theorem affineHyperplaneCoreGraph_adj_inr_inl (m : ℕ)
    (w : Fin m → ZMod 3) (H : ↥(f3AffineHyperplanes m)) :
    (affineHyperplaneCoreGraph m).Adj (Sum.inr w) (Sum.inl H) ↔
      w ∉ (H.1 : Set (Fin m → ZMod 3)) :=
  Iff.rfl

@[simp, grind =]
theorem affineHyperplaneCoreGraph_adj_inr_inr (m : ℕ) (w w' : Fin m → ZMod 3) :
    (affineHyperplaneCoreGraph m).Adj (Sum.inr w) (Sum.inr w') ↔ False :=
  Iff.rfl

/-- Adjacency between `Sum.inl H` and `Sum.inr w` in `affineHyperplaneCoreGraph m` is equivalent to
membership of `w` in the complement `f3HyperplaneComplement H.1`. -/
theorem affineHyperplaneCoreGraph_adj_inl_inr_iff_mem_complement (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) (w : Fin m → ZMod 3) :
    (affineHyperplaneCoreGraph m).Adj (Sum.inl H) (Sum.inr w) ↔
      w ∈ f3HyperplaneComplement H.1 := by
  rw [affineHyperplaneCoreGraph_adj_inl_inr, mem_f3HyperplaneComplement_iff]

/-- `affineHyperplaneCoreGraph m` is explicitly bipartite between its hyperplane part
`Set.range Sum.inl` and its point part `Set.range Sum.inr`. -/
theorem isBipartiteWith_affineHyperplaneCoreGraph (m : ℕ) :
    (affineHyperplaneCoreGraph m).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨H, rfl⟩ ⟨w, hw⟩
    cases hw
  mem_of_adj := by
    rintro (H₁ | w₁) (H₂ | w₂) hadj
    · simp at hadj
    · exact Or.inl ⟨⟨H₁, rfl⟩, ⟨w₂, rfl⟩⟩
    · exact Or.inr ⟨⟨w₁, rfl⟩, ⟨H₂, rfl⟩⟩
    · simp at hadj

/-- `affineHyperplaneCoreGraph m` is bipartite for every dimension `m`. -/
theorem isBipartite_affineHyperplaneCoreGraph (m : ℕ) :
    (affineHyperplaneCoreGraph m).IsBipartite :=
  (isBipartiteWith_affineHyperplaneCoreGraph m).isBipartite

private lemma card_univ_filter_f3AffineHyperplanes (m : ℕ)
    (P : AffineSubspace (ZMod 3) (Fin m → ZMod 3) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).filter
      (fun H ↦ P H.1)).card =
      ((f3AffineHyperplanes m).filter P).card := by
  let emb : ↥(f3AffineHyperplanes m) ↪
      AffineSubspace (ZMod 3) (Fin m → ZMod 3) :=
    Function.Embedding.subtype _
  have hmap :
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).filter
        (fun H ↦ P H.1)).map emb =
        (f3AffineHyperplanes m).filter P := by
    ext H₀
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, emb, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨H, hH, hP, hEq⟩ ↦ hEq ▸ ⟨hH, hP⟩,
      fun ⟨hH₀, hP₀⟩ ↦ ⟨H₀, hH₀, hP₀, rfl⟩⟩
  rw [← hmap, Finset.card_map]

private lemma neighborFinset_affineHyperplaneCoreGraph_inl (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) :
    (affineHyperplaneCoreGraph m).neighborFinset (Sum.inl H) =
      (f3HyperplaneComplement H.1).map Function.Embedding.inr := by
  ext z
  cases z with
  | inl H' => simp
  | inr w => simp

private lemma neighborFinset_affineHyperplaneCoreGraph_inr (m : ℕ) (w : Fin m → ZMod 3) :
    (affineHyperplaneCoreGraph m).neighborFinset (Sum.inr w) =
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).filter
        (fun H ↦ w ∉ (H.1 : Set (Fin m → ZMod 3)))).map Function.Embedding.inl := by
  ext z
  cases z with
  | inr w' => simp
  | inl H => simp

/-- Every hyperplane vertex `Sum.inl H` ($x_H \in X$) in `affineHyperplaneCoreGraph m` has degree
`2 * 3 ^ (m - 1)`. -/
theorem degree_affineHyperplaneCoreGraph_inl (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) :
    (affineHyperplaneCoreGraph m).degree (Sum.inl H) = 2 * 3 ^ (m - 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_affineHyperplaneCoreGraph_inl,
    Finset.card_map]
  exact card_f3HyperplaneComplement H.2

/-- Every point vertex `Sum.inr w` ($w \in W$) in `affineHyperplaneCoreGraph m` has degree
`3 ^ m - 1`. -/
theorem degree_affineHyperplaneCoreGraph_inr (m : ℕ) (w : Fin m → ZMod 3) :
    (affineHyperplaneCoreGraph m).degree (Sum.inr w) = 3 ^ m - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_affineHyperplaneCoreGraph_inr,
    Finset.card_map,
    card_univ_filter_f3AffineHyperplanes m (fun H ↦ w ∉ (H : Set (Fin m → ZMod 3)))]
  exact card_filter_notMem_f3AffineHyperplanes w

/-- For any two distinct points `u ≠ v` in `Fin m → ZMod 3`, `Sum.inr u` and `Sum.inr v` have
exactly `2 * 3 ^ (m - 1) - 1` common neighbors in the hyperplane part of
`affineHyperplaneCoreGraph m`. -/
theorem card_commonNeighbors_affineHyperplaneCoreGraph {m : ℕ} {u v : Fin m → ZMod 3}
    (huv : u ≠ v) :
    ((affineHyperplaneCoreGraph m).neighborFinset (Sum.inr u) ∩
      (affineHyperplaneCoreGraph m).neighborFinset (Sum.inr v) ∩
      (Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
        Function.Embedding.inl).card =
      2 * 3 ^ (m - 1) - 1 := by
  have hinter :
      (affineHyperplaneCoreGraph m).neighborFinset (Sum.inr u) ∩
          (affineHyperplaneCoreGraph m).neighborFinset (Sum.inr v) ∩
          (Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
            Function.Embedding.inl =
        ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).filter
          (fun H ↦ u ∉ (H.1 : Set (Fin m → ZMod 3)) ∧
            v ∉ (H.1 : Set (Fin m → ZMod 3)))).map Function.Embedding.inl := by
    rw [neighborFinset_affineHyperplaneCoreGraph_inr,
      neighborFinset_affineHyperplaneCoreGraph_inr,
      ← Finset.map_inter, ← Finset.map_inter]
    congr 1
    ext H
    simp
  rw [hinter, Finset.card_map,
    card_univ_filter_f3AffineHyperplanes m
      (fun H ↦ u ∉ (H : Set (Fin m → ZMod 3)) ∧ v ∉ (H : Set (Fin m → ZMod 3)))]
  exact card_filter_pair_notMem_f3AffineHyperplanes huv

/-- Multiplicity of degree-one pendant vertices attached to each vertex of
`affineHyperplaneCoreGraph m`: `0` on the hyperplane part (`Sum.inl`) and `1` ($y_w$) on the point
part (`Sum.inr`). -/
def affineHyperplanePendantCount (m : ℕ) :
    ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3) → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Definitional expansion of `SimpleGraph.affineHyperplanePendantCount`. -/
lemma affineHyperplanePendantCount_def (m : ℕ)
    (v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) :
    affineHyperplanePendantCount m v =
      match v with
      | Sum.inl _ => 0
      | Sum.inr _ => 1 := by
  cases v <;> rfl

@[simp, grind =]
theorem affineHyperplanePendantCount_inl (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) :
    affineHyperplanePendantCount m (Sum.inl H) = 0 :=
  rfl

@[simp, grind =]
theorem affineHyperplanePendantCount_inr (m : ℕ) (w : Fin m → ZMod 3) :
    affineHyperplanePendantCount m (Sum.inr w) = 1 :=
  rfl

/-- The explicit affine-hyperplane bipartite graph $G_m$, obtained from
`affineHyperplaneCoreGraph m` by attaching a single degree-one pendant vertex $y_w$ adjacent only
to `Sum.inr w` for each $w \in \mathbb{F}_3^m$, with vertex bipartition $(X \cup Y, W)$. -/
def affineHyperplaneModGraph (m : ℕ) :
    SimpleGraph
      ((↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) ⊕
        Σ v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3),
          Fin (affineHyperplanePendantCount m v)) :=
  attachPendants (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m)

/-- Definitional expansion of `SimpleGraph.affineHyperplaneModGraph` as a pendant completion of
`affineHyperplaneCoreGraph m`. -/
lemma affineHyperplaneModGraph_def (m : ℕ) :
    affineHyperplaneModGraph m =
      attachPendants (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m) :=
  rfl

/-- Decidability of adjacency in `SimpleGraph.affineHyperplaneModGraph`. -/
noncomputable instance instDecidableRelAffineHyperplaneModGraphAdj (m : ℕ) :
    DecidableRel (affineHyperplaneModGraph m).Adj :=
  inferInstanceAs
    (DecidableRel
      (attachPendants (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m)).Adj)

@[simp, grind =]
theorem affineHyperplaneModGraph_adj_inl_inl (m : ℕ)
    (u v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) :
    (affineHyperplaneModGraph m).Adj (Sum.inl u) (Sum.inl v) ↔
      (affineHyperplaneCoreGraph m).Adj u v := by
  rw [affineHyperplaneModGraph_def, attachPendants_adj_inl_inl]

@[simp, grind =]
theorem affineHyperplaneModGraph_adj_inl_inr (m : ℕ)
    (v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3))
    (p : Σ z : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3),
      Fin (affineHyperplanePendantCount m z)) :
    (affineHyperplaneModGraph m).Adj (Sum.inl v) (Sum.inr p) ↔ v = p.1 := by
  rw [affineHyperplaneModGraph_def, attachPendants_adj_inl_inr]

@[simp, grind =]
theorem affineHyperplaneModGraph_adj_inr_inl (m : ℕ)
    (p : Σ z : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3),
      Fin (affineHyperplanePendantCount m z))
    (v : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)) :
    (affineHyperplaneModGraph m).Adj (Sum.inr p) (Sum.inl v) ↔ p.1 = v := by
  rw [affineHyperplaneModGraph_def, attachPendants_adj_inr_inl]

@[simp, grind =]
theorem affineHyperplaneModGraph_adj_inr_inr (m : ℕ)
    (p q : Σ z : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3),
      Fin (affineHyperplanePendantCount m z)) :
    (affineHyperplaneModGraph m).Adj (Sum.inr p) (Sum.inr q) ↔ False := by
  rw [affineHyperplaneModGraph_def, attachPendants_adj_inr_inr]

/-- `affineHyperplaneModGraph m` is a pendant extension of `affineHyperplaneCoreGraph m` supported
on the point part `Set.range Sum.inr`. -/
theorem isPendantExtensionOn_affineHyperplaneModGraph (m : ℕ) :
    IsPendantExtensionOn (affineHyperplaneCoreGraph m) (Set.range Sum.inr)
      (affineHyperplaneModGraph m) := by
  rw [affineHyperplaneModGraph_def]
  refine isPendantExtensionOn_attachPendants (affineHyperplaneCoreGraph m) ?_
  rintro (H | w) hv
  · rfl
  · exact False.elim (hv ⟨w, rfl⟩)

/-- Explicit `(X ∪ Y, W)` bipartition of `affineHyperplaneModGraph m`, placing all hyperplane
vertices $X$ and pendant vertices $Y$ on one side and all point vertices $W$ on the other. -/
theorem isBipartiteWith_affineHyperplaneModGraph (m : ℕ) :
    (affineHyperplaneModGraph m).IsBipartiteWith
      ((Sum.inl ''
          (Set.range Sum.inl :
            Set (↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)))) ∪
        Set.range Sum.inr)
      (Sum.inl '' (Set.range Sum.inr)) := by
  rw [affineHyperplaneModGraph_def]
  refine IsBipartiteWith.attachPendants (isBipartiteWith_affineHyperplaneCoreGraph m) ?_
  rintro (H | w) hv
  · rfl
  · exact False.elim (hv ⟨w, rfl⟩)

/-- `affineHyperplaneModGraph m` is bipartite for every dimension `m`. -/
theorem isBipartite_affineHyperplaneModGraph (m : ℕ) :
    (affineHyperplaneModGraph m).IsBipartite :=
  (isBipartiteWith_affineHyperplaneModGraph m).isBipartite

/-- Every hyperplane vertex `Sum.inl (Sum.inl H)` ($x_H \in X$) in `affineHyperplaneModGraph m` has
degree `2 * 3 ^ (m - 1)`. -/
theorem degree_affineHyperplaneModGraph_inl_inl (m : ℕ)
    (H : ↥(f3AffineHyperplanes m)) :
    (affineHyperplaneModGraph m).degree (Sum.inl (Sum.inl H)) = 2 * 3 ^ (m - 1) := by
  have h :
      (attachPendants (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m)).degree
        (Sum.inl (Sum.inl H)) = 2 * 3 ^ (m - 1) := by
    rw [degree_attachPendants_inl, degree_affineHyperplaneCoreGraph_inl,
      affineHyperplanePendantCount_inl, add_zero]
  exact h

/-- Every point vertex `Sum.inl (Sum.inr w)` ($w \in W$) in `affineHyperplaneModGraph m` has
exactly `3 ^ m - 1` neighbors inside the hyperplane part $X$. -/
theorem card_neighborFinset_affineHyperplaneModGraph_inter_partX (m : ℕ) (w : Fin m → ZMod 3) :
    ((affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr w)) ∩
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
        Function.Embedding.inl).map Function.Embedding.inl).card =
      3 ^ m - 1 := by
  have hinter :
      (affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr w)) ∩
          ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
            Function.Embedding.inl).map Function.Embedding.inl =
        ((affineHyperplaneCoreGraph m).neighborFinset (Sum.inr w)).map Function.Embedding.inl := by
    ext z
    cases z with
    | inr p => simp
    | inl u =>
      cases u with
      | inr w' => simp
      | inl H =>
        simp only [Finset.mem_inter, mem_neighborFinset, affineHyperplaneModGraph_adj_inl_inl,
          Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
        exact ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, Finset.mem_univ H⟩⟩
  rw [hinter, Finset.card_map, card_neighborFinset_eq_degree,
    degree_affineHyperplaneCoreGraph_inr]

/-- Every point vertex `Sum.inl (Sum.inr w)` ($w \in W$) in `affineHyperplaneModGraph m` has degree
`3 ^ m`. -/
theorem degree_affineHyperplaneModGraph_inl_inr (m : ℕ) (w : Fin m → ZMod 3) :
    (affineHyperplaneModGraph m).degree (Sum.inl (Sum.inr w)) = 3 ^ m := by
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h :
      (attachPendants (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m)).degree
        (Sum.inl (Sum.inr w)) = 3 ^ m := by
    rw [degree_attachPendants_inl, degree_affineHyperplaneCoreGraph_inr,
      affineHyperplanePendantCount_inr]
    omega
  exact h

/-- Every pendant vertex `Sum.inr p` ($y_w \in Y$) in `affineHyperplaneModGraph m` has degree
`1`. -/
theorem degree_affineHyperplaneModGraph_inr (m : ℕ)
    (p : Σ z : ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3),
      Fin (affineHyperplanePendantCount m z)) :
    (affineHyperplaneModGraph m).degree (Sum.inr p) = 1 :=
  degree_attachPendants_inr (affineHyperplaneCoreGraph m) (affineHyperplanePendantCount m) p

/-- For every dimension `m`, `affineHyperplaneModGraph m` has maximum degree `3 ^ m`. -/
theorem maxDegree_affineHyperplaneModGraph (m : ℕ) :
    (affineHyperplaneModGraph m).maxDegree = 3 ^ m := by
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  apply le_antisymm
  · refine (affineHyperplaneModGraph m).maxDegree_le_of_forall_degree_le (3 ^ m) ?_
    rintro ((H | w) | p)
    · rw [degree_affineHyperplaneModGraph_inl_inl]
      have hm : 1 ≤ m := by
        by_contra hm0
        have h0 : m = 0 := by omega
        subst h0
        have hcard := card_f3AffineHyperplanes 0
        have hposH : 0 < (f3AffineHyperplanes 0).card :=
          Finset.card_pos.mpr ⟨H.1, H.2⟩
        omega
      have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      omega
    · rw [degree_affineHyperplaneModGraph_inl_inr]
    · rw [degree_affineHyperplaneModGraph_inr]
      omega
  · have hdeg0 := degree_affineHyperplaneModGraph_inl_inr m 0
    exact le_trans hdeg0.symm.le
      ((affineHyperplaneModGraph m).degree_le_maxDegree (Sum.inl (Sum.inr 0)))

/-- Exact common-neighbor count in `affineHyperplaneModGraph m`: for any two distinct points
`u ≠ v` in `Fin m → ZMod 3`, `Sum.inl (Sum.inr u)` and `Sum.inl (Sum.inr v)` share **exactly**
`2 * 3 ^ (m - 1) - 1` common neighbors in the hyperplane part $X$. -/
theorem card_commonNeighbors_affineHyperplaneModGraph {m : ℕ} {u v : Fin m → ZMod 3}
    (huv : u ≠ v) :
    ((affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr u)) ∩
      (affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr v)) ∩
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
        Function.Embedding.inl).map Function.Embedding.inl).card =
      2 * 3 ^ (m - 1) - 1 := by
  have hcard :
      ((affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr u)) ∩
          (affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr v)) ∩
          ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
            Function.Embedding.inl).map Function.Embedding.inl).card =
        ((affineHyperplaneCoreGraph m).neighborFinset (Sum.inr u) ∩
          (affineHyperplaneCoreGraph m).neighborFinset (Sum.inr v) ∩
          (Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
            Function.Embedding.inl).card :=
    card_neighborFinset_attachPendants_inter_map_inl (affineHyperplaneCoreGraph m)
      (affineHyperplanePendantCount m)
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map Function.Embedding.inl)
      (Sum.inr u) (Sum.inr v)
  rw [hcard]
  exact card_commonNeighbors_affineHyperplaneCoreGraph huv

/-- `2 * c + 1` form of the exact common-neighbor count in `affineHyperplaneModGraph m` with
`c = 3 ^ (m - 1) - 1`. -/
theorem card_commonNeighbors_affineHyperplaneModGraph_eq_two_mul_add_one {m : ℕ}
    {u v : Fin m → ZMod 3} (huv : u ≠ v) :
    ((affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr u)) ∩
      (affineHyperplaneModGraph m).neighborFinset (Sum.inl (Sum.inr v)) ∩
      ((Finset.univ : Finset ↥(f3AffineHyperplanes m)).map
        Function.Embedding.inl).map Function.Embedding.inl).card =
      2 * (3 ^ (m - 1) - 1) + 1 := by
  rw [card_commonNeighbors_affineHyperplaneModGraph huv]
  have ha : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by decide)
  omega

end AffineHyperplaneGraph

/-! ### 2. Main affine-hyperplane theorem and extremal consequences -/

section MainAffineHyperplaneTheorem

/-- **Affine-Hyperplane Mod Chromatic Index Evaluation**: for every positive integer `m` (`1 ≤ m`),
with modulus `k_m = 2 * 3 ^ (m - 1)`, the explicit bipartite graph `affineHyperplaneModGraph m`
satisfies `(affineHyperplaneModGraph m).modChromaticIndex (2 * 3 ^ (m - 1)) = 3 ^ m`. -/
theorem modChromaticIndex_affineHyperplaneModGraph {m : ℕ} (hm : 1 ≤ m) :
    modChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1)) = 3 ^ m := by
  let CoreV := ↥(f3AffineHyperplanes m) ⊕ (Fin m → ZMod 3)
  let V := CoreV ⊕ Σ z : CoreV, Fin (affineHyperplanePendantCount m z)
  let a : ℕ := 3 ^ (m - 1)
  let k : ℕ := 2 * a
  let c : ℕ := a - 1
  have ha_pos : 1 ≤ a := Nat.one_le_pow (m - 1) 3 (by decide)
  have hpow : 3 ^ m = 3 * a := by
    dsimp only [a]
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hn_eq : k + c + 1 = 3 ^ m := by omega
  let X₀ : Finset CoreV :=
    (Finset.univ : Finset ↥(f3AffineHyperplanes m)).map Function.Embedding.inl
  let W₀ : Finset CoreV :=
    (Finset.univ : Finset (Fin m → ZMod 3)).map Function.Embedding.inr
  let X : Finset V := X₀.map Function.Embedding.inl
  let W : Finset V := W₀.map Function.Embedding.inl
  let Y : Finset V :=
    (Finset.univ : Finset (Σ z : CoreV, Fin (affineHyperplanePendantCount m z))).map
      Function.Embedding.inr
  let L : Finset V := X ∪ Y
  have hBip : (affineHyperplaneModGraph m).IsBipartiteWith (L : Set V) (W : Set V) := by
    have hL : (L : Set V) =
        (Sum.inl '' (Set.range Sum.inl : Set CoreV)) ∪ Set.range Sum.inr := by
      simp only [L, X, X₀, Y, Finset.coe_union, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl
    have hW : (W : Set V) = Sum.inl '' (Set.range Sum.inr) := by
      simp only [W, W₀, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl
    rw [hL, hW]
    exact isBipartiteWith_affineHyperplaneModGraph m
  have hW_card : W.card = k + c + 1 := by
    simp only [W, W₀, Finset.card_map, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    exact hn_eq.symm
  have hW_deg : ∀ w ∈ W, (affineHyperplaneModGraph m).degree w = k + c + 1 := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨pt, _, rfl⟩ := Finset.mem_map.mp hu
    exact (degree_affineHyperplaneModGraph_inl_inr m pt).trans hn_eq.symm
  have hX_deg : ∀ x ∈ X, (affineHyperplaneModGraph m).degree x ≤ k := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨H, _, rfl⟩ := Finset.mem_map.mp hu
    exact (degree_affineHyperplaneModGraph_inl_inl m H).le
  have h_codeg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      2 * c + 1 ≤
        ((affineHyperplaneModGraph m).neighborFinset u ∩
          (affineHyperplaneModGraph m).neighborFinset v ∩ X).card := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_map.mp hu₀
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_map.mp hv₀
    have hp_ne : p₁ ≠ p₂ := fun h ↦ huv (by simp [h])
    have heq := card_commonNeighbors_affineHyperplaneModGraph_eq_two_mul_add_one hp_ne
    exact heq.symm.le
  have hΔ : (affineHyperplaneModGraph m).maxDegree = k + c + 1 :=
    (maxDegree_affineHyperplaneModGraph m).trans hn_eq.symm
  exact (modChromaticIndex_eq_of_codegree (by omega) (by omega) hBip hW_card hW_deg
    Finset.subset_union_left hX_deg h_codeg hΔ).trans hn_eq

/-- Exact integer `3 / 2` ratio for `affineHyperplaneModGraph m`: for every `1 ≤ m`,
`2 * (affineHyperplaneModGraph m).modChromaticIndex (2 * 3 ^ (m - 1)) = 3 * (2 * 3 ^ (m - 1))`. -/
theorem two_mul_modChromaticIndex_affineHyperplaneModGraph {m : ℕ} (hm : 1 ≤ m) :
    2 * modChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1)) =
      3 * (2 * 3 ^ (m - 1)) := by
  rw [modChromaticIndex_affineHyperplaneModGraph hm]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

/-- Exact real-valued `3 / 2` ratio for `affineHyperplaneModGraph m`: for every `1 ≤ m`,
`(modChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1)) : ℝ)` equals
`(3 / 2 : ℝ) * ((2 * 3 ^ (m - 1) : ℕ) : ℝ)`. -/
theorem cast_modChromaticIndex_affineHyperplaneModGraph {m : ℕ} (hm : 1 ≤ m) :
    (modChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1)) : ℝ) =
      (3 / 2 : ℝ) * ((2 * 3 ^ (m - 1) : ℕ) : ℝ) := by
  have h2 :
      ((2 * modChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1)) : ℕ) : ℝ) =
        ((3 * (2 * 3 ^ (m - 1)) : ℕ) : ℝ) :=
    congrArg Nat.cast (two_mul_modChromaticIndex_affineHyperplaneModGraph hm)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h2
  linarith

/-- **Affine-Hyperplane Construction Theorem**: for every positive integer `m` (`1 ≤ m`), putting
`k_m = 2 * 3 ^ (m - 1)`, there exists a finite simple bipartite graph `G` with decidable adjacency
such that `G.maxDegree = 3 ^ m`, `modChromaticIndex G (2 * 3 ^ (m - 1)) = 3 ^ m`, and
`((modChromaticIndex G (2 * 3 ^ (m - 1)) : ℕ) : ℝ) = (3 / 2 : ℝ) * ((2 * 3 ^ (m - 1) : ℕ) : ℝ)`. -/
theorem exists_bipartite_affineHyperplane_modChromaticIndex {m : ℕ} (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧
        G.maxDegree = 3 ^ m ∧
        modChromaticIndex G (2 * 3 ^ (m - 1)) = 3 ^ m ∧
        ((modChromaticIndex G (2 * 3 ^ (m - 1)) : ℕ) : ℝ) =
          (3 / 2 : ℝ) * ((2 * 3 ^ (m - 1) : ℕ) : ℝ) :=
  ⟨_, inferInstance, affineHyperplaneModGraph m, inferInstance,
    isBipartite_affineHyperplaneModGraph m,
    maxDegree_affineHyperplaneModGraph m,
    modChromaticIndex_affineHyperplaneModGraph hm,
    cast_modChromaticIndex_affineHyperplaneModGraph hm⟩

/-- **Affine-Hyperplane Extremal Lower Bound (`3 ^ m ≤ χ'_{2 · 3 ^ (m - 1)}`)**: for every positive
integer `m` (`1 ≤ m`), `((3 ^ m : ℕ) : ℕ∞) ≤ extremalModChromaticIndex (2 * 3 ^ (m - 1))`. -/
theorem pow_three_le_extremalModChromaticIndex {m : ℕ} (hm : 1 ≤ m) :
    ((3 ^ m : ℕ) : ℕ∞) ≤ extremalModChromaticIndex (2 * 3 ^ (m - 1)) := by
  rw [← modChromaticIndex_affineHyperplaneModGraph hm]
  exact le_extremalModChromaticIndex (affineHyperplaneModGraph m) (2 * 3 ^ (m - 1))

/-- Concrete affine-plane instance `m = 2`:
`modChromaticIndex (affineHyperplaneModGraph 2) 6 = 9`. -/
theorem modChromaticIndex_affineHyperplaneModGraph_two :
    modChromaticIndex (affineHyperplaneModGraph 2) 6 = 9 :=
  modChromaticIndex_affineHyperplaneModGraph (by decide : 1 ≤ 2)

/-- Concrete extremal lower bound at `k = 6` (`m = 2`):
`(9 : ℕ∞) ≤ extremalModChromaticIndex 6`. -/
theorem nine_le_extremalModChromaticIndex_six :
    (9 : ℕ∞) ≤ extremalModChromaticIndex 6 := by
  simpa using pow_three_le_extremalModChromaticIndex (m := 2) (by decide)

end MainAffineHyperplaneTheorem

/-! ### 3. Open upper-bound questions and universal asymptotic slope lower bound -/

section OpenQuestionsAndSlopeLowerBound

/-- **Small-Moduli Exact-Value Question** (Liu, Xu, and Yang, `arXiv:2608.02239v1`): whether the
extremal mod `k` chromatic indices for `k = 3, 4, 5, 6` equal `(5, 6, 7, 9)`. -/
def SmallModChromaticIndexQuestion : Prop :=
  extremalModChromaticIndex 3 = 5 ∧
    extremalModChromaticIndex 4 = 6 ∧
    extremalModChromaticIndex 5 = 7 ∧
    extremalModChromaticIndex 6 = 9

/-- Definitional expansion of `SimpleGraph.SmallModChromaticIndexQuestion`. -/
lemma smallModChromaticIndexQuestion_def :
    SmallModChromaticIndexQuestion ↔
      extremalModChromaticIndex 3 = 5 ∧
        extremalModChromaticIndex 4 = 6 ∧
        extremalModChromaticIndex 5 = 7 ∧
        extremalModChromaticIndex 6 = 9 :=
  Iff.rfl

@[simp, grind =]
theorem smallModChromaticIndexQuestion_iff :
    SmallModChromaticIndexQuestion ↔
      extremalModChromaticIndex 3 = 5 ∧
        extremalModChromaticIndex 4 = 6 ∧
        extremalModChromaticIndex 5 = 7 ∧
        extremalModChromaticIndex 6 = 9 :=
  Iff.rfl

/-- Because `(9 : ℕ∞) ≤ extremalModChromaticIndex 6` holds unconditionally, equality
`extremalModChromaticIndex 6 = 9` reduces purely to the upper bound
`extremalModChromaticIndex 6 ≤ 9`. -/
theorem extremalModChromaticIndex_six_eq_nine_iff_le :
    extremalModChromaticIndex 6 = 9 ↔ extremalModChromaticIndex 6 ≤ 9 :=
  ⟨le_of_eq, fun hle ↦ le_antisymm hle nine_le_extremalModChromaticIndex_six⟩

/-- **Asymptotic `3 / 2` Subsequence Question** (Liu, Xu, and Yang, `arXiv:2608.02239v1`): whether
there exists an infinite sequence of moduli `k i → ∞` and an error sequence `ε i → 0` such that
`(extremalModChromaticIndex (k i) : ℝ≥0∞) ≤ ENNReal.ofReal ((3 / 2 + ε i) * (k i : ℝ))` for all
`i`. -/
def ThreeHalvesSubsequenceQuestion : Prop :=
  ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ i : ℕ,
        (extremalModChromaticIndex (k i) : ℝ≥0∞) ≤
          ENNReal.ofReal ((3 / 2 + ε i) * (k i : ℝ))

/-- Definitional expansion of `SimpleGraph.ThreeHalvesSubsequenceQuestion`. -/
lemma threeHalvesSubsequenceQuestion_def :
    ThreeHalvesSubsequenceQuestion ↔
      ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
        ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ i : ℕ,
            (extremalModChromaticIndex (k i) : ℝ≥0∞) ≤
              ENNReal.ofReal ((3 / 2 + ε i) * (k i : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem threeHalvesSubsequenceQuestion_iff :
    ThreeHalvesSubsequenceQuestion ↔
      ∃ k : ℕ → ℕ, Filter.Tendsto k Filter.atTop Filter.atTop ∧
        ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ i : ℕ,
            (extremalModChromaticIndex (k i) : ℝ≥0∞) ≤
              ENNReal.ofReal ((3 / 2 + ε i) * (k i : ℝ)) :=
  Iff.rfl

private lemma tendsto_two_mul_pow_three_atTop :
    Filter.Tendsto (fun m : ℕ ↦ 2 * 3 ^ m) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun m ↦ ?_) Filter.tendsto_id
  dsimp only [id]
  have hlt : m < 3 ^ m := m.lt_pow_self (by decide : 1 < 3)
  omega

/-- **Universal Asymptotic Slope Lower Bound (`tendsto` quotient form)**: if `err k / k → 0` as
`k → ∞` and `(extremalModChromaticIndex k : ℝ≥0∞) ≤ ENNReal.ofReal (α * (k : ℝ) + err k)` holds
eventually as `k → ∞`, then `3 / 2 ≤ α`. -/
theorem three_halves_le_of_tendsto_div_zero_upper_bound {α : ℝ} {err : ℕ → ℝ}
    (herr : Filter.Tendsto (fun k : ℕ ↦ err k / (k : ℝ)) Filter.atTop (nhds 0))
    (hub : ∀ᶠ k in Filter.atTop,
      (extremalModChromaticIndex k : ℝ≥0∞) ≤ ENNReal.ofReal (α * (k : ℝ) + err k)) :
    (3 / 2 : ℝ) ≤ α := by
  let seq : ℕ → ℕ := fun m ↦ 2 * 3 ^ m
  have htend_seq : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    tendsto_two_mul_pow_three_atTop
  have herr_seq :
      Filter.Tendsto (fun m : ℕ ↦ err (seq m) / (seq m : ℝ)) Filter.atTop (nhds 0) :=
    herr.comp htend_seq
  have hlim :
      Filter.Tendsto (fun m : ℕ ↦ α + err (seq m) / (seq m : ℝ)) Filter.atTop (nhds α) := by
    simpa [add_zero] using herr_seq.const_add α
  have hev_ub : ∀ᶠ m in Filter.atTop,
      (extremalModChromaticIndex (seq m) : ℝ≥0∞) ≤
        ENNReal.ofReal (α * (seq m : ℝ) + err (seq m)) :=
    htend_seq.eventually hub
  have hev_le : ∀ᶠ m in Filter.atTop, (3 / 2 : ℝ) ≤ α + err (seq m) / (seq m : ℝ) := by
    refine hev_ub.mono fun m hm_ub ↦ ?_
    have hlow_enat :
        ((3 ^ (m + 1) : ℕ) : ℕ∞) ≤ extremalModChromaticIndex (seq m) := by
      simpa [seq] using pow_three_le_extremalModChromaticIndex (Nat.succ_le_succ (Nat.zero_le m))
    have hlow_ennreal :
        ENNReal.ofReal ((3 ^ (m + 1) : ℕ) : ℝ) ≤
          (extremalModChromaticIndex (seq m) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_natCast]
      simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono hlow_enat
    have hle_ofReal :
        ENNReal.ofReal ((3 ^ (m + 1) : ℕ) : ℝ) ≤
          ENNReal.ofReal (α * (seq m : ℝ) + err (seq m)) :=
      hlow_ennreal.trans hm_ub
    have hpow_pos : (0 : ℝ) < ((3 ^ (m + 1) : ℕ) : ℝ) := by positivity
    have hrhs_pos : 0 < α * (seq m : ℝ) + err (seq m) := by
      have hpos_enn : 0 < ENNReal.ofReal (α * (seq m : ℝ) + err (seq m)) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpow_pos) hle_ofReal
      exact ENNReal.ofReal_pos.mp hpos_enn
    have hreal_le : ((3 ^ (m + 1) : ℕ) : ℝ) ≤ α * (seq m : ℝ) + err (seq m) :=
      (ENNReal.ofReal_le_ofReal_iff hrhs_pos.le).mp hle_ofReal
    have hseq_pos : (0 : ℝ) < (seq m : ℝ) := by
      have hseq_nat_pos : 0 < seq m := by
        dsimp only [seq]
        positivity
      exact Nat.cast_pos.mpr hseq_nat_pos
    have hratio : ((3 ^ (m + 1) : ℕ) : ℝ) = (3 / 2 : ℝ) * (seq m : ℝ) := by
      dsimp only [seq]
      push_cast
      ring
    rw [hratio] at hreal_le
    have hdiv : (3 / 2 : ℝ) ≤ (α * (seq m : ℝ) + err (seq m)) / (seq m : ℝ) :=
      (le_div_iff₀ hseq_pos).mpr hreal_le
    have hsplit :
        (α * (seq m : ℝ) + err (seq m)) / (seq m : ℝ) = α + err (seq m) / (seq m : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ α hseq_pos.ne']
    rwa [hsplit] at hdiv
  exact ge_of_tendsto hlim hev_le

/-- **Universal Asymptotic Slope Lower Bound (`=o` form)**: any universal asymptotic upper bound of
the form `(extremalModChromaticIndex k : ℝ≥0∞) ≤ ENNReal.ofReal (α * (k : ℝ) + err k)` eventually as
`k → ∞` with `err =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ))` must satisfy `3 / 2 ≤ α`. -/
theorem three_halves_le_of_asymptotic_upper_bound {α : ℝ} {err : ℕ → ℝ}
    (herr : err =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)))
    (hub : ∀ᶠ k in Filter.atTop,
      (extremalModChromaticIndex k : ℝ≥0∞) ≤ ENNReal.ofReal (α * (k : ℝ) + err k)) :
    (3 / 2 : ℝ) ≤ α :=
  three_halves_le_of_tendsto_div_zero_upper_bound herr.tendsto_div_nhds_zero hub

end OpenQuestionsAndSlopeLowerBound

end Papers.arxiv_2608_02239
