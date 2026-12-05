module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2608_02239.AffineGeometry
public import Papers.arxiv_2608_02239.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Deterministic Finite-Geometric Construction via Thomason's Bipartite Graphs

This module formalizes Appendix A of Xiao-Chuan Liu, Boyan Xu, and Xu Yang, *Linear Lower Bounds
for the Modular Chromatic Index* (`arXiv:2608.02239v1`,
`modk723.tex`), providing a deterministic finite-geometric
alternative (based on Thomason's construction) to the probabilistic $(3/2 - o(1))k$ lower bound for
the modular chromatic index of finite simple bipartite graphs.

## Main declarations

- **Thomason finite-geometric bipartite graph**:
  - `SimpleGraph.thomasonModGraph`, `SimpleGraph.thomasonModGraph_def`,
    `SimpleGraph.instDecidableRelThomasonModGraphAdj`,
    `SimpleGraph.thomasonModGraph_adj_inl_inl`, `SimpleGraph.thomasonModGraph_adj_inl_inr`,
    `SimpleGraph.thomasonModGraph_adj_inr_inl`, `SimpleGraph.thomasonModGraph_adj_inr_inr`,
    `SimpleGraph.isBipartiteWith_thomasonModGraph`, `SimpleGraph.isBipartite_thomasonModGraph`.
  - `SimpleGraph.degree_thomasonModGraph_inr`, `SimpleGraph.degree_thomasonModGraph_inl_zero`,
    `SimpleGraph.degree_thomasonModGraph_inl_ne_zero`, `SimpleGraph.degree_thomasonModGraph_inl_le`,
    `SimpleGraph.maxDegree_thomasonModGraph`.
  - `SimpleGraph.le_card_commonNeighbors_thomasonModGraph`,
    `SimpleGraph.modChromaticIndex_thomasonModGraph`,
    `SimpleGraph.modChromaticIndex_thomasonModGraph_of_le`.
- **Special-sequence $O(\sqrt{k_q})$ error bound**:
  - `SimpleGraph.thomason_three_halves_sub_bounds`,
    `SimpleGraph.thomasonModGraph_three_halves_sub_bounds`.
- **Prime Number Theorem prime selection and deterministic main theorem**:
  - `SimpleGraph.exists_prime_in_ratio_interval`,
    `SimpleGraph.exists_prime_thomason_modulus`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_three_halves_bounds`,
    `SimpleGraph.exists_bipartite_modChromaticIndex_three_halves_sub_littleO`,
    `SimpleGraph.exists_bipartite_seq_modChromaticIndex_div_tendsto_three_halves`.

## Source correspondence

- `modk723.tex`, Appendix A, bipartite graph construction
  (lines 1032–1055, including the geometric degree bound): `thomasonModGraph`,
  `isBipartiteWith_thomasonModGraph`, `isBipartite_thomasonModGraph`,
  `degree_thomasonModGraph_inr`, `degree_thomasonModGraph_inl_zero`,
  `degree_thomasonModGraph_inl_ne_zero`, `degree_thomasonModGraph_inl_le`, and
  `maxDegree_thomasonModGraph`.
- `modk723.tex`, Appendix A, common-neighbor lower bound and exact
  modulus evaluation (lines 1057–1106 and 1136–1163): `le_card_commonNeighbors_thomasonModGraph`,
  `modChromaticIndex_thomasonModGraph`, and `modChromaticIndex_thomasonModGraph_of_le`.
- `modk723.tex`, Appendix A, special-sequence error bound and
  Remark A.2 (lines 1108–1126 and 1174–1185): `thomason_three_halves_sub_bounds` and
  `thomasonModGraph_three_halves_sub_bounds`.
- `modk723.tex`, Appendix A, Prime Number Theorem selection and
  Theorem A.1 (`[Finite geometric construction]`, lines 961–968 and 1128–1172):
  `exists_prime_in_ratio_interval`, `exists_prime_thomason_modulus`,
  `exists_bipartite_modChromaticIndex_three_halves_bounds`,
  `exists_bipartite_modChromaticIndex_three_halves_sub_littleO`, and
  `exists_bipartite_seq_modChromaticIndex_div_tendsto_three_halves`.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2608_02239

/-! ### 1. Thomason Finite-Geometric Bipartite Graph -/

section ThomasonModGraphDef

variable {F : Type*} [Field F] [Fintype F]

/-- The Thomason finite-geometric bipartite graph `G_q` associated with a finite family `L` of
subspaces of `F × F`: its left part is `F × F`, its right part is `↥(puncturedLineUnion L)`, and
`Sum.inl x` is adjacent to `Sum.inr w` if and only if `x - w.1 ∈ puncturedLineUnion L`. -/
def thomasonModGraph (L : Finset (Submodule F (F × F))) :
    SimpleGraph ((F × F) ⊕ ↥(puncturedLineUnion L)) where
  Adj
    | Sum.inl x, Sum.inr w => x - w.1 ∈ puncturedLineUnion L
    | Sum.inr w, Sum.inl x => x - w.1 ∈ puncturedLineUnion L
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x₁ | w₁) (x₂ | w₂) h <;> exact h⟩
  loopless := ⟨by
    rintro (x | w) h <;> exact h⟩

/-- Definitional expansion of `SimpleGraph.thomasonModGraph` adjacency. -/
lemma thomasonModGraph_def (L : Finset (Submodule F (F × F)))
    (u v : (F × F) ⊕ ↥(puncturedLineUnion L)) :
    (thomasonModGraph L).Adj u v ↔
      match u, v with
      | Sum.inl x, Sum.inr w => x - w.1 ∈ puncturedLineUnion L
      | Sum.inr w, Sum.inl x => x - w.1 ∈ puncturedLineUnion L
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  cases u <;> cases v <;> rfl

/-- Decidability of adjacency in `SimpleGraph.thomasonModGraph` from `DecidableEq F`. -/
noncomputable instance instDecidableRelThomasonModGraphAdj [DecidableEq F]
    (L : Finset (Submodule F (F × F))) :
    DecidableRel (thomasonModGraph L).Adj
  | Sum.inl x, Sum.inr w => inferInstanceAs (Decidable (x - w.1 ∈ puncturedLineUnion L))
  | Sum.inr w, Sum.inl x => inferInstanceAs (Decidable (x - w.1 ∈ puncturedLineUnion L))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp, grind =]
theorem thomasonModGraph_adj_inl_inl (L : Finset (Submodule F (F × F))) (x₁ x₂ : F × F) :
    (thomasonModGraph L).Adj (Sum.inl x₁) (Sum.inl x₂) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem thomasonModGraph_adj_inl_inr (L : Finset (Submodule F (F × F))) (x : F × F)
    (w : ↥(puncturedLineUnion L)) :
    (thomasonModGraph L).Adj (Sum.inl x) (Sum.inr w) ↔ x - w.1 ∈ puncturedLineUnion L :=
  Iff.rfl

@[simp, grind =]
theorem thomasonModGraph_adj_inr_inl (L : Finset (Submodule F (F × F)))
    (w : ↥(puncturedLineUnion L)) (x : F × F) :
    (thomasonModGraph L).Adj (Sum.inr w) (Sum.inl x) ↔ x - w.1 ∈ puncturedLineUnion L :=
  Iff.rfl

@[simp, grind =]
theorem thomasonModGraph_adj_inr_inr (L : Finset (Submodule F (F × F)))
    (w₁ w₂ : ↥(puncturedLineUnion L)) :
    (thomasonModGraph L).Adj (Sum.inr w₁) (Sum.inr w₂) ↔ False :=
  Iff.rfl

/-- `thomasonModGraph L` is explicitly bipartite between `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_thomasonModGraph (L : Finset (Submodule F (F × F))) :
    (thomasonModGraph L).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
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

/-- `thomasonModGraph L` is bipartite for every subspace family `L`. -/
theorem isBipartite_thomasonModGraph (L : Finset (Submodule F (F × F))) :
    (thomasonModGraph L).IsBipartite :=
  (isBipartiteWith_thomasonModGraph L).isBipartite

end ThomasonModGraphDef

/-! ### 2. Degrees, Common Neighbors, and Exact Modular Chromatic Index -/

section ThomasonModGraphProperties

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every right-part vertex `Sum.inr w` of `thomasonModGraph L` has degree
`L.card * (Fintype.card F - 1)` when `L` consists of `1`-dimensional subspaces. -/
theorem degree_thomasonModGraph_inr {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) (w : ↥(puncturedLineUnion L)) :
    (thomasonModGraph L).degree (Sum.inr w) = L.card * (Fintype.card F - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have himg : (thomasonModGraph L).neighborFinset (Sum.inr w) =
      ((planeLineCayleyGraph L).neighborFinset w.1).map Function.Embedding.inl := by
    ext v
    cases v with
    | inl x =>
      simp only [mem_neighborFinset, thomasonModGraph_adj_inr_inl, Finset.mem_map,
        Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
        planeLineCayleyGraph_adj_iff_sub_mem]
      rw [← neg_mem_puncturedLineUnion_iff L (w.1 - x), neg_sub]
    | inr w' =>
      simp
  rw [himg, Finset.card_map, card_neighborFinset_eq_degree, degree_planeLineCayleyGraph hL]

/-- The origin `Sum.inl 0` in `thomasonModGraph L` has degree `L.card * (Fintype.card F - 1)`
when `L` consists of `1`-dimensional subspaces. -/
theorem degree_thomasonModGraph_inl_zero {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) :
    (thomasonModGraph L).degree (Sum.inl 0) = L.card * (Fintype.card F - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have himg : (thomasonModGraph L).neighborFinset (Sum.inl 0) =
      (Finset.univ : Finset ↥(puncturedLineUnion L)).map Function.Embedding.inr := by
    ext v
    cases v with
    | inl x => simp
    | inr w =>
      simp only [mem_neighborFinset, thomasonModGraph_adj_inl_inr, zero_sub,
        neg_mem_puncturedLineUnion_iff, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.inr_apply, Sum.inr.injEq, true_and]
      exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ w.2⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_coe, card_puncturedLineUnion hL]

/-- Every nonzero left-part vertex `Sum.inl x` (`x ≠ 0`) in `thomasonModGraph L` has degree
`L.card * (L.card - 1) + Fintype.card F - 2 * L.card` if `x ∈ puncturedLineUnion L`, and
`L.card * (L.card - 1)` otherwise. -/
theorem degree_thomasonModGraph_inl_ne_zero {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) {x : F × F} (hx : x ≠ 0) :
    (thomasonModGraph L).degree (Sum.inl x) =
      if x ∈ puncturedLineUnion L then
        L.card * (L.card - 1) + Fintype.card F - 2 * L.card
      else
        L.card * (L.card - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have himg : ((thomasonModGraph L).neighborFinset (Sum.inl x)).card =
      ((planeLineCayleyGraph L).neighborFinset x ∩
        (planeLineCayleyGraph L).neighborFinset 0).card := by
    have hbij : (thomasonModGraph L).neighborFinset (Sum.inl x) =
        ((planeLineCayleyGraph L).neighborFinset x ∩
          (planeLineCayleyGraph L).neighborFinset 0).attach.image
          (fun w ↦ Sum.inr ⟨w.1, by
            have hw0 : (planeLineCayleyGraph L).Adj 0 w.1 :=
              (mem_neighborFinset _ 0 w.1).mp (Finset.mem_inter.mp w.2).2
            have hneg := (planeLineCayleyGraph_adj_iff_sub_mem L 0 w.1).mp hw0
            rwa [zero_sub, neg_mem_puncturedLineUnion_iff] at hneg⟩) := by
      ext v
      cases v with
      | inl y => simp
      | inr w =>
        simp only [mem_neighborFinset, thomasonModGraph_adj_inl_inr, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_inter,
          planeLineCayleyGraph_adj_iff_sub_mem, Sum.inr.injEq]
        refine ⟨fun hxw ↦ ⟨w.1, ⟨hxw, ?_⟩, rfl⟩, ?_⟩
        · rw [zero_sub, neg_mem_puncturedLineUnion_iff]
          exact w.2
        · rintro ⟨y, ⟨hxy, _⟩, hEq⟩
          have hy : y = w.1 := congrArg Subtype.val hEq
          rwa [← hy]
    rw [hbij, Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hEq
      have hval : w₁ = w₂ := congrArg Subtype.val (Sum.inr.inj hEq)
      exact Subtype.ext hval
  rw [himg, card_commonNeighbors_planeLineCayleyGraph_eq hL hx, sub_zero]

/-- Degree bound for nonzero left-part vertices in `thomasonModGraph L` when
`L.card = thomasonLineCount (Fintype.card F)`: every `x ≠ 0` has degree at most
`s_q * (s_q - 1)`. -/
theorem degree_thomasonModGraph_inl_le {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) (hL_card : L.card = thomasonLineCount (Fintype.card F))
    {x : F × F} (hx : x ≠ 0) :
    (thomasonModGraph L).degree (Sum.inl x) ≤
      thomasonLineCount (Fintype.card F) * (thomasonLineCount (Fintype.card F) - 1) := by
  rw [degree_thomasonModGraph_inl_ne_zero hL hx, hL_card]
  have hlt := lt_two_mul_thomasonLineCount (Fintype.card F)
  split_ifs <;> omega

private lemma thomason_kq_lt_nq {q : ℕ} (hq : 5 ≤ q) :
    thomasonLineCount q * (thomasonLineCount q - 1) < thomasonLineCount q * (q - 1) := by
  have hs_pos : 0 < thomasonLineCount q := by
    have h4 := four_le_thomasonLineCount hq
    omega
  have hs_lt : thomasonLineCount q < q := thomasonLineCount_lt hq
  exact Nat.mul_lt_mul_of_pos_left (by omega) hs_pos

/-- For a Thomason line family over a finite field of order `q ≥ 5`, the maximum degree of
`thomasonModGraph L` equals `thomasonLineCount q * (q - 1)`. -/
theorem maxDegree_thomasonModGraph {L : Finset (Submodule F (F × F))}
    (hq : 5 ≤ Fintype.card F) (hL : ∀ U ∈ L, IsAtom U)
    (hL_card : L.card = thomasonLineCount (Fintype.card F)) :
    (thomasonModGraph L).maxDegree =
      thomasonLineCount (Fintype.card F) * (Fintype.card F - 1) := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (x | w)
    · by_cases hx : x = 0
      · rw [hx, degree_thomasonModGraph_inl_zero hL, hL_card]
      · exact (degree_thomasonModGraph_inl_le hL hL_card hx).trans
          (thomason_kq_lt_nq hq).le
    · rw [degree_thomasonModGraph_inr hL w, hL_card]
  · calc thomasonLineCount (Fintype.card F) * (Fintype.card F - 1)
        = (thomasonModGraph L).degree (Sum.inl 0) := by
          rw [degree_thomasonModGraph_inl_zero hL, hL_card]
      _ ≤ (thomasonModGraph L).maxDegree := (thomasonModGraph L).degree_le_maxDegree (Sum.inl 0)

/-- Common-neighbor lower bound in the punctured left part `X = (F × F) \ {0}` for distinct
right-part vertices `u ≠ v` of `thomasonModGraph L` when `q ≥ 5` and
`L.card = thomasonLineCount q`: they have at least `k_q + q - 2 * s_q - 1` common neighbors in `X`,
which strictly exceeds `2 * c_q + 1` where `c_q = n_q - k_q - 1`. -/
theorem le_card_commonNeighbors_thomasonModGraph {L : Finset (Submodule F (F × F))}
    (hq : 5 ≤ Fintype.card F) (hL : ∀ U ∈ L, IsAtom U)
    (hL_card : L.card = thomasonLineCount (Fintype.card F))
    {u v : ↥(puncturedLineUnion L)} (huv : u ≠ v) :
    let q := Fintype.card F
    let s := thomasonLineCount q
    let k := s * (s - 1)
    let n := s * (q - 1)
    let X : Finset ((F × F) ⊕ ↥(puncturedLineUnion L)) :=
      (Finset.univ.erase (0 : F × F)).map Function.Embedding.inl
    2 * (n - k - 1) + 1 ≤ k + q - 2 * s - 1 ∧
      k + q - 2 * s - 1 ≤
        ((thomasonModGraph L).neighborFinset (Sum.inr u) ∩
          (thomasonModGraph L).neighborFinset (Sum.inr v) ∩ X).card := by
  intro q s k n X
  have hs4 : 4 ≤ s := four_le_thomasonLineCount hq
  have hslt : s < q := thomasonLineCount_lt hq
  have h2s : q < 2 * s := lt_two_mul_thomasonLineCount q
  have h3s : 2 * q + 2 ≤ 3 * s := two_mul_add_two_le_three_mul_thomasonLineCount q
  have hk_lt_n : k < n := thomason_kq_lt_nq hq
  have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hcommon_eq :
      ((thomasonModGraph L).neighborFinset (Sum.inr u) ∩
          (thomasonModGraph L).neighborFinset (Sum.inr v) ∩ X).card =
        ((planeLineCayleyGraph L).neighborFinset u.1 ∩
          (planeLineCayleyGraph L).neighborFinset v.1).card - 1 := by
    have hmap :
        (thomasonModGraph L).neighborFinset (Sum.inr u) ∩
            (thomasonModGraph L).neighborFinset (Sum.inr v) ∩ X =
          (((planeLineCayleyGraph L).neighborFinset u.1 ∩
            (planeLineCayleyGraph L).neighborFinset v.1).erase 0).map
              Function.Embedding.inl := by
      ext z
      cases z with
      | inl x =>
        simp only [Finset.mem_inter, mem_neighborFinset, thomasonModGraph_adj_inr_inl, X,
          Finset.mem_map, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right,
          planeLineCayleyGraph_adj_iff_sub_mem]
        have hu : u.1 - x ∈ puncturedLineUnion L ↔ x - u.1 ∈ puncturedLineUnion L := by
          rw [← neg_mem_puncturedLineUnion_iff L (u.1 - x), neg_sub]
        have hv : v.1 - x ∈ puncturedLineUnion L ↔ x - v.1 ∈ puncturedLineUnion L := by
          rw [← neg_mem_puncturedLineUnion_iff L (v.1 - x), neg_sub]
        rw [hu, hv]
        tauto
      | inr w =>
        simp [X]
    have h0mem : (0 : F × F) ∈ (planeLineCayleyGraph L).neighborFinset u.1 ∩
        (planeLineCayleyGraph L).neighborFinset v.1 := by
      simp only [Finset.mem_inter, mem_neighborFinset, planeLineCayleyGraph_adj_iff_sub_mem,
        sub_zero]
      exact ⟨u.2, v.2⟩
    rw [hmap, Finset.card_map, Finset.card_erase_of_mem h0mem]
  constructor
  · have hmul_k : k + s = s * s := by
      dsimp only [k]
      have h1 : s - 1 + 1 = s := by omega
      calc s * (s - 1) + s = s * (s - 1 + 1) := by ring
        _ = s * s := by rw [h1]
    have hmul_n : n + s = s * q := by
      dsimp only [n]
      have h1 : q - 1 + 1 = q := by omega
      calc s * (q - 1) + s = s * (q - 1 + 1) := by ring
        _ = s * q := by rw [h1]
    have hsq_ge : s * (2 * q + 2) ≤ s * (3 * s) := Nat.mul_le_mul_left s h3s
    have h2s_le_k : 2 * s ≤ k + q := by
      have : 4 * 3 ≤ s * (s - 1) := Nat.mul_le_mul hs4 (by omega)
      have : 2 * s ≤ s * (s - 1) := by
        have h3 : 3 ≤ s - 1 := by omega
        calc 2 * s = s * 2 := Nat.mul_comm 2 s
          _ ≤ s * (s - 1) := Nat.mul_le_mul_left s (by omega)
      dsimp only [k]
      omega
    have h_alg : 2 * n + 2 * s + 1 ≤ 3 * k + q := by
      nlinarith
    omega
  · rw [hcommon_eq, card_commonNeighbors_thomason hL hL_card huv_val]
    have hq_eq : Fintype.card F = q := rfl
    have hs_eq : thomasonLineCount q = s := rfl
    have hk_eq : s * (s - 1) = k := rfl
    rw [hq_eq, hs_eq, hk_eq]
    split_ifs <;> omega

private lemma thomason_c_lt_k {q : ℕ} (hq : 5 ≤ q) :
    thomasonLineCount q * (q - 1) - thomasonLineCount q * (thomasonLineCount q - 1) - 1 <
      thomasonLineCount q * (thomasonLineCount q - 1) := by
  set s := thomasonLineCount q
  have hs4 : 4 ≤ s := four_le_thomasonLineCount hq
  have h3s : 2 * q + 2 ≤ 3 * s := two_mul_add_two_le_three_mul_thomasonLineCount q
  have hmul_k : s * (s - 1) + s = s * s := by
    have h1 : s - 1 + 1 = s := by omega
    calc s * (s - 1) + s = s * (s - 1 + 1) := by ring
      _ = s * s := by rw [h1]
  have hmul_n : s * (q - 1) + s = s * q := by
    have h1 : q - 1 + 1 = q := by omega
    calc s * (q - 1) + s = s * (q - 1 + 1) := by ring
      _ = s * q := by rw [h1]
  have hsq : s * (2 * q + 2) ≤ s * (3 * s) := Nat.mul_le_mul_left s h3s
  have h2n_lt : 2 * (s * (q - 1)) < 3 * (s * (s - 1)) + 2 := by nlinarith
  have hlt_n : s * (s - 1) < s * (q - 1) := thomason_kq_lt_nq hq
  omega

end ThomasonModGraphProperties

section ThomasonModGraphIndex

variable {F : Type*} [Field F] [Fintype F]

/-- Generalized exact modulus evaluation for `thomasonModGraph L`: for a Thomason line family over
a finite field of order `q ≥ 5` and any modulus `k` satisfying `k_q ≤ k` and `k + 1 ≤ n_q`, the
mod-`k` chromatic index of `thomasonModGraph L` equals its maximum degree `n_q = s_q * (q - 1)`. -/
theorem modChromaticIndex_thomasonModGraph_of_le {L : Finset (Submodule F (F × F))}
    (hq : 5 ≤ Fintype.card F) (hL : ∀ U ∈ L, IsAtom U)
    (hL_card : L.card = thomasonLineCount (Fintype.card F)) {k : ℕ}
    (hk_lo : thomasonLineCount (Fintype.card F) * (thomasonLineCount (Fintype.card F) - 1) ≤ k)
    (hk_hi : k + 1 ≤ thomasonLineCount (Fintype.card F) * (Fintype.card F - 1)) :
    modChromaticIndex (thomasonModGraph L) k =
      thomasonLineCount (Fintype.card F) * (Fintype.card F - 1) := by
  classical
  set q := Fintype.card F
  set s := thomasonLineCount q
  set kq := s * (s - 1)
  set n := s * (q - 1)
  set c := n - k - 1
  have hkn : k + c + 1 = n := by omega
  have hs4 : 4 ≤ s := four_le_thomasonLineCount hq
  have hk2 : 2 ≤ k := by
    have h12 : 12 ≤ kq := by
      calc 12 = 4 * 3 := by decide
        _ ≤ s * (s - 1) := Nat.mul_le_mul hs4 (by omega)
    omega
  have hc_lt : c < k := by
    have hcq : n - kq - 1 < kq := thomason_c_lt_k hq
    omega
  let Lpart : Finset ((F × F) ⊕ ↥(puncturedLineUnion L)) :=
    Finset.univ.map Function.Embedding.inl
  let Wpart : Finset ((F × F) ⊕ ↥(puncturedLineUnion L)) :=
    Finset.univ.map Function.Embedding.inr
  let Xpart : Finset ((F × F) ⊕ ↥(puncturedLineUnion L)) :=
    (Finset.univ.erase (0 : F × F)).map Function.Embedding.inl
  have hLpart_coe : (Lpart : Set ((F × F) ⊕ ↥(puncturedLineUnion L))) = Set.range Sum.inl := by
    ext v
    cases v <;> simp [Lpart]
  have hWpart_coe : (Wpart : Set ((F × F) ⊕ ↥(puncturedLineUnion L))) = Set.range Sum.inr := by
    ext v
    cases v <;> simp [Wpart]
  have hBip : (thomasonModGraph L).IsBipartiteWith (Lpart : Set _) (Wpart : Set _) := by
    rw [hLpart_coe, hWpart_coe]
    exact isBipartiteWith_thomasonModGraph L
  have hW_card : Wpart.card = k + c + 1 := by
    rw [hkn]
    simp [Wpart, card_puncturedLineUnion hL, hL_card, n, s, q]
  have hW_deg : ∀ w ∈ Wpart, (thomasonModGraph L).degree w = k + c + 1 := by
    intro w hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    rw [hkn, Function.Embedding.inr_apply]
    simpa [n, s, q, hL_card] using degree_thomasonModGraph_inr hL u
  have hX_sub : Xpart ⊆ Lpart :=
    Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hX_deg : ∀ x ∈ Xpart, (thomasonModGraph L).degree x ≤ k := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    exact (degree_thomasonModGraph_inl_le hL hL_card hy0).trans hk_lo
  have h_codeg : ∀ u ∈ Wpart, ∀ v ∈ Wpart, u ≠ v →
      2 * c + 1 ≤
        ((thomasonModGraph L).neighborFinset u ∩
          (thomasonModGraph L).neighborFinset v ∩ Xpart).card := by
    intro u hu v hv huv
    obtain ⟨u', _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg Function.Embedding.inr h)
    obtain ⟨h1, h2⟩ := le_card_commonNeighbors_thomasonModGraph hq hL hL_card huv'
    have hcle : c ≤ n - kq - 1 := by omega
    calc 2 * c + 1 ≤ 2 * (n - kq - 1) + 1 := by omega
      _ ≤ kq + q - 2 * s - 1 := h1
      _ ≤ ((thomasonModGraph L).neighborFinset (Sum.inr u') ∩
            (thomasonModGraph L).neighborFinset (Sum.inr v') ∩ Xpart).card := h2
  have hΔ : (thomasonModGraph L).maxDegree = k + c + 1 := by
    rw [hkn]
    exact maxDegree_thomasonModGraph hq hL hL_card
  rw [← hkn]
  exact modChromaticIndex_eq_of_codegree hk2 hc_lt hBip hW_card hW_deg hX_sub hX_deg h_codeg hΔ

/-- Exact modulus evaluation of `thomasonModGraph L` at its native modulus `k_q = s_q * (s_q - 1)`:
`(thomasonModGraph L).modChromaticIndex (s_q * (s_q - 1)) = s_q * (q - 1)`. -/
theorem modChromaticIndex_thomasonModGraph {L : Finset (Submodule F (F × F))}
    (hq : 5 ≤ Fintype.card F) (hL : ∀ U ∈ L, IsAtom U)
    (hL_card : L.card = thomasonLineCount (Fintype.card F)) :
    modChromaticIndex (thomasonModGraph L)
        (thomasonLineCount (Fintype.card F) * (thomasonLineCount (Fintype.card F) - 1)) =
      thomasonLineCount (Fintype.card F) * (Fintype.card F - 1) :=
  modChromaticIndex_thomasonModGraph_of_le hq hL hL_card le_rfl (thomason_kq_lt_nq hq)

end ThomasonModGraphIndex

/-! ### 3. Special-Sequence `O(√k_q)` Error Bounds -/

section SpecialSequenceBounds

/-- Along the special sequence `k_q = s_q * (s_q - 1)` and `n_q = s_q * (q - 1)` for `q ≥ 5`,
the discrepancy `(3 / 2) * k_q - n_q` lies in `[s_q / 2, (3 / 2) * s_q]`, and in particular is at
most `3 * √k_q`. -/
theorem thomason_three_halves_sub_bounds {q : ℕ} (hq : 5 ≤ q) :
    let s := thomasonLineCount q
    let k := s * (s - 1)
    let n := s * (q - 1)
    (1 / 2 : ℝ) * (s : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ∧
      (3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) ≤ (3 / 2 : ℝ) * (s : ℝ) ∧
      (3 / 2 : ℝ) * (s : ℝ) ≤ 3 * Real.sqrt (k : ℝ) := by
  intro s k n
  have hs4 : 4 ≤ s := four_le_thomasonLineCount hq
  have h3s_lo : 2 * q + 2 ≤ 3 * s := two_mul_add_two_le_three_mul_thomasonLineCount q
  have h3s_hi : 3 * s - 2 * q ≤ 4 := three_mul_thomasonLineCount_sub_le_four q
  have h3s_lo_r : (2 : ℝ) * (q : ℝ) + 2 ≤ 3 * (s : ℝ) := by exact_mod_cast h3s_lo
  have h3s_hi_r : (3 : ℝ) * (s : ℝ) ≤ 2 * (q : ℝ) + 4 := by
    have : 3 * s ≤ 2 * q + 4 := by omega
    exact_mod_cast this
  have hk_r : (k : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have hn_r : (n : ℝ) = (s : ℝ) * ((q : ℝ) - 1) := by
    dsimp only [n]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hdiff : (3 / 2 : ℝ) * (k : ℝ) - (n : ℝ) =
      (s : ℝ) * ((3 / 2 : ℝ) * (s : ℝ) - (q : ℝ) - 1 / 2) := by
    rw [hk_r, hn_r]
    ring
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff]
    have hfac : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (s : ℝ) - (q : ℝ) - 1 / 2 := by linarith
    nlinarith
  · rw [hdiff]
    have hfac : (3 / 2 : ℝ) * (s : ℝ) - (q : ℝ) - 1 / 2 ≤ 3 / 2 := by linarith
    nlinarith
  · have hsq : ((s : ℝ) / 2) ^ 2 ≤ (k : ℝ) := by
      rw [hk_r]
      have hs4_r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
      nlinarith
    have hsqrt : (s : ℝ) / 2 ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (s : ℝ) / 2)]
      exact Real.sqrt_le_sqrt hsq
    linarith

/-- Graph-level `O(√k_q)` bound along the special sequence `k_q = s_q * (s_q - 1)`: for a Thomason
line family `L` over a finite field `F` of order `q ≥ 5`, the mod-`k_q` chromatic index
`(thomasonModGraph L).modChromaticIndex k_q` deviates below `(3 / 2) * k_q` by at least `s_q / 2`
and at most `(3 / 2) * s_q ≤ 3 * √k_q`. -/
theorem thomasonModGraph_three_halves_sub_bounds {F : Type*} [Field F] [Fintype F]
    {L : Finset (Submodule F (F × F))} (hq : 5 ≤ Fintype.card F) (hL : ∀ U ∈ L, IsAtom U)
    (hL_card : L.card = thomasonLineCount (Fintype.card F)) :
    let q := Fintype.card F
    let s := thomasonLineCount q
    let k := s * (s - 1)
    (1 / 2 : ℝ) * (s : ℝ) ≤
        (3 / 2 : ℝ) * (k : ℝ) - (modChromaticIndex (thomasonModGraph L) k : ℝ) ∧
      (3 / 2 : ℝ) * (k : ℝ) - (modChromaticIndex (thomasonModGraph L) k : ℝ) ≤
        (3 / 2 : ℝ) * (s : ℝ) ∧
      (3 / 2 : ℝ) * (s : ℝ) ≤ 3 * Real.sqrt (k : ℝ) := by
  intro q s k
  have hχ : modChromaticIndex (thomasonModGraph L) k = s * (q - 1) :=
    modChromaticIndex_thomasonModGraph hq hL hL_card
  rw [hχ]
  exact thomason_three_halves_sub_bounds hq

end SpecialSequenceBounds

/-! ### 4. Prime Number Theorem Selection and Deterministic Construction -/

section PrimeSelectionAndMainTheorem

private lemma tendsto_log_div_log_const_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (2 / c))] with x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hcx2 : 2 ≤ c * x := by
    have hx_c : 2 / c ≤ x := (le_max_right _ _).trans hx
    have hmul := mul_le_mul_of_nonneg_left hx_c hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at hmul
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  field_simp [hlogx]

/-- By the rational Prime Number Theorem, for every ratio `η ∈ (0, 1)`, eventually for all
sufficiently large real `x` there exists a prime `p` with `(1 - η) * x < p ≤ x`. -/
theorem exists_prime_in_ratio_interval {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ (1 - η) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  set c : ℝ := 1 - η
  have hc0 : 0 < c := by linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hc_term :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
        atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_const_mul hc0)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max (2 : ℝ) (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hx_c : 2 / c ≤ x := (le_max_right _ _).trans hx
      have hmul := mul_le_mul_of_nonneg_left hx_c hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, hc0.ne', hlogx, hlogcx]
  have hdiff :
      Tendsto
        (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ)) /
          (x / Real.log x)) atTop (𝓝 η) := by
    have hsub := hPNT.sub hc_term
    have h1c : (1 : ℝ) - c = η := by dsimp only [c]; ring
    rw [h1c] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hpos_ev := hdiff.eventually (Ioi_mem_nhds hη0)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hpos_ev] with x hx2 hpos
  have hquot_pos : 0 < x / Real.log x :=
    div_pos (by linarith) (Real.log_pos (by linarith))
  have hsub_pos : (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ) := by
    have hmul := mul_pos hpos hquot_pos
    rwa [div_mul_cancel₀ _ hquot_pos.ne'] at hmul
  have hcx_le : c * x ≤ x := by nlinarith
  have hy_nonneg : 0 ≤ x - c * x := sub_nonneg.mpr hcx_le
  have hcard_eq := Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub (c * x) hy_nonneg
  rw [add_sub_cancel] at hcard_eq
  have hcard_pos : 0 < ((Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    have hreal : (0 : ℝ) < (((Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
      linarith
    exact_mod_cast hreal
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  have hcx_nonneg : 0 ≤ c * x := by nlinarith
  have hmem := (Nat.mem_primes_Ioc_floor_iff hcx_nonneg hy_nonneg).mp
    (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hmem
  exact ⟨p, hmem.1, hmem.2.1, hmem.2.2⟩

private lemma thomason_kq_le_of_le {q : ℕ} {x : ℝ} (hq : (q : ℝ) ≤ x) (hx : 1 ≤ x) :
    ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) ≤
      (4 / 9 : ℝ) * x ^ 2 + 2 * x + 1 := by
  have hs_le : (thomasonLineCount q : ℝ) ≤ (2 / 3 : ℝ) * (q : ℝ) + 4 / 3 := by
    have h : 3 * thomasonLineCount q ≤ 2 * q + 4 := by
      have := three_mul_thomasonLineCount_sub_le_four q
      omega
    have hr : (3 : ℝ) * (thomasonLineCount q : ℝ) ≤ 2 * (q : ℝ) + 4 := by exact_mod_cast h
    linarith
  have hs_pos : 1 ≤ thomasonLineCount q := by
    have := two_mul_add_two_le_three_mul_thomasonLineCount q
    omega
  rw [Nat.cast_mul, Nat.cast_sub hs_pos, Nat.cast_one]
  have hs_nonneg : (0 : ℝ) ≤ (thomasonLineCount q : ℝ) := Nat.cast_nonneg _
  have hs_le_x : (thomasonLineCount q : ℝ) ≤ (2 / 3 : ℝ) * x + 4 / 3 := by linarith
  nlinarith

private lemma thomason_kq_ge_of_ge {q : ℕ} {y : ℝ} (hq : y ≤ (q : ℝ)) (hy : 1 ≤ y) :
    (4 / 9 : ℝ) * y ^ 2 - (2 / 3 : ℝ) * y ≤
      ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) := by
  have hs_ge : (2 / 3 : ℝ) * (q : ℝ) + 2 / 3 ≤ (thomasonLineCount q : ℝ) := by
    have h := two_mul_add_two_le_three_mul_thomasonLineCount q
    have hr : (2 : ℝ) * (q : ℝ) + 2 ≤ 3 * (thomasonLineCount q : ℝ) := by exact_mod_cast h
    linarith
  have hs_pos : 1 ≤ thomasonLineCount q := by
    have := two_mul_add_two_le_three_mul_thomasonLineCount q
    omega
  rw [Nat.cast_mul, Nat.cast_sub hs_pos, Nat.cast_one]
  have hs_ge_y : (2 / 3 : ℝ) * y + 2 / 3 ≤ (thomasonLineCount q : ℝ) := by linarith
  nlinarith

/-- For every `δ > 0`, for all sufficiently large integers `k` there exists a prime `q ≥ 5` whose
Thomason modulus `k_q = s_q * (s_q - 1)` satisfies `(1 - δ) * k ≤ k_q ≤ k`. -/
theorem exists_prime_thomason_modulus {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧
        thomasonLineCount q * (thomasonLineCount q - 1) ≤ k ∧
        (1 - δ) * (k : ℝ) ≤ ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) := by
  set δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  set η : ℝ := δ' / 8
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  have hη_le_half : η ≤ 1 / 2 := by dsimp only [η]; linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (exists_prime_in_ratio_interval hη0 hη1)
  set R : ℝ := max (max X₀ 100) (64 / δ')
  have hR_ge_X₀ : X₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_100 : (100 : ℝ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge_inv : 64 / δ' ≤ R := le_max_right _ _
  have hδR : 64 ≤ δ' * R := by
    have hmul := mul_le_mul_of_nonneg_left hR_ge_inv hδ'0.le
    rwa [mul_div_cancel₀ _ hδ'0.ne'] at hmul
  let k₀ : ℕ := ⌈R ^ 2⌉₊ + 1
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hk_r : R ^ 2 ≤ (k : ℝ) := by
    have h1 : R ^ 2 ≤ (⌈R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈R ^ 2⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hRpos : (0 : ℝ) < R := by linarith
    have hsq : 0 < R ^ 2 := sq_pos_of_pos hRpos
    linarith
  set sk : ℝ := Real.sqrt (k : ℝ)
  have hsk_nonneg : 0 ≤ sk := Real.sqrt_nonneg _
  have hsk_sq : sk ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hsk_ge_R : R ≤ sk := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ R)]
    exact Real.sqrt_le_sqrt hk_r
  set x : ℝ := (3 / 2 : ℝ) * sk - 4
  have hx_ge_R : R ≤ x := by dsimp only [x]; linarith
  have hx_ge_100 : 100 ≤ x := hR_ge_100.trans hx_ge_R
  have hx_ge_X₀ : X₀ ≤ x := hR_ge_X₀.trans hx_ge_R
  obtain ⟨q, hq_prime, hq_lo, hq_hi⟩ := hX₀ x hx_ge_X₀
  set y : ℝ := (1 - η) * x
  have hy_ge_50 : 50 ≤ y := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - η := by linarith
    have h2 : (1 / 2 : ℝ) * 100 ≤ (1 - η) * x :=
      mul_le_mul h1 hx_ge_100 (by norm_num) (by linarith)
    dsimp only [y]
    linarith
  have hq5 : 5 ≤ q := by
    have h5q : (5 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast h5q
  have hkq_le_r : ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
    have h1 := thomason_kq_le_of_le hq_hi (by linarith : (1 : ℝ) ≤ x)
    have hsq : (4 / 9 : ℝ) * x ^ 2 + 2 * x + 1 ≤ sk ^ 2 := by
      have hid : sk ^ 2 - ((4 / 9 : ℝ) * x ^ 2 + 2 * x + 1) = (7 / 3 : ℝ) * sk - 1 / 9 := by
        dsimp only [x]
        ring
      linarith
    linarith
  have hkq_le : thomasonLineCount q * (thomasonLineCount q - 1) ≤ k := by
    exact_mod_cast hkq_le_r
  have hkq_ge : (1 - δ) * (k : ℝ) ≤
      ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) := by
    have h1 := thomason_kq_ge_of_ge hq_lo.le (by linarith : (1 : ℝ) ≤ y)
    have hδsk : 64 ≤ δ' * sk := by
      have hmul := mul_le_mul_of_nonneg_left hsk_ge_R hδ'0.le
      linarith
    have h_4_le : (4 : ℝ) ≤ η * ((3 / 2 : ℝ) * sk) := by
      have hηsk : 8 ≤ η * sk := by dsimp only [η]; linarith
      linarith
    have hx_lo : (1 - η) * ((3 / 2 : ℝ) * sk) ≤ x := by dsimp only [x]; linarith
    have hy_lo : (1 - 2 * η) * ((3 / 2 : ℝ) * sk) ≤ y := by
      have hsq1 : 1 - 2 * η ≤ (1 - η) ^ 2 := by
        have : 0 ≤ η ^ 2 := sq_nonneg η
        linarith
      calc (1 - 2 * η) * ((3 / 2 : ℝ) * sk)
          ≤ (1 - η) ^ 2 * ((3 / 2 : ℝ) * sk) :=
            mul_le_mul_of_nonneg_right hsq1 (by linarith)
        _ = (1 - η) * ((1 - η) * ((3 / 2 : ℝ) * sk)) := by ring
        _ ≤ (1 - η) * x := mul_le_mul_of_nonneg_left hx_lo (by linarith)
    have h_y2 : (1 - 4 * η) * (k : ℝ) ≤ (4 / 9 : ℝ) * y ^ 2 := by
      have hsq2 : 1 - 4 * η ≤ (1 - 2 * η) ^ 2 := by
        have : 0 ≤ (2 * η) ^ 2 := sq_nonneg (2 * η)
        linarith
      have hnonneg_lhs : 0 ≤ (1 - 2 * η) * ((3 / 2 : ℝ) * sk) :=
        mul_nonneg (by dsimp only [η]; linarith) (by linarith)
      have hy_sq : ((1 - 2 * η) * ((3 / 2 : ℝ) * sk)) ^ 2 ≤ y ^ 2 := by
        simpa only [sq] using mul_le_mul hy_lo hy_lo hnonneg_lhs (by linarith)
      have hcalc : (4 / 9 : ℝ) * ((1 - 2 * η) * ((3 / 2 : ℝ) * sk)) ^ 2 =
          (1 - 2 * η) ^ 2 * (k : ℝ) := by
        calc (4 / 9 : ℝ) * ((1 - 2 * η) * ((3 / 2 : ℝ) * sk)) ^ 2
            = (1 - 2 * η) ^ 2 * sk ^ 2 := by ring
          _ = (1 - 2 * η) ^ 2 * (k : ℝ) := by rw [hsk_sq]
      have hmul_k : (1 - 4 * η) * (k : ℝ) ≤ (1 - 2 * η) ^ 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hsq2 hk_pos.le
      linarith
    have h_ylin : (2 / 3 : ℝ) * y ≤ (δ' / 2) * (k : ℝ) := by
      have hy_le_x : y ≤ x := by
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) (by linarith : 0 ≤ x)
        dsimp only [y]
        linarith
      have hy_le_s : y ≤ (3 / 2 : ℝ) * sk := by dsimp only [x] at hy_le_x; linarith
      have h2sk : 2 * sk ≤ δ' * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hδsk hsk_nonneg
        calc 2 * sk ≤ 64 * sk := by linarith
          _ ≤ (δ' * sk) * sk := hmul
          _ = δ' * sk ^ 2 := by ring
          _ = δ' * (k : ℝ) := by rw [hsk_sq]
      linarith
    have h1δ : (1 - δ) * (k : ℝ) ≤ (1 - δ') * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    have hη_k : (1 - δ') * (k : ℝ) = (1 - 4 * η) * (k : ℝ) - (δ' / 2) * (k : ℝ) := by
      dsimp only [η]
      ring
    linarith
  exact ⟨q, hq_prime, hq5, hkq_le, hkq_ge⟩

private lemma thomason_kq_five :
    thomasonLineCount 5 * (thomasonLineCount 5 - 1) = 12 := by
  have h1 : 3 * thomasonLineCount 5 ≥ 12 := two_mul_add_two_le_three_mul_thomasonLineCount 5
  have h2 : 3 * thomasonLineCount 5 - 10 ≤ 4 := three_mul_thomasonLineCount_sub_le_four 5
  have h3 : thomasonLineCount 5 = 4 := by omega
  rw [h3]

private lemma thomason_kq_mono {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) :
    thomasonLineCount q₁ * (thomasonLineCount q₁ - 1) ≤
      thomasonLineCount q₂ * (thomasonLineCount q₂ - 1) := by
  have hs : thomasonLineCount q₁ ≤ thomasonLineCount q₂ := by
    have h2a := two_mul_add_two_le_three_mul_thomasonLineCount q₂
    have h1b := three_mul_thomasonLineCount_sub_le_four q₁
    omega
  exact Nat.mul_le_mul hs (Nat.sub_le_sub_right hs 1)

private lemma thomason_le_of_kq_le {q k : ℕ} (hq : 5 ≤ q)
    (hkq : thomasonLineCount q * (thomasonLineCount q - 1) ≤ k) : q ≤ k := by
  have hs4 : 4 ≤ thomasonLineCount q := four_le_thomasonLineCount hq
  have h2s : q < 2 * thomasonLineCount q := lt_two_mul_thomasonLineCount q
  have hmul : 2 * thomasonLineCount q ≤ thomasonLineCount q * (thomasonLineCount q - 1) := by
    calc 2 * thomasonLineCount q = thomasonLineCount q * 2 := Nat.mul_comm _ _
      _ ≤ thomasonLineCount q * (thomasonLineCount q - 1) :=
        Nat.mul_le_mul_left _ (by omega)
  omega

private def thomasonPrimeCandidates (k : ℕ) : Finset ℕ :=
  (Finset.Icc 5 k).filter
    (fun q ↦ Nat.Prime q ∧ thomasonLineCount q * (thomasonLineCount q - 1) ≤ k)

private lemma thomasonPrimeCandidates_nonempty {k : ℕ} (hk : 12 ≤ k) :
    (thomasonPrimeCandidates k).Nonempty := by
  refine ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide, ?_⟩⟩
  rw [thomason_kq_five]
  exact hk

private def maxThomasonPrime (k : ℕ) : ℕ :=
  if h : 12 ≤ k then (thomasonPrimeCandidates k).max' (thomasonPrimeCandidates_nonempty h) else 5

private lemma maxThomasonPrime_prime (k : ℕ) : Nat.Prime (maxThomasonPrime k) := by
  unfold maxThomasonPrime
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ (thomasonPrimeCandidates_nonempty h))).2.1
  · decide

private lemma five_le_maxThomasonPrime (k : ℕ) : 5 ≤ maxThomasonPrime k := by
  unfold maxThomasonPrime
  split_ifs with h
  · exact (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Finset.max'_mem _ (thomasonPrimeCandidates_nonempty h))).1).1
  · decide

private lemma maxThomasonPrime_kq_le {k : ℕ} (hk : 12 ≤ k) :
    thomasonLineCount (maxThomasonPrime k) * (thomasonLineCount (maxThomasonPrime k) - 1) ≤ k := by
  unfold maxThomasonPrime
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (thomasonPrimeCandidates_nonempty hk))).2.2

private lemma le_maxThomasonPrime_of_prime {k q : ℕ} (hk : 12 ≤ k) (hq_prime : Nat.Prime q)
    (hq5 : 5 ≤ q) (hkq : thomasonLineCount q * (thomasonLineCount q - 1) ≤ k) :
    q ≤ maxThomasonPrime k := by
  unfold maxThomasonPrime
  split_ifs
  refine Finset.le_max' _ q ?_
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hq5, thomason_le_of_kq_le hq5 hkq⟩, hq_prime, hkq⟩

private lemma maxThomasonPrime_kq_div_tendsto_one :
    Tendsto
      (fun k : ℕ ↦
        ((thomasonLineCount (maxThomasonPrime k) *
          (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_prime_thomason_modulus (δ := ε / 2) (by linarith)
  refine ⟨max k₀ 12, fun k hk ↦ ?_⟩
  have hk_k₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk_12 : 12 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨q, hq_prime, hq5, hkq_le, hkq_ge⟩ := hk₀ k hk_k₀
  have hq_le_max : q ≤ maxThomasonPrime k := le_maxThomasonPrime_of_prime hk_12 hq_prime hq5 hkq_le
  have hkq_mono :
      ((thomasonLineCount q * (thomasonLineCount q - 1) : ℕ) : ℝ) ≤
        ((thomasonLineCount (maxThomasonPrime k) *
          (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) := by
    exact_mod_cast thomason_kq_mono hq_le_max
  have hmax_le :
      ((thomasonLineCount (maxThomasonPrime k) *
        (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast maxThomasonPrime_kq_le hk_12
  rw [Real.dist_eq]
  have hdiv_le :
      ((thomasonLineCount (maxThomasonPrime k) *
        (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr hmax_le
  have hdiv_ge :
      1 - ε / 2 ≤
        ((thomasonLineCount (maxThomasonPrime k) *
          (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma maxThomasonPrime_nq_div_tendsto_three_halves :
    Tendsto
      (fun k : ℕ ↦
        ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) / (k : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  have hk_div := maxThomasonPrime_kq_div_tendsto_one
  have hsqrt_div : Tendsto (fun k : ℕ ↦ 3 * Real.sqrt (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (3 : ℝ) * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 (3 * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 3
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    calc 3 * (Real.sqrt (k : ℝ))⁻¹
        = (3 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
          field_simp [hsqrt_ne]
      _ = 3 * Real.sqrt (k : ℝ) / (k : ℝ) := by rw [hsq]
  have hlo_cast : Tendsto
      (fun k : ℕ ↦
        (3 / 2 : ℝ) *
          (((thomasonLineCount (maxThomasonPrime k) *
            (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) / (k : ℝ)) -
        3 * Real.sqrt (k : ℝ) / (k : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
    have h := (hk_div.const_mul (3 / 2 : ℝ)).sub hsqrt_div
    have hval : (3 / 2 : ℝ) * 1 - 0 = 3 / 2 := by ring
    rwa [hval] at h
  have hhi_cast : Tendsto
      (fun k : ℕ ↦
        (3 / 2 : ℝ) *
          (((thomasonLineCount (maxThomasonPrime k) *
            (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) / (k : ℝ)))
      atTop (𝓝 (3 / 2 : ℝ)) := by
    have h := hk_div.const_mul (3 / 2 : ℝ)
    have hval : (3 / 2 : ℝ) * 1 = 3 / 2 := by ring
    rwa [hval] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_cast hhi_cast ?_ ?_
  · filter_upwards [eventually_ge_atTop 12] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hq5 := five_le_maxThomasonPrime k
    obtain ⟨_, hmid, hsqrt⟩ := thomason_three_halves_sub_bounds hq5
    have hkq_le :
        ((thomasonLineCount (maxThomasonPrime k) *
          (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast maxThomasonPrime_kq_le hk
    have hsqrt_mono :
        Real.sqrt
          ((thomasonLineCount (maxThomasonPrime k) *
            (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt hkq_le
    have hnum :
        (3 / 2 : ℝ) *
          ((thomasonLineCount (maxThomasonPrime k) *
            (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) -
          3 * Real.sqrt (k : ℝ) ≤
        ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hk_pos.le
    rwa [sub_div, mul_div_assoc] at hdiv
  · filter_upwards [eventually_ge_atTop 12] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hq5 := five_le_maxThomasonPrime k
    obtain ⟨hlo_s, _, _⟩ := thomason_three_halves_sub_bounds hq5
    have hs_nonneg : (0 : ℝ) ≤ (thomasonLineCount (maxThomasonPrime k) : ℝ) :=
      Nat.cast_nonneg _
    have hnum :
        ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) ≤
        (3 / 2 : ℝ) *
          ((thomasonLineCount (maxThomasonPrime k) *
            (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hk_pos.le
    rwa [mul_div_assoc] at hdiv

private lemma eventually_add_one_le_maxThomasonPrime_nq :
    ∀ᶠ k : ℕ in atTop,
      k + 1 ≤ thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) := by
  have hgt : ∀ᶠ k : ℕ in atTop,
      (5 / 4 : ℝ) <
        ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) / (k : ℝ) :=
    maxThomasonPrime_nq_div_tendsto_three_halves.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 4, hgt] with k hk4 hratio
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmul : (5 / 4 : ℝ) * (k : ℝ) <
      ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) :=
    (lt_div_iff₀ hk_pos).mp hratio
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hreal : ((k + 1 : ℕ) : ℝ) ≤
      ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  exact_mod_cast hreal

private instance instFactMaxThomasonPrime (k : ℕ) : Fact (Nat.Prime (maxThomasonPrime k)) :=
  ⟨maxThomasonPrime_prime k⟩

private noncomputable def canonicalThomasonFamily (k : ℕ) :
    Finset (Submodule (ZMod (maxThomasonPrime k))
      (ZMod (maxThomasonPrime k) × ZMod (maxThomasonPrime k))) :=
  Classical.choose
    (exists_thomasonLineFamily (F := ZMod (maxThomasonPrime k))
      (by simpa [ZMod.card] using five_le_maxThomasonPrime k))

private lemma canonicalThomasonFamily_spec (k : ℕ) :
    (canonicalThomasonFamily k).card = thomasonLineCount (maxThomasonPrime k) ∧
      ∀ U ∈ canonicalThomasonFamily k, IsAtom U := by
  have hspec := Classical.choose_spec
    (exists_thomasonLineFamily (F := ZMod (maxThomasonPrime k))
      (by simpa [ZMod.card] using five_le_maxThomasonPrime k))
  simpa [canonicalThomasonFamily, ZMod.card] using hspec

private noncomputable abbrev canonicalThomasonVertex (k : ℕ) : Type :=
  (ZMod (maxThomasonPrime k) × ZMod (maxThomasonPrime k)) ⊕
    ↥(puncturedLineUnion (F := ZMod (maxThomasonPrime k)) (canonicalThomasonFamily k))

private noncomputable abbrev canonicalThomasonGraph (k : ℕ) :
    SimpleGraph (canonicalThomasonVertex k) :=
  thomasonModGraph (F := ZMod (maxThomasonPrime k)) (canonicalThomasonFamily k)

private lemma canonicalThomasonGraph_spec {k : ℕ} (hk12 : 12 ≤ k)
    (hk_hi : k + 1 ≤ thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1)) :
    (canonicalThomasonGraph k).IsBipartite ∧
      (canonicalThomasonGraph k).maxDegree =
        thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) ∧
      modChromaticIndex (canonicalThomasonGraph k) k =
        thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) := by
  have hcard_F : Fintype.card (ZMod (maxThomasonPrime k)) = maxThomasonPrime k := ZMod.card _
  have hq5 : 5 ≤ Fintype.card (ZMod (maxThomasonPrime k)) := by
    rw [hcard_F]
    exact five_le_maxThomasonPrime k
  obtain ⟨hL_card, hL_atom⟩ := canonicalThomasonFamily_spec k
  have hL_card' : (canonicalThomasonFamily k).card =
      thomasonLineCount (Fintype.card (ZMod (maxThomasonPrime k))) := by
    rwa [hcard_F]
  have hk_lo' :
      thomasonLineCount (Fintype.card (ZMod (maxThomasonPrime k))) *
        (thomasonLineCount (Fintype.card (ZMod (maxThomasonPrime k))) - 1) ≤ k := by
    rw [hcard_F]
    exact maxThomasonPrime_kq_le hk12
  have hk_hi' :
      k + 1 ≤
        thomasonLineCount (Fintype.card (ZMod (maxThomasonPrime k))) *
          (Fintype.card (ZMod (maxThomasonPrime k)) - 1) := by
    rwa [hcard_F]
  refine ⟨isBipartite_thomasonModGraph (canonicalThomasonFamily k), ?_, ?_⟩
  · simpa [hcard_F] using maxDegree_thomasonModGraph hq5 hL_atom hL_card'
  · simpa [hcard_F] using
      modChromaticIndex_thomasonModGraph_of_le hq5 hL_atom hL_card' hk_lo' hk_hi'

/-- **Deterministic finite-geometric construction (`Tendsto` sequence form)**: there exists a
threshold `k₀ ≥ 1` and a sequence of finite simple bipartite graphs `G k` such that
`Δ(G k) = χ'_k(G k)` for all `k ≥ k₀` and `χ'_k(G k) / k → 3 / 2` as `k → ∞`. -/
theorem exists_bipartite_seq_modChromaticIndex_div_tendsto_three_halves :
    ∃ (k₀ : ℕ) (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (G : ∀ k, SimpleGraph (V k))
      (_ : ∀ k, DecidableRel (G k).Adj),
      1 ≤ k₀ ∧
      (∀ k ≥ k₀, (G k).IsBipartite ∧ (G k).maxDegree = modChromaticIndex (G k) k) ∧
      Tendsto (fun k : ℕ ↦ (modChromaticIndex (G k) k : ℝ) / (k : ℝ))
        atTop (𝓝 (3 / 2 : ℝ)) := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp eventually_add_one_le_maxThomasonPrime_nq
  let k₀ : ℕ := max K₁ 12
  refine ⟨k₀, canonicalThomasonVertex, fun k ↦ inferInstance,
    canonicalThomasonGraph, fun k ↦ inferInstance, by omega, ?_, ?_⟩
  · intro k hk
    obtain ⟨hbip, hΔ, hχ⟩ := canonicalThomasonGraph_spec
      ((le_max_right K₁ 12).trans hk) (hK₁ k ((le_max_left K₁ 12).trans hk))
    exact ⟨hbip, hΔ.trans hχ.symm⟩
  · refine maxThomasonPrime_nq_div_tendsto_three_halves.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨_, _, hχ⟩ := canonicalThomasonGraph_spec
      ((le_max_right K₁ 12).trans hk) (hK₁ k ((le_max_left K₁ 12).trans hk))
    rw [hχ]

/-- **Deterministic finite-geometric construction (two-sided linear bounds)**: for every `ε > 0`,
there exists `k₀ ≥ 1` such that for all `k ≥ k₀`, there exists a finite simple bipartite graph `G`
satisfying `G.maxDegree = modChromaticIndex G k` and
`(3 / 2 - ε) * k ≤ modChromaticIndex G k ≤ (3 / 2) * k`. -/
theorem exists_bipartite_modChromaticIndex_three_halves_bounds :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree = modChromaticIndex G k ∧
        (3 / 2 - ε) * (k : ℝ) ≤ (modChromaticIndex G k : ℝ) ∧
        (modChromaticIndex G k : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp eventually_add_one_le_maxThomasonPrime_nq
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp maxThomasonPrime_nq_div_tendsto_three_halves ε hε
  refine ⟨max (max K₁ K₂) 12, by omega, fun k hk ↦ ?_⟩
  have hk12 : 12 ≤ k := (le_max_right _ _).trans hk
  have hkK₁ : K₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkK₂ : K₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  obtain ⟨hbip, hΔ, hχ⟩ := canonicalThomasonGraph_spec hk12 (hK₁ k hkK₁)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdist := hK₂ k hkK₂
  rw [Real.dist_eq] at hdist
  have hkq_le_r :
      ((thomasonLineCount (maxThomasonPrime k) *
        (thomasonLineCount (maxThomasonPrime k) - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast maxThomasonPrime_kq_le hk12
  obtain ⟨hlo_s, _, _⟩ := thomason_three_halves_sub_bounds (five_le_maxThomasonPrime k)
  have hs_nonneg : (0 : ℝ) ≤ (thomasonLineCount (maxThomasonPrime k) : ℝ) := Nat.cast_nonneg _
  refine ⟨canonicalThomasonVertex k, inferInstance, canonicalThomasonGraph k, inferInstance,
    hbip, hΔ.trans hχ.symm, ?_, ?_⟩
  · rw [hχ]
    have hlt_left := (abs_lt.mp hdist).1
    have h1 : 3 / 2 - ε <
        ((thomasonLineCount (maxThomasonPrime k) * (maxThomasonPrime k - 1) : ℕ) : ℝ) /
          (k : ℝ) := by
      linarith
    exact ((lt_div_iff₀ hk_pos).mp h1).le
  · rw [hχ]
    linarith

/-- **Deterministic finite-geometric construction (`ε`–`k₀` form)**: for every `ε > 0`, there
exists `k₀ ≥ 1` such that for all `k ≥ k₀`, there exists a finite simple bipartite graph `G` with
`G.maxDegree = modChromaticIndex G k` and `|modChromaticIndex G k - (3 / 2) * k| ≤ ε * k`. -/
theorem exists_bipartite_modChromaticIndex_three_halves_sub_littleO :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree = modChromaticIndex G k ∧
        |(modChromaticIndex G k : ℝ) - (3 / 2 : ℝ) * (k : ℝ)| ≤ ε * (k : ℝ) := by
  intro ε hε
  obtain ⟨k₀, hk₀, h⟩ := exists_bipartite_modChromaticIndex_three_halves_bounds ε hε
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨V, instF, G, instD, hbip, hΔ, hlo, hhi⟩ := h k hk
  refine ⟨V, instF, G, instD, hbip, hΔ, ?_⟩
  rw [abs_of_nonpos (by linarith)]
  linarith

end PrimeSelectionAndMainTheorem

end Papers.arxiv_2608_02239
