module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_16921.BipartiteMatching
public import Papers.arxiv_2606_16921.Defs
public import Papers.arxiv_2606_16921.GraphPrelims

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of Theorem 1.2 and Corollaries 1.3–1.4 to Proposition 3.1

This module formalizes Subsection 3.1 ("Proof of Theorem 1.2 from Proposition 3.1") and the
Section 1 corollaries of Eli Berger and Ron Holzman, *A sharp bound on the integrality gap in the
$3$-set cover problem* (`arXiv:2606.16921v1`).

## Main declarations

- **Proposition 3.1 predicate**: `Papers.arxiv_2606_16921.PropCoverHolds`,
  `Papers.arxiv_2606_16921.propCoverHolds_def`, `Papers.arxiv_2606_16921.propCoverHolds_iff`.
- **Condition `(b')` relaxation**:
  `Papers.arxiv_2606_16921.propCover_relaxed_of_propCover`.
- **Theorem 1.2 (`\label{thm:3/2}`, `3`-uniform and general rank-`3`)**:
  `Papers.arxiv_2606_16921.three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_three_halves_fracWeight_of_propCover`,
  `Papers.arxiv_2606_16921.edgeCoverNum_le_three_halves_fracEdgeCoverNum_of_propCover`,
  `Papers.arxiv_2606_16921.edgeCoverNum_div_fracEdgeCoverNum_le_three_halves_of_propCover`.
- **Corollaries 1.3 and 1.4**:
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_of_exact_of_propCover`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_real_of_exact_of_propCover`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.edgeCoverNum_le_half_of_regular_of_propCover`,
  `Papers.arxiv_2606_16921.Hypergraph.IsUniform.
    edgeCoverNum_le_half_real_of_regular_of_propCover`.

## Source correspondence

Corresponds to Section 1 (lines 42–52) and Subsection 3.1 (lines 168–230) of
`3_cover.tex` (`arXiv:2606.16921v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def)

/-! ### Proposition 3.1 Statement -/

/-- Statement of Proposition 3.1 in universe `u`: every finite spanning
edge-covering hypergraph `H` of maximum rank at most `3` whose shadow graph `shadowGraph H` is
factor-critical and which admits an exact fractional edge cover `f` with `lowWeight H f < 1`
satisfies `edgeCoverNum H ≤ (Nat.card V - 1) / 2`. -/
def PropCoverHolds.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (H : Hypergraph V),
    IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 →
    (shadowGraph H).IsFactorCritical →
    (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) →
    edgeCoverNum H ≤ (Nat.card V - 1) / 2

lemma propCoverHolds_def.{u} :
    PropCoverHolds.{u} ↔
      ∀ {V : Type u} [Finite V] (H : Hypergraph V),
        IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 →
        (shadowGraph H).IsFactorCritical →
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) →
        edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
  Iff.rfl

@[simp, grind =]
theorem propCoverHolds_iff.{u} :
    PropCoverHolds.{u} ↔
      ∀ {V : Type u} [Finite V] (H : Hypergraph V),
        IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 →
        (shadowGraph H).IsFactorCritical →
        (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ lowWeight H f < 1) →
        edgeCoverNum H ≤ (Nat.card V - 1) / 2 :=
  Iff.rfl

/-! ### Part 1: Condition `(b')` Relaxation of Proposition 3.1 -/

section ConditionBPrime

private lemma vertexCoverWeight_eq_lowWeightAt_add_three {V : Type*} [Finite V]
    (H : Hypergraph V) (hrank : HasMaxRankLe H 3) (f : Set V → ℝ) (v : V) :
    vertexCoverWeight H f v =
      lowWeightAt H f v +
        by classical exact ∑ e ∈ (edgesOfCard H 3).filter (fun e ↦ v ∈ e), f e := by
  classical
  rw [vertexCoverWeight_def, lowWeightAt_def,
    ← Finset.sum_union (Finset.disjoint_left.mpr fun e h12 h3 ↦ by
      have := (Finset.mem_filter.mp h12).2.1
      have := (mem_edgesOfCard.mp (Finset.mem_filter.mp h3).1).2; omega)]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_union, mem_edgeFinset, mem_edgesOfCard]
  refine ⟨fun ⟨heE, hve⟩ ↦ ?_, fun h ↦ h.elim (fun x ↦ ⟨x.1, x.2.2⟩) (fun x ↦ ⟨x.1.1, x.2⟩)⟩
  have := (hrank e heE).2; have := (Set.ncard_pos (hrank e heE).1).mpr ⟨v, hve⟩
  by_cases h3 : e.ncard = 3
  · exact Or.inr ⟨⟨heE, h3⟩, hve⟩
  · exact Or.inl ⟨heE, by omega, hve⟩

private noncomputable def reassignHypergraph {V : Type*} (H : Hypergraph V) (v₀ : V) :
    Hypergraph V where
  vertexSet := V(H)
  edgeSet := E(H) ∪ {s : Set V | ∃ e ∈ E(H), e.ncard = 3 ∧ v₀ ∈ e ∧ s = e \ {v₀}}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro s (hs | ⟨e, he, -, -, rfl⟩)
    · exact H.subset_vertexSet_of_mem_edgeSet hs
    · exact Set.sdiff_subset.trans (H.subset_vertexSet_of_mem_edgeSet he)

private lemma reassignHypergraph_props {V : Type*} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3) (v₀ : V) :
    IsSpanning (reassignHypergraph H v₀) ∧ IsEdgeCovering (reassignHypergraph H v₀) ∧
      HasMaxRankLe (reassignHypergraph H v₀) 3 ∧
      shadowGraph (reassignHypergraph H v₀) = shadowGraph H ∧
      edgeCoverNum H ≤ edgeCoverNum (reassignHypergraph H v₀) := by
  have hcov' : IsEdgeCovering (reassignHypergraph H v₀) := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hcov v hv; exact ⟨e, Or.inl he, hve⟩
  have hrank' : HasMaxRankLe (reassignHypergraph H v₀) 3 := by
    rintro s (hs | ⟨e, he, hc3, hv₀, rfl⟩)
    · exact hrank s hs
    · exact ⟨(hrank e he).1.sdiff, by rw [Set.ncard_sdiff_singleton_of_mem hv₀, hc3]; omega⟩
  refine ⟨hspan, hcov', hrank', ?_, edgeCoverNum_le_of_contained hcov' Set.Subset.rfl ?_⟩
  · ext u w
    rw [shadowGraph_adj_iff_exists_mem hrank', shadowGraph_adj_iff_exists_mem hrank]
    exact ⟨fun ⟨hne, s, hs, hu, hw⟩ ↦ hs.elim (fun he ↦ ⟨hne, s, he, hu, hw⟩)
        (fun ⟨e, he, _, _, hse⟩ ↦ ⟨hne, e, he, (hse ▸ hu).1, (hse ▸ hw).1⟩),
      fun ⟨hne, e, he, hu, hw⟩ ↦ ⟨hne, e, Or.inl he, hu, hw⟩⟩
  · rintro s (hs | ⟨e, he, -, -, rfl⟩)
    · exact ⟨s, hs, Set.Subset.rfl⟩
    · exact ⟨e, he, Set.sdiff_subset⟩

private lemma exists_step_reduce_extraCover {V : Type*} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hrank : HasMaxRankLe H 3) {f : Set V → ℝ} (hf : IsFracEdgeCover H f)
    (hlow : lowWeight H f + extraCover H f < 1) {v₀ : V}
    (hv₀ : 0 < extraCoverAt H f v₀) :
    ∃ (H₁ : Hypergraph V) (f₁ : Set V → ℝ),
      IsSpanning H₁ ∧ IsEdgeCovering H₁ ∧ HasMaxRankLe H₁ 3 ∧
      shadowGraph H₁ = shadowGraph H ∧ edgeCoverNum H ≤ edgeCoverNum H₁ ∧
      IsFracEdgeCover H₁ f₁ ∧ lowWeight H₁ f₁ + extraCover H₁ f₁ < 1 ∧
      (by classical
          exact ((vertexFinset H₁).filter (fun v ↦ 0 < extraCoverAt H₁ f₁ v)).card <
            ((vertexFinset H).filter (fun v ↦ 0 < extraCoverAt H f v)).card) := by
  classical
  let α : ℝ := extraCoverAt H f v₀
  let E3v : Finset (Set V) := (edgesOfCard H 3).filter (fun e ↦ v₀ ∈ e)
  let W3 : ℝ := ∑ e ∈ E3v, f e
  have hα_le : α ≤ extraCover H f := Finset.single_le_sum (f := fun v ↦ extraCoverAt H f v)
    (fun v hv ↦ sub_nonneg.mpr (hf.2 v (mem_vertexFinset.mp hv)))
    (mem_vertexFinset.mpr (hspan ▸ Set.mem_univ v₀))
  have hlowAt_le : lowWeightAt H f v₀ ≤ lowWeight H f := lowWeightAt_le_lowWeight hf.1 v₀
  have hvwt : vertexCoverWeight H f v₀ = 1 + α := by simp [α, extraCoverAt_def]
  have hvwt_split : 1 + α = lowWeightAt H f v₀ + W3 := by
    rw [← hvwt, vertexCoverWeight_eq_lowWeightAt_add_three H hrank f v₀]
  have hα_lt_W3 : α < W3 := by linarith
  have hW3_pos : 0 < W3 := lt_trans hv₀ hα_lt_W3
  let r : ℝ := α / W3
  have hr_nonneg : 0 ≤ r := div_nonneg (le_of_lt hv₀) (le_of_lt hW3_pos)
  have hr_le_one : r ≤ 1 := (div_le_one hW3_pos).mpr (le_of_lt hα_lt_W3)
  have hrW3 : r * W3 = α := div_mul_cancel₀ α (ne_of_gt hW3_pos)
  let H₁ : Hypergraph V := reassignHypergraph H v₀
  let f₁ : Set V → ℝ := fun s ↦
    (if s ∈ E(H) then f s else 0) - (if s ∈ E3v then r * f s else 0) +
      ∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0
  have he_diff_mem : ∀ e ∈ E3v, e \ {v₀} ∈ edgeFinset H₁ := fun e he ↦ by
    obtain ⟨heE, hc3⟩ := mem_edgesOfCard.mp (Finset.mem_filter.mp he).1
    exact mem_edgeFinset.mpr (Or.inr ⟨e, heE, hc3, (Finset.mem_filter.mp he).2, rfl⟩)
  have he_diff_card : ∀ e ∈ E3v, (e \ {v₀}).ncard = 2 := fun e he ↦ by
    rw [Set.ncard_sdiff_singleton_of_mem (Finset.mem_filter.mp he).2,
      (mem_edgesOfCard.mp (Finset.mem_filter.mp he).1).2]
  have hf₁_nonneg : ∀ s ∈ E(H₁), 0 ≤ f₁ s := by
    intro s _; dsimp only [f₁]
    have hsum_nn : 0 ≤ ∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0 :=
      Finset.sum_nonneg fun e he ↦ by
        split_ifs
        · exact mul_nonneg hr_nonneg (hf.1 e (mem_edgesOfCard.mp (Finset.mem_filter.mp he).1).1)
        · exact le_rfl
    by_cases hs3 : s ∈ E3v
    · have hsE : s ∈ E(H) := (mem_edgesOfCard.mp (Finset.mem_filter.mp hs3).1).1
      simp only [hsE, hs3, ↓reduceIte]
      have h1r : 0 ≤ (1 - r) * f s := mul_nonneg (sub_nonneg.mpr hr_le_one) (hf.1 s hsE)
      linarith
    · simp only [hs3, ↓reduceIte]
      have hbase : 0 ≤ if s ∈ E(H) then f s else 0 := by
        split_ifs with hsE
        · exact hf.1 s hsE
        · exact le_rfl
      linarith
  have hvwt_eq : ∀ v : V,
      vertexCoverWeight H₁ f₁ v = vertexCoverWeight H f v - (if v = v₀ then α else 0) := by
    intro v; rw [vertexCoverWeight_eq_sum_ite]
    have hsplit : (∑ s ∈ edgeFinset H₁, if v ∈ s then f₁ s else 0) =
        (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E(H) then f s else 0) else 0) -
        (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E3v then r * f s else 0) else 0) +
        ∑ s ∈ edgeFinset H₁, if v ∈ s then (∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0)
          else 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [f₁]; split_ifs <;> ring
    have ht1 : (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E(H) then f s else 0) else 0) =
        vertexCoverWeight H f v := by
      have hlhs : (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E(H) then f s else 0) else 0) =
          ∑ s ∈ (edgeFinset H₁).filter (fun s ↦ v ∈ s ∧ s ∈ E(H)), f s := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hvs : v ∈ s <;> by_cases hsE : s ∈ E(H) <;> simp [hvs, hsE]
      rw [hlhs, vertexCoverWeight_def]; congr 1; ext s
      simp only [Finset.mem_filter, mem_edgeFinset]
      exact ⟨fun ⟨_, hvs, hsE⟩ ↦ ⟨hsE, hvs⟩, fun ⟨hsE, hvs⟩ ↦ ⟨Or.inl hsE, hvs, hsE⟩⟩
    have ht2 : (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E3v then r * f s else 0) else 0) =
        r * ∑ e ∈ E3v, if v ∈ e then f e else 0 := by
      have hrewrite :
          (∑ s ∈ edgeFinset H₁, if v ∈ s then (if s ∈ E3v then r * f s else 0) else 0) =
            ∑ s ∈ (edgeFinset H₁).filter (fun s ↦ v ∈ s ∧ s ∈ E3v), r * f s := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hvs : v ∈ s <;> by_cases hs3 : s ∈ E3v <;> simp [hvs, hs3]
      have hsub : (edgeFinset H₁).filter (fun s ↦ v ∈ s ∧ s ∈ E3v) =
          E3v.filter (fun e ↦ v ∈ e) := by
        ext s; simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨fun ⟨_, hvs, hs3⟩ ↦ ⟨hs3, hvs⟩, fun ⟨hs3, hvs⟩ ↦
          ⟨Or.inl (mem_edgesOfCard.mp (Finset.mem_filter.mp hs3).1).1, hvs, hs3⟩⟩
      rw [hrewrite, hsub, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
    have ht3 : (∑ s ∈ edgeFinset H₁,
        if v ∈ s then (∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0) else 0) =
        r * ∑ e ∈ E3v, if v ∈ e \ {v₀} then f e else 0 := by
      have hpush : (∑ s ∈ edgeFinset H₁,
          if v ∈ s then (∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0) else 0) =
          ∑ s ∈ edgeFinset H₁, ∑ e ∈ E3v, if v ∈ s ∧ s = e \ {v₀} then r * f e else 0 :=
        Finset.sum_congr rfl fun s _ ↦ by by_cases hvs : v ∈ s <;> simp [hvs]
      rw [hpush, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_eq_single (e \ {v₀})]
      · by_cases hv : v ∈ e \ {v₀} <;> simp [hv]
      · intro s _ hsne; simp [hsne]
      · intro hnot; exact (hnot (he_diff_mem e he)).elim
    rw [hsplit, ht1, ht2, ht3]
    by_cases hvv₀ : v = v₀
    · have hsum2 : (∑ e ∈ E3v, if v ∈ e then f e else 0) = W3 :=
        Finset.sum_congr rfl fun e he ↦ by rw [hvv₀]; simp [(Finset.mem_filter.mp he).2]
      have hsum3 : (∑ e ∈ E3v, if v ∈ e \ {v₀} then f e else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by rw [hvv₀]; simp
      rw [hsum2, hsum3, hrW3, ite_eq_left_iff.mpr fun h ↦ (h hvv₀).elim, hvv₀]; linarith [hvwt]
    · have hsum_eq : (∑ e ∈ E3v, if v ∈ e \ {v₀} then f e else 0) =
          ∑ e ∈ E3v, if v ∈ e then f e else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by simp [hvv₀]
      rw [hsum_eq, ite_eq_right_iff.mpr fun h ↦ (hvv₀ h).elim]; ring
  have hf₁_cov : IsFracEdgeCover H₁ f₁ := ⟨hf₁_nonneg, fun v hv ↦ by
    rw [hvwt_eq]; by_cases hvv₀ : v = v₀
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hvv₀).elim, hvv₀]; linarith [hvwt]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hvv₀ h).elim, sub_zero]; exact hf.2 v hv⟩
  have hlow₁ : lowWeight H₁ f₁ = lowWeight H f + α := by
    rw [lowWeight_def]; dsimp only [f₁]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : (∑ s ∈ (edgeFinset H₁).filter (fun s ↦ s.ncard = 1 ∨ s.ncard = 2),
        if s ∈ E(H) then f s else 0) = lowWeight H f := by
      rw [← Finset.sum_filter, lowWeight_def]; congr 1; ext s
      simp only [Finset.mem_filter, mem_edgeFinset]
      exact ⟨fun ⟨⟨_, hcard⟩, hsE⟩ ↦ ⟨hsE, hcard⟩, fun ⟨hsE, hcard⟩ ↦ ⟨⟨Or.inl hsE, hcard⟩, hsE⟩⟩
    have ht2 : (∑ s ∈ (edgeFinset H₁).filter (fun s ↦ s.ncard = 1 ∨ s.ncard = 2),
        if s ∈ E3v then r * f s else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      by_cases hs3 : s ∈ E3v
      · have := (Finset.mem_filter.mp hs).2
        have := (mem_edgesOfCard.mp (Finset.mem_filter.mp hs3).1).2; omega
      · simp [hs3]
    have ht3 : (∑ s ∈ (edgeFinset H₁).filter (fun s ↦ s.ncard = 1 ∨ s.ncard = 2),
        ∑ e ∈ E3v, if s = e \ {v₀} then r * f e else 0) = α := by
      rw [Finset.sum_comm, ← hrW3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_eq_single (e \ {v₀})]
      · simp
      · intro s _ hsne; simp [hsne]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨he_diff_mem e he, Or.inr (he_diff_card e he)⟩)).elim
    rw [ht1, ht2, ht3]; ring
  have hextra₁ : extraCover H₁ f₁ = extraCover H f - α := by
    rw [extraCover_def, extraCover_def]
    have hv₀_mem : v₀ ∈ vertexFinset H := mem_vertexFinset.mpr (hspan ▸ Set.mem_univ v₀)
    have hsum_eq : (∑ v ∈ vertexFinset H, extraCoverAt H₁ f₁ v) =
        ∑ v ∈ vertexFinset H, (extraCoverAt H f v - if v = v₀ then α else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by simp only [extraCoverAt_def, hvwt_eq]; ring
    exact hsum_eq.trans (by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (vertexFinset H) v₀ (fun _ ↦ α),
        ite_eq_left_iff.mpr fun h ↦ (h hv₀_mem).elim])
  have hcard_lt : ((vertexFinset H₁).filter (fun v ↦ 0 < extraCoverAt H₁ f₁ v)).card <
      ((vertexFinset H).filter (fun v ↦ 0 < extraCoverAt H f v)).card := by
    refine Finset.card_lt_card ⟨fun v hv ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hvV, hpos⟩ := Finset.mem_filter.mp hv
      simp only [extraCoverAt_def, hvwt_eq] at hpos
      by_cases hvv₀ : v = v₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hvv₀).elim, hvv₀] at hpos; linarith [hvwt]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hvv₀ h).elim, sub_zero] at hpos
        exact Finset.mem_filter.mpr ⟨hvV, hpos⟩
    · have hv₀_in : v₀ ∈ (vertexFinset H).filter (fun v ↦ 0 < extraCoverAt H f v) :=
        Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (hspan ▸ Set.mem_univ v₀), hv₀⟩
      have hpos := (Finset.mem_filter.mp (hsub hv₀_in)).2
      simp only [extraCoverAt_def, hvwt_eq, ↓reduceIte] at hpos; linarith [hvwt]
  obtain ⟨hsp₁, hcov₁, hrk₁, hsh₁, hrho₁⟩ := reassignHypergraph_props hspan hcov hrank v₀
  exact ⟨H₁, f₁, hsp₁, hcov₁, hrk₁, hsh₁, hrho₁, hf₁_cov, by linarith, hcard_lt⟩

end ConditionBPrime

/-- Generalized Proposition 3.1 (`3_cover.tex`, lines 183–184): if Proposition 3.1 holds in
universe `u`, then its conclusion `edgeCoverNum H ≤ (Nat.card V - 1) / 2` still holds when
condition `(b)` is relaxed to a fractional edge cover `f` with `lowWeight H f + extraCover H f < 1`.
-/
theorem propCover_relaxed_of_propCover.{u} (hprop : PropCoverHolds.{u})
    {V : Type u} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    (hfc : (shadowGraph H).IsFactorCritical)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f)
    (hlow : lowWeight H f + extraCover H f < 1) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  classical
  have hind : ∀ (n : ℕ) (H' : Hypergraph V) (f' : Set V → ℝ),
      ((vertexFinset H').filter (fun v ↦ 0 < extraCoverAt H' f' v)).card = n →
      IsSpanning H' → IsEdgeCovering H' → HasMaxRankLe H' 3 →
      (shadowGraph H').IsFactorCritical → IsFracEdgeCover H' f' →
      lowWeight H' f' + extraCover H' f' < 1 → edgeCoverNum H' ≤ (Nat.card V - 1) / 2 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H' f' hcard hspan' hcov' hrank' hfc' hf' hlow'
      by_cases hex : ∃ v₀ ∈ vertexFinset H', 0 < extraCoverAt H' f' v₀
      · obtain ⟨v₀, _, hv₀⟩ := hex
        obtain ⟨H₁, f₁, hspan₁, hcov₁, hrank₁, hsh₁, hrho, hf₁, hlow₁, hlt⟩ :=
          exists_step_reduce_extraCover hspan' hcov' hrank' hf' hlow' hv₀
        exact hrho.trans (ih _ (hcard ▸ hlt) H₁ f₁ rfl hspan₁ hcov₁ hrank₁ (hsh₁ ▸ hfc') hf₁ hlow₁)
      · push Not at hex
        have hextra0 : extraCover H' f' = 0 := by
          rw [extraCover_def]
          refine Finset.sum_eq_zero fun v hv ↦ le_antisymm (hex v hv) ?_
          exact sub_nonneg.mpr (hf'.2 v (mem_vertexFinset.mp hv))
        exact hprop H' hspan' hcov' hrank' hfc'
          ⟨f', (extraCover_eq_zero_iff hf').mp hextra0, by linarith⟩
  exact hind _ H f rfl hspan hcov hrank hfc hf hlow

/-! ### Part 2: Theorem 1.2 for `3`-Uniform Hypergraphs -/

section ThreeUniform

private lemma exists_finset_subset_edgeSet_cover_of_isMatchOn_full {V : Type*}
    {H : Hypergraph V} {S : Finset V} {m : V → Option V}
    (hm : (shadowGraph H).IsMatchOn S m) (hcard : matchedOn S m = S.card) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (S : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      2 * C.card ≤ S.card := by
  classical
  have hall : ∀ v ∈ S, (m v).isSome = true := fun v hv ↦
    (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S)
      (by rw [← matchedOn_def, hcard])).symm ▸ hv : v ∈ S.filter (fun v ↦ (m v).isSome))).2
  let pairOf : V → Finset V := fun x ↦ ({x, (m x).getD x} : Finset V)
  let P : Finset (Finset V) := S.image pairOf
  have hpair_prop : ∀ x ∈ S, ∃ y ∈ S, m x = some y ∧ m y = some x ∧
      (shadowGraph H).Adj x y ∧ pairOf x = {x, y} := by
    intro x hx; obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (hall x hx)
    exact ⟨y, (hm.1 x y hxy).2.1, hxy, hm.2 x y hxy, (hm.1 x y hxy).2.2, by simp [pairOf, hxy]⟩
  have hfiber : ∀ p ∈ P, (S.filter (fun x ↦ pairOf x = p)).card = 2 := by
    intro p hp; obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hyS, hxy, hyx, hadj, hp_eq⟩ := hpair_prop x hxS
    have hpy_eq : pairOf y = {x, y} := by
      simp only [pairOf, hyx, Option.getD_some]; exact Finset.pair_comm y x
    have hfib_eq : S.filter (fun z ↦ pairOf z = pairOf x) = {x, y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hzp⟩ ↦ ?_, ?_⟩
      · rw [hp_eq] at hzp
        have hzin : z ∈ ({x, y} : Finset V) := hzp ▸ Finset.mem_insert_self z _
        simpa using hzin
      · rintro (rfl | rfl)
        · exact ⟨hxS, rfl⟩
        · exact ⟨hyS, hpy_eq.trans hp_eq.symm⟩
    rw [hfib_eq, Finset.card_pair hadj.ne]
  have hScard_eq : S.card = 2 * P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pairOf) (t := P)
      (fun x hx ↦ Finset.mem_image_of_mem pairOf hx),
      Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_edge : ∀ p : Finset V, ∃ e : Set V, p ∈ P → e ∈ E(H) ∧ (p : Set V) ⊆ e := by
    intro p; by_cases hp : p ∈ P
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, _, _, _, hadj, hp_eq⟩ := hpair_prop x hxS
      obtain ⟨_, e, heE, _, hxe, hye⟩ := shadowGraph_adj_iff.mp hadj
      refine ⟨e, fun _ ↦ ⟨heE, fun z hz ↦ ?_⟩⟩
      rw [hp_eq] at hz; simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · exact ⟨∅, fun h ↦ (hp h).elim⟩
  choose g hg using hex_edge
  refine ⟨P.image g, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hg p hpP).1
  · intro v hvS; have hpP := Finset.mem_image_of_mem pairOf hvS
    exact ⟨g (pairOf v), Finset.mem_coe.mpr (Finset.mem_image_of_mem g hpP),
      (hg (pairOf v) hpP).2 (by simp [pairOf])⟩
  · calc 2 * (P.image g).card ≤ 2 * P.card := Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = S.card := hScard_eq.symm

private lemma exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical
    {V : Type*} [Finite V] [DecidableEq V] {H : Hypergraph V} {K : Finset V} {v₀ : V}
    (hv₀K : v₀ ∈ K) (hfc : ((shadowGraph H).induce (K : Set V)).IsFactorCritical) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      ((K.erase v₀ : Finset V) : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧ 2 * C.card ≤ K.card - 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨m, hm_ind, hcard_ind⟩ :=
    (_root_.Papers.arxiv_2606_16921.SimpleGraph.isFactorCritical_iff_forall_exists_isMatchOn
      ((shadowGraph H).induce (K : Set V))).mp hfc ⟨v₀, hv₀K⟩
  let m' : V → Option V := fun v ↦ if hv : v ∈ K then (m ⟨v, hv⟩).map Subtype.val else none
  have hm' : (shadowGraph H).IsMatchOn (K.erase v₀) m' := by
    refine ⟨fun u w huw ↦ ?_, fun u w huw ↦ ?_⟩
    · simp only [m'] at huw; split_ifs at huw with hu
      cases hmu : m ⟨u, hu⟩ with
      | none => rw [hmu] at huw; cases huw
      | some y =>
        rw [hmu] at huw; simp only [Option.map_some, Option.some.injEq] at huw; subst huw
        have h1 := (hm_ind.1 ⟨u, hu⟩ y hmu).1; have h2 := (hm_ind.1 ⟨u, hu⟩ y hmu).2.1
        simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq] at h1 h2
        exact ⟨Finset.mem_erase.mpr ⟨h1.1, hu⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ h2.1 (Subtype.ext h), y.2⟩, (hm_ind.1 ⟨u, hu⟩ y hmu).2.2⟩
    · simp only [m'] at huw ⊢; split_ifs at huw with hu
      cases hmu : m ⟨u, hu⟩ with
      | none => rw [hmu] at huw; cases huw
      | some y =>
        rw [hmu] at huw; simp only [Option.map_some, Option.some.injEq] at huw
        have hyK : y.1 ∈ K := y.2
        rw [← huw]; simp [hyK, hm_ind.2 ⟨u, hu⟩ y hmu]
  have hcard' : matchedOn (K.erase v₀) m' = (K.erase v₀).card := by
    have hbij : (K.erase v₀).filter (fun v ↦ (m' v).isSome) =
        ((Finset.univ : Finset (K : Set V)).erase ⟨v₀, hv₀K⟩ |>.filter
          (fun x ↦ (m x).isSome)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_univ,
        and_true, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hvne, hvK⟩, hs⟩ ↦ ⟨⟨v, hvK⟩, ⟨fun h ↦ hvne (congrArg Subtype.val h),
        by simpa [m', hvK] using hs⟩, rfl⟩,
        fun ⟨x, ⟨hxne, hs⟩, hvx⟩ ↦ ⟨⟨fun h ↦ hxne (Subtype.ext (hvx.trans h)), hvx ▸ x.2⟩,
          by subst hvx; simpa [m', x.2] using hs⟩⟩
    rw [matchedOn_def, hbij, Finset.card_map, ← matchedOn_def, hcard_ind,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_erase_of_mem hv₀K]
  obtain ⟨C₁, hC₁E, hC₁cov, hC₁card⟩ :=
    exists_finset_subset_edgeSet_cover_of_isMatchOn_full hm' hcard'
  rw [Finset.card_erase_of_mem hv₀K] at hC₁card
  exact ⟨C₁, hC₁E, hC₁cov, hC₁card⟩

private lemma exists_finset_subset_edgeSet_cover_of_isFactorCritical {V : Type*} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {K : Finset V} (hKne : K.Nonempty)
    (hfc : ((shadowGraph H).induce (K : Set V)).IsFactorCritical) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      2 * C.card ≤ K.card + 1 := by
  classical
  obtain ⟨v₀, hv₀K⟩ := hKne
  obtain ⟨C₁, hC₁E, hC₁cov, hC₁card⟩ :=
    exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical hv₀K hfc
  obtain ⟨e₀, he₀E, hv₀e₀⟩ := hcov v₀ (hspan ▸ Set.mem_univ v₀)
  refine ⟨insert e₀ C₁, ?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heC₁
    · exact he₀E
    · exact hC₁E heC₁
  · intro v hvK; by_cases hvv₀ : v = v₀
    · exact ⟨e₀, Finset.mem_coe.mpr (Finset.mem_insert_self e₀ C₁), hvv₀ ▸ hv₀e₀⟩
    · obtain ⟨e, heC₁, hve⟩ := hC₁cov (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvv₀, hvK⟩))
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem heC₁), hve⟩
  · have h1 := Finset.card_insert_le e₀ C₁; have h2 := Finset.card_pos.mpr ⟨v₀, hv₀K⟩; omega

private lemma highComps_deficiency_bound {V : Type*} [Fintype V]
    {H : Hypergraph V} (hu : H.IsUniform 3) (hspan : IsSpanning H)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) {S : Finset (Finset V)}
    (hS_sub : ∀ K ∈ S, K ∈ (shadowGraph H).gallaiEdmondsComps Finset.univ)
    (hS_high : ∀ K ∈ S,
      1 ≤ lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) +
        extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) :
    (S.card : ℝ) ≤
      (((by classical exact ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
        ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u) : Finset V).card : ℝ) + extraCover H f := by
  classical
  let G := shadowGraph H
  let A := G.gallaiEdmondsA Finset.univ
  let NA : Finset V := ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
    ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u
  obtain ⟨hCbasic, _, hCdisj, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  let edgeCross : Finset V → Finset (Set V) := fun K ↦
    (edgeFinset H).filter fun e ↦ (e ∩ (K : Set V)).Nonempty ∧ (e \ (K : Set V)).Nonempty
  have hcross_disj : (S : Set (Finset V)).PairwiseDisjoint edgeCross := by
    intro K₁ hK₁ K₂ hK₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heE, ⟨v₁, hv₁e, hv₁K₁⟩, _⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, ⟨v₂, hv₂e, hv₂K₂⟩, _⟩ := Finset.mem_filter.mp he₂
    have hv₁₂ : v₁ ≠ v₂ := fun heq ↦
      Finset.disjoint_left.mp (hCdisj (hS_sub K₁ hK₁) (hS_sub K₂ hK₂) hne) hv₁K₁ (heq ▸ hv₂K₂)
    have hadj : G.Adj v₁ v₂ := shadowGraph_adj_iff.mpr
      ⟨hv₁₂, e, mem_edgeFinset.mp heE, Or.inr (hu.ncard_eq (mem_edgeFinset.mp heE)), hv₁e, hv₂e⟩
    rcases gallaiEdmonds_adj_mem_comp_or_A (hS_sub K₁ hK₁) hv₁K₁ (Finset.mem_univ v₂) hadj with
      hv₂_in | hv₂A
    · exact Finset.disjoint_left.mp (hCdisj (hS_sub K₁ hK₁) (hS_sub K₂ hK₂) hne) hv₂_in hv₂K₂
    · exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        ((hCbasic K₂ (hS_sub K₂ hK₂)).2.1 hv₂K₂) hv₂A
  have hcross_sub : S.biUnion edgeCross ⊆ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e) := by
    intro e he; obtain ⟨K, hKS, heK⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heE, ⟨v, hve, hvK⟩, ⟨u, hue, huK⟩⟩ := Finset.mem_filter.mp heK
    have hadj : G.Adj v u := shadowGraph_adj_iff.mpr
      ⟨fun heq ↦ huK (heq ▸ hvK), e, mem_edgeFinset.mp heE,
        Or.inr (hu.ncard_eq (mem_edgeFinset.mp heE)), hve, hue⟩
    have huA : u ∈ A := by
      rcases gallaiEdmonds_adj_mem_comp_or_A (hS_sub K hKS) hvK (Finset.mem_univ u) hadj with
        huK' | huA
      · exact (huK huK').elim
      · exact huA
    exact Finset.mem_filter.mpr ⟨heE, u, Finset.mem_filter.mpr ⟨huA, K, hKS, v, hvK, hadj⟩, hue⟩
  have hsum_low :
      (∑ K ∈ S, lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) ≤
        (NA.card : ℝ) + ∑ u ∈ NA, extraCoverAt H f u := by
    have h1 : (∑ K ∈ S, lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) ≤
        ∑ e ∈ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e), f e := by
      calc (∑ K ∈ S, lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f))
          = ∑ K ∈ S, ∑ e ∈ edgeCross K, f e :=
            Finset.sum_congr rfl fun K _ ↦ IsUniform.traceWeight_lowWeight_eq hu (K : Set V) f
        _ = ∑ e ∈ S.biUnion edgeCross, f e := (Finset.sum_biUnion hcross_disj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcross_sub fun e he _ ↦
            hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    have h2 : (∑ e ∈ (edgeFinset H).filter (fun e ↦ ∃ u ∈ NA, u ∈ e), f e) ≤
        ∑ u ∈ NA, vertexCoverWeight H f u := by
      rw [Finset.sum_filter]
      have hswap : (∑ u ∈ NA, vertexCoverWeight H f u) =
          ∑ e ∈ edgeFinset H, ∑ u ∈ NA, if u ∈ e then f e else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ vertexCoverWeight_eq_sum_ite H f u
      rw [hswap]; refine Finset.sum_le_sum fun e he ↦ ?_; split_ifs with hex
      · obtain ⟨u₀, hu₀NA, hu₀e⟩ := hex
        conv_lhs => rw [show f e = if u₀ ∈ e then f e else 0 by simp [hu₀e]]
        exact Finset.single_le_sum (f := fun u ↦ if u ∈ e then f e else 0)
          (fun u _ ↦ by split_ifs <;> [exact hf.1 e (mem_edgeFinset.mp he); exact le_rfl]) hu₀NA
      · exact Finset.sum_nonneg fun u _ ↦ by
          split_ifs <;> [exact hf.1 e (mem_edgeFinset.mp he); exact le_rfl]
    have h3 : (∑ u ∈ NA, vertexCoverWeight H f u) =
        (NA.card : ℝ) + ∑ u ∈ NA, extraCoverAt H f u := by
      rw [Finset.sum_congr rfl (fun u _ ↦ show vertexCoverWeight H f u = 1 + extraCoverAt H f u by
        simp [extraCoverAt_def]), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [h1, h2, h3]
  have hsum_extra :
      (∑ K ∈ S, extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) =
        ∑ v ∈ S.biUnion id, extraCoverAt H f v := by
    rw [Finset.sum_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj (hS_sub K₁ hK₁) (hS_sub K₂ hK₂) hne]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [traceWeight_extraCover_eq]; congr 1; ext v
    simp only [Finset.mem_filter, mem_vertexFinset, id_eq]; rw [hspan]
    exact and_iff_right (Set.mem_univ v)
  have hdisj_NA_S : Disjoint NA (S.biUnion id) := Finset.disjoint_left.mpr fun v hvNA hvS ↦ by
    obtain ⟨K, hKS, hvK⟩ := Finset.mem_biUnion.mp hvS
    exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
      ((hCbasic K (hS_sub K hKS)).2.1 hvK) (Finset.mem_filter.mp hvNA).1
  have hsum_part :
      (∑ u ∈ NA, extraCoverAt H f u) + (∑ v ∈ S.biUnion id, extraCoverAt H f v) ≤
        extraCover H f := by
    rw [← Finset.sum_union hdisj_NA_S, extraCover_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun v _ ↦ mem_vertexFinset.mpr (hspan ▸ Set.mem_univ v))
      fun v _ _ ↦ sub_nonneg.mpr (hf.2 v (hspan ▸ Set.mem_univ v))
  have hS_le : (S.card : ℝ) ≤
      (∑ K ∈ S, lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) +
        ∑ K ∈ S, extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) := by
    rw [← Finset.sum_add_distrib]
    exact (by simp : (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ)).trans_le (Finset.sum_le_sum hS_high)
  linarith only [hS_le, hsum_low, hsum_extra, hsum_part]

/-- Theorem 1.2 for `3`-uniform hypergraphs (`3_cover.tex`, lines 187–226):
assuming Proposition 3.1 holds in universe `u`, every `3`-uniform spanning edge-covering hypergraph
`H` on `V : Type u` and fractional edge cover `f` satisfy
`(edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f`. -/
theorem three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f := by
  classical
  cases nonempty_fintype V
  let G := shadowGraph H
  let D := G.gallaiEdmondsD Finset.univ
  let A := G.gallaiEdmondsA Finset.univ
  let C := gallaiEdmondsC G Finset.univ
  let Comps := G.gallaiEdmondsComps Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  let High : Finset (Finset V) := Comps.filter fun K ↦
    1 ≤ lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) +
      extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)
  let α := {K : Finset V // K ∈ Comps}
  let β := {a : V // a ∈ A}
  let R : α → β → Prop := gallaiEdmondsBipartiteAdj G Finset.univ
  have hRight : IsMatchable (ofBipartiteAdj R) (Set.range Sum.inr) := by
    rw [isMatchable_range_inr_ofBipartiteAdj_iff]
    by_cases hD : D.Nonempty
    · obtain ⟨v₀, hv₀D⟩ := hD
      have hv₀D' : v₀ ∈ (G.gallaiEdmondsComps Finset.univ).biUnion id := hCun.symm ▸ hv₀D
      obtain ⟨K₀, hK₀, _⟩ := Finset.mem_biUnion.mp hv₀D'
      obtain ⟨φ, v_of, hφinj, _, hv_prop⟩ := gallaiEdmonds_exists_matching_A_avoiding hK₀
      exact ⟨φ, hφinj, fun b ↦ ⟨v_of b, (hv_prop b).1, (hv_prop b).2⟩⟩
    · have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      have hA0 : A = ∅ := by ext a; simp [A, D, hD0]
      have hemp : IsEmpty β := ⟨fun b ↦ by have := b.2; simp [hA0] at this⟩
      exact ⟨IsEmpty.elim hemp, fun b ↦ IsEmpty.elim hemp b, fun b ↦ IsEmpty.elim hemp b⟩
  let d : ℕ := ⌊extraCover H f⌋₊
  have hextra_nn : 0 ≤ extraCover H f := by
    rw [extraCover_def]
    exact Finset.sum_nonneg fun v hv ↦ sub_nonneg.mpr (hf.2 v (mem_vertexFinset.mp hv))
  let H_sub : Finset α := Finset.univ.filter fun K ↦ K.1 ∈ High
  have hdef_cond : ∀ S_sub ⊆ H_sub, S_sub.card ≤
      ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).card + d := by
    intro S_sub hS_sub
    let S : Finset (Finset V) := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_comps : ∀ K ∈ S, K ∈ Comps := by
      intro K hK; obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK; exact K'.2
    have hS_high : ∀ K ∈ S,
        1 ≤ lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) +
          extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) := by
      intro K hK; obtain ⟨K', hK'S, rfl⟩ := Finset.mem_map.mp hK
      have hK'H : K' ∈ H_sub := hS_sub hK'S
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hK'H).2).2
    have hbound := highComps_deficiency_bound hu hspan hf hS_comps hS_high
    let NA : Finset V := ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
      ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u
    have hNA_card :
        ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).card = NA.card := by
      have hmap : ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).map
          ⟨Subtype.val, Subtype.val_injective⟩ = NA := by
        ext u; simp only [NA, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, S]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨a, haA⟩, ⟨K', hK'S, v, hvK', hadj⟩, hau⟩
          exact ⟨hau ▸ haA, K'.1, ⟨K', hK'S, rfl⟩, v, hvK', hau ▸ hadj⟩
        · rintro ⟨huA, K, ⟨K', hK'S, rfl⟩, v, hvK', hadj⟩
          exact ⟨⟨u, huA⟩, ⟨K', hK'S, v, hvK', hadj⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    have hScard : S.card = S_sub.card := Finset.card_map _
    rw [hNA_card, ← hScard]
    by_cases hle : S.card ≤ NA.card
    · omega
    · push Not at hle
      have hfloor : S.card - NA.card ≤ d :=
        Nat.le_floor (by rw [Nat.cast_sub (le_of_lt hle)]; linarith only [hbound])
      omega
  obtain ⟨B_sub, hBH, hB_match, _, hHB_le⟩ :=
    exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add R H_sub hdef_cond
  obtain ⟨I_sub, φ, hBI, hI_card, hφ_adj⟩ :=
    exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj hB_match hRight
  let I : Finset (Finset V) := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  let I_c : Finset (Finset V) := Comps \ I
  have hI_sub_Comps : I ⊆ Comps := fun K hK ↦ by
    obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK; exact K'.2
  have hI_card_eq : I.card = A.card := by rw [Finset.card_map, hI_card, Fintype.card_coe]
  have hHigh_diff_le : ((I_c ∩ High).card : ℝ) ≤ extraCover H f := by
    have hsub_B : I_c ∩ High ⊆ (H_sub \ B_sub).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro K hK; obtain ⟨hKIc, hKHigh⟩ := Finset.mem_inter.mp hK
      obtain ⟨hKComps, hKnI⟩ := Finset.mem_sdiff.mp hKIc
      exact Finset.mem_map.mpr ⟨⟨K, hKComps⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKHigh⟩,
          fun hB ↦ hKnI (Finset.mem_map.mpr ⟨⟨K, hKComps⟩, hBI hB, rfl⟩)⟩, rfl⟩
    have hcard_le : (I_c ∩ High).card ≤ d := by
      have hsum_B : (H_sub \ B_sub).card + B_sub.card = H_sub.card :=
        Finset.card_sdiff_add_card_eq_card hBH
      calc (I_c ∩ High).card ≤ ((H_sub \ B_sub).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            Finset.card_le_card hsub_B
        _ = (H_sub \ B_sub).card := Finset.card_map _
        _ ≤ d := by omega
    exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le hextra_nn)
  have hex_va : ∀ b : β, ∃ v ∈ (φ b).1.1, G.Adj v b.1 := fun b ↦
    (gallaiEdmondsBipartiteAdj_iff G Finset.univ (φ b).1 b).mp (hφ_adj b)
  let v_of : β → V := fun b ↦ (hex_va b).choose
  have hex_edge_A : ∀ b : β, ∃ e ∈ E(H), v_of b ∈ e ∧ b.1 ∈ e := fun b ↦ by
    obtain ⟨_, e, heE, _, hv, hb⟩ := shadowGraph_adj_iff.mp (hex_va b).choose_spec.2
    exact ⟨e, heE, hv, hb⟩
  let C_A : Finset (Set V) := Finset.univ.image fun b : β ↦ (hex_edge_A b).choose
  have hCA_sub : (C_A : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hex_edge_A b).choose_spec.1
  have hCA_card : C_A.card ≤ A.card := Finset.card_image_le.trans (by simp [β])
  have hex_cover_I : ∀ K : I_sub, ∃ C_K : Finset (Set V),
      (C_K : Set (Set V)) ⊆ E(H) ∧
      ((K.1.1.erase (v_of (φ.symm K)) : Finset V) : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.1.1.card - 1 := fun K ↦
    exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical
      (by
        have h : v_of (φ.symm K) ∈ (φ (φ.symm K)).1.1 := (hex_va (φ.symm K)).choose_spec.1
        simpa [φ.apply_symm_apply K] using h)
      (gallaiEdmonds_comp_isFactorCritical K.1.2)
  let C_I : Finset (Set V) := Finset.univ.biUnion fun K : I_sub ↦ (hex_cover_I K).choose
  have hCI_sub : (C_I : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    exact (hex_cover_I K).choose_spec.1 heK
  have hCI_card : 2 * C_I.card ≤ (∑ K ∈ I, K.card) - I.card := by
    have h1 : C_I.card ≤ ∑ K : I_sub, (hex_cover_I K).choose.card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K : I_sub, (hex_cover_I K).choose.card ≤ ∑ K : I_sub, (K.1.1.card - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K _ ↦ (hex_cover_I K).choose_spec.2.2
    have hsum_eq : (∑ K : I_sub, (K.1.1.card - 1)) = ∑ K ∈ I, (K.card - 1) :=
      Finset.sum_bij (fun (K : I_sub) _ ↦ K.1.1)
        (fun K _ ↦ Finset.mem_map.mpr ⟨K.1, K.2, rfl⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun K hK ↦ by
          obtain ⟨K', hK'I, rfl⟩ := Finset.mem_map.mp hK
          exact ⟨⟨K', hK'I⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hsum_eq, Finset.sum_tsub_distrib _ fun K hK ↦ (hCbasic K (hI_sub_Comps hK)).1.card_pos,
      Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨M_C, hM_C⟩ := gallaiEdmonds_C_has_perfectMatching G Finset.univ
  obtain ⟨m_C, hm_C, hcard_C⟩ := (exists_isPerfectMatching_iff_exists_isMatchOn G C).mp ⟨M_C, hM_C⟩
  obtain ⟨C_C, hCC_sub, hCC_cov, hCC_card⟩ :=
    exists_finset_subset_edgeSet_cover_of_isMatchOn_full hm_C hcard_C
  have hex_cover_High : ∀ K : Finset V, ∃ C_K : Finset (Set V), K ∈ I_c ∩ High →
      (C_K : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.card + 1 := by
    intro K; by_cases hK : K ∈ I_c ∩ High
    · have hKComps : K ∈ Comps := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hK).1).1
      obtain ⟨C_K, h1, h2, h3⟩ := exists_finset_subset_edgeSet_cover_of_isFactorCritical hspan hcov
        (hCbasic K hKComps).1 (gallaiEdmonds_comp_isFactorCritical hKComps)
      exact ⟨C_K, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h ↦ (hK h).elim⟩
  choose gHigh hgHigh using hex_cover_High
  let C_High : Finset (Set V) := (I_c ∩ High).biUnion gHigh
  have hCHigh_sub : (C_High : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, hK, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he); exact (hgHigh K hK).1 heK
  have hCHigh_card : 2 * C_High.card ≤ (∑ K ∈ I_c ∩ High, K.card) + (I_c ∩ High).card := by
    have h1 : C_High.card ≤ ∑ K ∈ I_c ∩ High, (gHigh K).card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K ∈ I_c ∩ High, (gHigh K).card ≤ ∑ K ∈ I_c ∩ High, (K.card + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK ↦ (hgHigh K hK).2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h2; omega
  have hex_cover_Low : ∀ K : Finset V, ∃ C_K : Finset (Set V), K ∈ I_c \ High →
      (C_K : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.card - 1 := by
    intro K; by_cases hK : K ∈ I_c \ High
    · obtain ⟨hKIc, hKnHigh⟩ := Finset.mem_sdiff.mp hK
      have hKComps : K ∈ Comps := (Finset.mem_sdiff.mp hKIc).1
      have hlow_lt :
          lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) +
            extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) < 1 := by
        have hnot : ¬ (1 ≤ lowWeight (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) +
            extraCover (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)) :=
          fun hle ↦ hKnHigh (Finset.mem_filter.mpr ⟨hKComps, hle⟩)
        linarith
      have hfc_trace : (shadowGraph (traceSubtype H (K : Set V))).IsFactorCritical := by
        rw [IsUniform.traceSubtype_shadowGraph_eq_shadowGraph_induce hu (K : Set V)]
        exact gallaiEdmonds_comp_isFactorCritical hKComps
      have hrho_le : edgeCoverNum (traceSubtype H (K : Set V)) ≤ (Nat.card (K : Set V) - 1) / 2 :=
        propCover_relaxed_of_propCover hprop
          (traceSubtype_isSpanning_of_subset (by rw [hspan]; exact Set.subset_univ _))
          (IsEdgeCovering.traceSubtype hcov (K : Set V))
          (HasMaxRankLe.traceSubtype (IsUniform.hasMaxRankLe hu) (K : Set V))
          hfc_trace (IsFracEdgeCover.traceWeight hf (K : Set V)) hlow_lt
      obtain ⟨C_K, hsub, hcovK, hcardK⟩ :=
        exists_finset_subset_edgeSet_cover_of_traceSubtype (K : Set V)
          (by rw [hspan]; exact Set.subset_univ _) hcov
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hrho_le
      have hle_div : C_K.card ≤ (K.card - 1) / 2 := hcardK.trans hrho_le
      exact ⟨C_K, fun _ ↦ ⟨hsub, hcovK, by omega⟩⟩
    · exact ⟨∅, fun h ↦ (hK h).elim⟩
  choose gLow hgLow using hex_cover_Low
  let C_Low : Finset (Set V) := (I_c \ High).biUnion gLow
  have hCLow_sub : (C_Low : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, hK, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he); exact (hgLow K hK).1 heK
  have hCLow_card : 2 * C_Low.card ≤ (∑ K ∈ I_c \ High, K.card) - (I_c \ High).card := by
    have h1 : C_Low.card ≤ ∑ K ∈ I_c \ High, (gLow K).card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K ∈ I_c \ High, (gLow K).card ≤ ∑ K ∈ I_c \ High, (K.card - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK ↦ (hgLow K hK).2.2
    have h3 : (∑ K ∈ I_c \ High, (K.card - 1)) =
        (∑ K ∈ I_c \ High, K.card) - (I_c \ High).card := by
      rw [Finset.sum_tsub_distrib (s := I_c \ High) (f := fun K ↦ K.card) (g := fun _ ↦ 1)
        fun K hK ↦ (hCbasic K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1).1.card_pos,
        Finset.sum_const, smul_eq_mul, mul_one]
    omega
  let C_all : Finset (Set V) := C_A ∪ C_I ∪ C_C ∪ C_High ∪ C_Low
  have hCall_cov : IsEdgeCover H (C_all : Set (Set V)) := by
    have hmem_all : ∀ {e}, e ∈ C_A ∨ e ∈ C_I ∨ e ∈ C_C ∨ e ∈ C_High ∨ e ∈ C_Low → e ∈ C_all := by
      intro e h; simp only [C_all, Finset.mem_union]; tauto
    refine ⟨?_, fun v _ ↦ ?_⟩
    · intro e he; simp only [C_all, Finset.coe_union, Set.mem_union] at he
      rcases he with (((he | he) | he) | he) | he
      · exact hCA_sub he
      · exact hCI_sub he
      · exact hCC_sub he
      · exact hCHigh_sub he
      · exact hCLow_sub he
    · by_cases hvD : v ∈ D
      · have hvD' : v ∈ (G.gallaiEdmondsComps Finset.univ).biUnion id := by rw [hCun]; exact hvD
        obtain ⟨K, hKComps, hvK⟩ := Finset.mem_biUnion.mp hvD'
        by_cases hKI : K ∈ I
        · obtain ⟨K', hK'I, rfl⟩ := Finset.mem_map.mp hKI
          let Ksub : I_sub := ⟨K', hK'I⟩
          by_cases hvv : v = v_of (φ.symm Ksub)
          · exact ⟨(hex_edge_A (φ.symm Ksub)).choose, Finset.mem_coe.mpr (hmem_all
              (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
              hvv ▸ (hex_edge_A (φ.symm Ksub)).choose_spec.2.1⟩
          · have hvKsub : v ∈ Ksub.1.1 := hvK
            obtain ⟨e, heK, hve⟩ := (hex_cover_I Ksub).choose_spec.2.1
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvv, hvKsub⟩))
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inl (Finset.mem_biUnion.mpr
              ⟨Ksub, Finset.mem_univ _, Finset.mem_coe.mp heK⟩)))), hve⟩
        · have hKIc : K ∈ I_c := Finset.mem_sdiff.mpr ⟨hKComps, hKI⟩
          by_cases hKHigh : K ∈ High
          · obtain ⟨e, heK, hve⟩ := (hgHigh K (Finset.mem_inter.mpr ⟨hKIc, hKHigh⟩)).2.1 hvK
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.mem_biUnion.mpr ⟨K, Finset.mem_inter.mpr ⟨hKIc, hKHigh⟩,
                Finset.mem_coe.mp heK⟩)))))), hve⟩
          · obtain ⟨e, heK, hve⟩ := (hgLow K (Finset.mem_sdiff.mpr ⟨hKIc, hKHigh⟩)).2.1 hvK
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inr (Or.inr
              (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKIc, hKHigh⟩,
                Finset.mem_coe.mp heK⟩)))))), hve⟩
      · by_cases hvA : v ∈ A
        · exact ⟨(hex_edge_A ⟨v, hvA⟩).choose, Finset.mem_coe.mpr (hmem_all
            (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
            (hex_edge_A ⟨v, hvA⟩).choose_spec.2.2⟩
        · obtain ⟨e, heC, hve⟩ := hCC_cov (mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ v, hvD, hvA⟩)
          exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inl
            (Finset.mem_coe.mp heC))))), hve⟩
  have hCall_card : C_all.card ≤ C_A.card + C_I.card + C_C.card + C_High.card + C_Low.card := by
    have h1 := Finset.card_union_le (C_A ∪ C_I ∪ C_C ∪ C_High) C_Low
    have h2 := Finset.card_union_le (C_A ∪ C_I ∪ C_C) C_High
    have h3 := Finset.card_union_le (C_A ∪ C_I) C_C
    have h4 := Finset.card_union_le C_A C_I
    dsimp only [C_all] at *; omega
  have hD_sum : D.card = ∑ K ∈ Comps, K.card := by
    dsimp only [D, Comps]; rw [← hCun, Finset.card_biUnion hCdisj]; rfl
  have hComps_sum : (∑ K ∈ Comps, K.card) =
      (∑ K ∈ I, K.card) + (∑ K ∈ I_c ∩ High, K.card) + (∑ K ∈ I_c \ High, K.card) := by
    have h1 : (∑ K ∈ Comps, K.card) = (∑ K ∈ I, K.card) + ∑ K ∈ I_c, K.card := by
      rw [← Finset.union_sdiff_of_subset hI_sub_Comps, Finset.sum_union Finset.disjoint_sdiff]
    have h2 : (∑ K ∈ I_c, K.card) = (∑ K ∈ I_c ∩ High, K.card) + ∑ K ∈ I_c \ High, K.card := by
      conv_lhs => rw [← Finset.sdiff_union_inter I_c High]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter I_c High), add_comm]
    omega
  have hV_sum : D.card + A.card + C.card = Fintype.card V :=
    SimpleGraph.gallaiEdmonds_card_sum G Finset.univ
  have hrho_nat : edgeCoverNum H ≤ C_all.card := edgeCoverNum_le_of_isEdgeCover hCall_cov
  have h2rho : 2 * edgeCoverNum H ≤ Fintype.card V + (I_c ∩ High).card := by
    have hI_le_sum : I.card ≤ ∑ K ∈ I, K.card := by
      calc I.card = ∑ _ ∈ I, 1 := by simp
        _ ≤ ∑ K ∈ I, K.card := Finset.sum_le_sum fun K hK ↦ (hCbasic K (hI_sub_Comps hK)).1.card_pos
    have hLow_le_sum : (I_c \ High).card ≤ ∑ K ∈ I_c \ High, K.card := by
      calc (I_c \ High).card = ∑ _ ∈ I_c \ High, 1 := by simp
        _ ≤ ∑ K ∈ I_c \ High, K.card := Finset.sum_le_sum fun K hK ↦
            (hCbasic K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1).1.card_pos
    omega
  have h2rho_real : 2 * (edgeCoverNum H : ℝ) ≤ (Fintype.card V : ℝ) + extraCover H f := by
    have hcast : 2 * (edgeCoverNum H : ℝ) ≤ (Fintype.card V : ℝ) + ((I_c ∩ High).card : ℝ) := by
      exact_mod_cast h2rho
    linarith only [hcast, hHigh_diff_le]
  have hV_eq : vertexFinset H = Finset.univ := by ext v; rw [mem_vertexFinset, hspan]; simp
  have hsum_v : ∑ v ∈ vertexFinset H, vertexCoverWeight H f v = 3 * fracWeight H f := by
    rw [sum_vertexCoverWeight_eq_sum_ncard_mul, fracWeight_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hu.ncard_eq (mem_edgeFinset.mp he)]; norm_num
  have hextra_eq : extraCover H f =
      (∑ v ∈ vertexFinset H, vertexCoverWeight H f v) - (Fintype.card V : ℝ) := by
    rw [extraCover_def]; simp only [extraCoverAt_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hV_eq, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith only [h2rho_real, hsum_v, hextra_eq]

end ThreeUniform

/-! ### Part 3: Theorem 1.2 for General Rank-`3` Hypergraphs -/

section GeneralRankThree

private def blowupHypergraph {V : Type*} (H : Hypergraph V) (k : ℕ) :
    Hypergraph ((Fin k × V) ⊕ Unit) where
  vertexSet := Set.univ
  edgeSet :=
    {e' : Set ((Fin k × V) ⊕ Unit) |
      (∃ (i : Fin k) (e : Set V), e ∈ E(H) ∧ e.ncard = 3 ∧
        e' = (fun v ↦ Sum.inl (i, v)) '' e) ∨
      (∃ (i : Fin k) (e : Set V), e ∈ E(H) ∧ e.ncard = 2 ∧
        e' = insert (Sum.inr ()) ((fun v ↦ Sum.inl (i, v)) '' e))}
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := trivial

private lemma blowupHypergraph_isUniform {V : Type*} {H : Hypergraph V} (k : ℕ) :
    (blowupHypergraph H k).IsUniform 3 := by
  rintro e' (⟨i, e, _, hc3, rfl⟩ | ⟨i, e, _, hc2, rfl⟩) <;>
    have hinj : Function.Injective (fun v : V ↦ (Sum.inl (i, v) : (Fin k × V) ⊕ Unit)) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2 <;>
    have hfin : e.Finite := Set.finite_of_ncard_ne_zero (by omega)
  · exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ hinj, hc3]⟩
  · have hnot : (Sum.inr () : (Fin k × V) ⊕ Unit) ∉ (fun v : V ↦ Sum.inl (i, v)) '' e := by
      rintro ⟨_, _, h⟩; cases h
    exact ⟨(hfin.image _).insert _, by
      rw [Set.ncard_insert_of_notMem hnot (hfin.image _), Set.ncard_image_of_injective _ hinj, hc2]⟩

private lemma blowupHypergraph_isEdgeCovering {V : Type*} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (h23 : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3)
    {k : ℕ} (hk : 1 ≤ k) (he2 : (edgesOfCard H 2).Nonempty) :
    IsEdgeCovering (blowupHypergraph H k) := by
  rintro (⟨i, v⟩ | u) _
  · obtain ⟨e, heE, hve⟩ := hcov v (hspan ▸ Set.mem_univ v)
    rcases h23 e heE with hc2 | hc3
    · exact ⟨insert (Sum.inr ()) ((fun w ↦ Sum.inl (i, w)) '' e),
        Or.inr ⟨i, e, heE, hc2, rfl⟩, Or.inr ⟨v, hve, rfl⟩⟩
    · exact ⟨(fun w ↦ Sum.inl (i, w)) '' e, Or.inl ⟨i, e, heE, hc3, rfl⟩, ⟨v, hve, rfl⟩⟩
  · cases u; obtain ⟨e₀, he₀⟩ := he2; obtain ⟨he₀E, hc2⟩ := mem_edgesOfCard.mp he₀
    exact ⟨insert (Sum.inr ()) ((fun w ↦ Sum.inl (⟨0, hk⟩, w)) '' e₀),
      Or.inr ⟨⟨0, hk⟩, e₀, he₀E, hc2, rfl⟩, Or.inl rfl⟩

private lemma k_mul_edgeCoverNum_le_blowupHypergraph {V : Type*} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (h23 : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3)
    {k : ℕ} (hk : 1 ≤ k) (he2 : (edgesOfCard H 2).Nonempty) :
    k * edgeCoverNum H ≤ edgeCoverNum (blowupHypergraph H k) := by
  classical
  obtain ⟨C', hC'cov, hC'card⟩ :=
    exists_isEdgeCover_card_eq_edgeCoverNum (blowupHypergraph_isEdgeCovering hspan hcov h23 hk he2)
  let proj : Fin k → Set ((Fin k × V) ⊕ Unit) → Set V := fun i e' ↦ {v : V | Sum.inl (i, v) ∈ e'}
  have hproj_info : ∀ e' ∈ E(blowupHypergraph H k), ∀ (i : Fin k) (v : V),
      Sum.inl (i, v) ∈ e' → proj i e' ∈ E(H) ∧ ∀ j ≠ i, ∀ w : V, Sum.inl (j, w) ∉ e' := by
    rintro e' (⟨i₀, e, heE, _, rfl⟩ | ⟨i₀, e, heE, _, rfl⟩) i v hv
    · obtain ⟨_, _, h0⟩ := hv; obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inl.inj h0)
      exact ⟨by convert heE using 1; ext w; simp [proj],
        fun j hji w ⟨_, _, h1⟩ ↦ hji (Prod.mk.inj (Sum.inl.inj h1)).1.symm⟩
    · rcases hv with h | ⟨_, _, h0⟩
      · cases h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inl.inj h0)
        refine ⟨by convert heE using 1; ext w; simp [proj], fun j hji w hw ↦ ?_⟩
        rcases hw with h | ⟨_, _, h1⟩
        · cases h
        · exact hji (Prod.mk.inj (Sum.inl.inj h1)).1.symm
  let slice : Fin k → Finset (Set ((Fin k × V) ⊕ Unit)) := fun i ↦
    C'.filter fun e' ↦ ∃ v : V, Sum.inl (i, v) ∈ e'
  have hslice_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) slice := by
    intro i _ j _ hij; refine Finset.disjoint_left.mpr fun e' hei hej ↦ ?_
    obtain ⟨he'C', v₁, hv₁⟩ := Finset.mem_filter.mp hei
    obtain ⟨_, v₂, hv₂⟩ := Finset.mem_filter.mp hej
    exact (hproj_info e' (hC'cov.1 he'C') i v₁ hv₁).2 j hij.symm v₂ hv₂
  have hsum_le : ∑ i : Fin k, (slice i).card ≤ C'.card := by
    rw [← Finset.card_biUnion hslice_disj]
    refine Finset.card_le_card fun e' he' ↦ ?_
    obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he'
    exact (Finset.mem_filter.mp hei).1
  have hslice_ge : ∀ i : Fin k, edgeCoverNum H ≤ (slice i).card := fun i ↦ by
    refine (edgeCoverNum_le_of_isEdgeCover (C := (slice i).image (proj i))
      ⟨?_, fun v _ ↦ ?_⟩).trans Finset.card_image_le
    · intro e he; obtain ⟨e', he's, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      obtain ⟨he'C', v₀, hv₀⟩ := Finset.mem_filter.mp he's
      exact (hproj_info e' (hC'cov.1 he'C') i v₀ hv₀).1
    · obtain ⟨e', he'C', hv_mem⟩ := hC'cov.2 (Set.mem_univ (Sum.inl (i, v)))
      exact ⟨proj i e', Finset.mem_coe.mpr (Finset.mem_image_of_mem (proj i)
        (Finset.mem_filter.mpr ⟨he'C', v, hv_mem⟩)), hv_mem⟩
  calc k * edgeCoverNum H = ∑ _ : Fin k, edgeCoverNum H := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin k, (slice i).card := Finset.sum_le_sum fun i _ ↦ hslice_ge i
    _ ≤ C'.card := hsum_le
    _ = edgeCoverNum (blowupHypergraph H k) := hC'card

private lemma blowupHypergraph_fracCover_and_weight {V : Type*} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H)
    (h23 : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) (hf_supp : ∀ e ∉ E(H), f e = 0)
    {k : ℕ} (hkm : 1 ≤ (k : ℝ) * ∑ e ∈ edgesOfCard H 2, f e) :
    let kf : Set ((Fin k × V) ⊕ Unit) → ℝ := fun e' ↦
      ∑ i : Fin k, f {v : V | Sum.inl (i, v) ∈ e'}
    IsFracEdgeCover (blowupHypergraph H k) kf ∧
      fracWeight (blowupHypergraph H k) kf = (k : ℝ) * fracWeight H f := by
  classical
  let kH := blowupHypergraph H k
  let kf : Set ((Fin k × V) ⊕ Unit) → ℝ := fun e' ↦ ∑ i : Fin k, f {v : V | Sum.inl (i, v) ∈ e'}
  have hf0 : f ∅ = 0 := hf_supp ∅ fun h0 ↦ by have := h23 ∅ h0; simp at this
  have hkf_eval3 : ∀ (i₀ : Fin k) (e : Set V), kf ((fun v ↦ Sum.inl (i₀, v)) '' e) = f e := by
    intro i₀ e; dsimp only [kf]; rw [Finset.sum_eq_single i₀]
    · congr 1; ext v; simp
    · intro i _ hne
      have hemp : {v : V | (Sum.inl (i, v) : (Fin k × V) ⊕ Unit) ∈
          (fun w ↦ (Sum.inl (i₀, w) : (Fin k × V) ⊕ Unit)) '' e} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.inl.injEq, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro w _ rfl _; exact hne rfl
      rw [hemp, hf0]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  have hkf_eval2 : ∀ (i₀ : Fin k) (e : Set V),
      kf (insert (Sum.inr ()) ((fun v ↦ Sum.inl (i₀, v)) '' e)) = f e := by
    intro i₀ e; dsimp only [kf]; rw [Finset.sum_eq_single i₀]
    · congr 1; ext v; simp
    · intro i _ hne
      have hemp : {v : V | Sum.inl (i, v) ∈
          insert (Sum.inr () : (Fin k × V) ⊕ Unit) ((fun w ↦ Sum.inl (i₀, w)) '' e)} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, Sum.inl.injEq,
          Prod.mk.injEq, reduceCtorEq, false_or, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        rintro w _ rfl _; exact hne rfl
      rw [hemp, hf0]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  have hkf_nn : ∀ e' ∈ E(kH), 0 ≤ kf e' := by
    rintro e' (⟨i, e, heE, _, rfl⟩ | ⟨i, e, heE, _, rfl⟩)
    · rw [hkf_eval3]; exact hf.1 e heE
    · rw [hkf_eval2]; exact hf.1 e heE
  let mk3 : Fin k × Set V → Set ((Fin k × V) ⊕ Unit) := fun p ↦ (fun v ↦ Sum.inl (p.1, v)) '' p.2
  let mk2 : Fin k × Set V → Set ((Fin k × V) ⊕ Unit) := fun p ↦
    insert (Sum.inr ()) ((fun v ↦ Sum.inl (p.1, v)) '' p.2)
  let S3 := (Finset.univ ×ˢ edgesOfCard H 3).image mk3
  let S2 := (Finset.univ ×ˢ edgesOfCard H 2).image mk2
  have hmk3_inj : Set.InjOn mk3 (Finset.univ ×ˢ edgesOfCard H 3 : Finset (Fin k × Set V)) := by
    rintro ⟨i₁, e₁⟩ h1 ⟨i₂, e₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_edgesOfCard] at h1 h2
    obtain ⟨v₁, hv₁⟩ :=
      (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by omega))).mp (by omega : 0 < e₁.ncard)
    obtain ⟨v₂, _, h12⟩ := (heq ▸ ⟨v₁, hv₁, rfl⟩ : Sum.inl (i₁, v₁) ∈ mk3 (i₂, e₂))
    have hii : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj h12)).1.symm
    subst hii; refine Prod.ext rfl (Set.ext fun w ↦ ?_)
    have hiff : Sum.inl (i₁, w) ∈ mk3 (i₁, e₁) ↔ Sum.inl (i₁, w) ∈ mk3 (i₁, e₂) := by rw [heq]
    simpa [mk3] using hiff
  have hmk2_inj : Set.InjOn mk2 (Finset.univ ×ˢ edgesOfCard H 2 : Finset (Fin k × Set V)) := by
    rintro ⟨i₁, e₁⟩ h1 ⟨i₂, e₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_edgesOfCard] at h1 h2
    obtain ⟨v₁, hv₁⟩ :=
      (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by omega))).mp (by omega : 0 < e₁.ncard)
    have hmem : Sum.inl (i₁, v₁) ∈ mk2 (i₂, e₂) := heq ▸ Or.inr ⟨v₁, hv₁, rfl⟩
    simp only [mk2, Set.mem_insert_iff, Set.mem_image] at hmem
    obtain ⟨_, _, h12⟩ := hmem.resolve_left (by simp)
    have hii : i₁ = i₂ := (Prod.mk.inj (Sum.inl.inj h12)).1.symm
    subst hii; refine Prod.ext rfl (Set.ext fun w ↦ ?_)
    have hiff : Sum.inl (i₁, w) ∈ mk2 (i₁, e₁) ↔ Sum.inl (i₁, w) ∈ mk2 (i₁, e₂) := by rw [heq]
    simpa [mk2] using hiff
  have hS3_S2_disj : Disjoint S3 S2 := Finset.disjoint_left.mpr fun e' h3 h2 ↦ by
    obtain ⟨⟨i₁, e₁⟩, _, rfl⟩ := Finset.mem_image.mp h3
    obtain ⟨⟨i₂, e₂⟩, _, heq⟩ := Finset.mem_image.mp h2
    obtain ⟨_, _, h⟩ := (heq ▸ Or.inl rfl : (Sum.inr () : (Fin k × V) ⊕ Unit) ∈ mk3 (i₁, e₁))
    cases h
  have hE_eq : edgeFinset kH = S3 ∪ S2 := by
    ext e'; rw [mem_edgeFinset, Finset.mem_union]
    simp only [S3, S2, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      mem_edgesOfCard]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, e, heE, hc3, rfl⟩ | ⟨i, e, heE, hc2, rfl⟩)
      · exact Or.inl ⟨(i, e), ⟨heE, hc3⟩, rfl⟩
      · exact Or.inr ⟨(i, e), ⟨heE, hc2⟩, rfl⟩
    · rintro (⟨⟨i, e⟩, ⟨heE, hc3⟩, rfl⟩ | ⟨⟨i, e⟩, ⟨heE, hc2⟩, rfl⟩)
      · exact Or.inl ⟨i, e, heE, hc3, rfl⟩
      · exact Or.inr ⟨i, e, heE, hc2, rfl⟩
  have hsum_S3 : ∑ e' ∈ S3, kf e' = (k : ℝ) * ∑ e ∈ edgesOfCard H 3, f e := by
    rw [Finset.sum_image hmk3_inj, Finset.sum_product,
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ hkf_eval3 i e,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_S2 : ∑ e' ∈ S2, kf e' = (k : ℝ) * ∑ e ∈ edgesOfCard H 2, f e := by
    rw [Finset.sum_image hmk2_inj, Finset.sum_product,
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ hkf_eval2 i e,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hH_split : fracWeight H f = (∑ e ∈ edgesOfCard H 3, f e) + ∑ e ∈ edgesOfCard H 2, f e := by
    rw [fracWeight_def, ← Finset.sum_union (Finset.disjoint_left.mpr fun e h3 h2 ↦ by
      have := (mem_edgesOfCard.mp h3).2; have := (mem_edgesOfCard.mp h2).2; omega)]
    congr 1; ext e; simp only [Finset.mem_union, mem_edgesOfCard, mem_edgeFinset]
    exact ⟨fun heE ↦ (h23 e heE).elim (fun h2 ↦ Or.inr ⟨heE, h2⟩) (fun h3 ↦ Or.inl ⟨heE, h3⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hwt : fracWeight kH kf = (k : ℝ) * fracWeight H f := by
    rw [fracWeight_def, hE_eq, Finset.sum_union hS3_S2_disj, hsum_S3, hsum_S2, hH_split]; ring
  have hcov_kf : ∀ x ∈ V(kH), 1 ≤ vertexCoverWeight kH kf x := by
    rintro (⟨i, v⟩ | u) _
    · rw [vertexCoverWeight_eq_sum_ite, hE_eq, Finset.sum_union hS3_S2_disj,
        Finset.sum_image hmk3_inj, Finset.sum_image hmk2_inj, Finset.sum_product,
        Finset.sum_product]
      have hs3_i : (∑ j : Fin k, ∑ e ∈ edgesOfCard H 3,
          if Sum.inl (i, v) ∈ mk3 (j, e) then kf (mk3 (j, e)) else 0) =
          ∑ e ∈ edgesOfCard H 3, if v ∈ e then f e else 0 := by
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun e _ ↦ by
            by_cases hve : v ∈ e <;> simp [mk3, hve, hkf_eval3]
        · intro j _ hji; exact Finset.sum_eq_zero fun e _ ↦ by simp [mk3, hji]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      have hs2_i : (∑ j : Fin k, ∑ e ∈ edgesOfCard H 2,
          if Sum.inl (i, v) ∈ mk2 (j, e) then kf (mk2 (j, e)) else 0) =
          ∑ e ∈ edgesOfCard H 2, if v ∈ e then f e else 0 := by
        rw [Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun e _ ↦ by
            by_cases hve : v ∈ e <;> simp [mk2, hve, hkf_eval2]
        · intro j _ hji; exact Finset.sum_eq_zero fun e _ ↦ by simp [mk2, hji]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      have hmerge : (∑ e ∈ edgesOfCard H 3, if v ∈ e then f e else 0) +
          (∑ e ∈ edgesOfCard H 2, if v ∈ e then f e else 0) = vertexCoverWeight H f v := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun e h3 h2 ↦ by
          have := (mem_edgesOfCard.mp h3).2; have := (mem_edgesOfCard.mp h2).2; omega),
          vertexCoverWeight_eq_sum_ite]
        congr 1; ext e; simp only [Finset.mem_union, mem_edgesOfCard, mem_edgeFinset]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun heE ↦ (h23 e heE).elim (fun h2 ↦ Or.inr ⟨heE, h2⟩) (fun h3 ↦ Or.inl ⟨heE, h3⟩)⟩
      convert hf.2 v (hspan ▸ Set.mem_univ v) using 1
      rw [← hmerge]; refine congrArg₂ (· + ·) ?_ ?_
      · convert hs3_i using 2
      · convert hs2_i using 3; split_ifs <;> rfl
    · cases u
      rw [vertexCoverWeight_eq_sum_ite, hE_eq, Finset.sum_union hS3_S2_disj,
        Finset.sum_image hmk3_inj, Finset.sum_image hmk2_inj]
      have hs3_w : (∑ p ∈ Finset.univ ×ˢ edgesOfCard H 3,
          if (Sum.inr () : (Fin k × V) ⊕ Unit) ∈ mk3 p then kf (mk3 p) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [mk3]
      have hs2_w : (∑ p ∈ Finset.univ ×ˢ edgesOfCard H 2,
          if (Sum.inr () : (Fin k × V) ⊕ Unit) ∈ mk2 p then kf (mk2 p) else 0) =
          (k : ℝ) * ∑ e ∈ edgesOfCard H 2, f e := by
        rw [Finset.sum_congr rfl (g := fun p ↦ kf (mk2 p)) (fun p _ ↦ by simp [mk2]),
          ← Finset.sum_image hmk2_inj, hsum_S2]
      convert hkm using 1
      rw [← zero_add ((k : ℝ) * ∑ e ∈ edgesOfCard H 2, f e)]
      refine congrArg₂ (· + ·) ?_ ?_
      · convert hs3_w using 2
      · convert hs2_w using 2; split_ifs <;> rfl
  exact ⟨⟨hkf_nn, hcov_kf⟩, hwt⟩

private lemma step_drop_zero_edge {V : Type*} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) {e₀ : Set V} (he₀E : e₀ ∈ E(H)) (hfe₀ : f e₀ = 0) :
    ∃ H' : Hypergraph V, IsSpanning H' ∧ IsEdgeCovering H' ∧ HasMaxRankLe H' 3 ∧
      IsFracEdgeCover H' f ∧ fracWeight H' f = fracWeight H f ∧
      edgeCoverNum H ≤ edgeCoverNum H' ∧ (edgeFinset H').card < (edgeFinset H).card := by
  classical
  let H' : Hypergraph V := H.spanningSub (E(H) \ {e₀})
  have hsub : edgeFinset H' ⊆ edgeFinset H :=
    fun e he ↦ mem_edgeFinset.mpr ((mem_edgeFinset.mp he).2)
  have hdiff_eq : ∀ e ∈ edgeFinset H \ edgeFinset H', e = e₀ := fun e he ↦ by
    obtain ⟨heH, henH'⟩ := Finset.mem_sdiff.mp he
    by_contra hne
    exact henH' (mem_edgeFinset.mpr ⟨⟨mem_edgeFinset.mp heH, hne⟩, mem_edgeFinset.mp heH⟩)
  have hvwt' : ∀ v : V, vertexCoverWeight H' f v = vertexCoverWeight H f v := fun v ↦ by
    rw [vertexCoverWeight_eq_sum_ite, vertexCoverWeight_eq_sum_ite, ← Finset.sum_sdiff hsub]
    have hz : ∑ e ∈ edgeFinset H \ edgeFinset H', (if v ∈ e then f e else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by simp [hdiff_eq e he, hfe₀]
    linarith
  have hf' : IsFracEdgeCover H' f :=
    ⟨fun e he ↦ hf.1 e he.2, fun v hv ↦ by rw [hvwt']; exact hf.2 v hv⟩
  have hcov' : IsEdgeCovering H' := fun v hv ↦ by
    have h1 := hf'.2 v hv; rw [vertexCoverWeight_def] at h1
    by_contra hnot; push Not at hnot
    have hemp : (edgeFinset H').filter (fun e ↦ v ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun heE' hve ↦ hnot e heE' hve
    rw [hemp, Finset.sum_empty] at h1; linarith
  have hwt' : fracWeight H' f = fracWeight H f := by
    rw [fracWeight_def, fracWeight_def, ← Finset.sum_sdiff hsub]
    have hz : ∑ e ∈ edgeFinset H \ edgeFinset H', f e = 0 :=
      Finset.sum_eq_zero fun e he ↦ by rw [hdiff_eq e he, hfe₀]
    linarith
  refine ⟨H', hspan, hcov', fun e he ↦ hrank e he.2, hf', hwt',
    edgeCoverNum_le_of_contained hcov' Set.Subset.rfl fun e he ↦ ⟨e, he.2, Set.Subset.rfl⟩,
    Finset.card_lt_card ⟨hsub, fun hs ↦ (mem_edgeFinset.mp (hs (mem_edgeFinset.mpr he₀E))).1.2 rfl⟩⟩

private lemma step_absorb_subset_edge {V : Type*} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f)
    {e₁ e₂ : Set V} (he₁E : e₁ ∈ E(H)) (he₂E : e₂ ∈ E(H)) (hsub12 : e₁ ⊂ e₂) :
    ∃ (H' : Hypergraph V) (f' : Set V → ℝ),
      IsSpanning H' ∧ IsEdgeCovering H' ∧ HasMaxRankLe H' 3 ∧
      IsFracEdgeCover H' f' ∧ fracWeight H' f' = fracWeight H f ∧
      edgeCoverNum H ≤ edgeCoverNum H' ∧ (edgeFinset H').card < (edgeFinset H).card := by
  classical
  let H' : Hypergraph V := H.spanningSub (E(H) \ {e₁})
  let f' : Set V → ℝ := fun e ↦ if e = e₂ then f e₂ + f e₁ else f e
  have he₂E' : e₂ ∈ E(H') := ⟨⟨he₂E, hsub12.ne.symm⟩, he₂E⟩
  have hsub_fin : edgeFinset H' ⊆ edgeFinset H :=
    fun e he ↦ mem_edgeFinset.mpr ((mem_edgeFinset.mp he).2)
  have hsdiff_eq : edgeFinset H \ edgeFinset H' = {e₁} := by
    ext e; simp only [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_singleton, H',
      Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_sdiff]
    exact ⟨fun ⟨heE, hnot⟩ ↦ by by_contra hne; exact hnot ⟨⟨heE, hne⟩, heE⟩,
      fun heq ↦ ⟨heq ▸ he₁E, fun h ↦ h.1.2 heq⟩⟩
  have hf'_nn : ∀ e ∈ E(H'), 0 ≤ f' e := fun e he ↦ by
    dsimp only [f']; split_ifs
    · exact add_nonneg (hf.1 e₂ he₂E) (hf.1 e₁ he₁E)
    · exact hf.1 e he.2
  have hf'_cov : ∀ v ∈ V(H'), 1 ≤ vertexCoverWeight H' f' v := fun v hv ↦ by
    rw [vertexCoverWeight_eq_sum_ite]
    have hsplit : ∀ e ∈ edgeFinset H', (if v ∈ e then f' e else 0) =
        (if v ∈ e then f e else 0) + (if e = e₂ then (if v ∈ e₂ then f e₁ else 0) else 0) := by
      intro e _; dsimp only [f']; by_cases heq : e = e₂
      · rw [heq]; by_cases hv2 : v ∈ e₂ <;> simp [hv2, add_comm]
      · simp [heq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (edgeFinset H') e₂ (fun _ ↦ if v ∈ e₂ then f e₁ else 0),
      ite_eq_left_iff.mpr fun h ↦ (h (mem_edgeFinset.mpr he₂E')).elim]
    have hsum_H : vertexCoverWeight H f v =
        (∑ e ∈ edgeFinset H', if v ∈ e then f e else 0) + (if v ∈ e₁ then f e₁ else 0) := by
      rw [vertexCoverWeight_eq_sum_ite, ← Finset.sum_sdiff hsub_fin, hsdiff_eq,
        Finset.sum_singleton, add_comm]
    have hvwt_H := hf.2 v hv
    by_cases hv1 : v ∈ e₁
    · have hv2 : v ∈ e₂ := hsub12.1 hv1; simp only [hv1, hv2, ↓reduceIte] at *; linarith
    · simp only [hv1, ↓reduceIte, add_zero] at hsum_H
      have hnn : 0 ≤ if v ∈ e₂ then f e₁ else 0 := by
        split_ifs
        · exact hf.1 e₁ he₁E
        · exact le_rfl
      linarith
  have hwt' : fracWeight H' f' = fracWeight H f := by
    have hsplit : ∀ e ∈ edgeFinset H', f' e = f e + (if e = e₂ then f e₁ else 0) :=
      fun e _ ↦ by dsimp only [f']; by_cases heq : e = e₂ <;> simp [heq, add_comm]
    rw [fracWeight_def, fracWeight_def, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (edgeFinset H') e₂ (fun _ ↦ f e₁),
      ite_eq_left_iff.mpr fun h ↦ (h (mem_edgeFinset.mpr he₂E')).elim]
    have hH_split : fracWeight H f = (∑ e ∈ edgeFinset H', f e) + f e₁ := by
      rw [fracWeight_def, ← Finset.sum_sdiff hsub_fin, hsdiff_eq, Finset.sum_singleton, add_comm]
    rw [fracWeight_def] at hH_split; linarith
  have hcov' : IsEdgeCovering H' := fun v hv ↦ by
    obtain ⟨e, heE, hve⟩ := hcov v hv
    by_cases hee₁ : e = e₁
    · exact ⟨e₂, he₂E', hsub12.1 (hee₁ ▸ hve)⟩
    · exact ⟨e, ⟨⟨heE, hee₁⟩, heE⟩, hve⟩
  refine ⟨H', f', hspan, hcov', fun e he ↦ hrank e he.2, ⟨hf'_nn, hf'_cov⟩, hwt',
    edgeCoverNum_le_of_contained hcov' Set.Subset.rfl fun e he ↦ ⟨e, he.2, Set.Subset.rfl⟩,
    Finset.card_lt_card ⟨hsub_fin, fun hs ↦
      (mem_edgeFinset.mp (hs (mem_edgeFinset.mpr he₁E))).1.2 rfl⟩⟩

private lemma step_remove_singleton {V : Type*} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f)
    (hanti : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), ¬ e₁ ⊂ e₂)
    (hne_edges : ∀ e ∈ E(H), e.Nonempty) {v₀ : V} (he₀E : {v₀} ∈ E(H)) :
    let W : Set V := ({v₀}ᶜ : Set V)
    fracWeight (traceSubtype H W) (traceWeight H W f) ≤ fracWeight H f - 1 ∧
      edgeCoverNum H ≤ edgeCoverNum (traceSubtype H W) + 1 ∧
      Nat.card W + (edgeFinset (traceSubtype H W)).card < Nat.card V + (edgeFinset H).card := by
  classical
  have huniq_v₀ : ∀ e ∈ E(H), v₀ ∈ e → e = {v₀} := fun e heE hv₀e ↦ by
    by_contra hne
    exact hanti {v₀} he₀E e heE ⟨Set.singleton_subset_iff.mpr hv₀e, fun hsub ↦
      hne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hv₀e))⟩
  have hf_v₀ : 1 ≤ f {v₀} := by
    have h1 := hf.2 v₀ (hspan ▸ Set.mem_univ v₀)
    rw [vertexCoverWeight_def] at h1
    have hfilt : (edgeFinset H).filter (fun e ↦ v₀ ∈ e) = {{v₀}} := by
      ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
      exact ⟨fun ⟨heE, hv₀e⟩ ↦ huniq_v₀ e heE hv₀e,
        fun heq ↦ ⟨heq ▸ he₀E, heq ▸ Set.mem_singleton v₀⟩⟩
    rwa [hfilt, Finset.sum_singleton] at h1
  let W : Set V := ({v₀}ᶜ : Set V)
  let H' : Hypergraph W := traceSubtype H W
  let f' : Set W → ℝ := traceWeight H W f
  have hsub_W : ∀ e ∈ E(H), e ≠ {v₀} → e ⊆ W := fun e heE hne v hve hvv₀ ↦
    hne (huniq_v₀ e heE (hvv₀ ▸ hve))
  have hwt' : fracWeight H' f' = fracWeight H f - f {v₀} := by
    rw [fracWeight_def, fracWeight_def,
      Finset.sum_congr rfl fun e' _ ↦ traceWeight_def H W f e']
    have hdisj : (edgeFinset H' : Set (Set W)).PairwiseDisjoint
        (fun e' : Set W ↦ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e')) :=
      fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [← Finset.sum_biUnion hdisj]
    have hbiUnion_eq :
        (edgeFinset H').biUnion
            (fun e' : Set W ↦ (edgeFinset H).filter (fun e ↦ Subtype.val ⁻¹' e = e')) =
          (edgeFinset H).erase {v₀} := by
      ext e; simp only [Finset.mem_biUnion, mem_edgeFinset, Finset.mem_filter, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨e', he'E, heE, rfl⟩
        obtain ⟨hne', _⟩ := mem_traceSubtype_edgeSet_iff.mp he'E
        refine ⟨fun heq ↦ ?_, heE⟩
        obtain ⟨x, hx⟩ := hne'; exact x.2 (heq ▸ hx)
      · rintro ⟨hne, heE⟩; obtain ⟨v₁, hv₁e⟩ := hne_edges e heE
        exact ⟨Subtype.val ⁻¹' e, mem_traceSubtype_edgeSet_iff.mpr
          ⟨⟨⟨v₁, hsub_W e heE hne hv₁e⟩, hv₁e⟩, e, heE, rfl⟩, heE, rfl⟩
    rw [hbiUnion_eq, ← Finset.sum_erase_add (edgeFinset H) f (mem_edgeFinset.mpr he₀E)]; ring
  have hrho_le : edgeCoverNum H ≤ edgeCoverNum H' + 1 := by
    obtain ⟨C', hC'E, hC'cov, hC'card⟩ :=
      exists_finset_subset_edgeSet_cover_of_traceSubtype W
        (by rw [hspan]; exact Set.subset_univ _) hcov
    have hC_cov : IsEdgeCover H ((insert {v₀} C' : Finset (Set V)) : Set (Set V)) := by
      refine ⟨?_, fun v _ ↦ ?_⟩
      · intro e he; rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heC'
        · exact he₀E
        · exact hC'E heC'
      · by_cases hvv₀ : v = v₀
        · exact ⟨{v₀}, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hvv₀ ▸ rfl⟩
        · obtain ⟨e, heC', hve⟩ := hC'cov hvv₀
          exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem heC'), hve⟩
    calc edgeCoverNum H ≤ (insert {v₀} C').card := edgeCoverNum_le_of_isEdgeCover hC_cov
      _ ≤ C'.card + 1 := Finset.card_insert_le _ _
      _ ≤ edgeCoverNum H' + 1 := Nat.add_le_add_right hC'card 1
  have hcard_lt : Nat.card W + (edgeFinset H').card < Nat.card V + (edgeFinset H).card := by
    cases nonempty_fintype V; have : Nonempty V := ⟨v₀⟩
    have hW_lt : Nat.card W < Nat.card V := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card W (Set.toFinite W)]
      have hfin_W : (Set.toFinite W).toFinset = (Finset.univ : Finset V).erase v₀ := by
        ext x; simp [W]
      rw [hfin_W, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
        Nat.card_eq_fintype_card]; have := Fintype.card_pos (α := V); omega
    have hE'_le : (edgeFinset H').card ≤ (edgeFinset H).card := by
      refine Finset.card_le_card_of_injOn (fun e' : Set W ↦ Subtype.val '' e') (fun e' he' ↦ ?_)
        fun _ _ _ _ h ↦ Set.image_injective.mpr Subtype.val_injective h
      obtain ⟨hne', e, heE, rfl⟩ := mem_traceSubtype_edgeSet_iff.mp (mem_edgeFinset.mp he')
      by_cases hee₀ : e = {v₀}
      · obtain ⟨x, hx⟩ := hne'; exact (x.2 (hee₀ ▸ hx)).elim
      · have himg : Subtype.val '' (Subtype.val ⁻¹' e : Set W) = e := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨y, hye, hyx⟩ ↦ hyx ▸ hye, fun hxe ↦ ⟨⟨x, hsub_W e heE hee₀ hxe⟩, hxe, rfl⟩⟩
        dsimp only; rw [himg]; exact mem_edgeFinset.mpr heE
    omega
  exact ⟨by linarith, hrho_le, hcard_lt⟩

/-- Theorem 1.2 (`\label{thm:3/2}`, `3_cover.tex`, lines 42–44 and 228–230): assuming
Proposition 3.1 holds in universe `u`, for every spanning edge-covering hypergraph `H` on
`V : Type u` of maximum rank at most `3` and every fractional edge cover `f` of `H`,
`(edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f`. -/
theorem edgeCoverNum_le_three_halves_fracWeight_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf : IsFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f := by
  classical
  have hind : ∀ (n : ℕ) {V : Type u} [Finite V] (H : Hypergraph V) (f : Set V → ℝ),
      Nat.card V + (edgeFinset H).card = n →
      IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 → IsFracEdgeCover H f →
      (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracWeight H f := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ H f hn hspan hcov hrank hf
      by_cases hV : IsEmpty V
      · have hrho0 : edgeCoverNum H = 0 := Nat.eq_zero_of_le_zero (edgeCoverNum_le_of_isEdgeCover
          (C := ∅) ⟨by simp, by rw [Set.eq_empty_of_isEmpty V(H)]; exact Set.empty_subset _⟩)
        rw [hrho0, Nat.cast_zero]; exact mul_nonneg (by norm_num) (fracWeight_nonneg hf.1)
      · rw [not_isEmpty_iff] at hV
        by_cases hzero : ∃ e₀ ∈ E(H), f e₀ = 0
        · obtain ⟨e₀, he₀E, hfe₀⟩ := hzero
          obtain ⟨H', hsp', hcov', hrk', hf', hwt', hrho, hlt⟩ :=
            step_drop_zero_edge hspan hrank hf he₀E hfe₀
          have hih := ih _ (hn ▸ by omega) H' f rfl hsp' hcov' hrk' hf'
          have : (edgeCoverNum H : ℝ) ≤ (edgeCoverNum H' : ℝ) := Nat.cast_le.mpr hrho
          linarith
        push Not at hzero
        have hpos : ∀ e ∈ E(H), 0 < f e :=
          fun e he ↦ lt_of_le_of_ne (hf.1 e he) (Ne.symm (hzero e he))
        by_cases hcont : ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ⊂ e₂
        · obtain ⟨e₁, he₁E, e₂, he₂E, hsub12⟩ := hcont
          obtain ⟨H', f', hsp', hcov', hrk', hf', hwt', hrho, hlt⟩ :=
            step_absorb_subset_edge hspan hcov hrank hf he₁E he₂E hsub12
          have hih := ih _ (hn ▸ by omega) H' f' rfl hsp' hcov' hrk' hf'
          have : (edgeCoverNum H : ℝ) ≤ (edgeCoverNum H' : ℝ) := Nat.cast_le.mpr hrho
          linarith
        push Not at hcont
        have hne_edges : ∀ e ∈ E(H), e.Nonempty := fun e heE ↦ by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨v₀⟩ := hV; obtain ⟨e₂, he₂E, hv₀e₂⟩ := hcov v₀ (hspan ▸ Set.mem_univ v₀)
          exact hcont e heE e₂ he₂E ⟨hemp ▸ Set.empty_subset e₂,
            fun hsub ↦ by have h := hsub hv₀e₂; rw [hemp] at h; exact h⟩
        by_cases hsing : ∃ e₀ ∈ E(H), e₀.ncard = 1
        · obtain ⟨e₀, he₀E, hc1⟩ := hsing; obtain ⟨v₀, rfl⟩ := Set.ncard_eq_one.mp hc1
          obtain ⟨hwt', hrho, hlt⟩ := step_remove_singleton hspan hcov hf hcont hne_edges he₀E
          let W : Set V := ({v₀}ᶜ : Set V)
          have hih := ih _ (hn ▸ hlt) (traceSubtype H W) (traceWeight H W f) rfl
            (traceSubtype_isSpanning_of_subset (by rw [hspan]; exact Set.subset_univ _))
            (IsEdgeCovering.traceSubtype hcov W) (HasMaxRankLe.traceSubtype hrank W)
            (IsFracEdgeCover.traceWeight hf W)
          have : (edgeCoverNum H : ℝ) ≤ (edgeCoverNum (traceSubtype H W) : ℝ) + 1 := by
            exact_mod_cast hrho
          linarith
        push Not at hsing
        have h23 : ∀ e ∈ E(H), e.ncard = 2 ∨ e.ncard = 3 := fun e heE ↦ by
          have := (Set.ncard_pos (hrank e heE).1).mpr (hne_edges e heE)
          have := (hrank e heE).2; have := hsing e heE; omega
        by_cases he2_ne : (edgesOfCard H 2).Nonempty
        · let f₀ : Set V → ℝ := fun e ↦ if e ∈ E(H) then f e else 0
          have hf₀_eq : ∀ e ∈ E(H), f₀ e = f e :=
            fun e he ↦ ite_eq_left_iff.mpr fun h ↦ (h he).elim
          have hf₀_cov : IsFracEdgeCover H f₀ := ⟨fun e heE ↦ by simp [f₀, heE, hf.1 e heE],
            fun v hv ↦ by
              have heq : vertexCoverWeight H f₀ v = vertexCoverWeight H f v :=
                Finset.sum_congr rfl fun e he ↦
                  hf₀_eq e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
              rw [heq]; exact hf.2 v hv⟩
          have hwt_f₀ : fracWeight H f₀ = fracWeight H f :=
            Finset.sum_congr rfl fun e he ↦ hf₀_eq e (mem_edgeFinset.mp he)
          let m : ℝ := ∑ e ∈ edgesOfCard H 2, f₀ e
          have hm_pos : 0 < m := by
            obtain ⟨e₂, he₂⟩ := he2_ne; have he₂E := (mem_edgesOfCard.mp he₂).1
            exact lt_of_lt_of_le (by simpa [f₀, he₂E] using hpos e₂ he₂E)
              (Finset.single_le_sum (f := f₀)
                (fun e he ↦ hf₀_cov.1 e (mem_edgesOfCard.mp he).1) he₂)
          obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / m)
          let k : ℕ := max k₀ 1
          have hk1 : 1 ≤ k := le_max_right k₀ 1
          have hkm : 1 ≤ (k : ℝ) * m := by
            have h1 := mul_le_mul_of_nonneg_right
              (hk₀.trans (Nat.cast_le.mpr (le_max_left k₀ 1))) (le_of_lt hm_pos)
            rwa [div_mul_cancel₀ 1 (ne_of_gt hm_pos)] at h1
          obtain ⟨hkf_cov, hkf_wt⟩ := blowupHypergraph_fracCover_and_weight hspan h23 hf₀_cov
            (fun e he ↦ by simp [f₀, he]) hkm
          rw [hwt_f₀] at hkf_wt
          have hkH_bound := three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover hprop
            (blowupHypergraph_isUniform k) rfl
            (blowupHypergraph_isEdgeCovering hspan hcov h23 hk1 he2_ne) hkf_cov
          have hkrho_real : (k : ℝ) * (edgeCoverNum H : ℝ) ≤
              (edgeCoverNum (blowupHypergraph H k) : ℝ) := by
            exact_mod_cast k_mul_edgeCoverNum_le_blowupHypergraph hspan hcov h23 hk1 he2_ne
          have hmul : (3 / 2 : ℝ) * ((k : ℝ) * fracWeight H f) =
              (k : ℝ) * ((3 / 2 : ℝ) * fracWeight H f) := by ring
          exact le_of_mul_le_mul_left (a := (k : ℝ))
            (by linarith only [hkH_bound, hkf_wt, hkrho_real, hmul])
            (Nat.cast_pos.mpr (by have : 1 ≤ k := hk1; omega))
        · rw [Finset.not_nonempty_iff_eq_empty] at he2_ne
          exact three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover hprop
            (fun e heE ↦ ⟨(hrank e heE).1, (h23 e heE).elim
              (fun hc2 ↦ (Finset.notMem_empty e (he2_ne ▸ mem_edgesOfCard.mpr ⟨heE, hc2⟩)).elim)
              id⟩) hspan hcov hf
  exact hind _ H f rfl hspan hcov hrank hf

/-- Theorem 1.2 (`\label{thm:3/2}` in terms of `ρ*(H)`). -/
theorem edgeCoverNum_le_three_halves_fracEdgeCoverNum_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3) :
    (edgeCoverNum H : ℝ) ≤ (3 / 2 : ℝ) * fracEdgeCoverNum H := by
  obtain ⟨f, hf, hwt⟩ := exists_isFracEdgeCover_fracWeight_eq_fracEdgeCoverNum hcov
  rw [← hwt]; exact edgeCoverNum_le_three_halves_fracWeight_of_propCover hprop hspan hcov hrank hf

/-- Theorem 1.2 (`\label{thm:3/2}` in ratio form). -/
theorem edgeCoverNum_div_fracEdgeCoverNum_le_three_halves_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] [Nonempty V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hcov : IsEdgeCovering H) (hrank : HasMaxRankLe H 3) :
    (edgeCoverNum H : ℝ) / fracEdgeCoverNum H ≤ 3 / 2 := by
  rw [div_le_iff₀ (fracEdgeCoverNum_pos (hspan ▸ Set.univ_nonempty) hcov hrank (by omega))]
  exact edgeCoverNum_le_three_halves_fracEdgeCoverNum_of_propCover hprop hspan hcov hrank

end GeneralRankThree

/-! ### Part 4: Corollaries 1.3 and 1.4 (`3`-Uniform Exact and Regular Cases) -/

namespace Hypergraph

private lemma nat_le_half_imp_real_le_half {a b : ℕ} (h : a ≤ b / 2) : (a : ℝ) ≤ (b : ℝ) / 2 := by
  have h2 : ((2 * a : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at h2; linarith

/-- Corollary 1.3 (`\label{cor:Ex}`, `3_cover.tex`, lines 46–48): `edgeCoverNum H ≤ Nat.card V / 2`
when `H` on `V : Type u` is `3`-uniform, spanning, edge-covering, and admits an exact fractional
edge cover `f`. -/
theorem IsUniform.edgeCoverNum_le_half_of_exact_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    edgeCoverNum H ≤ Nat.card V / 2 := by
  have hle := three_uniform_edgeCoverNum_le_three_halves_fracWeight_of_propCover
    hprop hu hspan hcov (IsExactFracEdgeCover.isFracEdgeCover hf)
  rw [(IsUniform.fracWeight_eq_card_div_three_iff hu
    (IsExactFracEdgeCover.isFracEdgeCover hf)).mpr hf, hspan, Set.ncard_univ] at hle
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by
    rw [mul_comm]
    exact Nat.cast_le.mp (by push_cast; linarith : ((2 * edgeCoverNum H : ℕ) : ℝ) ≤ _))

/-- Real-valued form of Corollary 1.3. -/
theorem IsUniform.edgeCoverNum_le_half_real_of_exact_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) : (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  nat_le_half_imp_real_le_half
    (IsUniform.edgeCoverNum_le_half_of_exact_of_propCover hprop hu hspan hcov hf)

/-- Corollary 1.4 (`\label{cor:Reg}`, `3_cover.tex`, lines 50–52): `edgeCoverNum H ≤ Nat.card V / 2`
when `H` on `V : Type u` is `3`-uniform, spanning, edge-covering, and regular. -/
theorem IsUniform.edgeCoverNum_le_half_of_regular_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hreg : IsRegular H) :
    edgeCoverNum H ≤ Nat.card V / 2 := by
  obtain ⟨d, hd⟩ := hreg
  by_cases hV : IsEmpty V
  · exact Nat.le_trans (edgeCoverNum_le_of_isEdgeCover (C := ∅)
      ⟨by simp, by rw [Set.eq_empty_of_isEmpty V(H)]; exact Set.empty_subset _⟩) (Nat.zero_le _)
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    obtain ⟨e₀, he₀E, hv₀e₀⟩ := hcov v₀ (hspan ▸ Set.mem_univ v₀)
    exact IsUniform.edgeCoverNum_le_half_of_exact_of_propCover hprop hu hspan hcov
      (IsRegularOfDegree.isExactFracEdgeCover_const hd (by
        rw [← hd v₀ (hspan ▸ Set.mem_univ v₀), H.degree_def]
        exact (Set.ncard_pos (H.finite_incEdges (Set.toFinite V(H)) v₀)).mpr
          ⟨e₀, H.mem_incEdges_iff.mpr ⟨he₀E, hv₀e₀⟩⟩))

/-- Real-valued form of Corollary 1.4. -/
theorem IsUniform.edgeCoverNum_le_half_real_of_regular_of_propCover.{u}
    (hprop : PropCoverHolds.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hu : H.IsUniform 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    (hreg : IsRegular H) :
    (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  nat_le_half_imp_real_le_half
    (IsUniform.edgeCoverNum_le_half_of_regular_of_propCover hprop hu hspan hcov hreg)

end Hypergraph

end Papers.arxiv_2606_16921
