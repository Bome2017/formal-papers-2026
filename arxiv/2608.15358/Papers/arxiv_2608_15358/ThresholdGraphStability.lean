module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, "Stability of Shifted
   Complexes via the Second-Moment Defect of the Up-Laplacian", arXiv:2608.15358,
   https://arxiv.org/abs/2608.15358v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2608_15358.GraphBridge
public import Papers.arxiv_2608_15358.Spectral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold-Graph Stability via the Laplacian Second-Moment Gap

Active-vertex complex reduction to `spectral_stability` (`k = 1`), the threshold-graph stability
theorem (`thresholdGraph_stability` and `tsum_thresholdGraph_stability`), ordered and unlabeled
zero-defect characterizations of threshold graphs, and concrete four-vertex graph witnesses on
`diamondGraph` and `pathGraph 4`.

## Main declarations

- `thresholdGraph_stability`, `tsum_thresholdGraph_stability`: quantitative threshold-graph
  stability bounding the edge symmetric-difference distance to a threshold graph with the same
  number of edges by one half of the Laplacian second-moment gap.
- `isThresholdGraph_of_graphSecondMomentDefect_eq_zero`,
  `tsum_isThresholdGraph_of_graphSecondMomentDefect_eq_zero`,
  `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph`,
  `tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph`,
  `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled`,
  `tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled`: zero-defect recovery and
  characterizations of threshold graphs with and without pre-ordering vertex degrees.
- `diamondOrderPerm`, `diamondGraphOrdered`, `isThresholdGraph_diamondGraphOrdered`,
  `antitone_degree_diamondGraphOrdered`, `tsum_graphSecondMomentDefect_diamondGraphOrdered`,
  `pathFourGraphPerm`, `pathGraphFourOrdered`, `not_isThresholdGraph_pathGraphFourOrdered`,
  `antitone_degree_pathGraphFourOrdered`, `tsum_graphSecondMomentDefect_pathGraphFourOrdered`:
  concrete four-vertex graph witnesses.

## Source correspondence

From `stability_1_.tex` (`arXiv:2608.15358v1`):

- Section 1 & Section 6:
  - `\label{cor:graph}`: `thresholdGraph_stability`, `tsum_thresholdGraph_stability`,
    `isThresholdGraph_of_graphSecondMomentDefect_eq_zero`,
    `tsum_isThresholdGraph_of_graphSecondMomentDefect_eq_zero`.
  - `\eqref{eq:equality}` for graphs (`k = 1`):
    `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph`,
    `tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph`,
    `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled`,
    `tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled`.
  - Four-vertex threshold and non-threshold witnesses: `diamondGraphOrdered`,
    `pathGraphFourOrdered`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15358

/-! ### 1. Active-vertex complex reduction to `spectral_stability` (`k = 1`) -/

private def activeVertices {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ 0 < G.degree v

private lemma mem_activeVertices_iff_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : Antitone fun v ↦ G.degree v) (v : Fin n) :
    v ∈ activeVertices G ↔ v.1 < (activeVertices G).card := by
  let S := activeVertices G
  let m := S.card
  have hdown : ∀ u w : Fin n, u ≤ w → w ∈ S → u ∈ S := by
    intro u w huw hw
    change u ∈ activeVertices G
    change w ∈ activeVertices G at hw
    rw [activeVertices, Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, hw.2.trans_le (hdeg huw)⟩
  have hm : m ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  let I : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 < m
  have hSI : S = I := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      have hge : m ≤ w.1 := not_lt.mp hnot
      let J : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 ≤ m
      have hJS : J ⊆ S := by
        intro u hu
        exact hdown u w (Fin.le_def.mpr ((Finset.mem_filter.mp hu).2.trans hge)) hw
      have hJcard : J.card = m + 1 := by
        rw [← Fintype.card_fin (m + 1), ← Finset.card_univ]
        refine Finset.card_bij (fun (u : Fin n) (hu : u ∈ J) ↦
            (⟨u.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2⟩ : Fin (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            rfl⟩
      have hcontra := hJcard.symm.trans_le (Finset.card_le_card hJS)
      omega
    · have hIcard : I.card = m := by
        rw [← Fintype.card_fin m, ← Finset.card_univ]
        refine Finset.card_bij (fun (u : Fin n) (hu : u ∈ I) ↦
            (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun k _ ↦ ⟨⟨k.1, k.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      exact hIcard.le
  change v ∈ S ↔ v.1 < m
  rw [hSI]
  simp [I]

private lemma isShifted_image_castLE {m n : ℕ} (hmn : m ≤ n)
    {H : Finset (Finset (Fin m))} (hHs : IsShifted H) :
    IsShifted (H.image (Finset.image (Fin.castLE hmn))) := by
  rw [isShifted_iff]
  intro A hA i j hij hj hi
  obtain ⟨B, hBH, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j', hj'B, rfl⟩ := Finset.mem_image.mp hj
  have hi_lt : i.1 < m := (Fin.lt_def.mp hij).trans j'.2
  let i' : Fin m := ⟨i.1, hi_lt⟩
  have hi_eq : Fin.castLE hmn i' = i := Fin.ext rfl
  have hij' : i' < j' := Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hi'B : i' ∉ B := fun h ↦ hi (hi_eq ▸ Finset.mem_image_of_mem (Fin.castLE hmn) h)
  have hshift := (isShifted_iff H).mp hHs B hBH i' j' hij' hj'B hi'B
  have himg_eq :
      elementaryShift i (Fin.castLE hmn j') (B.image (Fin.castLE hmn)) =
        (elementaryShift i' j' B).image (Fin.castLE hmn) := by
    rw [← hi_eq]
    ext x
    simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨hxj, y, hyB, rfl⟩)
      · exact ⟨i', Or.inl rfl, rfl⟩
      · have hyj' : y ≠ j' := fun h ↦ hxj (h ▸ rfl)
        exact ⟨y, Or.inr ⟨hyj', hyB⟩, rfl⟩
    · rintro ⟨y, rfl | ⟨hyj', hyB⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨fun h ↦ hyj' (Fin.castLE_injective hmn h), y, hyB, rfl⟩
  rw [himg_eq]
  exact Finset.mem_image_of_mem _ hshift

private lemma inter_image_emb {m n : ℕ} (emb : Fin m ↪ Fin n) (B₁ B₂ : Finset (Fin m)) :
    B₁.image emb ∩ B₂.image emb = (B₁ ∩ B₂).image emb := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    exact ⟨a, ⟨ha, emb.injective hab ▸ hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

private lemma vertexDegree_preimage_emb {m n : ℕ} (emb : Fin m ↪ Fin n)
    (F₀ : Finset (Finset (Fin m))) (F : Finset (Finset (Fin n)))
    (hF₀ : F₀.image (Finset.image emb) = F) (z : Fin m) :
    vertexDegree F₀ z = vertexDegree F (emb z) := by
  rw [vertexDegree_eq_card_filter, vertexDegree_eq_card_filter, ← hF₀]
  refine Finset.card_bij (fun B _ ↦ B.image emb) ?_ (fun B₁ _ B₂ _ h ↦ ?_) ?_
  · intro B hB
    rw [Finset.mem_filter] at hB
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hB.1, Finset.mem_image_of_mem emb hB.2⟩
  · ext x
    have hx := Finset.ext_iff.mp h (emb x)
    simpa [emb.injective.eq_iff] using hx
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_image] at hA
    obtain ⟨⟨B, hBF₀, rfl⟩, hzB⟩ := hA
    obtain ⟨w, hwB, hwz⟩ := Finset.mem_image.mp hzB
    rw [emb.injective hwz] at hwB
    exact ⟨B, Finset.mem_filter.mpr ⟨hBF₀, hwB⟩, rfl⟩

private lemma spectral_stability_via_active {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) (hG : G ≠ ⊥) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform 2 H ∧ IsShifted H ∧ H.card = (edgeFamily G).card ∧
        ((symmDiff (edgeFamily G) H).card : ℝ) / 2 ≤
          ((∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
            (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2)) / 2 := by
  let S := activeVertices G
  let m := S.card
  have hm_pos : 0 < m := by
    obtain ⟨e, he⟩ := SimpleGraph.edgeFinset_nonempty.mpr hG
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hdeg_u : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr he⟩
      have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_u⟩
      exact Finset.card_pos.mpr ⟨u, hu⟩
  have hm_le : m ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
  let lift : Finset (Fin m) → Finset (Fin n) := Finset.image emb
  have hlift_inj : Function.Injective lift := Finset.image_injective emb.injective
  have hex_pre : ∀ A ∈ edgeFamily G, ∃ B : Finset (Fin m), lift B = A := by
    intro A hA
    obtain ⟨u, v, huv, rfl⟩ := mem_edgeFamily_iff.mp hA
    have hdeg_u : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hdeg_v : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_u⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_v⟩
    have hu_lt : u.1 < m := (mem_activeVertices_iff_lt hdeg u).mp huS
    have hv_lt : v.1 < m := (mem_activeVertices_iff_lt hdeg v).mp hvS
    refine ⟨{⟨u.1, hu_lt⟩, ⟨v.1, hv_lt⟩}, ?_⟩
    simp [lift, emb]
  let F₀ : Finset (Finset (Fin m)) :=
    (Finset.univ.powersetCard 2).filter fun B ↦ lift B ∈ edgeFamily G
  have hF₀_lift : F₀.image lift = edgeFamily G := by
    ext A
    rw [Finset.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (Finset.mem_filter.mp hB).2
    · intro hA
      obtain ⟨B, rfl⟩ := hex_pre A hA
      have hB2 : B.card = 2 := by
        have h := isUniform_edgeFamily G (lift B) hA
        rwa [Finset.card_image_of_injective _ emb.injective] at h
      exact ⟨B, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB2⟩, hA⟩, rfl⟩
  have hF₀_unif : IsUniform 2 F₀ := by
    rw [isUniform_iff]
    intro B hB
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  let K₀ : AbstractSimplicialComplex (Fin m) :=
    { faces := {σ | σ.Nonempty ∧ ∃ B ∈ F₀, σ ⊆ B}
      isRelLowerSet_faces := by
        rintro σ ⟨hσ, B, hB, hσB⟩
        exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, B, hB, hτσ.trans hσB⟩⟩
      singleton_mem := fun x ↦ by
        have hxS : emb x ∈ S := (mem_activeVertices_iff_lt hdeg (emb x)).mpr x.2
        have hxpos : 0 < vertexDegree (edgeFamily G) (emb x) := by
          rw [vertexDegree_edgeFamily]
          exact (Finset.mem_filter.mp hxS).2
        obtain ⟨A, hA⟩ := Finset.card_pos.mp hxpos
        rw [Finset.mem_filter] at hA
        obtain ⟨B, rfl⟩ := hex_pre A hA.1
        have hxB : x ∈ B := by
          obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp hA.2
          rwa [emb.injective hyx] at hyB
        have hB2 : B.card = 2 := by
          have h := isUniform_edgeFamily G (lift B) hA.1
          rwa [Finset.card_image_of_injective _ emb.injective] at h
        have hBF₀ : B ∈ F₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB2⟩, hA.1⟩
        exact ⟨Finset.singleton_nonempty x, B, hBF₀, Finset.singleton_subset_iff.mpr hxB⟩ }
  have hK₀_pure : K₀.toPreAbstractSimplicialComplex.IsPure 1 := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    intro σ hσ
    obtain ⟨_, B, hB, hσB⟩ := hσ
    have hB2 := hF₀_unif B hB
    exact ⟨B, ⟨Finset.card_pos.mp (by omega), B, hB, subset_rfl⟩, hσB, hB2⟩
  have hK₀_facets : facets K₀ = F₀ := by
    classical
    rw [facets_eq_filter_card hK₀_pure]
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (σ.Nonempty ∧ ∃ B ∈ F₀, σ ⊆ B) ∧ σ.card = 2 ↔ σ ∈ F₀
    constructor
    · rintro ⟨⟨_, B, hB, hσB⟩, hcard⟩
      have hB2 := hF₀_unif B hB
      rwa [Finset.eq_of_subset_of_card_le hσB (by omega)]
    · intro hσ
      have h2 := hF₀_unif σ hσ
      exact ⟨⟨Finset.card_pos.mp (by omega), σ, hσ, subset_rfl⟩, h2⟩
  have hvd : ∀ z : Fin m, vertexDegree F₀ z = G.degree (emb z) := fun z ↦
    (vertexDegree_preimage_emb emb F₀ (edgeFamily G) hF₀_lift z).trans
      (vertexDegree_edgeFamily G (emb z))
  have hdeg_K₀ : Antitone (vertexDegree (facets K₀)) := by
    intro x y hxy
    rw [hK₀_facets, hvd x, hvd y]
    exact hdeg (Fin.le_def.mpr (Fin.le_def.mp hxy))
  obtain ⟨H₀, hH₀u, hH₀s, hH₀card, hK₀_symm, _, _, _⟩ :=
    spectral_stability (hk := le_rfl) hK₀_pure hdeg_K₀
  let H : Finset (Finset (Fin n)) := H₀.image lift
  have hHu : IsUniform 2 H := by
    rw [isUniform_iff]
    intro A hA
    obtain ⟨B, hBH₀, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.card_image_of_injective _ emb.injective]
    exact hH₀u B hBH₀
  have hHs : IsShifted H := isShifted_image_castLE hm_le hH₀s
  have hHcard : H.card = (edgeFamily G).card := by
    rw [← hF₀_lift, ← hK₀_facets,
      Finset.card_image_of_injective H₀ hlift_inj,
      Finset.card_image_of_injective (facets K₀) hlift_inj]
    exact hH₀card
  have hsymm_eq : (symmDiff (edgeFamily G) H).card = (symmDiff (facets K₀) H₀).card := by
    rw [← hF₀_lift, ← hK₀_facets]
    have himg :
        symmDiff ((facets K₀).image lift) (H₀.image lift) =
          (symmDiff (facets K₀) H₀).image lift := by
      ext A
      simp only [Finset.mem_symmDiff, Finset.mem_image]
      constructor
      · rintro (⟨⟨B, hB1, rfl⟩, hnot⟩ | ⟨⟨B, hB2, rfl⟩, hnot⟩)
        · exact ⟨B, Or.inl ⟨hB1, fun h ↦ hnot ⟨B, h, rfl⟩⟩, rfl⟩
        · exact ⟨B, Or.inr ⟨hB2, fun h ↦ hnot ⟨B, h, rfl⟩⟩, rfl⟩
      · rintro ⟨B, ⟨hB1, hnot⟩ | ⟨hB2, hnot⟩, rfl⟩
        · exact Or.inl ⟨⟨B, hB1, rfl⟩, fun ⟨B', hB', heq⟩ ↦ hnot (hlift_inj heq ▸ hB')⟩
        · exact Or.inr ⟨⟨B, hB2, rfl⟩, fun ⟨B', hB', heq⟩ ↦ hnot (hlift_inj heq ▸ hB')⟩
    rw [himg, Finset.card_image_of_injective _ hlift_inj]
  have hshdef_eq : shdef (facets K₀) = shdef (edgeFamily G) := by
    have hK₀_gap := secondMomentDefect_eq_two_mul_shdef (hk := le_rfl) hK₀_pure hdeg_K₀
    have hG_gap := graphSecondMomentDefect_eq_two_mul_shdef G hdeg
    have hK₀_conj :
        (∑ r ∈ Finset.Icc 1 (facets K₀).card, ((conjDegree K₀ r : ℝ) ^ 2)) =
          ∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2) := by
      have hcard_eq : (facets K₀).card = G.edgeFinset.card := by
        rw [← card_edgeFamily G, ← hF₀_lift, ← hK₀_facets,
          Finset.card_image_of_injective _ hlift_inj]
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hcr : conjDegree K₀ r = graphConjDegree G r := by
        rw [conjDegree_eq_card_filter, graphConjDegree_eq_card_filter, hK₀_facets]
        refine Finset.card_bij (fun (x : Fin m) _ ↦ emb x) ?_
          (fun _ _ _ _ h ↦ emb.injective h) ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hvd x ▸ hx.2⟩
        · intro v hv
          rw [Finset.mem_filter] at hv
          have hvS : v ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_trans hr1 hv.2⟩
          have hvlt : v.1 < m := (mem_activeVertices_iff_lt hdeg v).mp hvS
          have hv_emb : emb ⟨v.1, hvlt⟩ = v := Fin.ext rfl
          refine ⟨⟨v.1, hvlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv_emb⟩
          rw [hvd ⟨v.1, hvlt⟩, hv_emb]
          exact hv.2
      rw [hcr]
    have hK₀_spec :
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K₀.RealizationCell 0)) ↦
            0 < (K₀.isSymmetric_unitUpLaplacian 0).eigenvalues
              (K₀.finrank_hilbertChain 0) i),
          ((K₀.isSymmetric_unitUpLaplacian 0).eigenvalues
            (K₀.finrank_hilbertChain 0) i) ^ 2) =
          ∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 := by
      rw [K₀.sum_posEigenvalues_sq_unitUpLaplacian 0,
        ← card_facets_eq_card_realizationCell hK₀_pure,
        card_ridgeAdjacentCellPairs_eq_adjCount (by decide : 1 ≤ 1) hK₀_pure,
        hK₀_facets]
      have hadj_eq : adjCount 2 F₀ = adjCount 2 (edgeFamily G) := by
        rw [← hF₀_lift, ← Nat.mul_left_cancel_iff (by decide : 0 < 2),
          ← card_orderedAdjPairs_eq_two_mul_adjCount,
          ← card_orderedAdjPairs_eq_two_mul_adjCount]
        refine Finset.card_bij (fun p _ ↦ (lift p.1, lift p.2)) ?_
          (fun _ _ _ _ h ↦ Prod.ext (hlift_inj (Prod.ext_iff.mp h).1)
            (hlift_inj (Prod.ext_iff.mp h).2)) ?_
        · rintro ⟨B₁, B₂⟩ hp
          rw [mem_orderedAdjPairs_iff] at hp ⊢
          refine ⟨Finset.mem_image_of_mem lift hp.1, Finset.mem_image_of_mem lift hp.2.1,
            fun h ↦ hp.2.2.1 (hlift_inj h), ?_⟩
          rw [inter_image_emb emb B₁ B₂, Finset.card_image_of_injective _ emb.injective, hp.2.2.2]
        · rintro ⟨A₁, A₂⟩ hp
          rw [mem_orderedAdjPairs_iff, Finset.mem_image, Finset.mem_image] at hp
          obtain ⟨⟨B₁, hB₁, rfl⟩, ⟨B₂, hB₂, rfl⟩, hne, hinter⟩ := hp
          refine ⟨(B₁, B₂), mem_orderedAdjPairs_iff.mpr
            ⟨hB₁, hB₂, fun h ↦ hne (congrArg lift h), ?_⟩, rfl⟩
          rw [inter_image_emb emb B₁ B₂, Finset.card_image_of_injective _ emb.injective] at hinter
          exact hinter
      have hF₀_card : F₀.card = G.edgeFinset.card := by
        rw [← card_edgeFamily G, ← hF₀_lift, Finset.card_image_of_injective _ hlift_inj]
      have h02 : (0 + 2 : ℕ) = 2 := rfl
      have hch2 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
      rw [h02, hF₀_card, hadj_eq, hch2, sum_eigenvalues_sq_lapMatrix_eq_adjCount G]
    have htwo : 2 * (shdef (facets K₀) : ℝ) = 2 * (shdef (edgeFamily G) : ℝ) := by
      rw [← hK₀_gap, ← hG_gap, hK₀_conj, hK₀_spec]
    exact Nat.cast_injective (by linarith : (shdef (facets K₀) : ℝ) = (shdef (edgeFamily G) : ℝ))
  refine ⟨H, hHu, hHs, hHcard, ?_⟩
  rw [hsymm_eq, graphSecondMomentDefect_eq_two_mul_shdef G hdeg, ← hshdef_eq]
  linarith

/-! ### 2. Threshold-graph stability and zero-defect characterizations -/

/-- Threshold-graph stability (`cor:graph`, finite-sum form): let `G` be a finite simple graph
on `Fin n` labeled so that `G.degree` is nonincreasing (`Antitone`). Then there exists a threshold
graph `H` on `Fin n` with `H.edgeFinset.card = G.edgeFinset.card` such that
`((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) / 2` is bounded above by one half of the
second-moment gap between `graphConjDegree G` and the Laplacian eigenvalues of `G`. -/
theorem thresholdGraph_stability {n : ℕ} (G : SimpleGraph (Fin n)) [instG : DecidableRel G.Adj]
    (hdeg : Antitone fun v ↦ G.degree v) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      H.IsThresholdGraph ∧ H.edgeFinset.card = G.edgeFinset.card ∧
        ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) / 2 ≤
          ((∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
            (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2)) / 2 := by
  by_cases hG : G = ⊥
  · have hfam0 : edgeFamily G = ∅ := by simp [hG]
    refine ⟨G, instG, hG ▸ SimpleGraph.isThresholdGraph_bot, rfl, ?_⟩
    rw [graphSecondMomentDefect_eq_two_mul_shdef G hdeg, hfam0]
    simp
  · obtain ⟨F', hF'u, hF's, hF'card, hbound⟩ := spectral_stability_via_active G hdeg hG
    let H := graphOfEdgeFamily F'
    have hHF' : edgeFamily H = F' := edgeFamily_graphOfEdgeFamily hF'u
    refine ⟨H, inferInstance, isThresholdGraph_graphOfEdgeFamily hF'u hF's, ?_, ?_⟩
    · rw [← card_edgeFamily H, ← card_edgeFamily G, hHF', hF'card]
    · rw [← card_symmDiff_edgeFamily G H, hHF']
      exact hbound

/-- Infinite-sum (`PNat`) form of the threshold-graph stability theorem (`cor:graph`). -/
theorem tsum_thresholdGraph_stability {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : Antitone fun v ↦ G.degree v) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      H.IsThresholdGraph ∧ H.edgeFinset.card = G.edgeFinset.card ∧
        ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) / 2 ≤
          ((∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) -
            (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2)) / 2 := by
  rw [tsum_graphConjDegree_sq_eq]
  exact thresholdGraph_stability G hdeg

/-- Zero-defect recovery of thresholdness: if `G` has nonincreasing vertex degrees and its
Laplacian second-moment gap vanishes, then `G` is a threshold graph. -/
theorem isThresholdGraph_of_graphSecondMomentDefect_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v)
    (hzero :
      (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
        (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0) :
    G.IsThresholdGraph := by
  obtain ⟨H, instH, hHthr, _, hbound⟩ := thresholdGraph_stability G hdeg
  rw [hzero, zero_div] at hbound
  have hnonneg : (0 : ℝ) ≤ ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) / 2 := by positivity
  have hzero_real : ((symmDiff G.edgeFinset H.edgeFinset).card : ℝ) = 0 := by linarith
  have hcard0 : (symmDiff G.edgeFinset H.edgeFinset).card = 0 := Nat.cast_eq_zero.mp hzero_real
  have hsymm0 : symmDiff G.edgeFinset H.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard0
  have hedge_eq : G.edgeFinset = H.edgeFinset := symmDiff_eq_bot.mp hsymm0
  have hGH : G = H := SimpleGraph.edgeFinset_inj.mp hedge_eq
  exact hGH ▸ hHthr

/-- Infinite-sum (`PNat`) zero-defect recovery of thresholdness. -/
theorem tsum_isThresholdGraph_of_graphSecondMomentDefect_eq_zero {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v)
    (hzero :
      (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) -
        (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0) :
    G.IsThresholdGraph := by
  rw [tsum_graphConjDegree_sq_eq] at hzero
  exact isThresholdGraph_of_graphSecondMomentDefect_eq_zero G hdeg hzero

/-- Characterization of threshold graphs on `Fin n` with nonincreasing vertex degrees via
vanishing of the Laplacian second-moment gap. -/
theorem graphSecondMomentDefect_eq_zero_iff_isThresholdGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) :
    (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0 ↔
      G.IsThresholdGraph := by
  refine ⟨isThresholdGraph_of_graphSecondMomentDefect_eq_zero G hdeg, fun hG ↦ ?_⟩
  rw [graphSecondMomentDefect_eq_two_mul_shdef G hdeg,
    shdef_eq_zero_iff_isShifted.mpr (isShifted_edgeFamily_of_isThresholdGraph hG hdeg)]
  norm_num

/-- Infinite-sum (`PNat`) characterization of threshold graphs with nonincreasing vertex degrees via
vanishing of the Laplacian second-moment gap. -/
theorem tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) :
    (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0 ↔
      G.IsThresholdGraph := by
  rw [tsum_graphConjDegree_sq_eq]
  exact graphSecondMomentDefect_eq_zero_iff_isThresholdGraph G hdeg

private lemma graphSecondMomentDefect_comap_perm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n))
    [DecidableRel (G.comap σ.symm).Adj] :
    (∑ r ∈ Finset.Icc 1 (G.comap σ.symm).edgeFinset.card,
        ((graphConjDegree (G.comap σ.symm) r : ℝ) ^ 2)) -
      (∑ i : Fin n, (((G.comap σ.symm).isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) =
      (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
        (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) := by
  let G' := G.comap σ.symm
  let e : G ≃g G' :=
    { toFun := σ
      invFun := σ.symm
      left_inv := σ.symm_apply_apply
      right_inv := σ.apply_symm_apply
      map_rel_iff' := by simp [G'] }
  have hcard : G'.edgeFinset.card = G.edgeFinset.card := by
    rw [← card_edgeFamily G', ← card_edgeFamily G]
    refine Finset.card_bij (fun A _ ↦ A.image σ.symm) ?_
      (fun _ _ _ _ h ↦ Finset.image_injective σ.symm.injective h) ?_
    · intro A hA
      obtain ⟨u, v, huv, rfl⟩ := mem_edgeFamily_iff.mp hA
      rw [mem_edgeFamily_iff]
      exact ⟨σ.symm u, σ.symm v, huv, by simp⟩
    · intro A hA
      obtain ⟨u, v, huv, rfl⟩ := mem_edgeFamily_iff.mp hA
      refine ⟨{σ u, σ v}, mem_edgeFamily_iff.mpr ⟨σ u, σ v, ?_, rfl⟩, ?_⟩
      · simpa [G'] using huv
      · simp
  have hdeg_eq : ∀ v : Fin n, G'.degree v = G.degree (σ.symm v) := by
    intro v
    have h := e.degree_eq (σ.symm v)
    have hev : e (σ.symm v) = v := σ.apply_symm_apply v
    rwa [hev] at h
  have hconj : ∀ r : ℕ, graphConjDegree G' r = graphConjDegree G r := by
    intro r
    rw [graphConjDegree_eq_card_filter, graphConjDegree_eq_card_filter]
    refine Finset.card_bij (fun v _ ↦ σ.symm v) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, hdeg_eq v ▸ hv.2⟩
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply w⟩
      have hdeg_w : G'.degree (σ w) = G.degree w := e.degree_eq w
      exact hdeg_w ▸ hw.2
  have hsum_deg : ∑ v : Fin n, (G'.degree v : ℝ) = ∑ v : Fin n, (G.degree v : ℝ) := by
    refine Fintype.sum_equiv σ.symm (fun v ↦ (G'.degree v : ℝ)) (fun w ↦ (G.degree w : ℝ))
      fun v ↦ ?_
    congr 1
    exact hdeg_eq v
  have hsum_deg_sq :
      ∑ v : Fin n, (G'.degree v : ℝ) ^ 2 = ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := by
    refine Fintype.sum_equiv σ.symm (fun v ↦ (G'.degree v : ℝ) ^ 2)
      (fun w ↦ (G.degree w : ℝ) ^ 2) fun v ↦ ?_
    congr 2
    exact hdeg_eq v
  have hsum_conj :
      (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G' r : ℝ) ^ 2)) =
        ∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [hconj r]
  rw [sum_eigenvalues_sq_lapMatrix G', sum_eigenvalues_sq_lapMatrix G,
    hsum_deg, hsum_deg_sq, hcard, hsum_conj]

/-- Unlabeled characterization of threshold graphs via vanishing of the Laplacian second-moment
gap (`\eqref{eq:equality}` for `k = 1`, without pre-ordering vertex degrees). -/
theorem graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0 ↔
      G.IsThresholdGraph := by
  classical
  let π : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort fun v ↦ G.degree v)
  let σ : Equiv.Perm (Fin n) := π.symm
  let e : G ≃g G.comap σ.symm :=
    { toFun := σ
      invFun := σ.symm
      left_inv := σ.symm_apply_apply
      right_inv := σ.apply_symm_apply
      map_rel_iff' := by simp }
  have hdeg' : Antitone fun v ↦ (G.comap σ.symm).degree v := by
    have hdeg_eq : ∀ v : Fin n, (G.comap σ.symm).degree v = G.degree (σ.symm v) := by
      intro v
      have h := e.degree_eq (σ.symm v)
      have hev : e (σ.symm v) = v := σ.apply_symm_apply v
      rwa [hev] at h
    intro x y hxy
    dsimp only
    rw [hdeg_eq y, hdeg_eq x]
    simp only [Equiv.symm_symm, σ, π, Equiv.trans_apply]
    exact Tuple.monotone_sort (fun v ↦ G.degree v) (Fin.rev_le_rev.mpr hxy)
  rw [← graphSecondMomentDefect_comap_perm G σ,
    graphSecondMomentDefect_eq_zero_iff_isThresholdGraph (G.comap σ.symm) hdeg']
  exact e.isThresholdGraph_iff.symm

/-- Infinite-sum (`PNat`) unlabeled characterization of threshold graphs via vanishing of the
Laplacian second-moment gap. -/
theorem tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0 ↔
      G.IsThresholdGraph := by
  rw [tsum_graphConjDegree_sq_eq]
  exact graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled G

/-! ### 3. Concrete four-vertex graph witnesses (`diamondGraph` and `pathGraph 4`) -/

/-- Vertex permutation `swap 0 2` on `Fin 4` ordering the vertices of `SimpleGraph.diamondGraph`
by nonincreasing degree `(3, 3, 2, 2)`. -/
def diamondOrderPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (2 : Fin 4)

/-- Definitional unfolding of `diamondOrderPerm`. -/
theorem diamondOrderPerm_def :
    diamondOrderPerm = Equiv.swap (0 : Fin 4) (2 : Fin 4) := rfl

/-- The four-vertex diamond graph relabeled so that vertices `{0, 1}` have degree `3` and
vertices `{2, 3}` have degree `2`. -/
def diamondGraphOrdered : SimpleGraph (Fin 4) :=
  SimpleGraph.diamondGraph.comap diamondOrderPerm

/-- Decidable adjacency instance for `diamondGraphOrdered`. -/
instance instDecidableRelDiamondGraphOrderedAdj : DecidableRel diamondGraphOrdered.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (SimpleGraph.diamondGraph.Adj (diamondOrderPerm u) (diamondOrderPerm v)))

/-- Definitional unfolding of `diamondGraphOrdered`. -/
theorem diamondGraphOrdered_def :
    diamondGraphOrdered = SimpleGraph.diamondGraph.comap diamondOrderPerm := rfl

/-- `diamondGraphOrdered` is a threshold graph on `Fin 4`. -/
theorem isThresholdGraph_diamondGraphOrdered : diamondGraphOrdered.IsThresholdGraph := by
  let e : SimpleGraph.diamondGraph ≃g diamondGraphOrdered :=
    { toFun := diamondOrderPerm
      invFun := diamondOrderPerm.symm
      left_inv := diamondOrderPerm.symm_apply_apply
      right_inv := diamondOrderPerm.apply_symm_apply
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  exact (e.isThresholdGraph_iff).mp SimpleGraph.isThresholdGraph_diamondGraph

/-- Vertex degrees of `diamondGraphOrdered` are nonincreasing (`3, 3, 2, 2`). -/
theorem antitone_degree_diamondGraphOrdered : Antitone fun v ↦ diamondGraphOrdered.degree v := by
  decide

/-- The Laplacian second-moment gap of `diamondGraphOrdered` vanishes (`shdef = 0`). -/
theorem tsum_graphSecondMomentDefect_diamondGraphOrdered :
    (∑' r : ℕ+, ((graphConjDegree diamondGraphOrdered r : ℝ) ^ 2)) -
      (∑ i : Fin 4, ((diamondGraphOrdered.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 0 :=
  (tsum_graphSecondMomentDefect_eq_zero_iff_isThresholdGraph diamondGraphOrdered
    antitone_degree_diamondGraphOrdered).mpr isThresholdGraph_diamondGraphOrdered

/-- Vertex permutation on `Fin 4` sending the standard path `0 - 1 - 2 - 3` to
`2 - 0 - 1 - 3` with nonincreasing vertex degrees `(2, 2, 1, 1)`. -/
def pathFourGraphPerm : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

/-- Definitional unfolding of `pathFourGraphPerm`. -/
theorem pathFourGraphPerm_def :
    pathFourGraphPerm = ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ := rfl

/-- The four-vertex path graph relabeled with edges `{0, 1}, {0, 2}, {1, 3}` and nonincreasing
vertex degrees `(2, 2, 1, 1)`. -/
def pathGraphFourOrdered : SimpleGraph (Fin 4) :=
  graphOfEdgeFamily pathFourOrderedEdges

/-- Decidable adjacency instance for `pathGraphFourOrdered`. -/
instance instDecidableRelPathGraphFourOrderedAdj : DecidableRel pathGraphFourOrdered.Adj :=
  instDecidableRelGraphOfEdgeFamilyAdj pathFourOrderedEdges

/-- Definitional unfolding of `pathGraphFourOrdered`. -/
theorem pathGraphFourOrdered_def :
    pathGraphFourOrdered = graphOfEdgeFamily pathFourOrderedEdges := rfl

/-- `pathGraphFourOrdered` is not a threshold graph. -/
theorem not_isThresholdGraph_pathGraphFourOrdered :
    ¬ pathGraphFourOrdered.IsThresholdGraph := by
  let e : SimpleGraph.pathGraph 4 ≃g pathGraphFourOrdered :=
    { toFun := pathFourGraphPerm
      invFun := pathFourGraphPerm.symm
      left_inv := pathFourGraphPerm.symm_apply_apply
      right_inv := pathFourGraphPerm.apply_symm_apply
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  intro h
  exact SimpleGraph.not_isThresholdGraph_pathGraph_four ((e.isThresholdGraph_iff).mpr h)

/-- Vertex degrees of `pathGraphFourOrdered` are nonincreasing (`2, 2, 1, 1`). -/
theorem antitone_degree_pathGraphFourOrdered :
    Antitone fun v ↦ pathGraphFourOrdered.degree v := by
  decide

/-- The Laplacian second-moment gap of `pathGraphFourOrdered` equals `4` (`shdef = 2`). -/
theorem tsum_graphSecondMomentDefect_pathGraphFourOrdered :
    (∑' r : ℕ+, ((graphConjDegree pathGraphFourOrdered r : ℝ) ^ 2)) -
      (∑ i : Fin 4, ((pathGraphFourOrdered.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) = 4 := by
  have hedge : edgeFamily pathGraphFourOrdered = pathFourOrderedEdges := by
    simpa [pathGraphFourOrdered_def] using
      edgeFamily_graphOfEdgeFamily (by decide : IsUniform 2 pathFourOrderedEdges)
  rw [tsum_graphSecondMomentDefect_eq_two_mul_shdef pathGraphFourOrdered
    antitone_degree_pathGraphFourOrdered, hedge]
  have hsh : shdef pathFourOrderedEdges = 2 := by decide
  rw [hsh]
  norm_num

end Papers.arxiv_2608_15358
