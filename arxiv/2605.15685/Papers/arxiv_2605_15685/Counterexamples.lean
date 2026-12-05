module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15685.GaussBonnet
public import Papers.arxiv_2605_15685.PrismDiscrepancy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Counterexamples on Genuine Carriers

Compiling counterexamples on genuine `ContactSequence` and `PreAbstractSimplicialComplex` carriers
satisfying all standing paper hypotheses (including strictly decreasing positive temporal weight
functions `g : ℝ → ℝ` on `(0, ∞)`) for the mathematical discrepancies documented in
`README.md#formalization-notes` for Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence
Temporal Networks via Spatiotemporal Prism Complexes* (`arXiv:2605.15685`), under standard Lean
axioms.

## Main declarations

- `prop_discrepancy_and_prism_specialization_sign_counterexample` (`\label{prop:discrepancy}`,
  `\label{cor:prism_specialization}`(ii))
- `cor_prism_specialization_empty_parallel_counterexample` (`\label{cor:prism_specialization}`(ii)
  when `parallelFinset` is empty)
- `cor_prism_specialization_diagonal_weight_two_counterexample`
  (`\label{cor:prism_specialization}`(ii) on diagonal edges when `g(Δt) = 2 ≠ 1`)
- `eq_hg_decomp_counterexample_gt_one_and_diagonal` (`\label{eq:hg_decomp}` when `g(Δt) > 1` or on
  diagonal edges)
- `gauss_bonnet_alternating_sum_prism_counterexample` (`\label{prop:gauss_bonnet}` first equality
  and `\label{lem:forman_GB}` on a spatiotemporal prism complex)
- `forman_gauss_bonnet_closed_sphere_counterexample` (`\label{lem:forman_GB}` on the closed
  boundaryless `2`-sphere `∂Δ³`)
- `appendix_gauss_bonnet_coeff_two_counterexample` (`\label{app:GB_proof}` and
  `\label{eq:R_explicit}` factor-of-`2` discrepancy)
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex ContactSequence

/-! ### Shared genuine contact-sequence witnesses and strictly decreasing weights -/

section DiscrepancyCounterexamples

private def threeNodeWitnessCS : ContactSequence (Fin 3) where
  contacts := {((0 : Fin 3), (1 : Fin 3), (0 : ℝ)), ((1 : Fin 3), (2 : Fin 3), (0 : ℝ)),
    ((0 : Fin 3), (2 : Fin 3), (0 : ℝ)), ((0 : Fin 3), (1 : Fin 3), (1 : ℝ))}
  finite_contacts := by simp
  loopless := by
    rintro i j t h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide

private lemma strictAntiOn_inv_one_add :
    StrictAntiOn (fun x : ℝ ↦ 1 / (1 + x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private lemma strictAntiOn_four_div_one_add :
    StrictAntiOn (fun x : ℝ ↦ 4 / (1 + x)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

private lemma mem_threeNode_activeTimes_iff {t : ℝ} :
    t ∈ threeNodeWitnessCS.activeTimes ↔ t = 0 ∨ t = 1 := by
  rw [ContactSequence.mem_activeTimes_iff]
  constructor
  · rintro ⟨i, j, h⟩
    simp only [threeNodeWitnessCS, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  · rintro (rfl | rfl) <;> exact ⟨0, 1, by simp [threeNodeWitnessCS]⟩

private lemma threeNode_activeTimesList_eq :
    threeNodeWitnessCS.activeTimesList = [0, 1] := by
  have hfin : threeNodeWitnessCS.activeTimesFinset = ({0, 1} : Finset ℝ) := by
    ext t; rw [ContactSequence.mem_activeTimesFinset_iff, mem_threeNode_activeTimes_iff]; simp
  rw [ContactSequence.activeTimesList_def, hfin]
  have heq : ({(0 : ℝ), 1} : Finset ℝ) = ([(0 : ℝ), 1] : List ℝ).toFinset := by ext x; simp
  rw [heq]; exact (List.toFinset_sort (· ≤ ·) (by simp)).mpr (by norm_num)

private lemma mem_threeNode_activeTimePairs_iff {p : ℝ × ℝ} :
    p ∈ threeNodeWitnessCS.activeTimePairs 1 ↔ p = (0, 1) := by
  rw [ContactSequence.mem_activeTimePairs_iff, threeNode_activeTimesList_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  constructor
  · rintro ⟨i, j, hi, hj, hpos, _, rfl⟩
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; rfl
  · rintro rfl
    exact ⟨0, 1, by omega, by omega, by omega, by omega, rfl⟩

private lemma two_notMem_threeNode_activeVerticesAt_one :
    (2 : Fin 3) ∉ threeNodeWitnessCS.activeVerticesAt 1 := by
  rw [ContactSequence.mem_activeVerticesAt_iff]
  rintro ⟨w, hw⟩
  rw [ContactSequence.instantaneousGraph_adj] at hw
  simp only [threeNodeWitnessCS, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hw
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
    (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
    first | (exfalso; linarith) | exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma threeNode_spatial_edge_mem {i j : Fin 3} (hij : i ≠ j)
    (hadj : (threeNodeWitnessCS.instantaneousGraph 0).Adj i j) :
    ({(i, (0 : ℝ)), (j, (0 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      threeNodeWitnessCS.spatiotemporalPrismComplex 1 := by
  refine (IsConcreteLE.le_iff.mp
    (threeNodeWitnessCS.spacetimeFlagComplex_le_spatiotemporalPrismComplex 1 0)) ?_
  rw [ContactSequence.mem_spacetimeFlagComplex_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have himg : ({(i, (0 : ℝ)), (j, (0 : ℝ))} : Finset (Fin 3 × ℝ)).image Prod.fst = {i, j} := by
      rw [Finset.image_insert, Finset.image_singleton]
    rw [himg]
    exact (ContactSequence.pair_mem_spatialFlagComplex_iff hij).mpr hadj
  · rcases Finset.mem_insert.mp hp with rfl | hp'
    · rfl
    · rw [Finset.mem_singleton.mp hp']

private lemma threeNode_parallel_zero_two {e : Finset (Fin 3 × ℝ)}
    (he : e ∈ threeNodeWitnessCS.spatiotemporalPrismComplex 1) (he2 : e.card = 2)
    (h0 : ((0 : Fin 3), (0 : ℝ)) ∈ e) (h1 : ∃ p ∈ e, p.2 = 1) :
    IsParallel (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      e {((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} := by
  have he' : ({((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} : Finset (Fin 3 × ℝ)) ∈
      threeNodeWitnessCS.spatiotemporalPrismComplex 1 :=
    threeNode_spatial_edge_mem (by decide)
      (ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [threeNodeWitnessCS])))
  have he'2 : ({((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} : Finset (Fin 3 × ℝ)).card = 2 :=
    Finset.card_pair (by decide)
  have hne : e ≠ {((0 : Fin 3), (0 : ℝ)), ((2 : Fin 3), (0 : ℝ))} := by
    intro h; obtain ⟨p, hp, hp1⟩ := h1; rw [h] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact absurd hp1 (by norm_num)
    · rw [Finset.mem_singleton.mp hp'] at hp1; exact absurd hp1 (by norm_num)
  refine (isParallel_one_simplex_iff he he' he2 he'2 hne).mpr ⟨⟨(0, 0), Finset.mem_inter.mpr
    ⟨h0, Finset.mem_insert_self _ _⟩⟩, ?_⟩
  rintro ⟨β, hβ, -, heβ, he'β⟩
  obtain ⟨p, hp, hp1⟩ := h1
  have hpβ : p ∈ β := heβ.subset hp
  have h0β : ((0 : Fin 3), (0 : ℝ)) ∈ β := he'β.subset (Finset.mem_insert_self _ _)
  have h2β : ((2 : Fin 3), (0 : ℝ)) ∈ β := he'β.subset (by simp)
  rcases ContactSequence.mem_spatiotemporalPrismComplex_iff.mp hβ with
    ⟨t, -, hβt⟩ | ⟨pair, hpair, hβp⟩
  · have ht0 : (0 : ℝ) = t := (ContactSequence.mem_spacetimeFlagComplex_iff.mp hβt).2 _ h0β
    have ht1 : (1 : ℝ) = t := hp1 ▸ (ContactSequence.mem_spacetimeFlagComplex_iff.mp hβt).2 _ hpβ
    exact absurd (ht0.trans ht1.symm) (by norm_num)
  · rw [mem_threeNode_activeTimePairs_iff] at hpair; subst hpair
    obtain ⟨σ, hσ, hβσ⟩ := ContactSequence.mem_prismStack_iff.mp hβp
    have h2σ : (2 : Fin 3) ∈ σ :=
      fst_image_subset_of_mem_hatcherPrism hβσ (Finset.mem_image.mpr ⟨(2, 0), h2β, rfl⟩)
    exact two_notMem_threeNode_activeVerticesAt_one
      ((ContactSequence.mem_spatialFlagComplex_iff.mp
        (PreAbstractSimplicialComplex.mem_inf.mp hσ).2).2.1 h2σ)

private lemma edgeTimeGap_zero_one {V : Type*} [DecidableEq V] (a b : V) :
    edgeTimeGap ({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (V × ℝ)) = 1 := by
  have himg : ({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (V × ℝ)).image Prod.snd = {0, 1} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have hne : (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (V × ℝ)).image Prod.snd).Nonempty := by
    rw [himg]; exact Finset.insert_nonempty _ _
  rw [edgeTimeGap_def, dite_eq_left hne]
  have hmax : (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (V × ℝ)).image Prod.snd).max' hne = 1 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ (himg ▸ by simp))
    rw [himg] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · rw [Finset.mem_singleton.mp hy']
  have hmin : (({(a, (0 : ℝ)), (b, (1 : ℝ))} : Finset (V × ℝ)).image Prod.snd).min' hne = 0 := by
    refine le_antisymm (Finset.min'_le _ _ (himg ▸ Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun y hy ↦ ?_)
    rw [himg] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · rw [Finset.mem_singleton.mp hy']; norm_num
  rw [hmax, hmin, sub_zero]

private lemma threeNode_eTp_mem :
    threeNodeWitnessCS.IsTemporalEdge 1 {(0, 0), (0, 1)} :=
  ContactSequence.isTemporalEdge_iff.mpr ⟨0, 0, 1,
    mem_threeNode_activeTimePairs_iff.mpr rfl,
    ContactSequence.mem_activeVerticesAt_iff.mpr ⟨1,
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [threeNodeWitnessCS]))⟩,
    ContactSequence.mem_activeVerticesAt_iff.mpr ⟨1,
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [threeNodeWitnessCS]))⟩,
    rfl⟩

private lemma threeNode_eDg_mem :
    threeNodeWitnessCS.IsDiagonalEdge 1 {(0, 0), (1, 1)} :=
  ContactSequence.isDiagonalEdge_iff.mpr ⟨0, 1, 0, 1,
    mem_threeNode_activeTimePairs_iff.mpr rfl, by norm_num, by decide,
    ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [threeNodeWitnessCS])),
    ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [threeNodeWitnessCS])),
    rfl⟩

/-- Counterexample refuting the negated sign printed in `\label{prop:discrepancy}`, and
`\label{cor:prism_specialization}`(ii): on a genuine `3`-node contact sequence with `K = 1` and
strictly
decreasing positive temporal weight `g(x) = 1 / (1 + x)`, a temporal edge `e` has
`formanCurvature - augmentedFormanCurvature < 0`, whereas the printed unfactored, factored, and
specialized sums are all strictly positive. -/
theorem prop_discrepancy_and_prism_specialization_sign_counterexample :
    ∃ (C : ContactSequence (Fin 3)) (K : ℕ) (g : ℝ → ℝ) (e : Finset (Fin 3 × ℝ)),
      StrictAntiOn g (Set.Ioi 0) ∧
      (∀ {x : ℝ}, 0 < x → 0 < g x) ∧
      C.IsTemporalEdge K e ∧
      0 < edgeTimeGap e ∧
      let w := defaultPrismWeight g
      let hK := C.finite_faces_spatiotemporalPrismComplex K
      formanCurvature (C.spatiotemporalPrismComplex K) w e -
          augmentedFormanCurvature (C.spatiotemporalPrismComplex K) w e < 0 ∧
        0 < (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK e,
          (Real.sqrt (w e * w {sharedVertex e e'} ^ 2 / w e') -
            w e * Real.sqrt (w e / w e'))) ∧
        0 < (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK e,
          Real.sqrt (w e / w e') * (w {sharedVertex e e'} - w e)) ∧
        0 < (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK e,
          Real.sqrt (w e / w e') * (1 - w e)) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hg_pos : ∀ {x : ℝ}, 0 < x → 0 < g x := fun hx ↦ by positivity
  let e : Finset (Fin 3 × ℝ) := {(0, 0), (0, 1)}
  have he := threeNode_eTp_mem
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isTemporalEdge_def _ _ _).mp he
  have hpar : (parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (threeNode_parallel_zero_two he_mem he_card
      (Finset.mem_insert_self _ _) ⟨(0, 1), by simp [e], rfl⟩)⟩
  have hgap : edgeTimeGap e = 1 := edgeTimeGap_zero_one 0 0
  have hwe : defaultPrismWeight g e = 1 / 2 := by
    rw [defaultPrismWeight_temporal g he, hgap]; dsimp [g]; norm_num
  have hlt : formanCurvature (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (defaultPrismWeight g) e -
      augmentedFormanCurvature (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (defaultPrismWeight g) e < 0 :=
    sub_neg.mpr (formanCurvature_lt_augmentedFormanCurvature_of_isTemporalEdge hg_pos he hpar
      (by rw [hgap]; dsimp [g]; norm_num))
  have hpos3 : 0 < ∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e,
      Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
        (1 - defaultPrismWeight g e) := by
    refine Finset.sum_pos (fun e' _ ↦ ?_) hpar
    have hpos_e' := defaultPrismWeight_pos hg_pos e'
    rw [hwe]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) hpos_e')) (by norm_num)
  have heq2 : (∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e,
        Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
          (defaultPrismWeight g {sharedVertex e e'} - defaultPrismWeight g e)) =
      ∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e,
        Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
          (1 - defaultPrismWeight g e) :=
    Finset.sum_congr rfl fun e' he' ↦ by
      rw [defaultPrismWeight_sharedVertex_eq_one g he_mem he_card he']
  have heq1 : (∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e,
        (Real.sqrt (defaultPrismWeight g e *
            defaultPrismWeight g {sharedVertex e e'} ^ 2 / defaultPrismWeight g e') -
          defaultPrismWeight g e *
            Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e'))) =
      ∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
        (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e,
        Real.sqrt (defaultPrismWeight g e / defaultPrismWeight g e') *
          (1 - defaultPrismWeight g e) := by
    refine Finset.sum_congr rfl fun e' he' ↦ ?_
    rw [defaultPrismWeight_sharedVertex_eq_one g he_mem he_card he', one_pow, mul_one]
    ring
  refine ⟨threeNodeWitnessCS, 1, g, e, strictAntiOn_inv_one_add, hg_pos, he,
    by rw [hgap]; norm_num, hlt, ?_, ?_, hpos3⟩
  · rwa [heq1]
  · rwa [heq2]

/-- Two-node persistent single-edge contact sequence over active times `0` and `1`. -/
private def twoSliceEdgeCS : ContactSequence (Fin 2) where
  contacts := {((0 : Fin 2), (1 : Fin 2), (0 : ℝ)), ((0 : Fin 2), (1 : Fin 2), (1 : ℝ))}
  finite_contacts := by simp
  loopless := by
    rintro i j t h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide

private lemma twoSliceEdgeCS_activeTimesFinset :
    twoSliceEdgeCS.activeTimesFinset = {0, 1} := by
  ext t
  rw [ContactSequence.mem_activeTimesFinset_iff, ContactSequence.mem_activeTimes_iff]
  constructor
  · rintro ⟨i, j, h⟩
    simp only [twoSliceEdgeCS, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  · rintro ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨0, 1, by simp [twoSliceEdgeCS]⟩
    · rw [Finset.mem_singleton.mp ht']; exact ⟨0, 1, by simp [twoSliceEdgeCS]⟩

private lemma twoSliceEdgeCS_activeTimesList :
    twoSliceEdgeCS.activeTimesList = [0, 1] := by
  rw [ContactSequence.activeTimesList_def, twoSliceEdgeCS_activeTimesFinset]
  have heq : ({(0 : ℝ), 1} : Finset ℝ) = ([(0 : ℝ), 1] : List ℝ).toFinset := by ext x; simp
  rw [heq]; exact (List.toFinset_sort (· ≤ ·) (by simp)).mpr (by norm_num)

private lemma mem_twoSliceEdgeCS_activeTimePairs_iff {p : ℝ × ℝ} :
    p ∈ twoSliceEdgeCS.activeTimePairs 1 ↔ p = (0, 1) := by
  rw [ContactSequence.mem_activeTimePairs_iff, twoSliceEdgeCS_activeTimesList]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  constructor
  · rintro ⟨i, j, hi, hj, hpos, _, rfl⟩
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; rfl
  · rintro rfl
    exact ⟨0, 1, by omega, by omega, by omega, by omega, rfl⟩

private lemma twoSliceEdgeCS_spatial_eq (t : ℝ) (ht : t = 0 ∨ t = 1) :
    twoSliceEdgeCS.spatialFlagComplex t =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [ContactSequence.mem_spatialFlagComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
  refine ⟨fun ⟨hne, _, _⟩ ↦ ⟨hne, Finset.subset_univ σ⟩, fun ⟨hne, _⟩ ↦ ⟨hne, ?_, ?_⟩⟩
  · intro v _; rw [ContactSequence.mem_activeVerticesAt_iff]
    fin_cases v
    · refine ⟨1, ContactSequence.instantaneousGraph_adj.mpr (Or.inl ?_)⟩
      rcases ht with rfl | rfl <;> simp [twoSliceEdgeCS]
    · refine ⟨0, ContactSequence.instantaneousGraph_adj.mpr (Or.inr ?_)⟩
      rcases ht with rfl | rfl <;> simp [twoSliceEdgeCS]
  · intro u _ v _ huv
    rw [ContactSequence.instantaneousGraph_adj]
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact Or.inl (by rcases ht with rfl | rfl <;> simp [twoSliceEdgeCS])
    · exact Or.inr (by rcases ht with rfl | rfl <;> simp [twoSliceEdgeCS])
    · exact absurd rfl huv

private lemma snd_zero_or_one_of_mem_twoSliceEdgeCS {τ : Finset (Fin 2 × ℝ)}
    (hτ : τ ∈ twoSliceEdgeCS.spatiotemporalPrismComplex 1) {p : Fin 2 × ℝ} (hp : p ∈ τ) :
    p.2 = 0 ∨ p.2 = 1 := by
  rcases ContactSequence.mem_spatiotemporalPrismComplex_iff.mp hτ with ⟨t, ht, hτs⟩ | ⟨q, hq, hτp⟩
  · have ht' : t ∈ twoSliceEdgeCS.activeTimesFinset :=
      ContactSequence.mem_activeTimesFinset_iff.mpr ht
    rw [twoSliceEdgeCS_activeTimesFinset] at ht'
    rw [(ContactSequence.mem_spacetimeFlagComplex_iff.mp hτs).2 p hp]
    simpa using ht'
  · rw [mem_twoSliceEdgeCS_activeTimePairs_iff] at hq; subst hq
    obtain ⟨σ, _, hτσ⟩ := ContactSequence.mem_prismStack_iff.mp hτp
    exact snd_subset_pair_of_mem_hatcherPrism hτσ hp

/-- Counterexample to the final sentence of `\label{cor:prism_specialization}`(ii)
("In particular, the discrepancy is non-zero when `g(Δt) ≠ 1`"): on `twoSliceEdgeCS` (`Fin 2`
over active times `0, 1` with `K = 1` and strictly decreasing positive `g(x) = 1 / (1 + x)`), the
diagonal edge `e = {(0, 0), (1, 1)}` has `edgeTimeGap e = 1 > 0` and `g(Δt) = 1/2 ≠ 1` (and
`(1/2) g(Δt) = 1/4 ≠ 1`), yet `parallelFinset` at `e` is empty, so
`formanCurvature = augmentedFormanCurvature`. -/
theorem cor_prism_specialization_empty_parallel_counterexample :
    ∃ (C : ContactSequence (Fin 2)) (K : ℕ) (g : ℝ → ℝ) (e : Finset (Fin 2 × ℝ)),
      StrictAntiOn g (Set.Ioi 0) ∧
      (∀ {x : ℝ}, 0 < x → 0 < g x) ∧
      C.IsDiagonalEdge K e ∧
      0 < edgeTimeGap e ∧
      g (edgeTimeGap e) ≠ 1 ∧
      (1 / 2 : ℝ) * g (edgeTimeGap e) ≠ 1 ∧
      parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e = ∅ ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  classical
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hg_pos : ∀ {x : ℝ}, 0 < x → 0 < g x := fun hx ↦ by positivity
  let e : Finset (Fin 2 × ℝ) := {(0, 0), (1, 1)}
  let T1 : Finset (Fin 2 × ℝ) := {(0, 0), (0, 1), (1, 1)}
  let T2 : Finset (Fin 2 × ℝ) := {(0, 0), (1, 0), (1, 1)}
  have hT1_card : T1.card = 3 := by
    dsimp [T1]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have hT2_card : T2.card = 3 := by
    dsimp [T2]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have he : twoSliceEdgeCS.IsDiagonalEdge 1 e :=
    ContactSequence.isDiagonalEdge_iff.mpr ⟨0, 1, 0, 1,
      mem_twoSliceEdgeCS_activeTimePairs_iff.mpr rfl, by norm_num, by decide,
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [twoSliceEdgeCS])),
      ContactSequence.instantaneousGraph_adj.mpr (Or.inl (by simp [twoSliceEdgeCS])),
      rfl⟩
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isDiagonalEdge_def _ _ _).mp he
  have hT1 : T1 ∈ twoSliceEdgeCS.spatiotemporalPrismComplex 1 := by
    refine twoSliceEdgeCS.prismStack_le_spatiotemporalPrismComplex 1
      (mem_twoSliceEdgeCS_activeTimePairs_iff.mpr rfl)
      (ContactSequence.mem_prismStack_iff.mpr ⟨Finset.univ, ⟨?_, ?_⟩,
        mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, 0, Finset.mem_univ 0, fun p hp ↦ ?_⟩⟩)
    · rw [twoSliceEdgeCS_spatial_eq 0 (Or.inl rfl)]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, subset_rfl⟩
    · rw [twoSliceEdgeCS_spatial_eq 1 (Or.inr rfl)]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, subset_rfl⟩
    · simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩)
  have hT2 : T2 ∈ twoSliceEdgeCS.spatiotemporalPrismComplex 1 := by
    refine twoSliceEdgeCS.prismStack_le_spatiotemporalPrismComplex 1
      (mem_twoSliceEdgeCS_activeTimePairs_iff.mpr rfl)
      (ContactSequence.mem_prismStack_iff.mpr ⟨Finset.univ, ⟨?_, ?_⟩,
        mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, 1, Finset.mem_univ 1, fun p hp ↦ ?_⟩⟩)
    · rw [twoSliceEdgeCS_spatial_eq 0 (Or.inl rfl)]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, subset_rfl⟩
    · rw [twoSliceEdgeCS_spatial_eq 1 (Or.inr rfl)]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty, subset_rfl⟩
    · simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
  have hpar_empty : parallelFinset (twoSliceEdgeCS.spatiotemporalPrismComplex 1)
      (twoSliceEdgeCS.finite_faces_spatiotemporalPrismComplex 1) e = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e' he'
    have hpar := mem_parallelFinset.mp he'
    have he'2 : e'.card = 2 := by rw [← hpar.card_eq, he_card]
    have hred := (isParallel_one_simplex_iff he_mem hpar.mem_right he_card he'2 hpar.ne').mp hpar
    have hnot_sub : ¬ e' ⊆ e := fun hsub ↦
      hpar.ne' (Finset.eq_of_subset_of_card_le hsub (by rw [he_card, he'2])).symm
    obtain ⟨q, hqe', hqnot⟩ := Finset.not_subset.mp hnot_sub
    have hq2 := snd_zero_or_one_of_mem_twoSliceEdgeCS hpar.mem_right hqe'
    rcases q with ⟨q1, q2⟩
    have hq_cases : (q1, q2) = (0, 1) ∨ (q1, q2) = (1, 0) := by
      fin_cases q1 <;> rcases hq2 with rfl | rfl
      · exact absurd (by simp [e] : ((0 : Fin 2), (0 : ℝ)) ∈ e) hqnot
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (by simp [e] : ((1 : Fin 2), (1 : ℝ)) ∈ e) hqnot
    obtain ⟨p, hpe⟩ := hred.1
    obtain ⟨hpe1, hpe2⟩ := Finset.mem_inter.mp hpe
    have he'_eq : e' = {p, (q1, q2)} := by
      have hpne : p ≠ (q1, q2) := fun h ↦ hqnot (h ▸ hpe1)
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpe2
        · rw [Finset.mem_singleton.mp hx']; exact hqe'
      · rw [he'2]; exact (Finset.card_pair hpne).ge
    rcases hq_cases with hq01 | hq10
    · refine hred.2 ⟨T1, hT1, hT1_card, ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_,
          fun h ↦ by rw [← h, he_card] at hT1_card; omega⟩
        simp only [e, T1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_,
          fun h ↦ by rw [← h, he'2] at hT1_card; omega⟩
        rw [he'_eq, hq01] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases (by simpa [e] using hpe1 : x = (0, 0) ∨ x = (1, 1)) with rfl | rfl <;> simp [T1]
        · rw [Finset.mem_singleton.mp hx']; simp [T1]
    · refine hred.2 ⟨T2, hT2, hT2_card, ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_,
          fun h ↦ by rw [← h, he_card] at hT2_card; omega⟩
        simp only [e, T2, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_,
          fun h ↦ by rw [← h, he'2] at hT2_card; omega⟩
        rw [he'_eq, hq10] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases (by simpa [e] using hpe1 : x = (0, 0) ∨ x = (1, 1)) with rfl | rfl <;> simp [T2]
        · rw [Finset.mem_singleton.mp hx']; simp [T2]
  have hgap : edgeTimeGap e = 1 := edgeTimeGap_zero_one 0 1
  refine ⟨twoSliceEdgeCS, 1, g, e, strictAntiOn_inv_one_add, hg_pos, he,
    by rw [hgap]; norm_num, by rw [hgap]; dsimp [g]; norm_num,
    by rw [hgap]; dsimp [g]; norm_num, hpar_empty, ?_⟩
  exact formanCurvature_eq_augmentedFormanCurvature_of_parallel_empty
    (twoSliceEdgeCS.spatiotemporalPrismComplex 1)
    (twoSliceEdgeCS.finite_faces_spatiotemporalPrismComplex 1)
    (defaultPrismWeight g) (fun σ _ ↦ defaultPrismWeight_pos hg_pos σ) he_mem he_card hpar_empty

/-- Counterexample to `\label{cor:prism_specialization}`(ii) on diagonal edges even when
`parallelFinset` is nonempty: with strictly decreasing positive `g(x) = 4 / (1 + x)`, at `Δt = 1`
we have `g(Δt) = 2 ≠ 1`, yet the diagonal edge weight is `(1/2) * g(Δt) = 1`, so
`formanCurvature = augmentedFormanCurvature`. -/
theorem cor_prism_specialization_diagonal_weight_two_counterexample :
    ∃ (C : ContactSequence (Fin 3)) (K : ℕ) (g : ℝ → ℝ) (e : Finset (Fin 3 × ℝ)),
      StrictAntiOn g (Set.Ioi 0) ∧
      (∀ {x : ℝ}, 0 < x → 0 < g x) ∧
      C.IsDiagonalEdge K e ∧
      (parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e).Nonempty ∧
      0 < edgeTimeGap e ∧
      g (edgeTimeGap e) ≠ 1 ∧
      formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e =
        augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g) e := by
  let g : ℝ → ℝ := fun x ↦ 4 / (1 + x)
  have hg_pos : ∀ {x : ℝ}, 0 < x → 0 < g x := fun hx ↦ by positivity
  let e : Finset (Fin 3 × ℝ) := {(0, 0), (1, 1)}
  have he := threeNode_eDg_mem
  obtain ⟨he_mem, he_card, _⟩ := (ContactSequence.isDiagonalEdge_def _ _ _).mp he
  have hpar : (parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) e).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (threeNode_parallel_zero_two he_mem he_card
      (Finset.mem_insert_self _ _) ⟨(1, 1), by simp [e], rfl⟩)⟩
  have hgap : edgeTimeGap e = 1 := edgeTimeGap_zero_one 0 1
  have hdiff := formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge hg_pos he
  have hzero : (1 / 2 : ℝ) * g (edgeTimeGap e) - 1 = 0 := by
    rw [hgap]; dsimp [g]; norm_num
  rw [Finset.sum_eq_zero (fun e' _ ↦ by rw [hzero, mul_zero])] at hdiff
  exact ⟨threeNodeWitnessCS, 1, g, e, strictAntiOn_four_div_one_add, hg_pos, he, hpar,
    by rw [hgap]; norm_num, by rw [hgap]; dsimp [g]; norm_num, sub_eq_zero.mp hdiff⟩

/-- Counterexample showing both domain restrictions needed in `\label{eq:hg_decomp}`:
(1) for a temporal edge when `g(Δt) > 1` (`g(x) = 4 / (1 + x)` at `Δt = 1`), the printed right-hand
side `(1 - g(Δt)) * √(g(Δt)) * ∑ 1 / √(w(e'))` is strictly negative while `|F - F_aug| > 0`; and
(2) for a diagonal edge even when `g(Δt) ≤ 1` (`g(x) = 1 / (1 + x)` at `Δt = 1`),
`|F - F_aug|` uses `(1/2) * g(Δt)` rather than `g(Δt)`. -/
theorem eq_hg_decomp_counterexample_gt_one_and_diagonal :
    ∃ (C : ContactSequence (Fin 3)) (K : ℕ)
      (g₁ g₂ : ℝ → ℝ) (eTp eDg : Finset (Fin 3 × ℝ)),
      StrictAntiOn g₁ (Set.Ioi 0) ∧ (∀ {x : ℝ}, 0 < x → 0 < g₁ x) ∧
      StrictAntiOn g₂ (Set.Ioi 0) ∧ (∀ {x : ℝ}, 0 < x → 0 < g₂ x) ∧
      C.IsTemporalEdge K eTp ∧ C.IsDiagonalEdge K eDg ∧
      g₂ (edgeTimeGap eDg) ≤ 1 ∧
      let hK := C.finite_faces_spatiotemporalPrismComplex K
      (hGapFactor (g₁ (edgeTimeGap eTp)) *
          ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK eTp,
            (1 / Real.sqrt (defaultPrismWeight g₁ e')) <
        |formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g₁) eTp -
          augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g₁) eTp|) ∧
      (|formanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g₂) eDg -
          augmentedFormanCurvature (C.spatiotemporalPrismComplex K) (defaultPrismWeight g₂) eDg| ≠
        hGapFactor (g₂ (edgeTimeGap eDg)) *
          ∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K) hK eDg,
            (1 / Real.sqrt (defaultPrismWeight g₂ e'))) := by
  let g₁ : ℝ → ℝ := fun x ↦ 4 / (1 + x)
  let g₂ : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hg₁_pos : ∀ {x : ℝ}, 0 < x → 0 < g₁ x := fun hx ↦ by positivity
  have hg₂_pos : ∀ {x : ℝ}, 0 < x → 0 < g₂ x := fun hx ↦ by positivity
  let eTp : Finset (Fin 3 × ℝ) := {(0, 0), (0, 1)}
  let eDg : Finset (Fin 3 × ℝ) := {(0, 0), (1, 1)}
  have heTp := threeNode_eTp_mem
  have heDg := threeNode_eDg_mem
  obtain ⟨hTp_mem, hTp_card, _⟩ := (ContactSequence.isTemporalEdge_def _ _ _).mp heTp
  obtain ⟨hDg_mem, hDg_card, _⟩ := (ContactSequence.isDiagonalEdge_def _ _ _).mp heDg
  have hparTp : (parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) eTp).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (threeNode_parallel_zero_two hTp_mem hTp_card
      (Finset.mem_insert_self _ _) ⟨(0, 1), by simp [eTp], rfl⟩)⟩
  have hparDg : (parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) eDg).Nonempty :=
    ⟨{(0, 0), (2, 0)}, mem_parallelFinset.mpr (threeNode_parallel_zero_two hDg_mem hDg_card
      (Finset.mem_insert_self _ _) ⟨(1, 1), by simp [eDg], rfl⟩)⟩
  have hgapTp : edgeTimeGap eTp = 1 := edgeTimeGap_zero_one 0 0
  have hgapDg : edgeTimeGap eDg = 1 := edgeTimeGap_zero_one 0 1
  have hsum1_pos : 0 < ∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) eTp,
      (1 / Real.sqrt (defaultPrismWeight g₁ e')) :=
    Finset.sum_pos (fun e' _ ↦ one_div_pos.mpr
      (Real.sqrt_pos.mpr (defaultPrismWeight_pos hg₁_pos e'))) hparTp
  have hsum2_pos : 0 < ∑ e' ∈ parallelFinset (threeNodeWitnessCS.spatiotemporalPrismComplex 1)
      (threeNodeWitnessCS.finite_faces_spatiotemporalPrismComplex 1) eDg,
      (1 / Real.sqrt (defaultPrismWeight g₂ e')) :=
    Finset.sum_pos (fun e' _ ↦ one_div_pos.mpr
      (Real.sqrt_pos.mpr (defaultPrismWeight_pos hg₂_pos e'))) hparDg
  have hh1_neg : hGapFactor (g₁ (edgeTimeGap eTp)) < 0 := by
    rw [hGapFactor_def, hgapTp]; dsimp [g₁]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hh_ne : hGapFactor ((1 / 2 : ℝ) * g₂ (edgeTimeGap eDg)) ≠
      hGapFactor (g₂ (edgeTimeGap eDg)) := by
    rw [hGapFactor_def, hGapFactor_def, hgapDg]; dsimp [g₂]
    intro heq
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) heq
    have hsq1 : ((1 - (1 / 2 : ℝ) * (1 / (1 + 1))) *
        Real.sqrt ((1 / 2 : ℝ) * (1 / (1 + 1)))) ^ 2 = 9 / 64 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq2 : ((1 - (1 : ℝ) / (1 + 1)) * Real.sqrt ((1 : ℝ) / (1 + 1))) ^ 2 = 8 / 64 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq1, hsq2] at hsq; norm_num at hsq
  refine ⟨threeNodeWitnessCS, 1, g₁, g₂, eTp, eDg,
    strictAntiOn_four_div_one_add, hg₁_pos, strictAntiOn_inv_one_add, hg₂_pos,
    heTp, heDg, by rw [hgapDg]; dsimp [g₂]; norm_num, ?_, ?_⟩
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hh1_neg hsum1_pos) (abs_nonneg _)
  · rw [abs_discrepancy_isDiagonalEdge_eq_hGapFactor hg₂_pos heDg
      (by rw [hgapDg]; dsimp [g₂]; norm_num)]
    exact fun h ↦ hh_ne (mul_right_cancel₀ hsum2_pos.ne' h)

end DiscrepancyCounterexamples

/-! ### Counterexamples for Theorem 2 and Appendix A -/

section GaussBonnetCounterexamples

private lemma formanAlternatingSum_unit_eq_neg_sum_card_parallel {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    formanAlternatingSum K (fun _ ↦ 1) =
      -∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) * ((parallelFinset K hK σ).card : ℝ) := by
  classical
  rw [formanAlternatingSum_unit_eq_neg_sum_parallel hK]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner :
      (∑ α' ∈ parallelFinset K hK σ,
        |((commonCodimOneCofacesFinset K hK σ α').card : ℝ) -
          ((commonCodimOneFacesFinset K hK σ α').card : ℝ)|) =
      ((parallelFinset K hK σ).card : ℝ) := by
    have hterm : ∀ α' ∈ parallelFinset K hK σ,
        |((commonCodimOneCofacesFinset K hK σ α').card : ℝ) -
          ((commonCodimOneFacesFinset K hK σ α').card : ℝ)| = 1 := by
      intro α' hα'
      have hpar := mem_parallelFinset.mp hα'
      obtain ⟨_, _, hcard, hne, hor⟩ := (isParallel_def K σ α').mp hpar
      rcases hor with ⟨⟨β₀, hβ₀K, hσβ₀, hα'β₀, hβ₀c⟩, hno_face⟩ |
        ⟨⟨γ₀, hγ₀K, hγ₀σ, hγ₀α', hγ₀c⟩, hno_cof⟩
      · have hface : commonCodimOneFacesFinset K hK σ α' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          obtain ⟨h1, h2, h3, h4⟩ := mem_commonCodimOneFacesFinset.mp hγ
          exact hno_face ⟨γ, h1, h2, h3, h4⟩
        have hcof : commonCodimOneCofacesFinset K hK σ α' = {β₀} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr
            ⟨mem_commonCodimOneCofacesFinset.mpr ⟨hβ₀K, hσβ₀, hα'β₀, hβ₀c⟩, fun β hβ ↦ ?_⟩
          obtain ⟨_, hσβ, hα'β, hβc⟩ := mem_commonCodimOneCofacesFinset.mp hβ
          have hunion_gt : σ.card < (σ ∪ α').card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_union_left, fun h ↦ hne ?_⟩)
            refine Finset.eq_of_subset_of_card_le ?_ hcard.le
            exact h ▸ Finset.subset_union_right
          have h1 : σ ∪ α' = β := Finset.eq_of_subset_of_card_le
            (Finset.union_subset hσβ.subset hα'β.subset) (by omega)
          have h2 : σ ∪ α' = β₀ := Finset.eq_of_subset_of_card_le
            (Finset.union_subset hσβ₀.subset hα'β₀.subset) (by omega)
          exact h1.symm.trans h2
        rw [hcof, hface]; norm_num
      · have hcof : commonCodimOneCofacesFinset K hK σ α' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro β hβ
          obtain ⟨h1, h2, h3, h4⟩ := mem_commonCodimOneCofacesFinset.mp hβ
          exact hno_cof ⟨β, h1, h2, h3, h4⟩
        have hface : commonCodimOneFacesFinset K hK σ α' = {γ₀} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr
            ⟨mem_commonCodimOneFacesFinset.mpr ⟨hγ₀K, hγ₀σ, hγ₀α', hγ₀c⟩, fun γ hγ ↦ ?_⟩
          obtain ⟨_, hγσ, hγα', hγc⟩ := mem_commonCodimOneFacesFinset.mp hγ
          have hinter_lt : (σ ∩ α').card < σ.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_left, fun h ↦ hne ?_⟩)
            refine (Finset.eq_of_subset_of_card_le ?_ hcard.ge).symm
            exact h ▸ Finset.inter_subset_right
          have h1 : γ = σ ∩ α' := Finset.eq_of_subset_of_card_le
            (Finset.subset_inter hγσ.subset hγα'.subset) (by omega)
          have h2 : γ₀ = σ ∩ α' := Finset.eq_of_subset_of_card_le
            (Finset.subset_inter hγ₀σ.subset hγ₀α'.subset) (by omega)
          exact h1.trans h2.symm
        rw [hcof, hface]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hinner]

private def singleEdgeCS : ContactSequence (Fin 2) where
  contacts := {((0 : Fin 2), (1 : Fin 2), (0 : ℝ))}
  finite_contacts := Set.finite_singleton _
  loopless := by
    rintro i j t hp
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, -⟩; decide

private lemma singleEdgeCS_prism_eq_simplex :
    singleEdgeCS.spatiotemporalPrismComplex 1 =
      PreAbstractSimplicialComplex.simplex ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} :
        Finset (Fin 2 × ℝ)) := by
  have hact : ∀ t : ℝ, t ∈ singleEdgeCS.activeTimes ↔ t = 0 := fun t ↦ by
    rw [ContactSequence.mem_activeTimes_iff]
    constructor
    · rintro ⟨i, j, h⟩
      simp only [singleEdgeCS, Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.2.2
    · rintro rfl; exact ⟨0, 1, Set.mem_singleton _⟩
  have hfin : singleEdgeCS.activeTimesFinset = {0} := by
    ext t; rw [ContactSequence.mem_activeTimesFinset_iff, hact]; simp
  have hlist : singleEdgeCS.activeTimesList = [0] := by
    rw [ContactSequence.activeTimesList_def, hfin, Finset.sort_singleton]
  have hpairs : ∀ p : ℝ × ℝ, p ∉ singleEdgeCS.activeTimePairs 1 := by
    rintro p hp
    rw [ContactSequence.mem_activeTimePairs_iff, hlist] at hp
    obtain ⟨i, j, hi, hj, hpos, _, _⟩ := hp
    simp at hi hj; omega
  have hsp0 : singleEdgeCS.spatialFlagComplex 0 =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 2)) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [ContactSequence.mem_spatialFlagComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
    refine ⟨fun ⟨hne, _, _⟩ ↦ ⟨hne, Finset.subset_univ σ⟩, fun ⟨hne, _⟩ ↦ ⟨hne, ?_, ?_⟩⟩
    · intro v _; rw [ContactSequence.mem_activeVerticesAt_iff]
      fin_cases v
      · exact ⟨1, ContactSequence.instantaneousGraph_adj.mpr (Or.inl (Set.mem_singleton _))⟩
      · exact ⟨0, ContactSequence.instantaneousGraph_adj.mpr (Or.inr (Set.mem_singleton _))⟩
    · intro u _ v _ huv; rw [ContactSequence.instantaneousGraph_adj]
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr (Set.mem_singleton _)
      · exact absurd rfl huv
  refine SetLike.ext fun τ ↦ ?_
  rw [ContactSequence.mem_spatiotemporalPrismComplex_iff,
    PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro (⟨t, ht, hτ⟩ | ⟨p, hp, _⟩)
    · rw [hact] at ht; subst ht
      obtain ⟨hτ_fst, hτ_snd⟩ := ContactSequence.mem_spacetimeFlagComplex_iff.mp hτ
      rw [hsp0, PreAbstractSimplicialComplex.mem_simplex] at hτ_fst
      obtain ⟨⟨v, hv⟩, _⟩ := hτ_fst
      obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hv
      refine ⟨⟨q, hq⟩, fun r hr ↦ ?_⟩
      have hr2 := hτ_snd r hr
      rcases r with ⟨r1, r2⟩
      dsimp at hr2; subst hr2
      fin_cases r1 <;> simp
    · exact absurd hp (hpairs p)
  · rintro ⟨hne, hsub⟩
    refine Or.inl ⟨0, (hact 0).mpr rfl, ContactSequence.mem_spacetimeFlagComplex_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hsp0, PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨hne.image _, Finset.subset_univ _⟩
    · intro p hp
      rcases (by simpa using hsub hp : p = (0, 0) ∨ p = (1, 0)) with rfl | rfl <;> rfl

/-- Counterexample refuting `\label{lem:forman_GB}` and the first equality
`formanAlternatingSum = eulerChar` of `\label{prop:gauss_bonnet}` on a spatiotemporal prism complex:
for a single-contact `ContactSequence (Fin 2)` (`K = 1`), the prism complex has `χ(K_ST) = 1`,
whereas `formanAlternatingSum K_ST 1 = -2`. -/
theorem gauss_bonnet_alternating_sum_prism_counterexample :
    ∃ (C : ContactSequence (Fin 2)) (K : ℕ),
      1 ≤ K ∧
      (C.spatiotemporalPrismComplex K).eulerChar = 1 ∧
      formanAlternatingSum (C.spatiotemporalPrismComplex K) (fun _ ↦ 1) = -2 ∧
      formanAlternatingSum (C.spatiotemporalPrismComplex K) (fun _ ↦ 1) ≠
        (C.spatiotemporalPrismComplex K).eulerChar := by
  classical
  let a : Fin 2 × ℝ := (0, 0)
  let b : Fin 2 × ℝ := (1, 0)
  have hab : a ≠ b := by simp [a, b]
  let S := PreAbstractSimplicialComplex.simplex ({a, b} : Finset (Fin 2 × ℝ))
  have hfinS : S.faces.Finite := by
    refine ((Finset.powerset ({a, b} : Finset (Fin 2 × ℝ))).finite_toSet).subset fun σ hσ ↦ ?_
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr
      (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2)
  have htoFinset : hfinS.toFinset = {{a}, {b}, {a, b}} := by
    ext σ
    rw [Set.Finite.mem_toFinset]
    change σ ∈ S ↔ σ ∈ ({{a}, {b}, {a, b}} : Finset (Finset (Fin 2 × ℝ)))
    rw [PreAbstractSimplicialComplex.mem_simplex,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hx⟩, hsub⟩
      by_cases ha : a ∈ σ <;> by_cases hb : b ∈ σ
      · right; right
        refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
        · rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ha
          · rw [Finset.mem_singleton.mp hz']; exact hb
        · exact Finset.card_le_card hsub
      · left; refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
        · rfl
        · exact absurd (Finset.mem_singleton.mp hz' ▸ hz) hb
      · right; left; refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hz'
        · exact absurd hz ha
        · exact Finset.mem_singleton.mp hz'
      · rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact absurd hx ha
        · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hb
    · rintro (rfl | rfl | rfl)
      · exact ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr (by simp)⟩
      · exact ⟨Finset.singleton_nonempty b, Finset.singleton_subset_iff.mpr (by simp)⟩
      · exact ⟨Finset.insert_nonempty _ _, subset_rfl⟩
  have hpar_vertex {u v : Fin 2 × ℝ} (huv : u ≠ v)
      (huv_eq : ({u, v} : Finset (Fin 2 × ℝ)) = {a, b}) :
      parallelFinset S hfinS {u} = {{v}} := by
    ext τ; rw [mem_parallelFinset, Finset.mem_singleton]
    have huS : ({u} : Finset (Fin 2 × ℝ)) ∈ S := PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr (by rw [← huv_eq]; simp)⟩
    have hvS : ({v} : Finset (Fin 2 × ℝ)) ∈ S := PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr (by rw [← huv_eq]; simp)⟩
    constructor
    · intro hpar
      have hcard1 : τ.card = 1 := by rw [← hpar.card_eq, Finset.card_singleton]
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hsub := (PreAbstractSimplicialComplex.mem_simplex.mp hpar.mem_right).2
        (Finset.mem_singleton_self z)
      rw [← huv_eq] at hsub
      rcases Finset.mem_insert.mp hsub with rfl | hz
      · exact absurd rfl hpar.ne'
      · rw [Finset.mem_singleton.mp hz]
    · rintro rfl
      refine (isParallel_def S {u} {v}).mpr
        ⟨huS, hvS, by simp, fun h ↦ huv (Finset.singleton_injective h.symm), ?_⟩
      refine Or.inl ⟨⟨{a, b}, PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨Finset.insert_nonempty _ _, subset_rfl⟩, ?_, ?_, Finset.card_pair hab⟩, ?_⟩
      · rw [← huv_eq]; exact Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ by
          have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huv] at this
          omega⟩
      · rw [← huv_eq]; exact Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ by
          have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huv] at this
          omega⟩
      · rintro ⟨γ, hγS, hγu, _, _⟩
        have hpos : 0 < γ.card := Finset.card_pos.mpr
          (PreAbstractSimplicialComplex.mem_simplex.mp hγS).1
        have hlt := Finset.card_lt_card hγu
        rw [Finset.card_singleton] at hlt
        omega
  have hpar_edge : parallelFinset S hfinS {a, b} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro τ hτ
    have hpar := mem_parallelFinset.mp hτ
    have hcard2 : τ.card = 2 := by rw [← hpar.card_eq, Finset.card_pair hab]
    have hsub := (PreAbstractSimplicialComplex.mem_simplex.mp hpar.mem_right).2
    exact hpar.ne'
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hab])).symm
  have hnot1 : ({a} : Finset (Fin 2 × ℝ)) ∉ ({{b}, {a, b}} : Finset (Finset (Fin 2 × ℝ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hab (Finset.singleton_injective h)
    · have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hab] at this; omega
  have hnot2 : ({b} : Finset (Fin 2 × ℝ)) ∉ ({{a, b}} : Finset (Finset (Fin 2 × ℝ))) := by
    rw [Finset.mem_singleton]
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hab] at this; omega
  have hfS : formanAlternatingSum S (fun _ ↦ 1) = -2 := by
    rw [formanAlternatingSum_unit_eq_neg_sum_card_parallel hfinS, htoFinset,
      Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      hpar_vertex hab rfl, hpar_vertex hab.symm (Finset.pair_comm b a), hpar_edge]
    simp [Finset.card_pair hab]; norm_num
  have hχS : S.eulerChar = 1 :=
    PreAbstractSimplicialComplex.eulerChar_simplex (Finset.insert_nonempty _ _)
  refine ⟨singleEdgeCS, 1, le_rfl, ?_, ?_, ?_⟩
  · rw [singleEdgeCS_prism_eq_simplex]; exact hχS
  · rw [singleEdgeCS_prism_eq_simplex]; exact hfS
  · rw [singleEdgeCS_prism_eq_simplex, hfS, hχS]; norm_num

/-- Closed boundaryless combinatorial `2`-sphere `∂Δ³` on `Fin 4` (all nonempty proper subsets of
`Fin 4`), refuting `\label{lem:forman_GB}` even on finite boundaryless simplicial manifolds: every
`1`-simplex lies in `2` triangles, `χ(∂Δ³) = 2`, and `formanAlternatingSum ∂Δ³ 1 = -24 ≠ 2`. -/
def boundaryThreeSimplex : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ σ.card ≤ 3}
  isRelLowerSet_faces := fun _ ha ↦
    ⟨ha.1, fun _ hba hbne ↦ ⟨hbne, le_trans (Finset.card_le_card hba) ha.2⟩⟩

/-- Definitional membership predicate for `boundaryThreeSimplex`. -/
@[simp]
lemma mem_boundaryThreeSimplex_iff {σ : Finset (Fin 4)} :
    σ ∈ boundaryThreeSimplex ↔ σ.Nonempty ∧ σ.card ≤ 3 :=
  Iff.rfl

/-- Refutation of `\label{lem:forman_GB}` on the closed boundaryless `2`-sphere
`boundaryThreeSimplex` (`∂Δ³`): every `1`-simplex has exactly `2` triangle cofaces,
`eulerChar = 2`, yet `formanAlternatingSum = -24`. -/
theorem forman_gauss_bonnet_closed_sphere_counterexample :
    ∃ (K : PreAbstractSimplicialComplex (Fin 4)) (hK : K.faces.Finite),
      (∀ e ∈ K, e.card = 2 → (cof₂Finset K hK e).card = 2) ∧
      K.eulerChar = 2 ∧
      formanAlternatingSum K (fun _ ↦ 1) = -24 ∧
      formanAlternatingSum K (fun _ ↦ 1) ≠ K.eulerChar := by
  have hK : boundaryThreeSimplex.faces.Finite := Set.toFinite _
  have htoFin : hK.toFinset =
      (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3) := by
    ext σ
    rw [Set.Finite.mem_toFinset, Finset.mem_filter]
    change σ ∈ boundaryThreeSimplex ↔ _
    simp
  have hbdry : ∀ e ∈ boundaryThreeSimplex, e.card = 2 →
      (cof₂Finset boundaryThreeSimplex hK e).card = 2 := by
    intro e _ he2
    have hbij : cof₂Finset boundaryThreeSimplex hK e =
        ((Finset.univ : Finset (Fin 4)) \ e).image (fun v ↦ insert v e) := by
      ext T; rw [mem_cof₂Finset, mem_boundaryThreeSimplex_iff, Finset.mem_image]
      constructor
      · rintro ⟨_, heT, hT3⟩
        obtain ⟨v, hvT, hve⟩ := Finset.exists_of_ssubset heT
        refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hve⟩, ?_⟩
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hvT heT.subset) ?_
        rw [hT3, Finset.card_insert_of_notMem hve, he2]
      · rintro ⟨v, hv, rfl⟩
        have hve : v ∉ e := (Finset.mem_sdiff.mp hv).2
        have hcard3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hve, he2]
        exact ⟨⟨Finset.insert_nonempty v e, hcard3.le⟩,
          Finset.ssubset_insert hve, hcard3⟩
    rw [hbij, Finset.card_image_of_injOn (fun u hu w _ heq ↦ ?_)]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin,
        he2]
    · have hu_not : u ∉ e := (Finset.mem_sdiff.mp hu).2
      have hmem : u ∈ insert w e := by rw [← heq]; exact Finset.mem_insert_self u e
      rcases Finset.mem_insert.mp hmem with rfl | hue
      · rfl
      · exact absurd hue hu_not
  have hpar1 : ∀ σ : Finset (Fin 4), σ.card = 1 →
      parallelFinset boundaryThreeSimplex hK σ =
        ((Finset.univ : Finset (Finset (Fin 4))).filter (fun τ ↦ τ.card = 1 ∧ τ ≠ σ)) := by
    intro σ hσ1
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hσ1
    ext τ; rw [mem_parallelFinset, Finset.mem_filter]
    constructor
    · intro hpar
      exact ⟨Finset.mem_univ _, hpar.card_eq.symm.trans hσ1, hpar.ne⟩
    · rintro ⟨_, hτ1, hne⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hτ1
      have huv : u ≠ v := fun h ↦ hne (by rw [h])
      refine (isParallel_def boundaryThreeSimplex {u} {v}).mpr
        ⟨⟨Finset.singleton_nonempty u, by simp⟩, ⟨Finset.singleton_nonempty v, by simp⟩,
          by simp, hne, Or.inl ⟨⟨{u, v}, ⟨Finset.insert_nonempty _ _,
            le_trans (Finset.card_pair huv).le (by omega)⟩, ?_, ?_, Finset.card_pair huv⟩, ?_⟩⟩
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ by
          have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huv] at this
          omega⟩
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun h ↦ by
          have := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair huv] at this
          omega⟩
      · rintro ⟨γ, hγ, hγu, _, _⟩
        have hpos : 0 < γ.card := Finset.card_pos.mpr hγ.1
        have hlt := Finset.card_lt_card hγu
        rw [Finset.card_singleton] at hlt
        omega
  have hpar2 : ∀ σ : Finset (Fin 4), σ.card = 2 →
      parallelFinset boundaryThreeSimplex hK σ = ∅ := by
    intro σ hσ2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro τ hτ
    have hpar := mem_parallelFinset.mp hτ
    have hτ2 : τ.card = 2 := by rw [← hpar.card_eq, hσ2]
    have hred := (isParallel_one_simplex_iff hpar.mem_left hpar.mem_right hσ2 hτ2 hpar.ne').mp hpar
    have hinter1 : (σ ∩ τ).card = 1 := card_inter_eq_one_of_isParallel hpar hσ2
    have hunion3 : (σ ∪ τ).card = 3 := by
      have hc := Finset.card_union_add_card_inter σ τ
      omega
    refine hred.2 ⟨σ ∪ τ, ⟨Finset.card_pos.mp (by omega), hunion3.le⟩, hunion3, ?_, ?_⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun h ↦ by rw [← h, hσ2] at hunion3; omega⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
        fun h ↦ by rw [← h, hτ2] at hunion3; omega⟩
  have hpar3 : ∀ σ : Finset (Fin 4), σ.card = 3 →
      parallelFinset boundaryThreeSimplex hK σ =
        ((Finset.univ : Finset (Finset (Fin 4))).filter (fun τ ↦ τ.card = 3 ∧ τ ≠ σ)) := by
    intro σ hσ3
    ext τ; rw [mem_parallelFinset, Finset.mem_filter]
    constructor
    · intro hpar
      exact ⟨Finset.mem_univ _, hpar.card_eq.symm.trans hσ3, hpar.ne⟩
    · rintro ⟨_, hτ3, hne⟩
      refine (isParallel_def boundaryThreeSimplex σ τ).mpr
        ⟨⟨Finset.card_pos.mp (by omega), hσ3.le⟩, ⟨Finset.card_pos.mp (by omega), hτ3.le⟩,
          hσ3.trans hτ3.symm, hne, Or.inr ⟨?_, ?_⟩⟩
      · have hunion_le : (σ ∪ τ).card ≤ 4 :=
          le_trans (Finset.card_le_univ _) (by simp)
        have hunion_gt : 3 < (σ ∪ τ).card := by
          by_contra hle
          have hle' : (σ ∪ τ).card ≤ 3 := not_lt.mp hle
          have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := σ) (s₂ := τ))
            (by omega)
          have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := σ) (s₂ := τ))
            (by omega)
          exact hne (h2.trans h1.symm)
        have hinter2 : (σ ∩ τ).card = 2 := by
          have hc := Finset.card_union_add_card_inter σ τ; omega
        refine ⟨σ ∩ τ, ⟨Finset.card_pos.mp (by omega), by omega⟩, ?_, ?_, by omega⟩
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
            fun h ↦ by rw [h, hσ3] at hinter2; omega⟩
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
            fun h ↦ by rw [h, hτ3] at hinter2; omega⟩
      · rintro ⟨β, hβ, _, _, hβ4⟩
        have := hβ.2; omega
  have hχ : boundaryThreeSimplex.eulerChar = 2 := by
    rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hK, htoFin]
    decide
  have hf : formanAlternatingSum boundaryThreeSimplex (fun _ ↦ 1) = -24 := by
    rw [formanAlternatingSum_unit_eq_neg_sum_card_parallel hK, htoFin]
    have hcongr :
        (∑ σ ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3),
          (-1 : ℝ) ^ (σ.card - 1) * (parallelFinset boundaryThreeSimplex hK σ).card) =
        ∑ σ ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3),
          (if σ.card = 1 then (3 : ℝ) else if σ.card = 2 then 0 else 3) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨_, ⟨hne, hle3⟩⟩ := Finset.mem_filter.mp hσ
      have hpos : 0 < σ.card := Finset.card_pos.mpr hne
      have hcases : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · rw [hpar1 σ hc1, hc1]; simp only [tsub_self, pow_zero, one_mul, ↓reduceIte]
        exact_mod_cast (by revert σ hc1; decide :
          ∀ σ : Finset (Fin 4), σ.card = 1 →
            ((Finset.univ : Finset (Finset (Fin 4))).filter
              (fun τ ↦ τ.card = 1 ∧ τ ≠ σ)).card = 3)
          σ hc1
      · rw [hpar2 σ hc2, hc2]; norm_num
      · rw [hpar3 σ hc3, hc3]; norm_num
        exact_mod_cast (by revert σ hc3; decide :
          ∀ σ : Finset (Fin 4), σ.card = 3 →
            ((Finset.univ : Finset (Finset (Fin 4))).filter
              (fun τ ↦ τ.card = 3 ∧ τ ≠ σ)).card = 3)
          σ hc3
    rw [hcongr]
    have hsum_nat :
        (∑ σ ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3),
          (if σ.card = 1 then (3 : ℕ) else if σ.card = 2 then 0 else 3)) = 24 := by decide
    have hcast :
        (∑ σ ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3),
          (if σ.card = 1 then (3 : ℝ) else if σ.card = 2 then 0 else 3)) =
        Nat.cast (R := ℝ)
          (∑ σ ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun σ ↦ σ.Nonempty ∧ σ.card ≤ 3),
            (if σ.card = 1 then (3 : ℕ) else if σ.card = 2 then 0 else 3)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> norm_num
    rw [hcast, hsum_nat]; norm_num
  exact ⟨boundaryThreeSimplex, hK, hbdry, hχ, hf, by rw [hf, hχ]; norm_num⟩

/-- Counterexample refuting the coefficient `2` derived in Appendix A.2 (`\label{app:GB_proof}`,
L1321–1326) and `\label{eq:R_explicit}`: on `twoSliceEdgeCS` (`Fin 2` over active times `0, 1` with
`K = 1`), there are only `2` active slices and `1` active slice pair `(0, 1)`, so all three
remainder sums of `\label{eq:R_explicit}` have empty index sets (hence `R(C) = 0`), while
`∑_t χ(F_t) - 2 ∑_{(t,t') ∈ T_1} χ(F_t ∩ F_{t'}) = 0 ≠ 1 = χ(K_ST)`. -/
theorem appendix_gauss_bonnet_coeff_two_counterexample :
    ∃ (C : ContactSequence (Fin 2)) (K : ℕ),
      1 ≤ K ∧
      C.activeTimesFinset = {0, 1} ∧
      C.activeTimePairsFinset K = {(0, 1)} ∧
      (∀ t t' : ℝ, t ∈ C.activeTimesFinset → t' ∈ C.activeTimesFinset → t < t' →
        (t, t') ∈ C.activeTimePairsFinset K) ∧
      (C.activeTimePairsFinset K).card = 1 ∧
      C.activeTimesFinset.card < 3 ∧
      (∑ t ∈ C.activeTimesFinset, (C.spacetimeFlagComplex t).eulerChar) -
        2 * (∑ p ∈ C.activeTimePairsFinset K,
          (C.spatialFlagComplex p.1 ⊓ C.spatialFlagComplex p.2).eulerChar) ≠
        (C.spatiotemporalPrismComplex K).eulerChar := by
  have hpairs : twoSliceEdgeCS.activeTimePairsFinset 1 = {(0, 1)} := by
    ext p
    rw [ContactSequence.mem_activeTimePairsFinset_iff, mem_twoSliceEdgeCS_activeTimePairs_iff,
      Finset.mem_singleton]
  have hsnap : (∑ t ∈ twoSliceEdgeCS.activeTimesFinset,
      (twoSliceEdgeCS.spacetimeFlagComplex t).eulerChar) = 2 := by
    rw [twoSliceEdgeCS_activeTimesFinset, Finset.sum_pair (by norm_num),
      twoSliceEdgeCS.eulerChar_spacetimeFlagComplex_eq 0,
      twoSliceEdgeCS.eulerChar_spacetimeFlagComplex_eq 1,
      twoSliceEdgeCS_spatial_eq 0 (Or.inl rfl), twoSliceEdgeCS_spatial_eq 1 (Or.inr rfl),
      PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty]
    norm_num
  have hoverlap : (∑ p ∈ twoSliceEdgeCS.activeTimePairsFinset 1,
      (twoSliceEdgeCS.spatialFlagComplex p.1 ⊓ twoSliceEdgeCS.spatialFlagComplex p.2).eulerChar) =
      1 := by
    rw [hpairs, Finset.sum_singleton, twoSliceEdgeCS_spatial_eq 0 (Or.inl rfl),
      twoSliceEdgeCS_spatial_eq 1 (Or.inr rfl), inf_idem,
      PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty]
  have hχ : (twoSliceEdgeCS.spatiotemporalPrismComplex 1).eulerChar = 1 := by
    rw [twoSliceEdgeCS.eulerChar_spatiotemporalPrismComplex_eq 1, hsnap, hoverlap]; norm_num
  refine ⟨twoSliceEdgeCS, 1, le_rfl, twoSliceEdgeCS_activeTimesFinset, hpairs, ?_, ?_, ?_, ?_⟩
  · intro t t' ht ht' htt'
    rw [twoSliceEdgeCS_activeTimesFinset] at ht ht'
    rw [hpairs, Finset.mem_singleton]
    rcases Finset.mem_insert.mp ht with rfl | ht0 <;>
      rcases Finset.mem_insert.mp ht' with rfl | ht'0
    · linarith
    · rw [Finset.mem_singleton.mp ht'0]
    · rw [Finset.mem_singleton.mp ht0] at htt'; linarith
    · rw [Finset.mem_singleton.mp ht0, Finset.mem_singleton.mp ht'0] at htt'; linarith
  · rw [hpairs, Finset.card_singleton]
  · rw [twoSliceEdgeCS_activeTimesFinset, Finset.card_pair (by norm_num)]; omega
  · rw [hsnap, hoverlap, hχ]; norm_num

end GaussBonnetCounterexamples

end Papers.arxiv_2605_15685

end
