module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.MapAndPlanStability
public import Papers.arxiv_2609_35574.MultiscaleStabilityExample

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Sharpness of Exponents for Plan Stability, Map Stability, and Plan Coercivity

Formalizes Section 5.2 (`\label{prop: sharp exponent stability}`, `body.tex:1015-1289`) and
Section 5.3 (`\label{prop: sharp exponent coercivity}`, `body.tex:1292-1344`) of
`arXiv:2609.35574v1` in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.exists_sharpness_stability`: Proposition 5.2
  (`\label{prop: sharp exponent stability}`, `body.tex:1020-1035`).
- `Papers.arxiv_2609_35574.planW_optimalPlan_le_lq_optimalMap`,
  `Papers.arxiv_2609_35574.limsup_lq_optimalMap_div_marginalW_eq_top`: map-stability
  comparison (`body.tex:78-81, 1019`) and sharpness corollary for `optimalMap`.
- `Papers.arxiv_2609_35574.exists_sharpness_coercivity`: Proposition 5.3
  (`\label{prop: sharp exponent coercivity}`, `body.tex:1296-1308`).
- `Papers.arxiv_2609_35574.not_exists_better_exponent_stability`,
  `Papers.arxiv_2609_35574.not_exists_better_exponent_mapStability`,
  `Papers.arxiv_2609_35574.not_exists_better_exponent_coercivity`: non-existence of uniform
  bounds with any strictly larger exponent.

## Source correspondence

- `body.tex` (`arXiv:2609.35574v1`, lines 1015--1344).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Pigeonhole Lower Bound and Map-Distance Upper Comparison -/

private lemma ae_mem_cellUnion_baseRho {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ∀ᵐ x ∂(baseRho hd θ), x ∈ cellUnion hd :=
  mem_ae_iff.mpr (baseRho_cellUnion_compl hd θ)

private lemma ae_mem_cellPair_baseRho {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    ∀ᵐ x ∂(baseRho hd θ), ∃ j : ℕ, x ∈ cellPair hd j := by
  filter_upwards [ae_mem_cellUnion_baseRho hd θ] with x hx
  have hx' : x ∈ ⋃ j : ℕ, cellPair hd j := by
    change x ∈ cellUnion hd at hx
    simpa only [← cellUnion_def hd] using hx
  exact Set.mem_iUnion.mp hx'

private lemma cellSet_prod_measure_eq_baseMap {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {T : Euc d → Euc d} (hT : Measurable T) {u v : Euc d} (n : ℕ)
    (hu : ∀ x ∈ cellSet hd true n, T x = u) (hv : ∀ x ∈ cellSet hd false n, T x = v) :
    TauCeti.graphPlan T (baseRho hd θ)
        ((cellSet hd true n ×ˢ {u}) ∪ (cellSet hd false n ×ˢ {v})) =
      ENNReal.ofReal (2 * sigmaSeq θ n) := by
  let G : Set (Euc d × Euc d) := (cellSet hd true n ×ˢ {u}) ∪ (cellSet hd false n ×ˢ {v})
  have hGm : MeasurableSet G :=
    ((measurableSet_cellSet hd true n).prod (measurableSet_singleton u)).union
      ((measurableSet_cellSet hd false n).prod (measurableSet_singleton v))
  have hpre : (fun x : Euc d ↦ (x, T x)) ⁻¹' G = cellPair hd n := by
    ext x; simp only [G, Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      cellPair_def]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩); exacts [Or.inl hx, Or.inr hx]
    · rintro (hx | hx); exacts [Or.inl ⟨hx, hu x hx⟩, Or.inr ⟨hx, hv x hx⟩]
  rw [TauCeti.graphPlan_def]
  change (Measure.map (fun x : Euc d ↦ (x, T x)) (baseRho hd θ)) G = _
  have hf : Measurable (fun x : Euc d ↦ (x, T x)) := measurable_id.prodMk hT
  rw [Measure.map_apply hf hGm, hpre, cellPair_def,
    measure_union (cellSet_disjoint_sgn hd n) (measurableSet_cellSet hd false n),
    baseRho_cellSet hd hθ true n, baseRho_cellSet hd hθ false n,
    ← ENNReal.ofReal_add (sigmaSeq_pos hθ n).le (sigmaSeq_pos hθ n).le, ← two_mul]

private lemma cellHalf_prod_measure_eq_baseMapZero {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) :
    TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)
        (((cellSet hd true n ∩ {x : Euc d | 0 ≤ x (idx1 hd)}) ×ˢ {yPlus hd n}) ∪
         ((cellSet hd false n ∩ {x : Euc d | x (idx1 hd) < 0}) ×ˢ {yMinus hd n})) =
      ENNReal.ofReal (sigmaSeq θ n) := by
  let H1 : Set (Euc d) := cellSet hd true n ∩ {x : Euc d | 0 ≤ x (idx1 hd)}
  let H2 : Set (Euc d) := cellSet hd false n ∩ {x : Euc d | x (idx1 hd) < 0}
  have hH1m : MeasurableSet H1 := (measurableSet_cellSet hd true n).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (idx1 hd))).measurableSet
  have hH2m : MeasurableSet H2 := (measurableSet_cellSet hd false n).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet
  have hHm : MeasurableSet ((H1 ×ˢ {yPlus hd n}) ∪ (H2 ×ˢ {yMinus hd n})) :=
    (hH1m.prod (measurableSet_singleton _)).union (hH2m.prod (measurableSet_singleton _))
  have hpre : (fun x : Euc d ↦ (x, baseMapZero hd x)) ⁻¹'
      ((H1 ×ˢ {yPlus hd n}) ∪ (H2 ×ˢ {yMinus hd n})) = H1 ∪ H2 := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩); exacts [Or.inl hx, Or.inr hx]
    · rintro (⟨hx, hx1⟩ | ⟨hx, hx1⟩)
      · left; refine ⟨⟨hx, hx1⟩, ?_⟩
        have hmem : x ∈ cellPair hd n := by rw [cellPair_def]; exact Or.inl hx
        have hx1' : 0 ≤ x (idx1 hd) := hx1
        rw [baseMapZero_eq_of_mem hd hmem]; simp [hx1']
      · right; refine ⟨⟨hx, hx1⟩, ?_⟩
        have hmem : x ∈ cellPair hd n := by rw [cellPair_def]; exact Or.inr hx
        have hx1' : x (idx1 hd) < 0 := hx1
        rw [baseMapZero_eq_of_mem hd hmem]; simp [hx1'.not_ge]
  have hdj : Disjoint H1 H2 :=
    (cellSet_disjoint_sgn hd n).mono Set.inter_subset_left Set.inter_subset_left
  have hb1 := baseRho_cellHalf hd hθ true true n
  have hb2 := baseRho_cellHalf hd hθ false false n
  simp only [↓reduceIte, Bool.false_eq_true] at hb1 hb2
  rw [TauCeti.graphPlan_def]
  change (Measure.map (fun x : Euc d ↦ (x, baseMapZero hd x)) (baseRho hd θ))
    ((H1 ×ˢ {yPlus hd n}) ∪ (H2 ×ˢ {yMinus hd n})) = _
  have hf : Measurable (fun x : Euc d ↦ (x, baseMapZero hd x)) :=
    measurable_id.prodMk (measurable_baseMapZero hd)
  rw [Measure.map_apply hf hHm, hpre,
    measure_union hdj hH2m, hb1, hb2,
    ← ENNReal.ofReal_add (by positivity [sigmaSeq_pos hθ n]) (by positivity [sigmaSeq_pos hθ n]),
    add_halves]

private lemma ae_fst_mem_cellUnion_baseMapZero {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ z ∂(TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)),
      ∃ j : ℕ, (z.1 ∈ cellSet hd true j ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∧
          z.2 = yPlus hd j) ∨
        (z.1 ∈ cellSet hd true j ∩ {x : Euc d | x (idx1 hd) < 0} ∧ z.2 = yMinus hd j) ∨
        (z.1 ∈ cellSet hd false j ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∧ z.2 = yPlus hd j) ∨
        (z.1 ∈ cellSet hd false j ∩ {x : Euc d | x (idx1 hd) < 0} ∧ z.2 = yMinus hd j) := by
  have _ := (isSupportedProbOn_baseRho hd hθ).isProbabilityMeasure
  have hm := measurable_baseMapZero hd
  have hae_snd := TauCeti.ae_snd_eq_graphPlan (T := baseMapZero hd) (μ := baseRho hd θ)
    hm.aemeasurable
  have hae_fst :=
    (TauCeti.isCoupling_graphPlan
      (hasLaw_baseMapZero hd hθ)).measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_mem_cellPair_baseRho hd θ)
  filter_upwards [hae_fst, hae_snd] with z ⟨j, hj⟩ hz
  rw [hz, baseMapZero_eq_of_mem hd hj]
  rw [cellPair_def] at hj
  rcases hj with hj | hj
  · by_cases hx1 : 0 ≤ z.1 (idx1 hd)
    · exact ⟨j, Or.inl ⟨⟨hj, hx1⟩, by simp [hx1]⟩⟩
    · exact ⟨j, Or.inr (Or.inl ⟨⟨hj, lt_of_not_ge hx1⟩, by simp [hx1]⟩)⟩
  · by_cases hx1 : 0 ≤ z.1 (idx1 hd)
    · exact ⟨j, Or.inr (Or.inr (Or.inl ⟨⟨hj, hx1⟩, by simp [hx1]⟩))⟩
    · exact ⟨j, Or.inr (Or.inr (Or.inr ⟨⟨hj, lt_of_not_ge hx1⟩, by simp [hx1]⟩))⟩

private lemma pigeonhole_pointwise_mem_H {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {u v x₀ y₀ x₁ y₁ : Euc d}
    (hu1 : aSeq n ≤ u (idx1 hd)) (hv1 : v (idx1 hd) ≤ -aSeq n)
    (h1 : ((x₁ ∈ cellSet hd true n ∧ y₁ = u) ∨ (x₁ ∈ cellSet hd false n ∧ y₁ = v)))
    (h0 : ∃ j : ℕ, (x₀ ∈ cellSet hd true j ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∧ y₀ = yPlus hd j) ∨
      (x₀ ∈ cellSet hd true j ∩ {x : Euc d | x (idx1 hd) < 0} ∧ y₀ = yMinus hd j) ∨
      (x₀ ∈ cellSet hd false j ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∧ y₀ = yPlus hd j) ∨
      (x₀ ∈ cellSet hd false j ∩ {x : Euc d | x (idx1 hd) < 0} ∧ y₀ = yMinus hd j))
    (hdx : ‖x₀ - x₁‖ < 2 * aSeq n) (hdy : ‖y₀ - y₁‖ < 2 * aSeq n) :
    (x₀ ∈ cellSet hd true n ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∧ y₀ = yPlus hd n) ∨
      (x₀ ∈ cellSet hd false n ∩ {x : Euc d | x (idx1 hd) < 0} ∧ y₀ = yMinus hd n) := by
  obtain ⟨j, hj⟩ := h0
  have hdx0 : |x₀ (idx0 hd) - x₁ (idx0 hd)| < 2 * aSeq n :=
    lt_of_le_of_lt (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₀ - x₁) (idx0 hd)) hdx
  have hdy1 : |y₀ (idx1 hd) - y₁ (idx1 hd)| < 2 * aSeq n :=
    lt_of_le_of_lt (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y₀ - y₁) (idx1 hd)) hdy
  have hx0_bd : |x₀ (idx0 hd) - cSeq j| ≤ 2 * aSeq j := by
    rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact (mem_cellSet_coord_bounds hd h.1).1
  have hx1_bd : |x₁ (idx0 hd) - cSeq n| ≤ 2 * aSeq n := by
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (mem_cellSet_coord_bounds hd h).1
  have hjn : j = n := by
    by_contra hne
    have hsep : 100 * (aSeq j + aSeq n) ≤ |cSeq n - cSeq j| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_nonneg (by linarith [cSeq_sub_ge hlt, aSeq_pos j, aSeq_pos n])]
        exact cSeq_sub_ge hlt
      · rw [abs_of_neg (by linarith [cSeq_sub_ge hgt, aSeq_pos j, aSeq_pos n]), neg_sub]
        linarith [cSeq_sub_ge hgt]
    have htri : |cSeq n - cSeq j| ≤
        |x₁ (idx0 hd) - cSeq n| + |x₀ (idx0 hd) - x₁ (idx0 hd)| + |x₀ (idx0 hd) - cSeq j| := by
      have s1 := abs_add_le (cSeq n - x₁ (idx0 hd)) (x₁ (idx0 hd) - x₀ (idx0 hd))
      have s2 := abs_add_le (cSeq n - x₀ (idx0 hd)) (x₀ (idx0 hd) - cSeq j)
      rw [show (cSeq n - x₁ (idx0 hd)) + (x₁ (idx0 hd) - x₀ (idx0 hd)) = cSeq n - x₀ (idx0 hd) by
        ring, abs_sub_comm (cSeq n) (x₁ (idx0 hd)), abs_sub_comm (x₁ (idx0 hd)) (x₀ (idx0 hd))]
        at s1
      rw [show (cSeq n - x₀ (idx0 hd)) + (x₀ (idx0 hd) - cSeq j) = cSeq n - cSeq j by ring] at s2
      linarith
    linarith [aSeq_pos j, aSeq_pos n]
  subst hjn
  have han : 0 < aSeq j := aSeq_pos j
  rcases h1 with ⟨hx1t, rfl⟩ | ⟨hx1f, rfl⟩
  · have ht0 : cSeq j + aSeq j < x₁ (idx0 hd) := by
      rw [cellSet_def] at hx1t
      have ht := hx1t (idx0 hd)
      rw [cellInterval_def] at ht
      simp only [↓reduceIte, Set.mem_Ioo] at ht
      exact ht.1
    rcases hj with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩
    · exact Or.inl ⟨hx0, rfl⟩
    · exfalso; rw [(yMinus_apply hd j).2.1] at hdy1
      have := (abs_lt.mp hdy1).1; linarith
    · exfalso
      have hx0f := hx0.1
      rw [cellSet_def] at hx0f
      have hf := hx0f (idx0 hd)
      rw [cellInterval_def] at hf; simp only [↓reduceIte, Bool.false_eq_true, Set.mem_Ioo] at hf
      linarith [(abs_lt.mp hdx0).1]
    · exfalso; rw [(yMinus_apply hd j).2.1] at hdy1
      have := (abs_lt.mp hdy1).1; linarith
  · have hf1 : x₁ (idx0 hd) < cSeq j - aSeq j := by
      rw [cellSet_def] at hx1f
      have hf := hx1f (idx0 hd)
      rw [cellInterval_def] at hf
      simp only [↓reduceIte, Bool.false_eq_true, Set.mem_Ioo] at hf
      exact hf.2
    rcases hj with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩
    · exfalso; rw [(yPlus_apply hd j).2.1] at hdy1
      have := (abs_lt.mp hdy1).2; linarith
    · exfalso
      have hx0t := hx0.1
      rw [cellSet_def] at hx0t
      have ht := hx0t (idx0 hd)
      rw [cellInterval_def] at ht; simp only [↓reduceIte, Set.mem_Ioo] at ht
      linarith [(abs_lt.mp hdx0).2]
    · exfalso; rw [(yPlus_apply hd j).2.1] at hdy1
      have := (abs_lt.mp hdy1).2; linarith
    · exact Or.inr ⟨hx0, rfl⟩

private lemma pigeonhole_planW_rpow_ge {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    {q : ℝ} (hq : 1 ≤ q) {u v : Euc d}
    (hu1 : aSeq n ≤ u (idx1 hd)) (hv1 : v (idx1 hd) ≤ -aSeq n)
    {T : Euc d → Euc d} (hT : Measurable T) (hTu : ∀ x ∈ cellSet hd true n, T x = u)
    (hTv : ∀ x ∈ cellSet hd false n, T x = v)
    {R : ℝ} (hTR : ∀ᵐ x ∂(baseRho hd θ), T x ∈ Metric.closedBall 0 R) :
    (2 * aSeq n) * (sigmaSeq θ n) ^ (1 / q) ≤
      planW q (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ))
        (TauCeti.graphPlan T (baseRho hd θ)) := by
  have hρ := isSupportedProbOn_baseRho hd hθ
  have hμ₀ := isSupportedProbOn_baseMuZero hd hθ
  have _ := hρ.isProbabilityMeasure; have _ := hμ₀.isProbabilityMeasure
  let γ₀ := TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)
  let γ₁ := TauCeti.graphPlan T (baseRho hd θ)
  have hT_law : HasLaw T ((baseRho hd θ).map T) (baseRho hd θ) := ⟨hT.aemeasurable, rfl⟩
  have hT_supp : IsSupportedProbOn (Metric.closedBall 0 R) ((baseRho hd θ).map T) := by
    refine isSupportedProbOn_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance, ?_⟩
    rw [Measure.map_apply hT measurableSet_closedBall.compl]
    exact ae_iff.mp hTR
  have _ := hT_supp.isProbabilityMeasure
  have hγ₀_supp : IsSupportedProbOn (Metric.closedBall 0 (baseRadius d) ×ˢ
      Metric.closedBall 0 (baseRadius d)) γ₀ :=
    hρ.prod_of_isCoupling (TauCeti.isCoupling_graphPlan (hasLaw_baseMapZero hd hθ)) hμ₀
  have hγ₁_supp : IsSupportedProbOn (Metric.closedBall 0 (baseRadius d) ×ˢ
      Metric.closedBall 0 R) γ₁ :=
    hρ.prod_of_isCoupling (TauCeti.isCoupling_graphPlan hT_law) hT_supp
  obtain ⟨⟨π₀, hπ₀, hπ₀_eq⟩, -⟩ := planW_rpow_eq_sInf hq isBounded_closedBall
    isBounded_closedBall isBounded_closedBall isBounded_closedBall hγ₀_supp hγ₁_supp
  have _ := hπ₀.isProbabilityMeasure
  let G : Set (Euc d × Euc d) := (cellSet hd true n ×ˢ {u}) ∪ (cellSet hd false n ×ˢ {v})
  let H : Set (Euc d × Euc d) :=
    ((cellSet hd true n ∩ {x : Euc d | 0 ≤ x (idx1 hd)}) ×ˢ {yPlus hd n}) ∪
      ((cellSet hd false n ∩ {x : Euc d | x (idx1 hd) < 0}) ×ˢ {yMinus hd n})
  have hGm : MeasurableSet G :=
    ((measurableSet_cellSet hd true n).prod (measurableSet_singleton u)).union
      ((measurableSet_cellSet hd false n).prod (measurableSet_singleton v))
  have hHm : MeasurableSet H :=
    (((measurableSet_cellSet hd true n).inter (isClosed_le continuous_const
        (PiLp.continuous_apply 2 _ (idx1 hd))).measurableSet).prod
      (measurableSet_singleton _)).union
    (((measurableSet_cellSet hd false n).inter (isOpen_lt
        (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet).prod
      (measurableSet_singleton _))
  let F : Set ((Euc d × Euc d) × (Euc d × Euc d)) :=
    {w | ‖w.1.1 - w.2.1‖ < 2 * aSeq n ∧ ‖w.1.2 - w.2.2‖ < 2 * aSeq n}
  have hFm : MeasurableSet F :=
    (isOpen_lt (continuous_fst.fst.sub continuous_snd.fst).norm
      continuous_const).measurableSet.inter
      (isOpen_lt (continuous_fst.snd.sub continuous_snd.snd).norm continuous_const).measurableSet
  let Bad : Set ((Euc d × Euc d) × (Euc d × Euc d)) := (Set.univ ×ˢ G) ∩ Fᶜ
  have hBadm : MeasurableSet Bad := (MeasurableSet.univ.prod hGm).inter hFm.compl
  have hG_mass : π₀ (Set.univ ×ˢ G) = ENNReal.ofReal (2 * sigmaSeq θ n) := by
    rw [hπ₀.measure_univ_prod hGm]; exact cellSet_prod_measure_eq_baseMap hd hθ hT n hTu hTv
  have hH_mass : π₀ (H ×ˢ Set.univ) = ENNReal.ofReal (sigmaSeq θ n) := by
    rw [hπ₀.measure_prod_univ hHm]; exact cellHalf_prod_measure_eq_baseMapZero hd hθ n
  have hae_H : ∀ᵐ w ∂π₀, (w ∈ Set.univ ×ˢ G ∧ w ∈ F) → w ∈ H ×ˢ Set.univ := by
    filter_upwards [hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_fst_mem_cellUnion_baseMapZero hd hθ)] with w h0 ⟨hwG, hwF⟩
    exact ⟨pigeonhole_pointwise_mem_H hd n hu1 hv1 hwG.2 h0 hwF.1 hwF.2, trivial⟩
  have hGF_le : π₀ ((Set.univ ×ˢ G) ∩ F) ≤ π₀ (H ×ˢ Set.univ) :=
    measure_mono_ae (hae_H.mono fun w hw h ↦ hw h)
  have hsplit : π₀ (Set.univ ×ˢ G) = π₀ ((Set.univ ×ˢ G) ∩ F) + π₀ Bad := by
    have hu : Set.univ ×ˢ G = ((Set.univ ×ˢ G) ∩ F) ∪ Bad := (Set.inter_union_compl _ _).symm
    nth_rw 1 [hu]
    exact measure_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
      hBadm
  have hBad_ge : ENNReal.ofReal (sigmaSeq θ n) ≤ π₀ Bad := by
    have hfinH : π₀ (H ×ˢ Set.univ) ≠ ⊤ := measure_ne_top _ _
    have hadd : ENNReal.ofReal (sigmaSeq θ n) + π₀ (H ×ˢ Set.univ) ≤
        π₀ ((Set.univ ×ˢ G) ∩ F) + π₀ Bad := by
      rw [← hsplit, hG_mass, hH_mass, ← ENNReal.ofReal_add (sigmaSeq_pos hθ n).le
        (sigmaSeq_pos hθ n).le, ← two_mul]
    have hadd' : ENNReal.ofReal (sigmaSeq θ n) + π₀ (H ×ˢ Set.univ) ≤
        π₀ Bad + π₀ (H ×ˢ Set.univ) := by
      calc ENNReal.ofReal (sigmaSeq θ n) + π₀ (H ×ˢ Set.univ)
        _ ≤ π₀ ((Set.univ ×ˢ G) ∩ F) + π₀ Bad := hadd
        _ ≤ π₀ (H ×ˢ Set.univ) + π₀ Bad := add_le_add hGF_le le_rfl
        _ = π₀ Bad + π₀ (H ×ˢ Set.univ) := add_comm _ _
    exact (ENNReal.add_le_add_iff_right hfinH).mp hadd'
  have hBad_real : sigmaSeq θ n ≤ π₀.real Bad := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (sigmaSeq_pos hθ n).le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hBad_ge
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have ha2 : 0 ≤ 2 * aSeq n := by positivity [aSeq_pos n]
  have hint_pi : Integrable (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦
      ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) π₀ := by
    have hprod := hγ₀_supp.prod_of_isCoupling hπ₀ hγ₁_supp
    have hc1 : Continuous (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦ ‖w.1.1 - w.2.1‖ ^ q) :=
      (continuous_fst.fst.sub continuous_snd.fst).norm.rpow_const fun _ ↦ Or.inr hq0.le
    have hc2 : Continuous (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦ ‖w.1.2 - w.2.2‖ ^ q) :=
      (continuous_fst.snd.sub continuous_snd.snd).norm.rpow_const fun _ ↦ Or.inr hq0.le
    refine Integrable.of_bound (hc1.add hc2).aestronglyMeasurable
      ((2 * baseRadius d) ^ q + (baseRadius d + R) ^ q) ?_
    filter_upwards [hprod.ae_mem] with w ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀ hy₀ hx₁ hy₁
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) hq0.le)
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) hq0.le)
  have hBad_cost : ∀ w ∈ Bad, (2 * aSeq n) ^ q ≤ ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q := by
    intro w ⟨_, hwF⟩
    by_cases h1 : 2 * aSeq n ≤ ‖w.1.1 - w.2.1‖
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow ha2 h1 hq0.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at h1
      have h2 : 2 * aSeq n ≤ ‖w.1.2 - w.2.2‖ := by
        by_contra hc; push Not at hc; exact hwF ⟨h1, hc⟩
      exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_le_rpow ha2 h2 hq0.le)
  have hint_Bad : (2 * aSeq n) ^ q * sigmaSeq θ n ≤ planW q γ₀ γ₁ ^ q := by
    calc (2 * aSeq n) ^ q * sigmaSeq θ n
      _ ≤ (2 * aSeq n) ^ q * π₀.real Bad := by gcongr
      _ = ∫ _ in Bad, (2 * aSeq n) ^ q ∂π₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Bad, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_pi.integrableOn hBadm
            hBad_cost
      _ ≤ ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀ :=
          setIntegral_le_integral hint_pi (.of_forall fun _ ↦ add_nonneg
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = planW q γ₀ γ₁ ^ q := hπ₀_eq
  calc 2 * aSeq n * sigmaSeq θ n ^ (1 / q)
    _ = ((2 * aSeq n) ^ q * sigmaSeq θ n) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg ha2 _) (sigmaSeq_pos hθ n).le,
          ← Real.rpow_mul ha2, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ (planW q γ₀ γ₁ ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity [aSeq_pos n, sigmaSeq_pos hθ n]) hint_Bad (by positivity)
    _ = planW q γ₀ γ₁ := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma planW_baseMapPert_ge {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    {q : ℝ} (hq : 1 ≤ q) :
    (2 * aSeq n) * (sigmaSeq θ n) ^ (1 / q) ≤
      planW q (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ))
        (TauCeti.graphPlan (baseMapPert hd n) (baseRho hd θ)) := by
  have _ := (isSupportedProbOn_baseRho hd hθ).isProbabilityMeasure
  have hae : ∀ᵐ x ∂(baseRho hd θ),
      baseMapPert hd n x ∈ Metric.closedBall 0 (baseRadius d) := by
    have hmem :
        (baseRho hd θ).map (baseMapPert hd n) (Metric.closedBall 0 (baseRadius d))ᶜ = 0 := by
      rw [(hasLaw_baseMapPert hd hθ n).map_eq]
      exact (isSupportedProbOn_baseMuPert hd hθ n).measure_compl_eq_zero
    rw [Measure.map_apply (measurable_baseMapPert hd n) measurableSet_closedBall.compl] at hmem
    exact ae_iff.mpr hmem
  exact pigeonhole_planW_rpow_ge hd hθ n hq
    (by rw [(yHatPlus_apply hd n).2.1])
    (by rw [(yHatMinus_apply hd n).2.1])
    (measurable_baseMapPert hd n) (fun x hx ↦ by simp [baseMapPert_eq_of_mem hd n hx])
    (fun x hx ↦ by simp [baseMapPert_eq_of_mem hd n hx]) hae

private lemma planW_baseSuboptMap_eq {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    {q : ℝ} (hq : 1 ≤ q) :
    planW q (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ))
        (TauCeti.graphPlan (baseSuboptMap hd n) (baseRho hd θ)) =
      (2 * aSeq n) * (sigmaSeq θ n) ^ (1 / q) := by
  have _ := (isSupportedProbOn_baseRho hd hθ).isProbabilityMeasure
  have hae : ∀ᵐ x ∂(baseRho hd θ),
      baseSuboptMap hd n x ∈ Metric.closedBall 0 (baseRadius d) := by
    have hmem :
        (baseRho hd θ).map (baseSuboptMap hd n) (Metric.closedBall 0 (baseRadius d))ᶜ = 0 := by
      rw [(hasLaw_baseSuboptMap hd hθ n).map_eq]
      exact (isSupportedProbOn_baseMuZero hd hθ).measure_compl_eq_zero
    rw [Measure.map_apply (measurable_baseSuboptMap hd n) measurableSet_closedBall.compl] at hmem
    exact ae_iff.mpr hmem
  have hge := pigeonhole_planW_rpow_ge hd hθ n hq
    (by rw [(yPlus_apply hd n).2.1])
    (by rw [(yMinus_apply hd n).2.1])
    (measurable_baseSuboptMap hd n) (fun x hx ↦ by simp [baseSuboptMap_eq_of_mem hd n hx])
    (fun x hx ↦ by simp [baseSuboptMap_eq_of_mem hd n hx]) hae
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let B₁ := cellSet hd true n ∩ {x : Euc d | x (idx1 hd) < 0}
  let B₂ := cellSet hd false n ∩ {x : Euc d | 0 ≤ x (idx1 hd)}
  have hB1m : MeasurableSet B₁ := (measurableSet_cellSet hd true n).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet
  have hB2m : MeasurableSet B₂ := (measurableSet_cellSet hd false n).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (idx1 hd))).measurableSet
  have hdiff_eq : (fun x : Euc d ↦ ‖baseMapZero hd x - baseSuboptMap hd n x‖ ^ q) =
      (B₁ ∪ B₂).indicator (fun _ ↦ (2 * aSeq n) ^ q) := by
    ext x
    have hy : ‖yPlus hd n - yMinus hd n‖ = 2 * aSeq n := by
      have hvec : yPlus hd n - yMinus hd n =
          (2 * aSeq n) • EuclideanSpace.single (idx1 hd) (1 : ℝ) := by
        ext i
        by_cases hi0 : i = idx0 hd
        · subst hi0; rw [PiLp.sub_apply, PiLp.smul_apply, (yPlus_apply hd n).1,
            (yMinus_apply hd n).1]; simp [(idx0_ne_idx1 hd).symm]
        · by_cases hi1 : i = idx1 hd
          · subst hi1; rw [PiLp.sub_apply, PiLp.smul_apply, (yPlus_apply hd n).2.1,
              (yMinus_apply hd n).2.1]; simp; ring
          · rw [PiLp.sub_apply, PiLp.smul_apply, (yPlus_apply hd n).2.2 i hi0 hi1,
              (yMinus_apply hd n).2.2 i hi0 hi1]; simp [hi1]
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity [aSeq_pos n]), PiLp.norm_single]
      simp
    have hy_rev : ‖yMinus hd n - yPlus hd n‖ = 2 * aSeq n := by rwa [norm_sub_rev]
    by_cases ht : x ∈ cellSet hd true n
    · have hnf : x ∉ cellSet hd false n := Set.disjoint_left.mp (cellSet_disjoint_sgn hd n) ht
      have hmem : x ∈ cellPair hd n := by rw [cellPair_def]; exact Or.inl ht
      rw [baseMapZero_eq_of_mem hd hmem, baseSuboptMap_eq_of_mem hd n ht]
      simp only [↓reduceIte]
      by_cases hx1 : 0 ≤ x (idx1 hd)
      · simp only [hx1, ↓reduceIte, sub_self, norm_zero, Real.zero_rpow hq0.ne']
        rw [Set.indicator_of_notMem (by rintro (h | h); exacts [not_le.mpr h.2 hx1, hnf h.1])]
      · have hlt : x (idx1 hd) < 0 := lt_of_not_ge hx1
        simp only [hx1, ↓reduceIte, hy_rev]
        rw [Set.indicator_of_mem (Or.inl ⟨ht, hlt⟩)]
    · by_cases hf : x ∈ cellSet hd false n
      · have hmem : x ∈ cellPair hd n := by rw [cellPair_def]; exact Or.inr hf
        rw [baseMapZero_eq_of_mem hd hmem, baseSuboptMap_eq_of_mem hd n hf]
        simp only [↓reduceIte, Bool.false_eq_true]
        by_cases hx1 : 0 ≤ x (idx1 hd)
        · simp only [hx1, ↓reduceIte, hy]
          rw [Set.indicator_of_mem (Or.inr ⟨hf, hx1⟩)]
        · simp only [hx1, ↓reduceIte, sub_self, norm_zero, Real.zero_rpow hq0.ne']
          rw [Set.indicator_of_notMem (by rintro (h | h); exacts [ht h.1, hx1 h.2])]
      · have hsub : baseSuboptMap hd n x = baseMapZero hd x :=
          baseSuboptMap_eq_baseMapZero_of_notMem hd n ht hf
        rw [hsub, sub_self, norm_zero, Real.zero_rpow hq0.ne',
          Set.indicator_of_notMem (by rintro (h | h); exacts [ht h.1, hf h.1])]
  have hint_q :
      Integrable (fun x ↦ ‖baseMapZero hd x - baseSuboptMap hd n x‖ ^ q) (baseRho hd θ) := by
    have hm_diff :
        Measurable (fun x : Euc d ↦ ‖baseMapZero hd x - baseSuboptMap hd n x‖ ^ q) :=
      ((measurable_baseMapZero hd).sub (measurable_baseSuboptMap hd n)).norm.pow_const q
    have hind : Integrable ((B₁ ∪ B₂).indicator fun _ : Euc d ↦ (2 * aSeq n) ^ q) (baseRho hd θ) :=
      (integrableOn_const (measure_lt_top _ _).ne).integrable_indicator (hB1m.union hB2m)
    exact Integrable.congr hind (ae_of_all _ fun x ↦ (congrFun hdiff_eq x).symm)
  have hle := planW_graphPlan_le hq (measurable_baseMapZero hd).aemeasurable
    (measurable_baseSuboptMap hd n).aemeasurable hint_q
  have hint_val : ∫ x, ‖baseMapZero hd x - baseSuboptMap hd n x‖ ^ q ∂(baseRho hd θ) =
      (2 * aSeq n) ^ q * sigmaSeq θ n := by
    rw [integral_congr_ae (.of_forall fun x ↦ congrFun hdiff_eq x),
      integral_indicator (hB1m.union hB2m),
      setIntegral_const, smul_eq_mul, measureReal_union
        ((cellSet_disjoint_sgn hd n).mono Set.inter_subset_left Set.inter_subset_left) hB2m]
    have hb1 := baseRho_cellHalf hd hθ true false n
    have hb2 := baseRho_cellHalf hd hθ false true n
    simp only [↓reduceIte, Bool.false_eq_true] at hb1 hb2
    have hB1_real : (baseRho hd θ).real B₁ = sigmaSeq θ n / 2 := by
      rw [measureReal_def, hb1, ENNReal.toReal_ofReal (by positivity [sigmaSeq_pos hθ n])]
    have hB2_real : (baseRho hd θ).real B₂ = sigmaSeq θ n / 2 := by
      rw [measureReal_def, hb2, ENNReal.toReal_ofReal (by positivity [sigmaSeq_pos hθ n])]
    rw [hB1_real, hB2_real]; ring
  rw [hint_val, Real.mul_rpow (Real.rpow_nonneg (by positivity [aSeq_pos n]) _)
    (sigmaSeq_pos hθ n).le, ← Real.rpow_mul (by positivity [aSeq_pos n]),
    mul_one_div_cancel hq0.ne', Real.rpow_one] at hle
  exact le_antisymm hle hge

/-- Monge graph-plan comparison (`body.tex:78-81`):
$W_q(\gamma_{\rho \to \mu_0}, \gamma_{\rho \to \mu_1}) \le
\|T_{\rho \to \mu_0} - T_{\rho \to \mu_1}\|_{L^q(\rho)}$. -/
theorem planW_optimalPlan_le_lq_optimalMap {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X) (hY_cpt : IsCompact Y)
    {M θ : ℝ} {ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_supp : IsSupportedProbOn X ρ) (hρ_reg : IsUpperAhlforsMeasure M θ ρ)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁) :
    planW q (optimalPlan ρ μ₀) (optimalPlan ρ μ₁) ≤
      (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q ∂ρ) ^ (1 / q) :=
  (planW_optimalPlan_fixed_source_le hd hq hX_cpt hY_cpt hρ_supp hρ_reg hμ₀ hμ₁).1

/-! ### 2. Affine Embedding of Source and Target Constructions into Compact Convex Sets -/

private lemma exists_ball_subset_of_nonempty_interior {d : ℕ} {S : Set (Euc d)}
    (hS : (interior S).Nonempty) :
    ∃ (c : Euc d) (r : ℝ), 0 < r ∧ Metric.closedBall c r ⊆ S := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  exact ⟨c, r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans
    (hball.trans interior_subset)⟩

private def affineMap {d : ℕ} (c : Euc d) (s : ℝ) (x : Euc d) : Euc d := c + s • x

private lemma affineMap_continuous {d : ℕ} (c : Euc d) (s : ℝ) : Continuous (affineMap c s) :=
  continuous_const.add ((continuous_const (y := s)).smul continuous_id)

private lemma affineMap_measurable {d : ℕ} (c : Euc d) (s : ℝ) : Measurable (affineMap c s) :=
  (affineMap_continuous c s).measurable

private def affineEquiv {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 < s) : Euc d ≃ᵐ Euc d :=
  ((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft c)).toMeasurableEquiv

private lemma affineEquiv_apply {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 < s) (x : Euc d) :
    affineEquiv c hs x = affineMap c s x := rfl

private lemma affineEquiv_symm_apply {d : ℕ} (c : Euc d) {s : ℝ} (hs : 0 < s) (x : Euc d) :
    (affineEquiv c hs).symm x = s⁻¹ • (x - c) := by
  dsimp [affineEquiv]
  change (Homeomorph.smulOfNeZero s hs.ne').symm ((Homeomorph.addLeft c).symm x) = _
  rw [Homeomorph.smulOfNeZero_symm_apply]
  change s⁻¹ • (-c + x) = s⁻¹ • (x - c)
  rw [neg_add_eq_sub]

private lemma isSupportedProbOn_map_affine {d : ℕ} {c : Euc d} {s R : ℝ} (hs : 0 < s)
    {S : Set (Euc d)} (hS : Metric.closedBall c (s * R) ⊆ S)
    {ν : Measure (Euc d)} (hν : IsSupportedProbOn (Metric.closedBall 0 R) ν) :
    IsSupportedProbOn S (ν.map (affineMap c s)) := by
  have _ := hν.isProbabilityMeasure
  have hball : IsSupportedProbOn (Metric.closedBall c (s * R)) (ν.map (affineMap c s)) := by
    refine hν.map (affineMap_measurable c s).aemeasurable (fun x hx ↦ ?_) measurableSet_closedBall
    rw [Metric.mem_closedBall, affineMap, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hs.le
  exact hball.mono hS

private lemma isUpperAhlforsMeasure_map_affine {d : ℕ} {c : Euc d} {s M θ : ℝ} (hs : 0 < s)
    {ρ : Measure (Euc d)} (hρ : IsUpperAhlforsMeasure M θ ρ) :
    IsUpperAhlforsMeasure (M * s ^ (-((d : ℝ) - 1 + θ))) θ (ρ.map (affineMap c s)) := by
  have _ := hρ.isProbabilityMeasure
  have hm := affineMap_measurable c s
  have hM' : 0 < M * s ^ (-((d : ℝ) - 1 + θ)) :=
    mul_pos hρ.M_pos (Real.rpow_pos_of_pos hs _)
  refine isUpperAhlforsMeasure_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance, ?_, hM',
      hρ.θ_pos, hρ.θ_le_one, fun x {η} hη ↦ ?_⟩
  · have hmem : MemLp (id : Euc d → Euc d) 2 (ρ.map (affineMap c s)) := by
      rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
      change MemLp (fun z : Euc d ↦ c + s • z) 2 ρ
      exact (memLp_const c).add (hρ.hasFiniteMoment.memLp_id.const_smul s)
    exact (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable).mpr (by
        simpa only [edist_zero_left, ← eNorm_eq_nnNorm, id_eq] using hmem.eNorm)
  · rw [Measure.map_apply hm measurableSet_ball]
    have hpre : affineMap c s ⁻¹' Metric.ball x η = Metric.ball (s⁻¹ • (x - c)) (η / s) := by
      ext z; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, affineMap]
      have hsub : (c + s • z) - x = s • (z - s⁻¹ • (x - c)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hs.le, mul_comm s, ← lt_div_iff₀ hs]
    rw [hpre]
    refine (hρ.measure_ball_le (s⁻¹ • (x - c)) (div_pos hη hs)).trans_eq ?_
    congr 1; rw [Real.div_rpow hη.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring

private lemma marginalW_map_affine {d : ℕ} (r : ℝ≥0∞) (c : Euc d) {s : ℝ} (hs : 0 < s)
    (ν₀ ν₁ : Measure (Euc d)) :
    marginalW r (ν₀.map (affineMap c s)) (ν₁.map (affineMap c s)) = s * marginalW r ν₀ ν₁ := by
  let e := affineEquiv c hs
  have he : ∀ ν : Measure (Euc d), ν.map (affineMap c s) = ν.map e := fun _ ↦ rfl
  have hcost : ∀ π : Measure (Euc d × Euc d),
      eLpNorm (fun z ↦ edist z.1 z.2) r (π.map (Prod.map e e)) =
        ENNReal.ofReal s * eLpNorm (fun z ↦ edist z.1 z.2) r π := fun π ↦ by
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (e.measurable.prodMap e.measurable).aemeasurable]
    have hfun : (fun z : Euc d × Euc d ↦ edist (e z.1) (e z.2)) =
        fun z : Euc d × Euc d ↦ ENNReal.ofReal s * edist z.1 z.2 := by
      ext z
      dsimp only [e]
      rw [affineEquiv_apply, affineEquiv_apply, affineMap, affineMap,
        edist_dist, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hs.le, ENNReal.ofReal_mul hs.le, ← dist_eq_norm, ← edist_dist]
    change eLpNorm (fun z : Euc d × Euc d ↦ edist (e z.1) (e z.2)) r π = _
    rw [hfun, MeasureTheory.eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable]
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hstop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have wed_eq : TauCeti.wassersteinEDist r (ν₀.map e) (ν₁.map e) =
      ENNReal.ofReal s * TauCeti.wassersteinEDist r ν₀ ν₁ := by
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hs0) (Or.inl hstop)]
      refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
      have hc := (TauCeti.isCoupling_map_prodMap_iff e e).mpr hπ
      have hle := (TauCeti.wassersteinEDist_le hc r).trans_eq (hcost π)
      exact (ENNReal.div_le_iff_le_mul (Or.inl hs0) (Or.inl hstop)).mpr
        (hle.trans_eq (mul_comm _ _))
    · refine TauCeti.le_wassersteinEDist fun π' hπ' ↦ ?_
      let π := π'.map (Prod.map e.symm e.symm)
      have hπ_eq : π.map (Prod.map e e) = π' := by
        simp [π, Measure.map_map (e.measurable.prodMap e.measurable)
          (e.symm.measurable.prodMap e.symm.measurable), Prod.map_comp_map]
      have hπ : TauCeti.IsCoupling π ν₀ ν₁ := by
        rw [← TauCeti.isCoupling_map_prodMap_iff e e, hπ_eq]; exact hπ'
      have hc := hcost π
      rw [hπ_eq] at hc
      rw [hc]
      gcongr
      exact TauCeti.wassersteinEDist_le hπ r
  rw [marginalW_def, marginalW_def, he ν₀, he ν₁, wed_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hs.le]

private lemma planW_map_affine {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (c₁ c₂ : Euc d) {s : ℝ} (hs : 0 < s)
    (γ₀ γ₁ : Measure (Euc d × Euc d)) :
    planW q (γ₀.map (Prod.map (affineMap c₁ s) (affineMap c₂ s)))
        (γ₁.map (Prod.map (affineMap c₁ s) (affineMap c₂ s))) =
      s * planW q γ₀ γ₁ := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  let e : (Euc d × Euc d) ≃ᵐ (Euc d × Euc d) := (affineEquiv c₁ hs).prodCongr (affineEquiv c₂ hs)
  have he : ∀ γ : Measure (Euc d × Euc d),
      γ.map (Prod.map (affineMap c₁ s) (affineMap c₂ s)) = γ.map e := fun _ ↦ rfl
  let τ : WithLp (ENNReal.ofReal q) (Euc d × Euc d) ≃ᵐ
      WithLp (ENNReal.ofReal q) (Euc d × Euc d) :=
    (MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d)).symm.trans
      (e.trans (MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d)))
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp0 : 0 < (ENNReal.ofReal q).toReal := by rwa [ENNReal.toReal_ofReal hq0.le]
  have hmap_toLp : ∀ γ : Measure (Euc d × Euc d),
      (γ.map e).map (WithLp.toLp (ENNReal.ofReal q)) =
        (γ.map (WithLp.toLp (ENNReal.ofReal q))).map τ := fun γ ↦ by
    have hτ : (⇑τ ∘ ⇑(MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d))) =
        ⇑(MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d)) ∘ e := rfl
    change (γ.map e).map (MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d)) =
      (γ.map (MeasurableEquiv.toLp (ENNReal.ofReal q) (Euc d × Euc d))).map τ
    rw [Measure.map_map (MeasurableEquiv.toLp _ _).measurable e.measurable,
      Measure.map_map τ.measurable (MeasurableEquiv.toLp _ _).measurable, hτ]
  have hcost : ∀ π : Measure (WithLp (ENNReal.ofReal q) (Euc d × Euc d) ×
        WithLp (ENNReal.ofReal q) (Euc d × Euc d)),
      eLpNorm (fun z ↦ edist z.1 z.2) (ENNReal.ofReal q) (π.map (Prod.map τ τ)) =
        ENNReal.ofReal s * eLpNorm (fun z ↦ edist z.1 z.2) (ENNReal.ofReal q) π := fun π ↦ by
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (τ.measurable.prodMap τ.measurable).aemeasurable]
    have hfun : (fun z : WithLp (ENNReal.ofReal q) (Euc d × Euc d) ×
          WithLp (ENNReal.ofReal q) (Euc d × Euc d) ↦ edist (τ z.1) (τ z.2)) =
        fun z ↦ ENNReal.ofReal s * edist z.1 z.2 := by
      ext z
      have hz : edist (τ z.1) (τ z.2) ^ q =
          (ENNReal.ofReal s) ^ q * edist z.1 z.2 ^ q := by
        have hf1 : (τ z.1).fst = affineMap c₁ s (WithLp.ofLp z.1).1 := rfl
        have hs1 : (τ z.1).snd = affineMap c₂ s (WithLp.ofLp z.1).2 := rfl
        have hf2 : (τ z.2).fst = affineMap c₁ s (WithLp.ofLp z.2).1 := rfl
        have hs2 : (τ z.2).snd = affineMap c₂ s (WithLp.ofLp z.2).2 := rfl
        rw [WithLp.prod_edist_eq_add hp0, hf1, hs1, hf2, hs2,
          WithLp.prod_edist_eq_add hp0,
          ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
          ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        have hs_ed : ∀ (c : Euc d) (x y : Euc d),
            edist (affineMap c s x) (affineMap c s y) ^ q =
              ENNReal.ofReal s ^ q * edist x y ^ q := fun c x y ↦ by
          rw [edist_dist, dist_eq_norm, affineMap, affineMap, add_sub_add_left_eq_sub, ← smul_sub,
            norm_smul, Real.norm_of_nonneg hs.le, ENNReal.ofReal_mul hs.le, ← dist_eq_norm,
            ← edist_dist, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        rw [hs_ed c₁ (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1,
          hs_ed c₂ (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2, ← mul_add]
        rfl
      have hinj := congrArg (· ^ (1 / q)) hz
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hinj
    change eLpNorm (fun z ↦ edist (τ z.1) (τ z.2)) (ENNReal.ofReal q) π = _
    rw [hfun, MeasureTheory.eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable]
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hstop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have wed_eq : TauCeti.wassersteinEDist (ENNReal.ofReal q)
        ((γ₀.map (WithLp.toLp (ENNReal.ofReal q))).map τ)
        ((γ₁.map (WithLp.toLp (ENNReal.ofReal q))).map τ) =
      ENNReal.ofReal s * TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
        (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) := by
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hs0) (Or.inl hstop)]
      refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
      have hc := (TauCeti.isCoupling_map_prodMap_iff τ τ).mpr hπ
      have hle := (TauCeti.wassersteinEDist_le hc (ENNReal.ofReal q)).trans_eq (hcost π)
      exact (ENNReal.div_le_iff_le_mul (Or.inl hs0) (Or.inl hstop)).mpr
        (hle.trans_eq (mul_comm _ _))
    · refine TauCeti.le_wassersteinEDist fun π' hπ' ↦ ?_
      let π := π'.map (Prod.map τ.symm τ.symm)
      have hπ_eq : π.map (Prod.map τ τ) = π' := by
        simp [π, Measure.map_map (τ.measurable.prodMap τ.measurable)
          (τ.symm.measurable.prodMap τ.symm.measurable), Prod.map_comp_map]
      have hπ : TauCeti.IsCoupling π (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
          (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) := by
        rw [← TauCeti.isCoupling_map_prodMap_iff τ τ, hπ_eq]; exact hπ'
      have hc := hcost π
      rw [hπ_eq] at hc
      rw [hc]
      gcongr
      exact TauCeti.wassersteinEDist_le hπ (ENNReal.ofReal q)
  rw [planW_def, planW_def, he γ₀, he γ₁, hmap_toLp γ₀, hmap_toLp γ₁, wed_eq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]

private lemma isQuadraticOptimalPlan_map_affine_iff {d : ℕ} (c₁ c₂ : Euc d) {s : ℝ} (hs : 0 < s)
    {ρ μ : Measure (Euc d)} {γ : Measure (Euc d × Euc d)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) (hμ : TauCeti.HasFiniteMoment 2 μ) :
    IsQuadraticOptimalPlan (γ.map (Prod.map (affineMap c₁ s) (affineMap c₂ s)))
        (ρ.map (affineMap c₁ s)) (μ.map (affineMap c₂ s)) ↔
      IsQuadraticOptimalPlan γ ρ μ := by
  let e₁ := affineEquiv c₁ hs
  let e₂ := affineEquiv c₂ hs
  have he₁ : affineMap c₁ s = e₁ := rfl
  have he₂ : affineMap c₂ s = e₂ := rfl
  let ρ' := ρ.map e₁
  let μ' := μ.map e₂
  have _ : IsProbabilityMeasure ρ' :=
    (Measure.isProbabilityMeasure_map_iff e₁.measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff e₂.measurable.aemeasurable).mpr inferInstance
  have hρ' : TauCeti.HasFiniteMoment 2 ρ' := by
    refine (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable).mpr ?_
    have hm : MemLp (id : Euc d → Euc d) 2 ρ' := by
      rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable e₁.measurable.aemeasurable]
      change MemLp (fun z : Euc d ↦ c₁ + s • z) 2 ρ
      exact (memLp_const c₁).add (hρ.memLp_id.const_smul s)
    simpa only [edist_zero_left, ← eNorm_eq_nnNorm, id_eq] using hm.eNorm
  have hμ' : TauCeti.HasFiniteMoment 2 μ' := by
    refine (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable).mpr ?_
    have hm : MemLp (id : Euc d → Euc d) 2 μ' := by
      rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable e₂.measurable.aemeasurable]
      change MemLp (fun z : Euc d ↦ c₂ + s • z) 2 μ
      exact (memLp_const c₂).add (hμ.memLp_id.const_smul s)
    simpa only [edist_zero_left, ← eNorm_eq_nnNorm, id_eq] using hm.eNorm
  have hint_expand : ∀ {σ : Measure (Euc d × Euc d)}, TauCeti.IsCoupling σ ρ μ →
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(σ.map (Prod.map e₁ e₂)) =
        s ^ 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂σ +
          2 * s * ∫ z, ⟪z.1 - z.2, c₁ - c₂⟫ ∂σ + ‖c₁ - c₂‖ ^ 2 := fun {σ} hσ ↦ by
    have _ := hσ.isProbabilityMeasure
    rw [integral_map (e₁.measurable.prodMap e₂.measurable).aemeasurable (by fun_prop)]
    have h1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) σ :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hσ.fst_eq.symm ▸ hρ) (hσ.snd_eq.symm ▸ hμ)
    have h2 : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - z.2, c₁ - c₂⟫) σ := by
      have hm₁ := (hσ.fst_eq.symm ▸ hρ).memLp_id.integrable one_le_two
      have hm₂ := (hσ.snd_eq.symm ▸ hμ).memLp_id.integrable one_le_two
      exact ((hm₁.comp_measurable measurable_fst).sub
        (hm₂.comp_measurable measurable_snd)).inner_const (c₁ - c₂)
    have hfun : (fun z : Euc d × Euc d ↦ ‖(Prod.map e₁ e₂ z).1 - (Prod.map e₁ e₂ z).2‖ ^ 2) =
        fun z ↦ (s ^ 2 * ‖z.1 - z.2‖ ^ 2 + 2 * s * ⟪z.1 - z.2, c₁ - c₂⟫) + ‖c₁ - c₂‖ ^ 2 := by
      ext z
      have hsub : (Prod.map e₁ e₂ z).1 - (Prod.map e₁ e₂ z).2 = s • (z.1 - z.2) + (c₁ - c₂) := by
        change (c₁ + s • z.1) - (c₂ + s • z.2) = _; rw [smul_sub]; abel
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
        real_inner_smul_left]; ring
    rw [hfun]
    have hI : Integrable (fun z : Euc d × Euc d ↦ s ^ 2 * ‖z.1 - z.2‖ ^ 2 +
        2 * s * ⟪z.1 - z.2, c₁ - c₂⟫) σ := (h1.const_mul _).add (h2.const_mul _)
    rw [integral_add hI (integrable_const _), integral_add (h1.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hinner_inv : ∀ {σ : Measure (Euc d × Euc d)}, TauCeti.IsCoupling σ ρ μ →
      ∫ z, ⟪z.1 - z.2, c₁ - c₂⟫ ∂σ =
        ∫ x, ⟪x, c₁ - c₂⟫ ∂ρ - ∫ y, ⟪y, c₁ - c₂⟫ ∂μ := fun {σ} hσ ↦ by
    have _ := hσ.isProbabilityMeasure
    have h1 : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1, c₁ - c₂⟫) σ :=
      ((hσ.fst_eq.symm ▸ hρ).memLp_id.integrable one_le_two |>.comp_measurable
        measurable_fst).inner_const (c₁ - c₂)
    have h2 : Integrable (fun z : Euc d × Euc d ↦ ⟪z.2, c₁ - c₂⟫) σ :=
      ((hσ.snd_eq.symm ▸ hμ).memLp_id.integrable one_le_two |>.comp_measurable
        measurable_snd).inner_const (c₁ - c₂)
    simp_rw [inner_sub_left]
    rw [integral_sub h1 h2,
      hσ.integral_comp_fst (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ⟪x, c₁ - c₂⟫) ρ),
      hσ.integral_comp_snd (by fun_prop : AEStronglyMeasurable (fun y : Euc d ↦ ⟪y, c₁ - c₂⟫) μ)]
  rw [he₁, he₂,
    isQuadraticOptimalPlan_iff_forall_integral_le hρ' hμ',
    isQuadraticOptimalPlan_iff_forall_integral_le hρ hμ]
  change (TauCeti.IsCoupling (γ.map (Prod.map e₁ e₂)) ρ' μ' ∧ _) ↔ _
  rw [TauCeti.isCoupling_map_prodMap_iff e₁ e₂]
  refine and_congr_right fun hγ ↦ ⟨fun h σ hσ ↦ ?_, fun h σ' hσ' ↦ ?_⟩
  · have hle := h (σ.map (Prod.map e₁ e₂)) ((TauCeti.isCoupling_map_prodMap_iff e₁ e₂).mpr hσ)
    rw [hint_expand hγ, hint_expand hσ, hinner_inv hγ, hinner_inv hσ] at hle
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    nlinarith
  · let σ := σ'.map (Prod.map e₁.symm e₂.symm)
    have hσ_eq : σ.map (Prod.map e₁ e₂) = σ' := by
      simp [σ, Measure.map_map (e₁.measurable.prodMap e₂.measurable)
        (e₁.symm.measurable.prodMap e₂.symm.measurable), Prod.map_comp_map]
    have hσ : TauCeti.IsCoupling σ ρ μ := by
      rw [← TauCeti.isCoupling_map_prodMap_iff e₁ e₂, hσ_eq]
      exact hσ'
    have hle := h σ hσ
    rw [← hσ_eq, hint_expand hγ, hint_expand hσ, hinner_inv hγ, hinner_inv hσ]
    nlinarith [sq_nonneg s]

private lemma integral_inner_sub_map_affine {d : ℕ} {R : ℝ} (c₁ c₂ : Euc d) (s : ℝ)
    {ρ μ : Measure (Euc d)}
    (hρ : IsSupportedProbOn (Metric.closedBall 0 R) ρ)
    (hμ : IsSupportedProbOn (Metric.closedBall 0 R) μ)
    {γ₀ γ₁ : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ μ) (hγ₁ : TauCeti.IsCoupling γ₁ ρ μ) :
    (∫ z, ⟪z.1, z.2⟫ ∂(γ₀.map (Prod.map (affineMap c₁ s) (affineMap c₂ s))) -
        ∫ z, ⟪z.1, z.2⟫ ∂(γ₁.map (Prod.map (affineMap c₁ s) (affineMap c₂ s)))) =
      s ^ 2 * (∫ z, ⟪z.1, z.2⟫ ∂γ₀ - ∫ z, ⟪z.1, z.2⟫ ∂γ₁) := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hρ2 := hρ.hasFiniteMoment Metric.isBounded_closedBall 2
  have hμ2 := hμ.hasFiniteMoment Metric.isBounded_closedBall 2
  have hterm : ∀ {γ : Measure (Euc d × Euc d)}, TauCeti.IsCoupling γ ρ μ →
      ∫ z, ⟪z.1, z.2⟫ ∂(γ.map (Prod.map (affineMap c₁ s) (affineMap c₂ s))) =
        s ^ 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ + s * ∫ x, ⟪x, c₂⟫ ∂ρ + s * ∫ y, ⟪c₁, y⟫ ∂μ +
          ⟪c₁, c₂⟫ := fun {γ} hγ ↦ by
    have _ := hγ.isProbabilityMeasure
    have hsupp := hρ.prod_of_isCoupling hγ hμ
    have hint_xy : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) γ :=
      Integrable.of_bound (by fun_prop) (R ^ 2) (hsupp.ae_mem.mono fun z ⟨hx, hy⟩ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        have hmul : ‖z.1‖ * ‖z.2‖ ≤ R * R :=
          mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg z.1) hx)
        exact (abs_real_inner_le_norm z.1 z.2).trans (by simpa [sq] using hmul))
    have hint_x : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1, c₂⟫) γ :=
      ((hγ.fst_eq.symm ▸ hρ2).memLp_id.integrable one_le_two |>.comp_measurable
        measurable_fst).inner_const c₂
    have hint_y : Integrable (fun z : Euc d × Euc d ↦ ⟪c₁, z.2⟫) γ :=
      ((hγ.snd_eq.symm ▸ hμ2).memLp_id.integrable one_le_two |>.comp_measurable
        measurable_snd).const_inner c₁
    rw [integral_map ((affineMap_measurable c₁ s).prodMap (affineMap_measurable c₂ s)).aemeasurable
      (by fun_prop)]
    have hfun : (fun z : Euc d × Euc d ↦
          ⟪(Prod.map (affineMap c₁ s) (affineMap c₂ s) z).1,
           (Prod.map (affineMap c₁ s) (affineMap c₂ s) z).2⟫) =
        fun z ↦ ((s ^ 2 * ⟪z.1, z.2⟫ + s * ⟪z.1, c₂⟫) + s * ⟪c₁, z.2⟫) + ⟪c₁, c₂⟫ := by
      ext z; dsimp only [Prod.map, affineMap]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hfun]
    have hI₁ : Integrable (fun z : Euc d × Euc d ↦ s ^ 2 * ⟪z.1, z.2⟫ + s * ⟪z.1, c₂⟫) γ :=
      (hint_xy.const_mul _).add (hint_x.const_mul _)
    have hI₂ : Integrable (fun z : Euc d × Euc d ↦
        (s ^ 2 * ⟪z.1, z.2⟫ + s * ⟪z.1, c₂⟫) + s * ⟪c₁, z.2⟫) γ := hI₁.add (hint_y.const_mul _)
    rw [integral_add hI₂ (integrable_const _), integral_add hI₁ (hint_y.const_mul _),
      integral_add (hint_xy.const_mul _) (hint_x.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hγ.integral_comp_fst (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ⟪x, c₂⟫) ρ),
      hγ.integral_comp_snd (by fun_prop : AEStronglyMeasurable (fun y : Euc d ↦ ⟪c₁, y⟫) μ),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [hterm hγ₀, hterm hγ₁]; ring

/-! ### 3. Asymptotic Divergence and Propositions 5.2 and 5.3 -/

private lemma tendsto_nat_rpow_div_const_pow_of_one_lt (p : ℝ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 20) ^ p / r ^ (n + 20)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt p
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k / r ^ n)) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k hr
  rw [← Filter.tendsto_add_atTop_iff_nat 20] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun n ↦ div_nonneg (by positivity) (by positivity)) ?_
  filter_upwards with n
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 20 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast
  gcongr
  calc ((n : ℝ) + 20) ^ p
    _ ≤ ((n : ℝ) + 20) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hk.le
    _ = ((n : ℝ) + 20) ^ k := Real.rpow_natCast _ k

private lemma tendsto_rpow_base_inv_mul_rpow_atTop {A B b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ A * aSeq n ^ B * hSeq n ^ (-b)) atTop atTop := by
  have hr : 1 < (2 : ℝ) ^ b := Real.one_lt_rpow one_lt_two hb
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 20) ^ (2 * B) / ((2 : ℝ) ^ b) ^ (n + 20))
      atTop (𝓝 0) := tendsto_nat_rpow_div_const_pow_of_one_lt (2 * B) hr
  have hinv_tend : Tendsto (fun n : ℕ ↦ (A * aSeq n ^ B * hSeq n ^ (-b))⁻¹) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (A * aSeq n ^ B * hSeq n ^ (-b))⁻¹) =
        fun n : ℕ ↦ A⁻¹ * (((n : ℝ) + 20) ^ (2 * B) / ((2 : ℝ) ^ b) ^ (n + 20)) := by
      ext n
      have hn : 0 < (n : ℝ) + 20 := by positivity
      have ha : aSeq n = (((n : ℝ) + 20) ^ 2)⁻¹ := by simp [aSeq_def]
      have hh : hSeq n = ((2 : ℝ) ^ (n + 20))⁻¹ := by rw [hSeq_def]
      have ha_pow : aSeq n ^ B = (((n : ℝ) + 20) ^ (2 * B))⁻¹ := by
        have hexp : ((2 : ℕ) : ℝ) * B = 2 * B := by norm_num
        rw [ha, Real.inv_rpow (by positivity), ← Real.rpow_natCast ((n : ℝ) + 20) 2,
          ← Real.rpow_mul hn.le, hexp]
      have hh_pow : hSeq n ^ (-b) = ((2 : ℝ) ^ b) ^ (n + 20) := by
        have hexp : (((n + 20 : ℕ) : ℝ) * b) = b * ((n + 20 : ℕ) : ℝ) := by ring
        rw [hh, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
          ← Real.rpow_natCast (2 : ℝ) (n + 20), ← Real.rpow_mul two_pos.le, hexp,
          Real.rpow_mul two_pos.le, Real.rpow_natCast]
      rw [ha_pow, hh_pow, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
      ring
    rw [heq]
    simpa only [mul_zero] using hpow.const_mul A⁻¹
  rw [Filter.tendsto_atTop]
  intro C
  rcases le_or_gt C 0 with hC | hC
  · filter_upwards with n
    have ha := aSeq_pos n; have hh := hSeq_pos n
    exact hC.trans (by positivity)
  · have hCinv : 0 < C⁻¹ := inv_pos.mpr hC
    filter_upwards [hinv_tend (Iio_mem_nhds hCinv)] with n hn
    have hpos : 0 < A * aSeq n ^ B * hSeq n ^ (-b) := by
      have ha := aSeq_pos n; have hh := hSeq_pos n; positivity
    exact ((inv_lt_inv₀ hpos hC).mp (by simpa [Set.mem_Iio] using hn)).le

private lemma tendsto_limsup_ratio_stability {q θ c₀ s : ℝ} {r : ℝ≥0∞}
    (hq : 1 ≤ q) (hθ : 0 < θ) (hr : 1 ≤ r) (hs : 0 < s) (hc₀ : 0 < c₀)
    {α : ℝ} (hα : planExp q r θ < α) :
    Tendsto (fun n : ℕ ↦ ((c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
        ((s * (if r = ⊤ then hSeq n else (2 * sigmaSeq θ n) ^ (1 / r.toReal) * hSeq n)) ^ α) :
          ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let k0 : ℝ := 2 ^ (1 - θ) / (normConst θ * θ)
  have hk0 : 0 < k0 := by have := normConst_pos hθ; positivity
  have hsig : ∀ n, sigmaSeq θ n = k0 * aSeq n * hSeq n ^ θ :=
    fun n ↦ sigmaSeq_eq_mul_normConst_inv hθ n
  refine EReal.tendsto_coe_atTop.comp ?_
  by_cases hrtop : r = ⊤
  · subst hrtop; simp only [↓reduceIte, planExp_top] at hα ⊢
    let A : ℝ := c₀ * s * k0 ^ (1 / q) / s ^ α
    let B : ℝ := 1 + 1 / q
    let b : ℝ := α - θ / q
    have hA : 0 < A := by positivity
    have hb : 0 < b := sub_pos.mpr hα
    have heq : (fun n : ℕ ↦ c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) / (s * hSeq n) ^ α) =
        fun n ↦ A * aSeq n ^ B * hSeq n ^ (-b) := by
      ext n
      have ha : 0 < aSeq n := aSeq_pos n
      have hh : 0 < hSeq n := hSeq_pos n
      rw [hsig n, Real.mul_rpow (mul_nonneg hk0.le ha.le) (Real.rpow_nonneg hh.le _),
        Real.mul_rpow hk0.le ha.le, Real.mul_rpow hs.le hh.le,
        ← Real.rpow_mul hh.le, Real.rpow_add ha, Real.rpow_one, Real.rpow_neg hh.le]
      have hh_sub : hSeq n ^ (θ * (1 / q)) * (hSeq n ^ α)⁻¹ = (hSeq n ^ (α - θ / q))⁻¹ := by
        have hexp : θ * (1 / q) + -α = -(α - θ / q) := by ring
        rw [← Real.rpow_neg hh.le, ← Real.rpow_add hh, hexp, Real.rpow_neg hh.le]
      simp only [A, b, div_eq_mul_inv, mul_inv]
      calc c₀ * s * aSeq n * (k0 ^ (1 / q) * aSeq n ^ (1 / q) * hSeq n ^ (θ * (1 / q))) *
            ((s ^ α)⁻¹ * (hSeq n ^ α)⁻¹)
        _ = (c₀ * s * k0 ^ (1 / q) * (s ^ α)⁻¹) * (aSeq n * aSeq n ^ (1 / q)) *
            (hSeq n ^ (θ * (1 / q)) * (hSeq n ^ α)⁻¹) := by ring
        _ = (c₀ * s * k0 ^ (1 / q) * (s ^ α)⁻¹) * (aSeq n * aSeq n ^ (1 / q)) *
            (hSeq n ^ (α - θ / q))⁻¹ := by rw [hh_sub]
    rw [heq]
    exact tendsto_rpow_base_inv_mul_rpow_atTop hA hb
  · simp only [hrtop, ↓reduceIte, planExp_of_ne_top hrtop] at hα ⊢
    have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrtop
    let r0 : ℝ := r.toReal
    let A : ℝ := c₀ * s * k0 ^ (1 / q) / (s * (2 * k0) ^ (1 / r0)) ^ α
    let B : ℝ := 1 + 1 / q - α / r0
    let b : ℝ := α * (r0 + θ) / r0 - θ / q
    have hA : 0 < A := by positivity
    have hb : 0 < b := by
      have hrth : 0 < r0 + θ := add_pos hr0 hθ
      have h1 : r0 * θ / (q * (r0 + θ)) < α := hα
      rw [div_lt_iff₀ (mul_pos hq0 hrth)] at h1
      have hmul : θ / q < α * (r0 + θ) / r0 := by
        rw [lt_div_iff₀ hr0, div_mul_eq_mul_div, div_lt_iff₀ hq0]
        nlinarith
      exact sub_pos.mpr hmul
    have heq : (fun n : ℕ ↦ c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
          (s * ((2 * sigmaSeq θ n) ^ (1 / r0) * hSeq n)) ^ α) =
        fun n ↦ A * aSeq n ^ B * hSeq n ^ (-b) := by
      ext n
      have ha : 0 < aSeq n := aSeq_pos n
      have hh : 0 < hSeq n := hSeq_pos n
      have h2sig : 2 * sigmaSeq θ n = (2 * k0) * aSeq n * hSeq n ^ θ := by rw [hsig n]; ring
      have hnum_sig : sigmaSeq θ n ^ (1 / q) =
          k0 ^ (1 / q) * aSeq n ^ (1 / q) * hSeq n ^ (θ * (1 / q)) := by
        rw [hsig n, Real.mul_rpow (mul_nonneg hk0.le ha.le) (Real.rpow_nonneg hh.le _),
          Real.mul_rpow hk0.le ha.le, ← Real.rpow_mul hh.le]
      have hden_sig : (2 * sigmaSeq θ n) ^ (1 / r0) =
          (2 * k0) ^ (1 / r0) * aSeq n ^ (1 / r0) * hSeq n ^ (θ * (1 / r0)) := by
        rw [h2sig, Real.mul_rpow (mul_nonneg (by positivity) ha.le) (Real.rpow_nonneg hh.le _),
          Real.mul_rpow (by positivity) ha.le, ← Real.rpow_mul hh.le]
      have hden_pow : (s * ((2 * sigmaSeq θ n) ^ (1 / r0) * hSeq n)) ^ α =
          s ^ α * (((2 * k0) ^ (1 / r0)) ^ α * aSeq n ^ (1 / r0 * α) *
            hSeq n ^ (θ * (1 / r0) * α) * hSeq n ^ α) := by
        rw [hden_sig, Real.mul_rpow hs.le (by positivity),
          Real.mul_rpow (by positivity) hh.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg ha.le _),
          ← Real.rpow_mul ha.le, ← Real.rpow_mul hh.le]
      have hh_sub : hSeq n ^ (θ * (1 / q)) * (hSeq n ^ (θ * (1 / r0) * α) * hSeq n ^ α)⁻¹ =
          (hSeq n ^ b)⁻¹ := by
        have hexp : θ * (1 / q) + (-(θ * (1 / r0) * α) + -α) = -b := by
          simp only [b, r0]; field_simp [hq0.ne', hr0.ne']; ring
        rw [mul_inv, ← Real.rpow_neg hh.le, ← Real.rpow_neg hh.le,
          ← Real.rpow_add hh, ← Real.rpow_add hh, hexp, Real.rpow_neg hh.le]
      have hA_eq : A = c₀ * s * k0 ^ (1 / q) * (s ^ α * ((2 * k0) ^ (1 / r0)) ^ α)⁻¹ := by
        simp only [A, div_eq_mul_inv]
        rw [Real.mul_rpow hs.le (by positivity)]
      have ha_sub : aSeq n * aSeq n ^ (1 / q) * (aSeq n ^ (1 / r0 * α))⁻¹ = aSeq n ^ B := by
        have hexp : (1 : ℝ) + 1 / q + -(1 / r0 * α) = B := by simp only [B]; ring
        nth_rw 1 [← Real.rpow_one (aSeq n)]
        rw [← Real.rpow_neg ha.le, ← Real.rpow_add ha, ← Real.rpow_add ha, hexp]
      calc c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
            (s * ((2 * sigmaSeq θ n) ^ (1 / r0) * hSeq n)) ^ α
        _ = (c₀ * s * k0 ^ (1 / q) * (s ^ α * ((2 * k0) ^ (1 / r0)) ^ α)⁻¹) *
            (aSeq n * aSeq n ^ (1 / q) * (aSeq n ^ (1 / r0 * α))⁻¹) *
            (hSeq n ^ (θ * (1 / q)) * (hSeq n ^ (θ * (1 / r0) * α) * hSeq n ^ α)⁻¹) := by
            rw [hnum_sig, hden_pow, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
            ring
        _ = A * aSeq n ^ B * hSeq n ^ (-b) := by
            rw [← hA_eq, ha_sub, hh_sub, Real.rpow_neg hh.le]
    rw [heq]
    exact tendsto_rpow_base_inv_mul_rpow_atTop hA hb

private lemma tendsto_limsup_ratio_coercivity {q θ c₀ c₁ s : ℝ}
    (hq : 1 ≤ q) (hθ : 0 < θ) (hs : 0 < s) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    {α : ℝ} (hα : θ / (q * (1 + θ)) < α) :
    Tendsto (fun n : ℕ ↦ ((c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
        ((s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ))) ^ α) : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let k0 : ℝ := 2 ^ (1 - θ) / (normConst θ * θ)
  have hk0 : 0 < k0 := by have := normConst_pos hθ; positivity
  have hsig : ∀ n, sigmaSeq θ n = k0 * aSeq n * hSeq n ^ θ :=
    fun n ↦ sigmaSeq_eq_mul_normConst_inv hθ n
  let A : ℝ := c₀ * s * k0 ^ (1 / q) / (s ^ 2 * c₁) ^ α
  let B : ℝ := 1 + 1 / q - 2 * α
  let b : ℝ := α * (1 + θ) - θ / q
  have hA : 0 < A := by positivity
  have hb : 0 < b := by
    have h1th : 0 < 1 + θ := by positivity
    rw [div_lt_iff₀ (mul_pos hq0 h1th)] at hα
    have hlt : θ / q < α * (1 + θ) := by
      calc θ / q < (α * (q * (1 + θ))) / q := div_lt_div_of_pos_right hα hq0
        _ = α * (1 + θ) := by field_simp [hq0.ne']
    exact sub_pos.mpr hlt
  refine EReal.tendsto_coe_atTop.comp ?_
  have heq : (fun n : ℕ ↦ c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
        (s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ))) ^ α) =
      fun n ↦ A * aSeq n ^ B * hSeq n ^ (-b) := by
    ext n
    have ha : 0 < aSeq n := aSeq_pos n
    have hh : 0 < hSeq n := hSeq_pos n
    have hnum_sig : sigmaSeq θ n ^ (1 / q) =
        k0 ^ (1 / q) * aSeq n ^ (1 / q) * hSeq n ^ (θ * (1 / q)) := by
      rw [hsig n, Real.mul_rpow (mul_nonneg hk0.le ha.le) (Real.rpow_nonneg hh.le _),
        Real.mul_rpow hk0.le ha.le, ← Real.rpow_mul hh.le]
    have hden_pow : (s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ))) ^ α =
        (s ^ 2 * c₁) ^ α * aSeq n ^ (2 * α) * hSeq n ^ ((1 + θ) * α) := by
      rw [show s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ)) =
          (s ^ 2 * c₁) * aSeq n ^ 2 * hSeq n ^ (1 + θ) by ring,
        Real.mul_rpow (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg hh.le _),
        Real.mul_rpow (by positivity) (sq_nonneg _),
        ← Real.rpow_natCast (aSeq n) 2, ← Real.rpow_mul ha.le, ← Real.rpow_mul hh.le]
      push_cast; rfl
    have hh_sub : hSeq n ^ (θ * (1 / q)) * (hSeq n ^ ((1 + θ) * α))⁻¹ = (hSeq n ^ b)⁻¹ := by
      have hexp : θ * (1 / q) + -((1 + θ) * α) = -b := by simp only [b]; ring
      rw [← Real.rpow_neg hh.le, ← Real.rpow_add hh, hexp, Real.rpow_neg hh.le]
    have hA_eq : A = c₀ * s * k0 ^ (1 / q) * ((s ^ 2 * c₁) ^ α)⁻¹ := by
      simp only [A, div_eq_mul_inv]
    have ha_sub : aSeq n * aSeq n ^ (1 / q) * (aSeq n ^ (2 * α))⁻¹ = aSeq n ^ B := by
      have hexp : (1 : ℝ) + 1 / q + -(2 * α) = B := by simp only [B]; ring
      nth_rw 1 [← Real.rpow_one (aSeq n)]
      rw [← Real.rpow_neg ha.le, ← Real.rpow_add ha, ← Real.rpow_add ha, hexp]
    calc c₀ * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
          (s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ))) ^ α
      _ = (c₀ * s * k0 ^ (1 / q) * ((s ^ 2 * c₁) ^ α)⁻¹) *
          (aSeq n * aSeq n ^ (1 / q) * (aSeq n ^ (2 * α))⁻¹) *
          (hSeq n ^ (θ * (1 / q)) * (hSeq n ^ ((1 + θ) * α))⁻¹) := by
          rw [hnum_sig, hden_pow, div_eq_mul_inv, mul_inv, mul_inv]; ring
      _ = A * aSeq n ^ B * hSeq n ^ (-b) := by
          rw [← hA_eq, ha_sub, hh_sub, Real.rpow_neg hh.le]
  rw [heq]
  exact tendsto_rpow_base_inv_mul_rpow_atTop hA hb

private lemma exists_nat_gt_of_limsup_coe_eq_top {f : ℕ → ℝ}
    (hf : Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop = ⊤) (C : ℝ) :
    ∃ n : ℕ, C < f n := by
  by_contra hle; push Not at hle
  have hbound : Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop ≤ (C : EReal) :=
    Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le)
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hle n))
  rw [hf] at hbound
  exact (EReal.coe_lt_top C).not_ge hbound

/-- **Proposition 5.2 (`\label{prop: sharp exponent stability}`, `body.tex:1020-1035`).** -/
theorem exists_sharpness_stability {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (_hX_cpt : IsCompact X) (_hX_conv : Convex ℝ X)
    (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y) (_hY_conv : Convex ℝ Y)
    (hY_int : (interior Y).Nonempty) :
    ∃ (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))),
      0 < M ∧ IsSupportedProbOn X ρ ∧ IsUpperAhlforsMeasure M θ ρ ∧
      IsSupportedProbOn Y μ₀ ∧ (∀ n : ℕ, IsSupportedProbOn Y (μ n)) ∧
      (∀ q : ℝ, 1 ≤ q → ∀ r : ℝ≥0∞, 1 ≤ r → ∀ α : ℝ, planExp q r θ < α →
        Filter.limsup (fun n : ℕ ↦
          ((planW q (optimalPlan ρ μ₀) (optimalPlan ρ (μ n)) /
            marginalW r μ₀ (μ n) ^ α : ℝ) : EReal)) Filter.atTop = ⊤) := by
  obtain ⟨cX, rX, hrX, hBX⟩ := exists_ball_subset_of_nonempty_interior hX_int
  obtain ⟨cY, rY, hrY, hBY⟩ := exists_ball_subset_of_nonempty_interior hY_int
  let s : ℝ := min rX rY / baseRadius d
  have hs : 0 < s := div_pos (lt_min hrX hrY) (baseRadius_pos d)
  have hsBX : Metric.closedBall cX (s * baseRadius d) ⊆ X :=
    (Metric.closedBall_subset_closedBall (by
      rw [div_mul_cancel₀ _ (baseRadius_pos d).ne']; exact min_le_left _ _)).trans hBX
  have hsBY : Metric.closedBall cY (s * baseRadius d) ⊆ Y :=
    (Metric.closedBall_subset_closedBall (by
      rw [div_mul_cancel₀ _ (baseRadius_pos d).ne']; exact min_le_right _ _)).trans hBY
  let M₀ : ℝ := (normConst θ)⁻¹ * (4 / θ) * 2 ^ (d - 1)
  let M : ℝ := M₀ * s ^ (-((d : ℝ) - 1 + θ))
  let ρ : Measure (Euc d) := (baseRho hd θ).map (affineMap cX s)
  let μ₀ : Measure (Euc d) := (baseMuZero hd θ).map (affineMap cY s)
  let μ : ℕ → Measure (Euc d) := fun n ↦ (baseMuPert hd θ n).map (affineMap cY s)
  have hρ_base := isSupportedProbOn_baseRho hd hθ
  have hρ_reg_base := isUpperAhlforsMeasure_baseRho hd hθ hθ1
  have hμ₀_base := isSupportedProbOn_baseMuZero hd hθ
  have hμ_base : ∀ n, IsSupportedProbOn (Metric.closedBall 0 (baseRadius d)) (baseMuPert hd θ n) :=
    isSupportedProbOn_baseMuPert hd hθ
  have hρ_supp : IsSupportedProbOn X ρ := isSupportedProbOn_map_affine hs hsBX hρ_base
  have hρ_reg : IsUpperAhlforsMeasure M θ ρ := isUpperAhlforsMeasure_map_affine hs hρ_reg_base
  have hμ₀_supp : IsSupportedProbOn Y μ₀ := isSupportedProbOn_map_affine hs hsBY hμ₀_base
  have hμ_supp : ∀ n, IsSupportedProbOn Y (μ n) := fun n ↦
    isSupportedProbOn_map_affine hs hsBY (hμ_base n)
  refine ⟨M, ρ, μ₀, μ, hρ_reg.M_pos, hρ_supp, hρ_reg, hμ₀_supp, hμ_supp, fun q hq r hr α hα ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hα0 : 0 < α := (planExp_pos hq0 hr hθ).trans hα
  have _ := hρ_base.isProbabilityMeasure
  have _ := hμ₀_base.isProbabilityMeasure
  have hopt₀_base := isQuadraticOptimalPlan_graphPlan_baseMapZero hd hθ
  have hopt₀_aff := (isQuadraticOptimalPlan_map_affine_iff cX cY hs
    (hρ_base.hasFiniteMoment Metric.isBounded_closedBall 2)
    (hμ₀_base.hasFiniteMoment Metric.isBounded_closedBall 2)).mpr hopt₀_base
  have hopt₀ : optimalPlan ρ μ₀ =
      (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)).map
        (Prod.map (affineMap cX s) (affineMap cY s)) :=
    ((isQuadraticOptimalPlan_iff_eq_optimalPlan hρ_reg (one_le_two.trans hd)
      (hμ₀_supp.hasFiniteMoment hY_cpt.isBounded 2)).mp hopt₀_aff).symm
  have hopt_n : ∀ n, optimalPlan ρ (μ n) =
      (TauCeti.graphPlan (baseMapPert hd n) (baseRho hd θ)).map
        (Prod.map (affineMap cX s) (affineMap cY s)) := fun n ↦ by
    have _ := (hμ_base n).isProbabilityMeasure
    have hopt_aff := (isQuadraticOptimalPlan_map_affine_iff cX cY hs
      (hρ_base.hasFiniteMoment Metric.isBounded_closedBall 2)
      ((hμ_base n).hasFiniteMoment Metric.isBounded_closedBall 2)).mpr
      (isQuadraticOptimalPlan_graphPlan_baseMapPert hd hθ n)
    exact ((isQuadraticOptimalPlan_iff_eq_optimalPlan hρ_reg (one_le_two.trans hd)
      ((hμ_supp n).hasFiniteMoment hY_cpt.isBounded 2)).mp hopt_aff).symm
  have hplan_lb : ∀ n, 2 * s * aSeq n * sigmaSeq θ n ^ (1 / q) ≤
      planW q (optimalPlan ρ μ₀) (optimalPlan ρ (μ n)) := fun n ↦ by
    rw [hopt₀, hopt_n n, planW_map_affine hq cX cY hs]
    nlinarith [planW_baseMapPert_ge hd hθ n hq]
  have hmarg_ub : ∀ n,
      marginalW r μ₀ (μ n) ≤
        s * (if r = ⊤ then hSeq n else (2 * sigmaSeq θ n) ^ (1 / r.toReal) * hSeq n) :=
    fun n ↦ by
      rw [marginalW_map_affine r cY hs]
      exact mul_le_mul_of_nonneg_left (marginalW_baseMuZero_baseMuPert_le hd hθ n hr) hs.le
  have hmarg_pos : ∀ n, 0 < marginalW r μ₀ (μ n) := fun n ↦ by
    rw [marginalW_map_affine r cY hs]
    exact mul_pos hs (marginalW_baseMuZero_baseMuPert_pos hd hθ n hr)
  have htend := tendsto_limsup_ratio_stability hq hθ hr hs two_pos hα
  have hle : (fun n : ℕ ↦ ((2 * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
      ((s * (if r = ⊤ then hSeq n else (2 * sigmaSeq θ n) ^ (1 / r.toReal) * hSeq n)) ^ α) :
        ℝ) : EReal)) ≤ᶠ[atTop]
      fun n ↦ ((planW q (optimalPlan ρ μ₀) (optimalPlan ρ (μ n)) /
        marginalW r μ₀ (μ n) ^ α : ℝ) : EReal) := by
    refine Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_
    have hnum_nn : 0 ≤ 2 * s * aSeq n * sigmaSeq θ n ^ (1 / q) := by
      have ha := aSeq_pos n; have hsig := sigmaSeq_pos hθ n; positivity
    refine div_le_div₀ (planW_nonneg _ _ _) (hplan_lb n)
      (Real.rpow_pos_of_pos (hmarg_pos n) α)
      (Real.rpow_le_rpow (hmarg_pos n).le (hmarg_ub n) hα0.le)
  have hlim_top := (htend.limsup_eq).symm.trans_le
    (Filter.limsup_le_limsup hle htend.isCoboundedUnder_le
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
  exact top_unique hlim_top

private lemma coupling_integral_norm_sub_sq_eq {d : ℕ} {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = (∫ x, ‖x‖ ^ 2 ∂ρ + ∫ y, ‖y‖ ^ 2 ∂μ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have _ := hγ.isProbabilityMeasure; have hsupp := hρ.prod_of_isCoupling hγ hμ
  let B := setRadius X ^ 2 + setRadius Y ^ 2 + 2 * setRadius X * setRadius Y + 1
  have hint : ∀ {f : Euc d × Euc d → ℝ}, Continuous f → (∀ z ∈ X ×ˢ Y, |f z| ≤ B) →
      Integrable f γ := fun hf hbd ↦
    Integrable.of_bound hf.aestronglyMeasurable B (hsupp.ae_mem.mono hbd)
  have _ := setRadius_nonneg X; have _ := setRadius_nonneg Y
  have h1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) γ :=
    hint (by fun_prop) fun z ⟨hx, _⟩ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have := norm_le_setRadius hX hx; nlinarith [norm_nonneg z.1]
  have h2 : Integrable (fun z : Euc d × Euc d ↦ ‖z.2‖ ^ 2) γ :=
    hint (by fun_prop) fun z ⟨_, hy⟩ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have := norm_le_setRadius hY hy; nlinarith [norm_nonneg z.2]
  have h3 : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1, z.2⟫) γ :=
    hint (by fun_prop) fun z ⟨hx, hy⟩ ↦ by
      have := abs_real_inner_le_norm z.1 z.2; have := norm_le_setRadius hX hx
      have := norm_le_setRadius hY hy; rw [abs_mul, abs_of_pos zero_lt_two]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have h0 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (∫ z, ‖z.1‖ ^ 2 ∂γ + ∫ z, ‖z.2‖ ^ 2 ∂γ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
    have hs := integral_sub (h1.add h2) h3; have ha := integral_add h1 h2
    have hm := integral_const_mul (2 : ℝ) (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) (μ := γ)
    dsimp only [Pi.add_apply] at hs ha
    rw [show (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) =
        fun z ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ from
      funext fun z ↦ by rw [norm_sub_sq_real]; ring]; linarith
  rwa [hγ.integral_comp_fst (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ‖x‖ ^ 2) ρ),
    hγ.integral_comp_snd (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ‖x‖ ^ 2) μ)] at h0

private lemma integral_inner_optimalPlan_ge {d : ℕ} {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ) :
    ∫ z, ⟪z.1, z.2⟫ ∂γ ≤ ∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ) := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hρ2 := hρ.hasFiniteMoment hX 2; have hμ2 := hμ.hasFiniteMoment hY 2
  have hopt := (isQuadraticOptimalPlan_iff_forall_integral_le hρ2 hμ2).mp
    (isQuadraticOptimalPlan_optimalPlan ρ μ)
  have hle := hopt.2 γ hγ
  rw [coupling_integral_norm_sub_sq_eq hX hY hρ hμ hopt.1,
    coupling_integral_norm_sub_sq_eq hX hY hρ hμ hγ] at hle
  linarith

/-- Non-existence of any uniform plan-stability exponent strictly larger than `planExp q r θ`. -/
theorem not_exists_better_exponent_stability {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hY_int : (interior Y).Nonempty) {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : planExp q r θ < α) :
    ¬ ∀ (M : ℝ), 0 < M → ∃ C : ℝ,
      ∀ (ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))),
        IsSupportedProbOn X ρ → IsUpperAhlforsMeasure M θ ρ →
        IsSupportedProbOn Y μ₀ → IsSupportedProbOn Y μ₁ →
        planW q (optimalPlan ρ μ₀) (optimalPlan ρ μ₁) ≤ C * marginalW r μ₀ μ₁ ^ α := by
  intro hall
  obtain ⟨M, ρ, μ₀, μ, hM, hρ_supp, hρ_reg, hμ₀, hμ, hlim⟩ :=
    exists_sharpness_stability hd hθ hθ1 hX_cpt hX_conv hX_int hY_cpt hY_conv hY_int
  obtain ⟨C, hC⟩ := hall M hM
  obtain ⟨n, hn⟩ := exists_nat_gt_of_limsup_coe_eq_top (hlim q hq r hr α hα) (max C 0)
  have hbd := hC ρ μ₀ (μ n) hρ_supp hρ_reg hμ₀ (hμ n)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hα0 : 0 < α := (planExp_pos hq0 hr hθ).trans hα
  have hnonneg : 0 ≤ marginalW r μ₀ (μ n) ^ α := Real.rpow_nonneg (marginalW_nonneg _ _ _) _
  rcases hnonneg.lt_or_eq with hpos | hzero
  · exact hn.not_ge (((div_le_iff₀ hpos).mpr hbd).trans (le_max_left C 0))
  · change max C 0 < planW q (optimalPlan ρ μ₀) (optimalPlan ρ (μ n)) /
      marginalW r μ₀ (μ n) ^ α at hn
    rw [← hzero, div_zero] at hn
    exact hn.not_ge (le_max_right C 0)

/-- Map-stability sharpness corollary (`body.tex:1019, 1034`): $\limsup_{n\to\infty}
\|T_{\rho \to \mu_0} - T_{\rho \to \mu_n}\|_{L^q(\rho)} / W_r(\mu_0, \mu_n)^\alpha = \infty$
whenever $\alpha > \nu(q, r, \theta)$. -/
theorem limsup_lq_optimalMap_div_marginalW_eq_top {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hY_int : (interior Y).Nonempty) :
    ∃ (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))),
      0 < M ∧ IsSupportedProbOn X ρ ∧ IsUpperAhlforsMeasure M θ ρ ∧
      IsSupportedProbOn Y μ₀ ∧ (∀ n : ℕ, IsSupportedProbOn Y (μ n)) ∧
      (∀ q : ℝ, 1 ≤ q → ∀ r : ℝ≥0∞, 1 ≤ r → ∀ α : ℝ, planExp q r θ < α →
        Filter.limsup (fun n : ℕ ↦
          ((((∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ (μ n) x‖ ^ q ∂ρ) ^ (1 / q)) /
            marginalW r μ₀ (μ n) ^ α : ℝ) : EReal)) Filter.atTop = ⊤) := by
  obtain ⟨M, ρ, μ₀, μ, hM, hρ_supp, hρ_reg, hμ₀, hμ, hlim⟩ :=
    exists_sharpness_stability hd hθ hθ1 hX_cpt hX_conv hX_int hY_cpt hY_conv hY_int
  refine ⟨M, ρ, μ₀, μ, hM, hρ_supp, hρ_reg, hμ₀, hμ, fun q hq r hr α hα ↦ ?_⟩
  have hle : (fun n : ℕ ↦ ((planW q (optimalPlan ρ μ₀) (optimalPlan ρ (μ n)) /
      marginalW r μ₀ (μ n) ^ α : ℝ) : EReal)) ≤ᶠ[atTop]
      fun n ↦ ((((∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ (μ n) x‖ ^ q ∂ρ) ^ (1 / q)) /
        marginalW r μ₀ (μ n) ^ α : ℝ) : EReal) := by
    refine Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_
    exact div_le_div_of_nonneg_right
      (planW_optimalPlan_le_lq_optimalMap hd hq hX_cpt hY_cpt hρ_supp hρ_reg hμ₀ (hμ n))
      (Real.rpow_nonneg (marginalW_nonneg _ _ _) _)
  have htop := (hlim q hq r hr α hα).symm.trans_le
    (Filter.limsup_le_limsup hle
      (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
  exact top_unique htop

/-- Non-existence of any uniform map-stability exponent strictly larger than `planExp q r θ`. -/
theorem not_exists_better_exponent_mapStability {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hY_int : (interior Y).Nonempty) {q : ℝ} (hq : 1 ≤ q)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : planExp q r θ < α) :
    ¬ ∀ (M : ℝ), 0 < M → ∃ C : ℝ,
      ∀ (ρ μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))),
        IsSupportedProbOn X ρ → IsUpperAhlforsMeasure M θ ρ →
        IsSupportedProbOn Y μ₀ → IsSupportedProbOn Y μ₁ →
        (∫ x, ‖optimalMap ρ μ₀ x - optimalMap ρ μ₁ x‖ ^ q ∂ρ) ^ (1 / q) ≤
          C * marginalW r μ₀ μ₁ ^ α := by
  intro hall
  refine not_exists_better_exponent_stability hd hθ hθ1 hX_cpt hX_conv hX_int hY_cpt hY_conv
    hY_int hq hr hα fun M hM ↦ ?_
  obtain ⟨C, hC⟩ := hall M hM
  exact ⟨C, fun ρ μ₀ μ₁ hρ_supp hρ_reg hμ₀ hμ₁ ↦
    (planW_optimalPlan_le_lq_optimalMap hd hq hX_cpt hY_cpt hρ_supp hρ_reg hμ₀ hμ₁).trans
      (hC ρ μ₀ μ₁ hρ_supp hρ_reg hμ₀ hμ₁)⟩

/-- **Proposition 5.3 (`\label{prop: sharp exponent coercivity}`, `body.tex:1296-1308`).** -/
theorem exists_sharpness_coercivity {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (_hX_cpt : IsCompact X) (_hX_conv : Convex ℝ X)
    (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y) (_hY_conv : Convex ℝ Y)
    (hY_int : (interior Y).Nonempty) :
    ∃ (M : ℝ) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
      (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (γ : ℕ → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      0 < M ∧ IsSupportedProbOn X ρ ∧ IsUpperAhlforsMeasure M θ ρ ∧ IsSupportedProbOn Y μ ∧
      (∀ n : ℕ, TauCeti.IsCoupling (γ n) ρ μ) ∧
      (∀ q : ℝ, 1 ≤ q → ∀ α : ℝ, θ / (q * (1 + θ)) < α →
        Filter.limsup (fun n : ℕ ↦
          ((planW q (optimalPlan ρ μ) (γ n) /
            ((∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ)) - ∫ z, ⟪z.1, z.2⟫ ∂(γ n)) ^ α : ℝ) : EReal))
          Filter.atTop = ⊤) := by
  obtain ⟨cX, rX, hrX, hBX⟩ := exists_ball_subset_of_nonempty_interior hX_int
  obtain ⟨cY, rY, hrY, hBY⟩ := exists_ball_subset_of_nonempty_interior hY_int
  let s : ℝ := min rX rY / baseRadius d
  have hs : 0 < s := div_pos (lt_min hrX hrY) (baseRadius_pos d)
  have hsBX : Metric.closedBall cX (s * baseRadius d) ⊆ X :=
    (Metric.closedBall_subset_closedBall (by
      rw [div_mul_cancel₀ _ (baseRadius_pos d).ne']; exact min_le_left _ _)).trans hBX
  have hsBY : Metric.closedBall cY (s * baseRadius d) ⊆ Y :=
    (Metric.closedBall_subset_closedBall (by
      rw [div_mul_cancel₀ _ (baseRadius_pos d).ne']; exact min_le_right _ _)).trans hBY
  let M₀ : ℝ := (normConst θ)⁻¹ * (4 / θ) * 2 ^ (d - 1)
  let M : ℝ := M₀ * s ^ (-((d : ℝ) - 1 + θ))
  let ρ : Measure (Euc d) := (baseRho hd θ).map (affineMap cX s)
  let μ : Measure (Euc d) := (baseMuZero hd θ).map (affineMap cY s)
  let γ : ℕ → Measure (Euc d × Euc d) := fun n ↦
    (TauCeti.graphPlan (baseSuboptMap hd n) (baseRho hd θ)).map
      (Prod.map (affineMap cX s) (affineMap cY s))
  have hρ_base := isSupportedProbOn_baseRho hd hθ
  have hρ_reg_base := isUpperAhlforsMeasure_baseRho hd hθ hθ1
  have hμ_base := isSupportedProbOn_baseMuZero hd hθ
  have hρ_supp : IsSupportedProbOn X ρ := isSupportedProbOn_map_affine hs hsBX hρ_base
  have hρ_reg : IsUpperAhlforsMeasure M θ ρ := isUpperAhlforsMeasure_map_affine hs hρ_reg_base
  have hμ_supp : IsSupportedProbOn Y μ := isSupportedProbOn_map_affine hs hsBY hμ_base
  have _ := hρ_base.isProbabilityMeasure
  have _ := hμ_base.isProbabilityMeasure
  have hγ_coup : ∀ n, TauCeti.IsCoupling (γ n) ρ μ := fun n ↦ by
    let e₁ := affineEquiv cX hs
    let e₂ := affineEquiv cY hs
    change TauCeti.IsCoupling
      ((TauCeti.graphPlan (baseSuboptMap hd n) (baseRho hd θ)).map (Prod.map e₁ e₂))
      ((baseRho hd θ).map e₁) ((baseMuZero hd θ).map e₂)
    exact (TauCeti.isCoupling_map_prodMap_iff e₁ e₂).mpr
      (TauCeti.isCoupling_graphPlan (hasLaw_baseSuboptMap hd hθ n))
  refine ⟨M, ρ, μ, γ, hρ_reg.M_pos, hρ_supp, hρ_reg, hμ_supp, hγ_coup, fun q hq α hα ↦ ?_⟩
  have hopt_base := isQuadraticOptimalPlan_graphPlan_baseMapZero hd hθ
  have hopt_aff := (isQuadraticOptimalPlan_map_affine_iff cX cY hs
    (hρ_base.hasFiniteMoment Metric.isBounded_closedBall 2)
    (hμ_base.hasFiniteMoment Metric.isBounded_closedBall 2)).mpr hopt_base
  have hopt : optimalPlan ρ μ =
      (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)).map
        (Prod.map (affineMap cX s) (affineMap cY s)) :=
    ((isQuadraticOptimalPlan_iff_eq_optimalPlan hρ_reg (one_le_two.trans hd)
      (hμ_supp.hasFiniteMoment hY_cpt.isBounded 2)).mp hopt_aff).symm
  let c₁ : ℝ := 4 / (normConst θ * (1 + θ) * (2 : ℝ) ^ (1 + θ))
  have hc₁ : 0 < c₁ := by have := normConst_pos hθ; positivity
  have hplan_eq : ∀ n, planW q (optimalPlan ρ μ) (γ n) = 2 * s * aSeq n * sigmaSeq θ n ^ (1 / q) :=
    fun n ↦ by
      rw [hopt, planW_map_affine hq cX cY hs, planW_baseSuboptMap_eq hd hθ n hq]
      ring
  have hdef_eq : ∀ n,
      ((∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ)) - ∫ z, ⟪z.1, z.2⟫ ∂(γ n)) =
        s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ)) := fun n ↦ by
    rw [hopt, integral_inner_sub_map_affine cX cY s hρ_base hμ_base
      (TauCeti.isCoupling_graphPlan (hasLaw_baseMapZero hd hθ))
      (TauCeti.isCoupling_graphPlan (hasLaw_baseSuboptMap hd hθ n)),
      inner_deficit_baseSuboptMap hd hθ n]
  have htend := tendsto_limsup_ratio_coercivity hq hθ hs two_pos hc₁ hα
  have heq_fun : (fun n : ℕ ↦ ((planW q (optimalPlan ρ μ) (γ n) /
      ((∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ)) - ∫ z, ⟪z.1, z.2⟫ ∂(γ n)) ^ α : ℝ) : EReal)) =
      fun n ↦ ((2 * s * aSeq n * sigmaSeq θ n ^ (1 / q) /
        ((s ^ 2 * (c₁ * aSeq n ^ 2 * hSeq n ^ (1 + θ))) ^ α) : ℝ) : EReal) := by
    ext n; rw [hplan_eq n, hdef_eq n]
  rw [heq_fun]
  exact htend.limsup_eq

/-- Non-existence of any uniform plan-coercivity exponent strictly larger than
$\theta / (q(1 + \theta))$. -/
theorem not_exists_better_exponent_coercivity {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX_cpt : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty) (hY_cpt : IsCompact Y)
    (hY_conv : Convex ℝ Y) (hY_int : (interior Y).Nonempty) {q : ℝ} (hq : 1 ≤ q)
    {α : ℝ} (hα : θ / (q * (1 + θ)) < α) :
    ¬ ∀ (M : ℝ), 0 < M → ∃ C : ℝ,
      ∀ (ρ μ : Measure (EuclideanSpace ℝ (Fin d))),
        IsSupportedProbOn X ρ → IsUpperAhlforsMeasure M θ ρ → IsSupportedProbOn Y μ →
        ∀ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
          TauCeti.IsCoupling γ ρ μ →
          planW q (optimalPlan ρ μ) γ ≤
            C * |(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ)) - ∫ z, ⟪z.1, z.2⟫ ∂γ| ^ α := by
  intro hall
  obtain ⟨M, ρ, μ, γ, hM, hρ_supp, hρ_reg, hμ_supp, hγ_coup, hlim⟩ :=
    exists_sharpness_coercivity hd hθ hθ1 hX_cpt hX_conv hX_int hY_cpt hY_conv hY_int
  obtain ⟨C, hC⟩ := hall M hM
  obtain ⟨n, hn⟩ := exists_nat_gt_of_limsup_coe_eq_top (hlim q hq α hα) (max C 0)
  have hbd := hC ρ μ hρ_supp hρ_reg hμ_supp (γ n) (hγ_coup n)
  let Δ : ℝ := (∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ μ)) - ∫ z, ⟪z.1, z.2⟫ ∂(γ n)
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr
    (integral_inner_optimalPlan_ge hX_cpt.isBounded hY_cpt.isBounded hρ_supp hμ_supp (hγ_coup n))
  rw [abs_of_nonneg hΔ_nn] at hbd
  rcases hΔ_nn.lt_or_eq with hpos | hzero
  · exact hn.not_ge (((div_le_iff₀ (Real.rpow_pos_of_pos hpos α)).mpr hbd).trans (le_max_left C 0))
  · change max C 0 < planW q (optimalPlan ρ μ) (γ n) / Δ ^ α at hn
    have hα0 : 0 < α := (by positivity [hθ] : 0 < θ / (q * (1 + θ))).trans hα
    rw [← hzero, Real.zero_rpow hα0.ne', div_zero] at hn
    exact hn.not_ge (le_max_right C 0)

end Papers.arxiv_2609_35574
