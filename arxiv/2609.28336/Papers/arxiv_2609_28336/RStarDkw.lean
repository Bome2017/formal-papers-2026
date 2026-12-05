module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitzExt
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# One-Sided DKWMR Inequalities Directly on `RStar`

This module adapts the finite-sample Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve (DKWMR)
inequalities from `PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz` to probability
measures `Q : Measure RStar` by mapping `RStar` continuously into `ℝ` via `arctan` (sending
`star` above `π / 2`):

- `measurable_rStar_iff`: measurability of functions out of `RStar` reduces to composition with
  `RStar.ofReal`.
- `dkw_rStar_one_sided_cdf`: one-sided DKWMR bounds `exp (-2 n ε^2)` for `empCdf z t` vs
  `Q.real (RStar.ofReal '' Set.Iic t)`.
- `dkw_rStar_one_sided_surv`: one-sided DKWMR bounds `exp (-2 n ε^2)` for `empSurv z t` vs
  `Q.real (RStar.ofReal '' Set.Ioi t)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section Helpers

lemma measurable_rStar_iff {β : Type*} [MeasurableSpace β] {f : RStar → β} :
    Measurable f ↔ Measurable (fun x : ℝ ↦ f (RStar.ofReal x)) := by
  refine ⟨fun hf ↦ hf.comp RStar.measurable_ofReal, fun hcomp s hs ↦ ?_⟩
  rw [RStar.measurableSet_iff]
  exact hcomp hs

lemma measureReal_ofReal_Iic_add_Ioi (M : Measure RStar) [IsProbabilityMeasure M] (t : ℝ) :
    M.real (RStar.ofReal '' Set.Iic t) + M.real (RStar.ofReal '' Set.Ioi t) =
      M.real (RStar.ofReal '' Set.univ) := by
  have hdisj : Disjoint (RStar.ofReal '' Set.Iic t) (RStar.ofReal '' Set.Ioi t) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
    have hxy := RStar.ofReal_injective heq
    rw [Set.mem_Iic] at hx
    rw [Set.mem_Ioi] at hy
    linarith
  have hunion :
      RStar.ofReal '' Set.Iic t ∪ RStar.ofReal '' Set.Ioi t = RStar.ofReal '' Set.univ := by
    rw [← Set.image_union, Set.Iic_union_Ioi]
  rw [← measureReal_union hdisj
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioi), hunion]

end Helpers

section RStarDkw

private def toArctan : RStar → ℝ
  | RStar.ofReal x => Real.arctan x
  | RStar.star => Real.pi

private def toNegArctan : RStar → ℝ
  | RStar.ofReal x => -Real.arctan x
  | RStar.star => Real.pi

private lemma measurable_toArctan : Measurable toArctan := by
  rw [measurable_rStar_iff]; exact Real.continuous_arctan.measurable

private lemma measurable_toNegArctan : Measurable toNegArctan := by
  rw [measurable_rStar_iff]; exact Real.continuous_arctan.neg.measurable

private lemma toArctan_le_arctan_iff (z : RStar) (t : ℝ) :
    toArctan z ≤ Real.arctan t ↔ z.isReal = true ∧ z.toReal ≤ t := by
  cases z with
  | ofReal x =>
    simp only [toArctan, RStar.isReal_ofReal, RStar.toReal_ofReal, true_and]
    exact Real.arctan_le_arctan_iff
  | star =>
    simp only [toArctan, RStar.isReal_star, false_and, iff_false, not_le, Bool.false_eq_true]
    linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]

private lemma toNegArctan_le_neg_arctan_iff (z : RStar) (u : ℝ) :
    toNegArctan z ≤ -Real.arctan u ↔ z.isReal = true ∧ u ≤ z.toReal := by
  cases z with
  | ofReal x =>
    simp only [toNegArctan, RStar.isReal_ofReal, RStar.toReal_ofReal, true_and, neg_le_neg_iff]
    exact Real.arctan_le_arctan_iff
  | star =>
    simp only [toNegArctan, RStar.isReal_star, false_and, iff_false, not_le, Bool.false_eq_true]
    linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_pos]

private lemma sSup_range_eq_sSup_rat_of_rc {f : ℝ → ℝ}
    (hrc : ∀ t : ℝ, ContinuousWithinAt f (Set.Ici t) t) (hbdd : BddAbove (Set.range f)) :
    sSup (Set.range f) = sSup (Set.range fun q : ℚ ↦ f q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ f q) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨q, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto ((hrc t).tendsto.comp hq_lim)
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact le_csSup hbdd ⟨q, rfl⟩

private lemma measurableSet_sSup_emp_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (ε : ℝ) :
    MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} := by
  have hbdd : ∀ x : κ → ℝ,
      BddAbove (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) := fun x ↦
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]⟩
  have heq :
      (fun x : κ → ℝ ↦ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)) =
        fun x : κ → ℝ ↦ ⨆ q : ℚ, (empiricalCdfOfFintype x q - cdf Q q) := by
    ext x
    rw [sSup_range_eq_sSup_rat_of_rc _ (hbdd x), iSup]
    intro t
    exact (continuousWithinAt_empiricalCdfOfFintype_Ici x t).sub ((cdf Q).right_continuous t)
  have hm : Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)) := by
    rw [heq]
    exact Measurable.iSup fun q : ℚ ↦
      (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const
  exact hm measurableSet_Ici

private lemma measurableSet_sSup_cdf_sub_emp {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (ε : ℝ) :
    MeasurableSet
      {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} := by
  have hbdd : ∀ x : κ → ℝ,
      BddAbove (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t) := fun x ↦
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one Q t, empiricalCdfOfFintype_nonneg x t]⟩
  have heq :
      (fun x : κ → ℝ ↦ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) =
        fun x : κ → ℝ ↦ ⨆ q : ℚ, (cdf Q q - empiricalCdfOfFintype x q) := by
    ext x
    rw [sSup_range_eq_sSup_rat_of_rc _ (hbdd x), iSup]
    intro t
    exact ((cdf Q).right_continuous t).sub (continuousWithinAt_empiricalCdfOfFintype_Ici x t)
  have hm : Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)) := by
    rw [heq]
    exact Measurable.iSup fun q : ℚ ↦
      measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))
  exact hm measurableSet_Ici

/-- One-sided DKWMR bounds directly on `Measure RStar` for `empCdf` (`1 ≤ n`, `0 ≤ ε`). -/
lemma dkw_rStar_one_sided_cdf {n : ℕ} (hn : 1 ≤ n) (Q : Measure RStar) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ Q).real
        {z | ∃ t : ℝ, ε ≤ empCdf z t - Q.real (RStar.ofReal '' Set.Iic t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin n ↦ Q).real
        {z | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Iic t) - empCdf z t} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  let Q' : Measure ℝ := Q.map toArctan
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff measurable_toArctan.aemeasurable).mpr inferInstance
  let lift : (Fin n → RStar) → (Fin n → ℝ) := fun z i ↦ toArctan (z i)
  have hlift_meas : Measurable lift :=
    measurable_pi_iff.mpr fun i ↦ measurable_toArctan.comp (measurable_pi_apply i)
  have hmap_lift : (Measure.pi fun _ : Fin n ↦ Q).map lift = Measure.pi fun _ : Fin n ↦ Q' := by
    dsimp [lift, Q']
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ Q) (f := fun _ ↦ toArctan)
      fun _ ↦ measurable_toArctan.aemeasurable
  have hemp_eq : ∀ (z : Fin n → RStar) (t : ℝ),
      empiricalCdfOfFintype (lift z) (Real.arctan t) = empCdf z t := fun z t ↦ by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin, empCdf_def, div_eq_inv_mul]
    congr 1
    have h1 : ∀ i : Fin n, (Set.Iic (Real.arctan t)).indicator (1 : ℝ → ℝ) (lift z i) =
        if (z i).isReal = true ∧ (z i).toReal ≤ t then (1 : ℝ) else 0 := fun i ↦ by
      by_cases h : (z i).isReal = true ∧ (z i).toReal ≤ t
      · simp [lift, (toArctan_le_arctan_iff (z i) t).mpr h, h]
      · simp [lift, show ¬ toArctan (z i) ≤ Real.arctan t from
          fun hle ↦ h ((toArctan_le_arctan_iff (z i) t).mp hle), h]
    simp_rw [h1, Finset.sum_boole]
  have hcdf_eq : ∀ t : ℝ, cdf Q' (Real.arctan t) = Q.real (RStar.ofReal '' Set.Iic t) :=
    fun t ↦ by
      rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_toArctan measurableSet_Iic,
        measureReal_def]
      congr 2
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, toArctan_le_arctan_iff]
      cases z <;> simp [RStar.ofReal_injective.eq_iff]
  have hbdd1 : ∀ y : Fin n → ℝ,
      BddAbove (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q' s) := fun y ↦
    ⟨1, by rintro _ ⟨s, rfl⟩; linarith [empiricalCdfOfFintype_le_one y s, cdf_nonneg Q' s]⟩
  have hbdd2 : ∀ y : Fin n → ℝ,
      BddAbove (Set.range fun s ↦ cdf Q' s - empiricalCdfOfFintype y s) := fun y ↦
    ⟨1, by rintro _ ⟨s, rfl⟩; linarith [cdf_le_one Q' s, empiricalCdfOfFintype_nonneg y s]⟩
  constructor
  · have hsub :
        {z : Fin n → RStar | ∃ t : ℝ, ε ≤ empCdf z t - Q.real (RStar.ofReal '' Set.Iic t)} ⊆
          lift ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q' s)} := by
      rintro z ⟨t, ht⟩
      change ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype (lift z) s - cdf Q' s)
      rw [← hemp_eq z t, ← hcdf_eq t] at ht
      exact ht.trans (le_csSup (hbdd1 (lift z)) ⟨Real.arctan t, rfl⟩)
    calc
      (Measure.pi fun _ : Fin n ↦ Q).real
          {z | ∃ t : ℝ, ε ≤ empCdf z t - Q.real (RStar.ofReal '' Set.Iic t)}
        ≤ (Measure.pi fun _ : Fin n ↦ Q).real (lift ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q' s)}) :=
          measureReal_mono hsub
      _ = (Measure.pi fun _ : Fin n ↦ Q').real {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q' s)} := by
          rw [measureReal_def, measureReal_def, ← hmap_lift,
            Measure.map_apply hlift_meas (measurableSet_sSup_emp_sub_cdf Q' ε)]
      _ ≤ Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * ε ^ 2) :=
          dkw_one_sided_sSup_empirical_sub_cdf Q' hε
      _ = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by simp
  · have hsub :
        {z : Fin n → RStar | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Iic t) - empCdf z t} ⊆
          lift ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ cdf Q' s - empiricalCdfOfFintype y s)} := by
      rintro z ⟨t, ht⟩
      change ε ≤ sSup (Set.range fun s ↦ cdf Q' s - empiricalCdfOfFintype (lift z) s)
      rw [← hemp_eq z t, ← hcdf_eq t] at ht
      exact ht.trans (le_csSup (hbdd2 (lift z)) ⟨Real.arctan t, rfl⟩)
    calc
      (Measure.pi fun _ : Fin n ↦ Q).real
          {z | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Iic t) - empCdf z t}
        ≤ (Measure.pi fun _ : Fin n ↦ Q).real (lift ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ cdf Q' s - empiricalCdfOfFintype y s)}) :=
          measureReal_mono hsub
      _ = (Measure.pi fun _ : Fin n ↦ Q').real {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ cdf Q' s - empiricalCdfOfFintype y s)} := by
          rw [measureReal_def, measureReal_def, ← hmap_lift,
            Measure.map_apply hlift_meas (measurableSet_sSup_cdf_sub_emp Q' ε)]
      _ ≤ Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * ε ^ 2) :=
          dkw_one_sided_sSup_cdf_sub_empirical Q' hε
      _ = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by simp

/-- One-sided DKWMR bounds directly on `Measure RStar` for `empSurv` (`1 ≤ n`, `0 ≤ ε`). -/
lemma dkw_rStar_one_sided_surv {n : ℕ} (hn : 1 ≤ n) (Q : Measure RStar) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ Q).real
        {z | ∃ t : ℝ, ε ≤ empSurv z t - Q.real (RStar.ofReal '' Set.Ioi t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin n ↦ Q).real
        {z | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Ioi t) - empSurv z t} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  let Q'' : Measure ℝ := Q.map toNegArctan
  have : IsProbabilityMeasure Q'' :=
    (Measure.isProbabilityMeasure_map_iff measurable_toNegArctan.aemeasurable).mpr inferInstance
  let liftNeg : (Fin n → RStar) → (Fin n → ℝ) := fun z i ↦ toNegArctan (z i)
  have hlift_meas : Measurable liftNeg :=
    measurable_pi_iff.mpr fun i ↦ measurable_toNegArctan.comp (measurable_pi_apply i)
  have hmap_lift :
      (Measure.pi fun _ : Fin n ↦ Q).map liftNeg = Measure.pi fun _ : Fin n ↦ Q'' := by
    dsimp [liftNeg, Q'']
    exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ Q) (f := fun _ ↦ toNegArctan)
      fun _ ↦ measurable_toNegArctan.aemeasurable
  let empIci : (Fin n → RStar) → ℝ → ℝ := fun z u ↦
    ((Finset.univ.filter fun i : Fin n ↦ (z i).isReal = true ∧ u ≤ (z i).toReal).card : ℝ) / n
  have hemp_eq : ∀ (z : Fin n → RStar) (u : ℝ),
      empiricalCdfOfFintype (liftNeg z) (-Real.arctan u) = empIci z u := fun z u ↦ by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    dsimp [empIci]
    rw [div_eq_inv_mul]
    congr 1
    have h1 : ∀ i : Fin n, (Set.Iic (-Real.arctan u)).indicator (1 : ℝ → ℝ) (liftNeg z i) =
        if (z i).isReal = true ∧ u ≤ (z i).toReal then (1 : ℝ) else 0 := fun i ↦ by
      by_cases h : (z i).isReal = true ∧ u ≤ (z i).toReal
      · simp [liftNeg, (toNegArctan_le_neg_arctan_iff (z i) u).mpr h, h]
      · simp [liftNeg, show ¬ toNegArctan (z i) ≤ -Real.arctan u from
          fun hle ↦ h ((toNegArctan_le_neg_arctan_iff (z i) u).mp hle), h]
    simp_rw [h1, Finset.sum_boole]
  have hcdf_eq : ∀ u : ℝ,
      cdf Q'' (-Real.arctan u) = Q.real (RStar.ofReal '' Set.Ici u) := fun u ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_toNegArctan measurableSet_Iic,
      measureReal_def]
    congr 2
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, toNegArctan_le_neg_arctan_iff]
    cases z <;> simp [RStar.ofReal_injective.eq_iff]
  have hbdd1 : ∀ y : Fin n → ℝ,
      BddAbove (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q'' s) := fun y ↦
    ⟨1, by rintro _ ⟨s, rfl⟩; linarith [empiricalCdfOfFintype_le_one y s, cdf_nonneg Q'' s]⟩
  have hbdd2 : ∀ y : Fin n → ℝ,
      BddAbove (Set.range fun s ↦ cdf Q'' s - empiricalCdfOfFintype y s) := fun y ↦
    ⟨1, by rintro _ ⟨s, rfl⟩; linarith [cdf_le_one Q'' s, empiricalCdfOfFintype_nonneg y s]⟩
  have hempIci_le_surv : ∀ (z : Fin n → RStar) {t u : ℝ}, t < u → empIci z u ≤ empSurv z t := by
    intro z t u htu
    dsimp [empIci]
    rw [empSurv_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, htu.trans_le hi.2⟩
  have hemp_surv_eq : ∀ (z : Fin n → RStar) (t : ℝ),
      ∃ u : ℝ, t < u ∧ empSurv z t = empIci z u := fun z t ↦ by
    let Sgt := Finset.univ.filter fun i : Fin n ↦ (z i).isReal = true ∧ t < (z i).toReal
    by_cases hgt : Sgt.Nonempty
    · let m := Sgt.inf' hgt fun i ↦ (z i).toReal
      have hm_gt : t < m := (Finset.lt_inf'_iff hgt).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2.2
      refine ⟨(t + m) / 2, by linarith, ?_⟩
      dsimp [empIci]
      rw [empSurv_def]
      refine congrArg (fun x : ℝ ↦ x / n) (congrArg Nat.cast (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hir, hti⟩
        have hm_le : m ≤ (z i).toReal :=
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, hti⟩)
        exact ⟨hir, by linarith⟩
      · rintro ⟨hir, hui⟩; exact ⟨hir, by linarith⟩
    · refine ⟨t + 1, by linarith, ?_⟩
      dsimp [empIci]
      rw [empSurv_def]
      refine congrArg (fun x : ℝ ↦ x / n) (congrArg Nat.cast (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hir, hti⟩
        exact (hgt ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, hti⟩⟩).elim
      · rintro ⟨hir, hui⟩
        exact (hgt ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, by linarith⟩⟩).elim
  constructor
  · have hsub :
        {z : Fin n → RStar | ∃ t : ℝ, ε ≤ empSurv z t - Q.real (RStar.ofReal '' Set.Ioi t)} ⊆
          liftNeg ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q'' s)} := by
      rintro z ⟨t, ht⟩
      obtain ⟨u, htu, heq⟩ := hemp_surv_eq z t
      have hQ_le : Q.real (RStar.ofReal '' Set.Ici u) ≤ Q.real (RStar.ofReal '' Set.Ioi t) :=
        measureReal_mono (Set.image_mono (Set.Ici_subset_Ioi.mpr htu))
      change ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype (liftNeg z) s - cdf Q'' s)
      have hpt :
          ε ≤ empiricalCdfOfFintype (liftNeg z) (-Real.arctan u) - cdf Q'' (-Real.arctan u) := by
        rw [hemp_eq, hcdf_eq, ← heq]; linarith
      exact hpt.trans (le_csSup (hbdd1 (liftNeg z)) ⟨-Real.arctan u, rfl⟩)
    calc
      (Measure.pi fun _ : Fin n ↦ Q).real
          {z | ∃ t : ℝ, ε ≤ empSurv z t - Q.real (RStar.ofReal '' Set.Ioi t)}
        ≤ (Measure.pi fun _ : Fin n ↦ Q).real (liftNeg ⁻¹' {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q'' s)}) :=
          measureReal_mono hsub
      _ = (Measure.pi fun _ : Fin n ↦ Q'').real {y : Fin n → ℝ |
            ε ≤ sSup (Set.range fun s ↦ empiricalCdfOfFintype y s - cdf Q'' s)} := by
          rw [measureReal_def, measureReal_def, ← hmap_lift,
            Measure.map_apply hlift_meas (measurableSet_sSup_emp_sub_cdf Q'' ε)]
      _ ≤ Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * ε ^ 2) :=
          dkw_one_sided_sSup_empirical_sub_cdf Q'' hε
      _ = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by simp
  · rcases eq_or_lt_of_le hε with rfl | hε0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · let δ : ℕ → ℝ := fun k ↦ ε * (1 - 1 / ((k : ℝ) + 2))
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
        have : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        exact mul_pos hε0 this
      have hδ_lt : ∀ k, δ k < ε := fun k ↦ by
        have : 1 - 1 / ((k : ℝ) + 2) < 1 := by rw [sub_lt_self_iff]; positivity
        exact mul_lt_of_lt_one_right hε0 this
      have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-2 * (n : ℝ) * (δ k) ^ 2))
          atTop (𝓝 (Real.exp (-2 * (n : ℝ) * ε ^ 2))) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hδ_lim : Tendsto δ atTop (𝓝 ε) := by
          have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
          simpa [δ] using (tendsto_const_nhds (x := ε)).mul h1
        exact Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := -2 * (n : ℝ))).mul (hδ_lim.pow 2))
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
      have hsub :
          {z : Fin n → RStar | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Ioi t) - empSurv z t} ⊆
            liftNeg ⁻¹' {y : Fin n → ℝ |
              δ k ≤ sSup (Set.range fun s ↦ cdf Q'' s - empiricalCdfOfFintype y s)} := by
        rintro z ⟨t, ht⟩
        let u : ℕ → ℝ := fun m ↦ t + 1 / ((m : ℝ) + 1)
        have hunion :
            (RStar.ofReal '' Set.Ioi t) = ⋃ m : ℕ, RStar.ofReal '' Set.Ici (u m) := by
          rw [← Set.image_iUnion]
          congr 1
          ext x
          simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici, u]
          constructor
          · intro hx
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
            exact ⟨m, by linarith⟩
          · rintro ⟨m, hm⟩
            have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
        have hmono : Monotone fun m : ℕ ↦ RStar.ofReal '' Set.Ici (u m) := by
          intro a b hab
          refine Set.image_mono (Set.Ici_subset_Ici.mpr ?_)
          have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
          linarith
        have htend_meas : Tendsto (fun m : ℕ ↦ Q (RStar.ofReal '' Set.Ici (u m))) atTop
            (𝓝 (Q (RStar.ofReal '' Set.Ioi t))) := by
          rw [hunion]
          exact tendsto_measure_iUnion_atTop hmono
        have htend_real : Tendsto (fun m : ℕ ↦ Q.real (RStar.ofReal '' Set.Ici (u m))) atTop
            (𝓝 (Q.real (RStar.ofReal '' Set.Ioi t))) :=
          (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp htend_meas
        have hev : ∀ᶠ m in atTop, δ k - ε + Q.real (RStar.ofReal '' Set.Ioi t) <
            Q.real (RStar.ofReal '' Set.Ici (u m)) :=
          htend_real.eventually (Ioi_mem_nhds (by linarith [hδ_lt k]))
        obtain ⟨m, hm⟩ := hev.exists
        have htu : t < u m := by
          dsimp [u]
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        have hpt : δ k ≤ cdf Q'' (-Real.arctan (u m)) -
            empiricalCdfOfFintype (liftNeg z) (-Real.arctan (u m)) := by
          rw [hcdf_eq, hemp_eq]
          linarith [hempIci_le_surv z htu]
        change δ k ≤ sSup (Set.range fun s ↦ cdf Q'' s - empiricalCdfOfFintype (liftNeg z) s)
        exact hpt.trans (le_csSup (hbdd2 (liftNeg z)) ⟨-Real.arctan (u m), rfl⟩)
      calc
        (Measure.pi fun _ : Fin n ↦ Q).real
            {z | ∃ t : ℝ, ε ≤ Q.real (RStar.ofReal '' Set.Ioi t) - empSurv z t}
          ≤ (Measure.pi fun _ : Fin n ↦ Q).real (liftNeg ⁻¹' {y : Fin n → ℝ |
              δ k ≤ sSup (Set.range fun s ↦ cdf Q'' s - empiricalCdfOfFintype y s)}) :=
            measureReal_mono hsub
        _ = (Measure.pi fun _ : Fin n ↦ Q'').real {y : Fin n → ℝ |
              δ k ≤ sSup (Set.range fun s ↦ cdf Q'' s - empiricalCdfOfFintype y s)} := by
            rw [measureReal_def, measureReal_def, ← hmap_lift,
              Measure.map_apply hlift_meas (measurableSet_sSup_cdf_sub_emp Q'' (δ k))]
        _ ≤ Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * (δ k) ^ 2) :=
            dkw_one_sided_sSup_cdf_sub_empirical Q'' (hδ_pos k).le
        _ = Real.exp (-2 * (n : ℝ) * (δ k) ^ 2) := by simp

end RStarDkw

end Papers.arxiv_2609_28336
