module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ansari, "Couplings with prescribed
   maxima: A short proof of the quasi-copula characterization", arXiv:2610.30642,
   https://arxiv.org/abs/2610.30642. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.ExtremeValue.TailEquivalence

import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation

/-!
# Randomized Quantile Coupling and Distributional Transform on the Real Line

This module formalizes Rüschendorf's randomized distributional transform on general real
cumulative distribution functions (`ProbabilityTheory.IsCdf`) and establishes the randomized
quantile coupling lemma (Section 6, Lemma 5 of Jonathan Ansari, *Couplings with prescribed maxima:
A short proof of the quasi-copula characterization*, `arXiv:2610.30642`).

## Main declarations

* `Papers.arxiv_2610_30642.realDistributionalTransform`: the randomized distributional transform
  `W(y, v) = B(y-) + v * (B(y) - B(y-))` for a real distribution function `B`.
* `Papers.arxiv_2610_30642.map_genInvCdf_of_map_eq_unitUniformMeasure`: inverse-transform sampling
  showing that `genInvCdf A U` has distribution `A` whenever `U` is uniform on `(0, 1)`.
* `Papers.arxiv_2610_30642.randomized_quantile_coupling`: Lemma 5,
  showing that for `Y ~ B` and `V` independent uniform on `(0, 1)`, the randomized distributional
  transform `W = B(Y-) + V (B(Y) - B(Y-))` is uniform on `(0, 1)` and satisfies `B⁻¹(W) = Y`
  almost surely.

## Source correspondence

* Section 6, Lemma 5 in `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.realDistributionalTransform`,
  `Papers.arxiv_2610_30642.randomized_quantile_coupling`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_30642

/-- Rüschendorf's randomized distributional transform of a real cumulative distribution function
`B`: `realDistributionalTransform B y v = B(y-) + v * (B(y) - B(y-))`. -/
def realDistributionalTransform (B : ℝ → ℝ) (y v : ℝ) : ℝ :=
  cdfLeftLim B y + v * (B y - cdfLeftLim B y)

/-- Definitional unfolding of `realDistributionalTransform`. -/
theorem realDistributionalTransform_def (B : ℝ → ℝ) (y v : ℝ) :
    realDistributionalTransform B y v = cdfLeftLim B y + v * (B y - cdfLeftLim B y) := (rfl)

/-- For any CDF `B` and `v ∈ [0, 1]`, `realDistributionalTransform B y v ∈ [0, 1]`. -/
theorem realDistributionalTransform_mem_Icc {B : ℝ → ℝ} (hB : IsCdf B) (y : ℝ)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    realDistributionalTransform B y v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [realDistributionalTransform_def]
  have hle := hB.cdfLeftLim_le_self y
  exact ⟨by nlinarith [hB.cdfLeftLim_nonneg y, hv.1], by nlinarith [hB.le_one y, hv.2]⟩

/-- For any CDF `B`, `(y, v) ↦ realDistributionalTransform B y v` is Borel measurable. -/
theorem measurable_realDistributionalTransform {B : ℝ → ℝ} (hB : IsCdf B) :
    Measurable (fun p : ℝ × ℝ ↦ realDistributionalTransform B p.1 p.2) := by
  unfold realDistributionalTransform
  have hL : Measurable (cdfLeftLim B) := hB.monotone_cdfLeftLim.measurable
  exact (hL.comp measurable_fst).add
    (measurable_snd.mul ((hB.monotone.measurable.comp measurable_fst).sub
      (hL.comp measurable_fst)))

/-- A probability measure on `ℝ` equals the Lebesgue–Stieltjes measure of a CDF `B` iff its
cumulative distribution function agrees pointwise with `B`. -/
theorem map_eq_measure_iff_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ} (hY : Measurable Y) :
    P.map Y = hB.toStieltjesFunction.measure ↔ ∀ y : ℝ, P.real {ω | Y ω ≤ y} = B y := by
  have hmap_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hB_prob : IsProbabilityMeasure hB.toStieltjesFunction.measure :=
    hB.isProbabilityMeasure_measure
  refine ⟨fun hmap y ↦ ?_, fun hcdf ↦ ?_⟩
  · change P.real (Y ⁻¹' Set.Iic y) = B y
    rw [← map_measureReal_apply hY measurableSet_Iic, hmap, ← cdf_eq_real, hB.cdf_measure]
  · refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    have hy : P.real (Y ⁻¹' Set.Iic y) = B y := hcdf y
    rw [← ofReal_measureReal, ← ofReal_measureReal, map_measureReal_apply hY measurableSet_Iic,
      hy, ← cdf_eq_real, hB.cdf_measure]

/-- Inverse-transform sampling: if `U` is uniformly distributed on `(0, 1)` under `P` and `A` is a
real CDF, then `genInvCdf A ∘ U` has distribution `hA.toStieltjesFunction.measure`. -/
theorem map_genInvCdf_of_map_eq_unitUniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℝ → ℝ} (hA : IsCdf A) {U : Ω → ℝ}
    (hU : Measurable U) (hU_law : P.map U = unitUniformMeasure) :
    P.map (fun ω ↦ genInvCdf A (U ω)) = hA.toStieltjesFunction.measure := by
  refine (map_eq_measure_iff_measureReal_Iic hA (hA.measurable_genInvCdf.comp hU)).mpr fun x ↦ ?_
  have haeU : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp (hU_law ▸ ae_mem_Ioo_unitUniformMeasure)
  have hae_set : ({ω | genInvCdf A (U ω) ≤ x} : Set Ω) =ᵐ[P] {ω | U ω ≤ A x} := by
    filter_upwards [haeU] with ω hω
    exact hA.genInvCdf_le_iff hω.1 hω.2
  rw [show ({ω | (genInvCdf A ∘ U) ω ≤ x} : Set Ω) = {ω | genInvCdf A (U ω) ≤ x} from rfl,
    measureReal_congr hae_set]
  change P.real (U ⁻¹' Set.Iic (A x)) = A x
  rw [← map_measureReal_apply hU measurableSet_Iic, hU_law,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc (hA.mem_Icc x)]

section QuantileCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma cdf_map_eq_of_law {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ}
    (hY_law : P.map Y = hB.toStieltjesFunction.measure) (y : ℝ) :
    cdf (P.map Y) y = B y := by
  rw [hY_law, hB.cdf_measure]

private lemma measureReal_Iic_eq_of_law {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_law : P.map Y = hB.toStieltjesFunction.measure) (y : ℝ) :
    P.real {ω | Y ω ≤ y} = B y :=
  (map_eq_measure_iff_measureReal_Iic hB hY).mp hY_law y

private lemma measureReal_lt_eq_cdfLeftLim {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_law : P.map Y = hB.toStieltjesFunction.measure) (y : ℝ) :
    P.real {ω | Y ω < y} = cdfLeftLim B y := by
  have hmap_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  change P.real (Y ⁻¹' Set.Iio y) = cdfLeftLim B y
  rw [← map_measureReal_apply hY measurableSet_Iio, ← cdfLeftLim_cdf (P.map Y) y]
  congr 1; ext z; exact cdf_map_eq_of_law hB hY_law z

private lemma measureReal_eq_eq_sub_cdfLeftLim {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_law : P.map Y = hB.toStieltjesFunction.measure) (y : ℝ) :
    P.real {ω | Y ω = y} = B y - cdfLeftLim B y := by
  have hsplit : {ω | Y ω ≤ y} = {ω | Y ω < y} ∪ {ω | Y ω = y} := by
    ext ω; simp only [mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq
  have hdisj : Disjoint {ω | Y ω < y} {ω | Y ω = y} :=
    disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt heq
  have hunion := measureReal_union (μ := P) hdisj (measurableSet_eq_fun hY measurable_const)
  rw [← hsplit, measureReal_Iic_eq_of_law hB hY hY_law y,
    measureReal_lt_eq_cdfLeftLim hB hY hY_law y] at hunion
  linarith

private lemma measure_plateau_real_eq_zero {B : ℝ → ℝ} (hB : IsCdf B) {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_law : P.map Y = hB.toStieltjesFunction.measure) (x : ℝ) :
    P {ω | x < Y ω ∧ B x = B (Y ω)} = 0 := by
  have hmap_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hset : {ω | x < Y ω ∧ B x = B (Y ω)} =
      Y ⁻¹' {z : ℝ | x < z ∧ cdf (P.map Y) x = cdf (P.map Y) z} := by
    ext ω; simp [cdf_map_eq_of_law hB hY_law]
  have hmeas : MeasurableSet {z : ℝ | x < z ∧ cdf (P.map Y) x = cdf (P.map Y) z} :=
    measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf _).measurable)
  rw [hset, ← Measure.map_apply hY hmeas]
  exact Measure.measure_plateau_eq_zero

omit [IsProbabilityMeasure P] in
private lemma ae_mem_Ioo_of_unitUniform {V : Ω → ℝ} (hV : Measurable V)
    (hV_law : P.map V = unitUniformMeasure) : ∀ᵐ ω ∂P, V ω ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_map_iff hV.aemeasurable measurableSet_Ioo).mp (hV_law ▸ ae_mem_Ioo_unitUniformMeasure)

private lemma eq_of_realDistributionalTransform_le {B : ℝ → ℝ} (hB : IsCdf B)
    {y v c : ℝ} (hv : 0 < v) (hc : c ≤ cdfLeftLim B y)
    (hT : realDistributionalTransform B y v ≤ c) : B y = c := by
  rw [realDistributionalTransform_def] at hT
  have hle := hB.cdfLeftLim_le_self y
  have hmul0 : v * (B y - cdfLeftLim B y) = 0 := by nlinarith
  rcases mul_eq_zero.mp hmul0 with h0 | hsub
  · exact absurd h0 hv.ne'
  · linarith

private lemma cdfLeftLim_genInvCdf_le {B : ℝ → ℝ} (hB : IsCdf B) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) : cdfLeftLim B (genInvCdf B u) ≤ u := by
  refine le_of_tendsto (hB.tendsto_cdfLeftLim (genInvCdf B u)) ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_one_lt (genInvCdf B u))] with x hx
  by_contra hgt; push Not at hgt
  exact hx.2.not_ge ((hB.genInvCdf_le_iff hu0 hu1).mpr hgt.le)

/-- Joint CDF identity for `(Y, realDistributionalTransform B Y V)`: for `Y ~ B` and `V`
independent uniform on `(0, 1)`, `P.real {ω | Y ω ≤ y ∧ W ω ≤ u} = min (B y) u` for all
`y : ℝ` and `u ∈ (0, 1)`. -/
private theorem jointCdf_realDistributionalTransform {B : ℝ → ℝ} (hB : IsCdf B)
    {Y V : Ω → ℝ} (hY : Measurable Y) (hV : Measurable V)
    (hY_law : P.map Y = hB.toStieltjesFunction.measure)
    (hV_law : P.map V = unitUniformMeasure) (hindep : IndepFun Y V P)
    (y : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    P.real {ω | Y ω ≤ y ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u} = min (B y) u := by
  have haeV : ∀ᵐ ω ∂P, V ω ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_unitUniform hV hV_law
  let q : ℝ := genInvCdf B u
  have hT_lt : ∀ ω, V ω ∈ Set.Ioo (0 : ℝ) 1 → Y ω < q →
      realDistributionalTransform B (Y ω) (V ω) ≤ u := by
    intro ω hv hlt
    have hBy : B (Y ω) < u := (hB.lt_genInvCdf_iff hu0 hu1).mp hlt
    rw [realDistributionalTransform_def]; nlinarith [hB.cdfLeftLim_le_self (Y ω), hv.2]
  rcases lt_or_ge y q with hyq | hqy
  · have hByu : B y ≤ u := ((hB.lt_genInvCdf_iff hu0 hu1).mp hyq).le
    have hae : ({ω | Y ω ≤ y ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u} : Set Ω) =ᵐ[P]
        {ω | Y ω ≤ y} := by
      filter_upwards [haeV] with ω hv
      exact ⟨And.left, fun hy ↦ ⟨hy, hT_lt ω hv (hy.trans_lt hyq)⟩⟩
    rw [measureReal_congr hae, measureReal_Iic_eq_of_law hB hY hY_law y, min_eq_left hByu]
  · rw [min_eq_right ((hB.genInvCdf_le_iff hu0 hu1).mp hqy)]
    have hgt_null : P {ω | q < Y ω ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u} = 0 := by
      have hsub : {ω | q < Y ω ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u} ⊆
          {ω | V ω ∉ Set.Ioo (0 : ℝ) 1} ∪ {ω | q < Y ω ∧ B q = B (Y ω)} := by
        intro ω ⟨hgt, hT⟩
        by_cases hv : V ω ∈ Set.Ioo (0 : ℝ) 1
        · right
          have huBq : u ≤ B q := hB.le_apply_genInvCdf hu1
          have hBY := eq_of_realDistributionalTransform_le hB hv.1
            (huBq.trans (hB.le_cdfLeftLim hgt)) hT
          exact ⟨hgt, le_antisymm (hB.monotone hgt.le) (hBY ▸ huBq)⟩
        · exact Or.inl hv
      exact measure_mono_null hsub
        (measure_union_null (ae_iff.mp haeV) (measure_plateau_real_eq_zero hB hY hY_law q))
    have hae_notgt : ∀ᵐ ω ∂P, ¬ (q < Y ω ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u) :=
      ae_iff.mpr (by simpa using hgt_null)
    have hdecomp :
        ({ω | Y ω ≤ y ∧ realDistributionalTransform B (Y ω) (V ω) ≤ u} : Set Ω) =ᵐ[P]
          {ω | Y ω < q} ∪ {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} := by
      filter_upwards [haeV, hae_notgt] with ω hv hnotgt
      refine ⟨fun ⟨_, hT⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_trichotomy (Y ω) q with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, heq ▸ hT⟩
        · exact absurd ⟨hgt, hT⟩ hnotgt
      · rcases h with hlt | ⟨heq, hT⟩
        · exact ⟨hlt.le.trans hqy, hT_lt ω hv hlt⟩
        · exact ⟨heq.le.trans hqy, heq.symm ▸ hT⟩
    have hdisj : Disjoint {ω | Y ω < q}
        {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} :=
      disjoint_left.mpr fun _ hlt ⟨heq, _⟩ ↦ ne_of_lt hlt heq
    have hmeas_eqT : MeasurableSet {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} :=
      (measurableSet_eq_fun hY measurable_const).inter
        (measurableSet_le ((measurable_realDistributionalTransform hB).comp
          (measurable_const.prodMk hV)) measurable_const)
    rw [measureReal_congr hdecomp, measureReal_union hdisj hmeas_eqT,
      measureReal_lt_eq_cdfLeftLim hB hY hY_law q]
    have hLq : cdfLeftLim B q ≤ u := cdfLeftLim_genInvCdf_le hB hu0 hu1
    have huBq : u ≤ B q := hB.le_apply_genInvCdf hu1
    have h_atom : P.real {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} =
        u - cdfLeftLim B q := by
      rcases eq_or_lt_of_le (hB.cdfLeftLim_le_self q) with hjump | hjump
      · have hzero : P.real {ω | Y ω = q} = 0 := by
          rw [measureReal_eq_eq_sub_cdfLeftLim hB hY hY_law q, hjump, sub_self]
        have hle : P.real {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} ≤
            P.real {ω | Y ω = q} := measureReal_mono fun _ h ↦ h.1
        linarith [measureReal_nonneg (μ := P)
          (s := {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u})]
      · let p : ℝ := (u - cdfLeftLim B q) / (B q - cdfLeftLim B q)
        have hpos : 0 < B q - cdfLeftLim B q := sub_pos.mpr hjump
        have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hLq) hpos.le,
            (div_le_one hpos).mpr (sub_le_sub_right huBq _)⟩
        have hset_eq : {ω | Y ω = q ∧ realDistributionalTransform B q (V ω) ≤ u} =
            Y ⁻¹' {q} ∩ V ⁻¹' Set.Iic p := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
            mem_Iic, realDistributionalTransform_def, p, and_congr_right_iff]
          intro _; rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
        rw [hset_eq, measureReal_def,
          hindep.measure_inter_preimage_eq_mul {q} (Set.Iic p)
            (measurableSet_singleton q) measurableSet_Iic,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          show P.real (Y ⁻¹' {q}) = B q - cdfLeftLim B q from
            measureReal_eq_eq_sub_cdfLeftLim hB hY hY_law q,
          ← map_measureReal_apply hV measurableSet_Iic, hV_law,
          measureReal_Iic_unitUniformMeasure_of_mem_Icc hp_mem]
        exact mul_div_cancel₀ _ hpos.ne'
    linarith

/-- **Lemma 5 (Randomized quantile coupling)**: for a real cumulative distribution function `B`,
a random variable `Y ~ B`, and an independent random variable `V` uniformly distributed on
`(0, 1)`, the randomized distributional transform `W = B(Y-) + V * (B(Y) - B(Y-))` is uniformly
distributed on `(0, 1)` and satisfies `genInvCdf B W = Y` almost surely. -/
theorem randomized_quantile_coupling {B : ℝ → ℝ} (hB : IsCdf B)
    {Y V : Ω → ℝ} (hY : Measurable Y) (hV : Measurable V)
    (hY_law : P.map Y = hB.toStieltjesFunction.measure)
    (hV_law : P.map V = unitUniformMeasure) (hindep : IndepFun Y V P) :
    P.map (fun ω ↦ realDistributionalTransform B (Y ω) (V ω)) = unitUniformMeasure ∧
      ∀ᵐ ω ∂P, genInvCdf B (realDistributionalTransform B (Y ω) (V ω)) = Y ω := by
  let W : Ω → ℝ := fun ω ↦ realDistributionalTransform B (Y ω) (V ω)
  have hW_meas : Measurable W := (measurable_realDistributionalTransform hB).comp (hY.prodMk hV)
  have hW_prob : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have haeV : ∀ᵐ ω ∂P, V ω ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_unitUniform hV hV_law
  have hW_cdf_Ioo : ∀ {u : ℝ}, 0 < u → u < 1 → P.real {ω | W ω ≤ u} = u := by
    intro u hu0 hu1
    have hlim : Tendsto (fun n : ℕ ↦ P.real {ω | Y ω ≤ (n : ℝ) ∧ W ω ≤ u}) atTop
        (𝓝 (P.real {ω | W ω ≤ u})) := by
      have hS_mono : Monotone (fun n : ℕ ↦ {ω | Y ω ≤ (n : ℝ) ∧ W ω ≤ u}) :=
        fun m n hmn ω hω ↦ ⟨hω.1.trans (Nat.cast_le.mpr hmn), hω.2⟩
      have hS_union : (⋃ n : ℕ, {ω | Y ω ≤ (n : ℝ) ∧ W ω ≤ u}) = {ω | W ω ≤ u} := by
        ext ω; simp only [mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h⟩ ↦ h.2, fun hW ↦ ⟨⌈max (Y ω) 0⌉₊,
          ⟨(le_max_left _ _).trans (Nat.le_ceil _), hW⟩⟩⟩
      have h1 := tendsto_measure_iUnion_atTop (μ := P) hS_mono; rw [hS_union] at h1
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h1
    have hlim_rhs : Tendsto (fun n : ℕ ↦ min (B (n : ℝ)) u) atTop (𝓝 u) := by
      have hBn : Tendsto (fun n : ℕ ↦ B (n : ℝ)) atTop (𝓝 1) :=
        hB.tendsto_atTop.comp tendsto_natCast_atTop_atTop
      have hmin : Tendsto (fun n : ℕ ↦ min (B (n : ℝ)) u) atTop (𝓝 (min 1 u)) :=
        hBn.min tendsto_const_nhds
      rwa [min_eq_right hu1.le] at hmin
    have heq_seq : (fun n : ℕ ↦ P.real {ω | Y ω ≤ (n : ℝ) ∧ W ω ≤ u}) =
        fun n : ℕ ↦ min (B (n : ℝ)) u :=
      funext fun n ↦ jointCdf_realDistributionalTransform hB hY hV hY_law hV_law hindep n hu0 hu1
    rw [heq_seq] at hlim
    exact tendsto_nhds_unique hlim hlim_rhs
  have hW_law : P.map W = unitUniformMeasure := by
    refine Measure.ext_of_Iic _ _ fun u ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
    rw [map_measureReal_apply hW_meas measurableSet_Iic, measureReal_Iic_unitUniformMeasure]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [min_eq_left (hu0.trans zero_le_one), max_eq_left hu0]
      rcases lt_or_eq_of_le hu0 with hlt0 | rfl
      · have hae : (W ⁻¹' Set.Iic u : Set Ω) =ᵐ[P] ∅ := by
          filter_upwards [haeV] with ω hv
          exact ⟨fun hW ↦
            (hlt0.trans_le (realDistributionalTransform_mem_Icc hB (Y ω)
              ⟨hv.1.le, hv.2.le⟩).1).not_ge hW, False.elim⟩
        rw [measureReal_congr hae, measureReal_empty]
      · have hlim : Tendsto (fun n : ℕ ↦ P.real {ω | W ω ≤ 1 / ((n : ℝ) + 2)}) atTop
            (𝓝 (P.real {ω | W ω ≤ 0})) := by
          have hanti : Antitone (fun n : ℕ ↦ {ω | W ω ≤ 1 / ((n : ℝ) + 2)}) := by
            intro m n hmn ω hω
            have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hmn 2)
            exact hω.trans h1
          have hinter :
              (⋂ n : ℕ, {ω | W ω ≤ 1 / ((n : ℝ) + 2)}) = {ω | W ω ≤ 0} := by
            ext ω; simp only [mem_iInter, Set.mem_ofPred_eq]
            refine ⟨fun h ↦
                ge_of_tendsto' (x := atTop) (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) ?_ h,
              fun h n ↦ h.trans (by positivity)⟩
            simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 := tendsto_measure_iInter_atTop (μ := P)
            (fun _ ↦ (measurableSet_le hW_meas measurable_const).nullMeasurableSet)
            hanti ⟨0, measure_ne_top P _⟩
          rw [hinter] at h1
          simpa only [Function.comp_def, measureReal_def] using
            (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h1
        have hseq : (fun n : ℕ ↦ P.real {ω | W ω ≤ 1 / ((n : ℝ) + 2)}) =
            fun n : ℕ ↦ 1 / ((n : ℝ) + 2) :=
          funext fun n ↦ hW_cdf_Ioo (by positivity)
            ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have hlim0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [hseq] at hlim
        exact tendsto_nhds_unique hlim hlim0
    · rcases lt_or_ge u 1 with hu1 | hu1
      · rw [min_eq_left hu1.le, max_eq_right hu0.le]
        exact hW_cdf_Ioo hu0 hu1
      · rw [min_eq_right hu1, max_eq_right zero_le_one]
        have hae : (W ⁻¹' Set.Iic u : Set Ω) =ᵐ[P] Set.univ := by
          filter_upwards [haeV] with ω hv
          exact ⟨fun _ ↦ trivial, fun _ ↦
            (realDistributionalTransform_mem_Icc hB (Y ω) ⟨hv.1.le, hv.2.le⟩).2.trans hu1⟩
        rw [measureReal_congr hae, probReal_univ]
  refine ⟨hW_law, ?_⟩
  have haeW : ∀ᵐ ω ∂P, W ω ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_of_unitUniform hW_meas hW_law
  have hae_no_plateau : ∀ᵐ ω ∂P, ∀ r : ℚ, ¬ ((r : ℝ) < Y ω ∧ B r = B (Y ω)) :=
    ae_all_iff.mpr fun r ↦ ae_iff.mpr (by simpa using measure_plateau_real_eq_zero hB hY hY_law r)
  filter_upwards [haeV, haeW, hae_no_plateau] with ω hv hWω hnoplat
  have hW_le_BY : W ω ≤ B (Y ω) := by
    dsimp [W, realDistributionalTransform]; nlinarith [hB.cdfLeftLim_le_self (Y ω), hv.2]
  refine le_antisymm ((hB.genInvCdf_le_iff hWω.1 hWω.2).mpr hW_le_BY) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have hW_le_Br : W ω ≤ B r := (hB.genInvCdf_le_iff hWω.1 hWω.2).mp hr1.le
  exact hnoplat r ⟨hr2,
    (eq_of_realDistributionalTransform_le hB hv.1 (hB.le_cdfLeftLim hr2) hW_le_Br).symm⟩

end QuantileCoupling

end Papers.arxiv_2610_30642
