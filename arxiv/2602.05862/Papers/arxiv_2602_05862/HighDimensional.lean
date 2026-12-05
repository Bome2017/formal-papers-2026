module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Estimators

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import TauCeti.Probability.PopulationSampling.Finite

/-!
# High-Dimensional Behavior of Blurred Total Variation Distance

This module formalizes the high-dimensional curse-of-dimensionality results of Section 4.1 and
Appendix D of `arXiv:2602.05862v3` (with effective-dimension results in
`Papers/arxiv-2602.05862/EffectiveDimension.lean`):

1. Sample-to-resample reduction (`lem_apply_sample_resample`).
2. Large-bandwidth Gaussian blurred TV bound (`shiftModulus_gaussianKernel_le`,
   `blurredTvDist_gaussian_le_div`).
3. Curse of dimensionality for bounded densities on the unit ball (`IsBoundedBallDensity`,
   `thm_hardness_lowdim_highdim`).

## Main declarations

- `Papers.«arxiv-2602.05862».lem_apply_sample_resample`
- `Papers.«arxiv-2602.05862».shiftModulus_gaussianKernel_le`
- `Papers.«arxiv-2602.05862».blurredTvDist_gaussian_le_div`
- `Papers.«arxiv-2602.05862».IsBoundedBallDensity`
- `Papers.«arxiv-2602.05862».thm_hardness_lowdim_highdim`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{lem:apply_sample_resample}`: `lem_apply_sample_resample`.
  - Section `\label{sec:curse_of_dimensionality}` (large `h` bound):
    `blurredTvDist_gaussian_le_div`.
  - `\label{thm:hardness_lowdim_highdim}`: `IsBoundedBallDensity`,
    `thm_hardness_lowdim_highdim`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_05862

/-! ### 1. Sample-to-Resample Reduction -/

section SampleResample

private lemma map_injective_pi_eq_iidLaw {E : Type*} [MeasurableSpace E] {n N : ℕ}
    (P : Measure E) [IsProbabilityMeasure P] {k : Fin n → Fin N} (hk : Function.Injective k) :
    (iidLaw N P).map (fun x i ↦ x (k i)) = iidLaw n P := by
  rw [iidLaw_def, iidLaw_def]
  have hpre := (iIndepFun_pi (μ := fun _ : Fin N ↦ P) (X := fun (_ : Fin N) ↦ (id : E → E))
    fun _ ↦ aemeasurable_id).precomp hk
  exact (hpre.hasLaw_pi fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ P) (k i)).hasLaw).map_eq

private lemma sampleWithoutReplacement_iidLaw {E : Type*} [MeasurableSpace E] {n N : ℕ}
    (hnN : n ≤ N) (P : Measure E) [IsProbabilityMeasure P] :
    TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P) =
      iidLaw n P := by
  let E_inj : Set (Fin n → Fin N) := {k | Function.Injective k}
  let emb : Fin n → Fin N := Fin.castLE hnN
  have hemb : Function.Injective emb := fun _ _ hab ↦ Fin.castLE_inj.1 hab
  let μ_sel : Measure (Fin n → Fin N) := uniformOn E_inj
  have hμ_prob : IsProbabilityMeasure μ_sel :=
    isProbabilityMeasure_uniformOn (Set.toFinite E_inj) ⟨emb, hemb⟩
  have hμ_ae : ∀ᵐ k ∂μ_sel, Function.Injective k := by
    rw [ae_iff]; change μ_sel E_injᶜ = 0
    rw [measure_compl (Set.toFinite E_inj).measurableSet (measure_ne_top _ _), measure_univ,
      uniformOn_self (Set.toFinite E_inj) ⟨emb, hemb⟩, tsub_self]
  rw [TauCeti.Probability.sampleWithoutReplacement_def,
    TauCeti.Probability.samplePopulation_eq_bind,
    Measure.bind_congr_right (hμ_ae.mono fun k hk ↦ map_injective_pi_eq_iidLaw P hk),
    Measure.bind_const, measure_univ, one_smul]

/-- Sample-to-resample reduction: if a randomized distribution-free upper confidence bound
for blurred total variation has level `1 - α`, and on `N` i.i.d. draws from `P` the empirical
blurred total variation against `Q` exceeds `1 - ε` with probability at least `1 - δ'`, then
on a fresh `(n, m)` sample the bound exceeds `1 - ε` with probability at least
`1 - α - δ' - n(n - 1)/(2N)`. -/
theorem lem_apply_sample_resample {d n m N : ℕ} (_hd : 1 ≤ d) (hn : 1 ≤ n) (_hm : 1 ≤ m)
    (hN : 1 ≤ N) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    {α : ℝ}
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ)
    (hU : IsDFUCB (fun P Q ↦ blurredTvDist P Q ψ h) α U)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ' : ℝ}
    (hconc : 1 - δ' ≤ (iidLaw N P).real
      {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q ψ h}) :
    1 - α - δ' - (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) ≤
      (randomizedSampleLaw n m P Q).real {z | 1 - ε ≤ U z} := by
  have hα0 : 0 ≤ α := by
    have h1 := (isDFUCB_iff _ _ _).1 hU P Q
    linarith [measureReal_le_one (μ := randomizedSampleLaw n m P Q)
      (s := {z | blurredTvDist P Q ψ h ≤ U z})]
  have hδ0 : 0 ≤ δ' := by
    linarith [measureReal_le_one (μ := iidLaw N P)
      (s := {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q ψ h})]
  by_cases hnN : n ≤ N
  swap
  · push Not at hnN
    have hN1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : N + 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hcol : 1 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) := (one_le_div (by positivity)).2
      (by nlinarith)
    linarith [measureReal_nonneg (μ := randomizedSampleLaw n m P Q) (s := {z | 1 - ε ≤ U z})]
  by_cases htriv : 1 - α - δ' ≤ 0
  · have hcol : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) := div_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 (by exact_mod_cast hn))) (by positivity)
    linarith [measureReal_nonneg (μ := randomizedSampleLaw n m P Q) (s := {z | 1 - ε ≤ U z})]
  push Not at htriv
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  let S : Set (((Fin n → E) × (Fin m → E)) × I) := {z | 1 - ε ≤ U z}
  let B := toMeasurable (randomizedSampleLaw n m P Q) S
  let e_assoc : ((Fin n → E) × (Fin m → E)) × I ≃ᵐ (Fin n → E) × ((Fin m → E) × I) :=
    MeasurableEquiv.prodAssoc
  let B' := e_assoc.symm ⁻¹' B
  have hB'_meas : MeasurableSet B' := e_assoc.symm.measurable (measurableSet_toMeasurable _ _)
  let μYQ : Measure ((Fin m → E) × I) := (iidLaw m Q).prod (volume : Measure I)
  have hmap_assoc (ν : Measure (Fin n → E)) [IsProbabilityMeasure ν] :
      ((ν.prod (iidLaw m Q)).prod (volume : Measure I)) B = (ν.prod μYQ) B' := by
    have hpa := MeasurePreserving.symm e_assoc
      (measurePreserving_prodAssoc ν (iidLaw m Q) (volume : Measure I))
    rw [← Measure.map_apply e_assoc.symm.measurable (measurableSet_toMeasurable _ _)]
    exact congrArg (fun m ↦ m B) hpa.map_eq.symm
  let ρ_with := TauCeti.Probability.sampleWithReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P)
  let ρ_without :=
    TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P)
  have hwithout_eq : ρ_without = iidLaw n P := sampleWithoutReplacement_iidLaw hnN P
  have : IsProbabilityMeasure ρ_without := hwithout_eq ▸ isProbabilityMeasure_iidLaw n P
  have hwith_le_without :
      (ρ_with.prod μYQ) B' ≤ (ρ_without.prod μYQ) B' + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
    rw [Measure.prod_apply_symm hB'_meas, Measure.prod_apply_symm hB'_meas]
    have hpt (p : (Fin m → E) × I) : ρ_with ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') ≤
        ρ_without ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
      have h0 : ρ_with ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') ≤
          ρ_without ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') +
            ((Fintype.card (Fin n)).choose 2 : ℝ≥0∞) / Fintype.card (Fin N) :=
        TauCeti.Probability.sampleWithReplacement_le_sampleWithoutReplacement_add
          ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B')
      rwa [Fintype.card_fin, Fintype.card_fin] at h0
    calc ∫⁻ p, ρ_with ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') ∂μYQ
        ≤ ∫⁻ p, (ρ_without ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') +
            ((n.choose 2 : ℕ) : ℝ≥0∞) / N) ∂μYQ := lintegral_mono hpt
      _ = (∫⁻ p, ρ_without ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') ∂μYQ) +
            ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  let μ_all : Measure (Fin n → Fin N) := uniformOn (Set.univ : Set (Fin n → Fin N))
  have hμ_all_prob : IsProbabilityMeasure μ_all :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨fun _ ↦ ⟨0, hN⟩, Set.mem_univ _⟩
  have hwith_eq_bind :
      (ρ_with.prod μYQ) B' =
        ∫⁻ xs, (randomizedSampleLaw n m (empMeasure xs) Q) B ∂(iidLaw N P) := by
    have hsw : ρ_with = TauCeti.Probability.samplePopulation μ_all (iidLaw N P) :=
      TauCeti.Probability.sampleWithReplacement_eq_samplePopulation_uniformOn (iidLaw N P)
    let Φ : (Fin n → Fin N) × (((Fin m → E) × I) × (Fin N → E)) →
        (Fin n → E) × ((Fin m → E) × I) := fun q ↦ (fun i ↦ q.2.2 (q.1 i), q.2.1)
    have hΦ : Measurable Φ :=
      ((TauCeti.Probability.measurable_reindexPopulation (α := E) (ι := Fin n)
        (κ := Fin N)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)
    have hmeas_swap : Measurable (Function.uncurry fun (p : (Fin m → E) × I) (xs : Fin N → E) ↦
        μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B'))) := by
      convert measurable_measure_prodMk_right (μ := μ_all) (hΦ hB'_meas) using 1
      ext ⟨p, xs⟩; rfl
    rw [Measure.prod_apply_symm hB'_meas]
    have hrw (p : (Fin m → E) × I) :
        ρ_with ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') =
          ∫⁻ xs, μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B'))
            ∂(iidLaw N P) :=
      hsw ▸ TauCeti.Probability.samplePopulation_apply_population
        (hB'_meas.preimage measurable_prodMk_right)
    simp_rw [hrw]
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr fun xs ↦ ?_
    have hemp_eq : iidLaw n (empMeasure xs) = μ_all.map (fun k i ↦ xs (k i)) := by
      rw [iidLaw_def, empMeasure_def]
      have hpeq := TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn
        (ι := Fin n) (κ := Fin N) xs
      rw [ProbabilityMeasure.toMeasure_pi] at hpeq
      have heach :
          (TauCeti.Probability.empiricalFiniteMeasure xs : Measure E) =
            (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure E) := by
        rw [← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype xs,
          ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      simpa only [heach] using hpeq
    have hinner (p : (Fin m → E) × I) :
        μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B')) =
          (iidLaw n (empMeasure xs)) ((fun x : Fin n → E ↦ (x, p)) ⁻¹' B') := by
      rw [hemp_eq, Measure.map_apply (TauCeti.Probability.measurable_readPopulation xs)
        (hB'_meas.preimage measurable_prodMk_right)]
    have := isProbabilityMeasure_empMeasure hN xs
    simp_rw [hinner, ← Measure.prod_apply_symm hB'_meas]
    rw [randomizedSampleLaw_def, twoSampleLaw_def]
    exact (hmap_assoc (iidLaw n (empMeasure xs))).symm
  let E₀ : Set (Fin N → E) := {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q ψ h}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_le measurable_const (measurable_blurredTvDist_emp_measure hN Q hψ hh)
  have hpt_E₀ (xs : Fin N → E) :
      E₀.indicator (fun _ ↦ ENNReal.ofReal (1 - α)) xs ≤
        randomizedSampleLaw n m (empMeasure xs) Q B := by
    by_cases hx : xs ∈ E₀
    · simp only [Set.indicator_of_mem hx]
      have := isProbabilityMeasure_empMeasure hN xs
      have h2 : 1 - α ≤ (randomizedSampleLaw n m (empMeasure xs) Q).real B :=
        ((isDFUCB_iff _ _ _).1 hU (empMeasure xs) Q).trans (measureReal_mono fun z hz ↦
          subset_toMeasurable _ _ (le_trans (show 1 - ε ≤ _ from hx) hz))
      rw [measureReal_def] at h2
      exact (ENNReal.ofReal_le_ofReal h2).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    · simp only [Set.indicator_of_notMem hx, zero_le]
  have hchain : ENNReal.ofReal (1 - α - δ') ≤
      randomizedSampleLaw n m P Q S + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
    have hE₀_low : ENNReal.ofReal (1 - δ') ≤ iidLaw N P E₀ := by
      have h' := hconc; rw [measureReal_def] at h'
      exact (ENNReal.ofReal_le_ofReal h').trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    calc ENNReal.ofReal (1 - α - δ')
        ≤ ENNReal.ofReal ((1 - α) * (1 - δ')) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal (1 - α) * ENNReal.ofReal (1 - δ') := ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 - α) * iidLaw N P E₀ := mul_le_mul_of_nonneg_left hE₀_low zero_le
      _ = ∫⁻ xs, E₀.indicator (fun _ ↦ ENNReal.ofReal (1 - α)) xs ∂(iidLaw N P) := by
          rw [lintegral_indicator hE₀_meas, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ xs, randomizedSampleLaw n m (empMeasure xs) Q B ∂(iidLaw N P) :=
          lintegral_mono hpt_E₀
      _ = (ρ_with.prod μYQ) B' := hwith_eq_bind.symm
      _ ≤ (ρ_without.prod μYQ) B' + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := hwith_le_without
      _ = randomizedSampleLaw n m P Q S + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
          rw [hwithout_eq, ← hmap_assoc (iidLaw n P), ← twoSampleLaw_def,
            ← randomizedSampleLaw_def, measure_toMeasurable]
  have htop_col : ((n.choose 2 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 (zero_lt_one.trans_le hN).ne')
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, htop_col⟩) hchain
  rw [ENNReal.toReal_add (measure_ne_top _ _) htop_col, ← measureReal_def,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal htriv.le] at hreal
  have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (show 2 * n.choose 2 = n * (n - 1) by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd])
    push_cast at hcast; rw [Nat.cast_sub hn, Nat.cast_one] at hcast; linarith
  rw [hchoose_real] at hreal
  linarith [show (n : ℝ) * ((n : ℝ) - 1) / 2 / (N : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) by ring]

end SampleResample

/-! ### 2. Gaussian Shift Modulus and Large-Bandwidth Bound -/

section LargeBandwidthGaussian

private lemma probTvDist_gaussianReal_one_le_pos {a : ℝ} (ha : 0 < a) :
    probTvDist (gaussianReal a 1) (gaussianReal 0 1) ≤ a / √(2 * Real.pi) := by
  have hga : gaussianReal a 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal a 1 x) :=
    by rw [gaussianReal_of_var_ne_zero a one_ne_zero]; rfl
  have hg0 : gaussianReal 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
    by rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  rw [hga, hg0, probTvDist_withDensity_eq_integral_posPart volume
    (integrable_gaussianPDFReal a 1) (integrable_gaussianPDFReal 0 1)
    (gaussianPDFReal_nonneg a 1) (gaussianPDFReal_nonneg 0 1)
    (by rw [integral_gaussianPDFReal_eq_one a one_ne_zero,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero])]
  have hle_iff (x : ℝ) : gaussianPDFReal 0 1 x ≤ gaussianPDFReal a 1 x ↔ a / 2 ≤ x := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_le_mul_iff_right₀ (inv_pos.2 (Real.sqrt_pos.2 (by positivity))), Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith
  have hpos_eq : (fun x : ℝ ↦ max (gaussianPDFReal a 1 x - gaussianPDFReal 0 1 x) 0) =
      (Ici (a / 2)).indicator fun x ↦ gaussianPDFReal a 1 x - gaussianPDFReal 0 1 x := by
    ext x; by_cases hx : a / 2 ≤ x
    · simp [hx, sub_nonneg.2 ((hle_iff x).2 hx)]
    · simp [hx, sub_nonpos.2 (le_of_not_ge (mt (hle_iff x).1 hx))]
  rw [hpos_eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_sub (integrable_gaussianPDFReal a 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hshift : ∫ x in Ioi (a / 2), gaussianPDFReal a 1 x =
      ∫ y in Ioi (-a / 2), gaussianPDFReal 0 1 y := by
    have hpdf (x : ℝ) : gaussianPDFReal a 1 x = gaussianPDFReal 0 1 (x - a) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    simp_rw [hpdf, ← integral_indicator measurableSet_Ioi]
    have hind : (fun x : ℝ ↦ (Ioi (a / 2)).indicator (fun y ↦ gaussianPDFReal 0 1 (y - a)) x) =
        fun x ↦ (Ioi (-a / 2)).indicator (gaussianPDFReal 0 1) (x - a) := by
      ext x; by_cases hx : a / 2 < x <;>
        simp [hx, show -a / 2 < x - a ↔ a / 2 < x by constructor <;> intro <;> linarith]
    rw [hind, integral_sub_right_eq_self]
  rw [hshift, ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : -a / 2 ≤ a / 2),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn, add_sub_cancel_right]
  calc ∫ x in Ioc (-a / 2) (a / 2), gaussianPDFReal 0 1 x
      ≤ ∫ _x in Ioc (-a / 2) (a / 2), (√(2 * Real.pi))⁻¹ := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ ↦ ?_
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _))
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sq_nonneg x) zero_le_two)))
    _ = a / √(2 * Real.pi) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring

private lemma probTvDist_gaussianReal_one_le (a : ℝ) :
    probTvDist (gaussianReal a 1) (gaussianReal 0 1) ≤ |a| / √(2 * Real.pi) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
    have hm1 : (gaussianReal a 1).map e = gaussianReal (-a) 1 := gaussianReal_map_neg
    have hm0 : (gaussianReal 0 1).map e = gaussianReal 0 1 := by
      change (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [← probTvDist_map_eq_of_measurableEquiv e, hm1, hm0, abs_of_neg ha]
    exact probTvDist_gaussianReal_one_le_pos (neg_pos.2 ha)
  · simp
  · rw [abs_of_pos ha]; exact probTvDist_gaussianReal_one_le_pos ha

/-- Shift modulus bound for the standard Gaussian kernel:
`\omega_\psi(v) \le \|v\|_2 / \sqrt{2\pi}`. -/
theorem shiftModulus_gaussianKernel_le (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    shiftModulus (gaussianKernel d) v ≤ ‖v‖ / √(2 * Real.pi) := by
  by_cases hv : v = 0
  · subst hv; simp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact absurd (Subsingleton.elim v 0) hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)
  have hu_ortho : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
      fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; intro i j
    have hij : i = j := Subtype.ext (by
      have hi := i.2; have hj := j.2; simp only [Set.mem_singleton_iff] at hi hj
      exact hi.trans hj.symm)
    subst hij; simp [hu_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).trans (Fintype.card_fin (m + 1)).symm)
    hu_ortho
  have hbv : b.repr v = ‖v‖ • EuclideanSpace.single (0 : Fin (m + 1)) 1 := by
    have hv' : v = ‖v‖ • b 0 := by
      rw [hb 0 (Set.mem_singleton 0)]
      simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv)]
    nth_rw 1 [hv']; rw [map_smul, OrthonormalBasis.repr_self]
  let e_b : E ≃ᵐ E :=
    { toEquiv := b.repr.toLinearEquiv.toEquiv
      measurable_toFun := b.repr.continuous.measurable
      measurable_invFun := b.repr.symm.continuous.measurable }
  let e_split : E ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
  have he_std : (stdGaussian E).map e_b = stdGaussian E := stdGaussian_map b.repr
  have hsplit_std :
      (stdGaussian E).map e_split =
        (gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    have h1 : (stdGaussian E).map (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm =
        Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1 := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      convert Measure.map_id using 2
      ext x i; rfl
    rw [show (e_split : E → ℝ × (Fin m → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm from rfl,
      ← Measure.map_map (MeasurableEquiv.piFinSuccAbove _ 0).measurable
        (MeasurableEquiv.toLp 2 _).symm.measurable, h1]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).map_eq
  have he_b_conv :
      (Measure.dirac v ∗ stdGaussian E).map e_b = Measure.dirac (b.repr v) ∗ stdGaussian E := by
    have hcomm : (e_b : E → E) ∘ (v + ·) = (b.repr v + ·) ∘ e_b :=
      funext fun x ↦ b.repr.map_add v x
    rw [Measure.dirac_conv, Measure.dirac_conv, Measure.map_map e_b.measurable
      (measurable_const_add v), hcomm, ← Measure.map_map
      (measurable_const_add (b.repr v)) e_b.measurable, he_std]
  have he_split_conv :
      (Measure.dirac (b.repr v) ∗ stdGaussian E).map e_split =
        (gaussianReal ‖v‖ 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    have hadd : (e_split : E → ℝ × (Fin m → ℝ)) ∘ (b.repr v + ·) =
        Prod.map (‖v‖ + ·) id ∘ e_split := by
      ext1 x; refine Prod.ext ?_ (funext fun j ↦ ?_)
      · change WithLp.ofLp (b.repr v + x) 0 = ‖v‖ + WithLp.ofLp x 0
        rw [hbv, PiLp.add_apply, PiLp.smul_apply]; simp [EuclideanSpace.single]
      · change WithLp.ofLp (b.repr v + x) j.succ = WithLp.ofLp x j.succ
        rw [hbv, PiLp.add_apply, PiLp.smul_apply]; simp [EuclideanSpace.single]
    rw [Measure.dirac_conv, Measure.map_map e_split.measurable (measurable_const_add (b.repr v)),
      hadd, ← Measure.map_map (measurable_const_add ‖v‖ |>.prodMap measurable_id)
      e_split.measurable, hsplit_std, ← Measure.map_prod_map _ _ (measurable_const_add ‖v‖)
      measurable_id, Measure.map_id, gaussianReal_map_const_add, zero_add]
  rw [shiftModulus_def, kernelMeasure_gaussianKernel,
    ← probTvDist_map_eq_of_measurableEquiv e_b, he_b_conv, he_std,
    ← probTvDist_map_eq_of_measurableEquiv e_split, he_split_conv, hsplit_std,
    probTvDist_prod_right]
  exact (probTvDist_gaussianReal_one_le ‖v‖).trans_eq (by rw [abs_of_nonneg (norm_nonneg v)])

/-- Large-bandwidth Gaussian blurred TV bound: for probability measures `P, Q` supported on the
closed unit ball and `h > 0`, `\dtv^h(P, Q) \le \sqrt{2 / \pi} / h`. -/
theorem blurredTvDist_gaussian_le_div {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0)
    (hQ : Q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0)
    {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q (gaussianKernel d) h ≤ √(2 / Real.pi) / h := by
  have hψ := isKernel_gaussianKernel d
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  rw [blurredTvDist_of_pos _ _ _ hh]
  let ρ := scaledKernelMeasure (gaussianKernel d) h
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ)) (P.prod Q) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ)) =
        fun p ↦ shiftModulus (gaussianKernel d) (h⁻¹ • (p.1 - p.2)) by
      ext p; rw [← blurredTvDist_of_pos (Measure.dirac p.1) (Measure.dirac p.2) _ hh,
        blurredTvDist_dirac_dirac hψ hh p.1 p.2]]
    refine Integrable.of_bound ((measurable_shiftModulus hψ).comp
      ((continuous_const_smul h⁻¹).measurable.comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shiftModulus_nonneg _ _)]; exact shiftModulus_le_one hψ _
  refine (probTvDist_conv_le_integral_coupling P Q ρ (P.prod Q)
    Measure.fst_prod Measure.snd_prod hint).trans ?_
  have hae (R : Measure (EuclideanSpace ℝ (Fin d)))
      (hR : R (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0) :
      ∀ᵐ x ∂R, ‖x‖ ≤ 1 := by
    rw [ae_iff]; convert hR using 2; ext x; simp [Metric.mem_closedBall, dist_zero_right]
  have hPQ_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(P.prod Q),
      ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae (hae P hP)).and
      (measurePreserving_snd.quasiMeasurePreserving.ae (hae Q hQ))
  calc ∫ p, probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ) ∂(P.prod Q)
      ≤ ∫ _p, √(2 / Real.pi) / h ∂(P.prod Q) := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hPQ_ae] with p ⟨hp1, hp2⟩
        rw [← blurredTvDist_of_pos (Measure.dirac p.1) (Measure.dirac p.2) (gaussianKernel d) hh,
          blurredTvDist_dirac_dirac hψ hh p.1 p.2]
        refine (shiftModulus_gaussianKernel_le d _).trans ?_
        have hnorm : ‖h⁻¹ • (p.1 - p.2)‖ ≤ 2 / h := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (inv_pos.2 hh).le
        have hconst : (2 / h) / √(2 * Real.pi) = √(2 / Real.pi) / h := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
          have hs2 : √2 ≠ 0 := by positivity
          have hspi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 Real.pi_pos
          field_simp; linarith [Real.sq_sqrt zero_le_two]
        rw [← hconst]; exact div_le_div_of_nonneg_right hnorm (Real.sqrt_nonneg _)
    _ = √(2 / Real.pi) / h := by simp

end LargeBandwidthGaussian

/-! ### 3. Curse of Dimensionality on the Unit Ball -/

section CurseOfDimensionality

/-- Class `\mathcal{P}_d(C)` of probability distributions supported on the unit ball whose
Lebesgue density is bounded by `C \cdot \mathrm{Vol}(\mathbb{B}_d)^{-1}`. -/
def IsBoundedBallDensity (d : ℕ) (C : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ P (Metric.closedBall 0 1)ᶜ = 0 ∧
    ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, 0 ≤ p x ∧
        p x ≤ C * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹) ∧
      P = volume.withDensity fun x ↦ ENNReal.ofReal (p x)

theorem isBoundedBallDensity_iff (d : ℕ) (C : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsBoundedBallDensity d C P ↔
      IsProbabilityMeasure P ∧ P (Metric.closedBall 0 1)ᶜ = 0 ∧
        ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ x, 0 ≤ p x ∧
            p x ≤ C * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹) ∧
          P = volume.withDensity fun x ↦ ENNReal.ofReal (p x) := by
  rfl

/-- Non-vacuity of `IsBoundedBallDensity`: the uniform ball measure lies in `\mathcal{P}_d(1)`. -/
theorem exists_isBoundedBallDensity {d : ℕ} (_hd : 1 ≤ d) :
    ∃ P : Measure (EuclideanSpace ℝ (Fin d)), IsBoundedBallDensity d 1 P := by
  refine ⟨TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1, ?_⟩
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) zero_le_one
  have hsupp : (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.closedBall 0 1)ᶜ = 0 :=
    ae_iff.1 (TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure _ 1)
  refine ⟨hprob, hsupp, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
    fun _ ↦ ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹, ?_, ?_⟩
  · intro x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · simp only [Set.indicator_of_mem hx, one_mul]
      exact ⟨inv_nonneg.2 ENNReal.toReal_nonneg, le_rfl⟩
    · simp only [Set.indicator_of_notMem hx, one_mul]
      exact ⟨le_rfl, inv_nonneg.2 ENNReal.toReal_nonneg⟩
  · rw [TauCeti.Probability.uniformBallMeasure_eq_withDensity one_ne_zero]
    congr 1; ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    · simp only [pdf.uniformPDF, Set.indicator_of_mem hx, Pi.smul_def, smul_eq_mul, Pi.one_apply,
        mul_one]
      rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne')]
    · simp [pdf.uniformPDF, hx]

private lemma nontrivial_euclideanSpace_fin {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  refine ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), 0, fun h ↦ ?_⟩⟩
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h

private lemma isBoundedBallDensity_ball_compl_null {d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsBoundedBallDensity d C P) :
    P (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
  have := nontrivial_euclideanSpace_fin hd
  rcases hP with ⟨_, hclosed, p, _, rfl⟩
  have hsub : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ∪
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx
    simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, Set.mem_union,
      Metric.mem_closedBall, not_le, Metric.mem_sphere] at hx ⊢
    exact (lt_or_eq_of_le hx).imp id Eq.symm
  have hsphere : (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
    withDensity_absolutelyContinuous _ _
      (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin d)) 1)
  exact measure_mono_null hsub (measure_union_null hclosed hsphere)

private lemma isBoundedBallDensity_measure_le {d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsBoundedBallDensity d C P)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    P S ≤ ENNReal.ofReal (C * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ S) := by
  have := hP.1; have hnull := isBoundedBallDensity_ball_compl_null hd hP
  rcases hP with ⟨_, _, p, hp_bdd, rfl⟩
  let qmax := C * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹
  have hS_split : (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) S =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ S) :=
    le_antisymm ((measure_mono (show S ⊆ (Metric.ball 0 1 ∩ S) ∪ (Metric.ball 0 1)ᶜ from
      fun x hx ↦ (em (x ∈ Metric.ball 0 1)).imp (fun h ↦ ⟨h, hx⟩) id)).trans
      ((measure_union_le _ _).trans (by rw [hnull, add_zero])))
      (measure_mono Set.inter_subset_right)
  rw [hS_split]
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ S
  calc (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) B
      ≤ (volume.withDensity fun _ ↦ ENNReal.ofReal qmax) B :=
        withDensity_mono (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (hp_bdd x).2) B
    _ ≤ (volume.withDensity fun _ ↦ ENNReal.ofReal qmax) (toMeasurable volume B) :=
        measure_mono (subset_toMeasurable volume B)
    _ = ENNReal.ofReal qmax * volume B := by
        rw [withDensity_apply _ (measurableSet_toMeasurable volume B), setLIntegral_const,
          measure_toMeasurable, mul_comm]

private lemma isBoundedBallDensity_real_le_uniformBall {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsBoundedBallDensity d C P)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    P.real S ≤
      C * (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1).real S := by
  have := hP.1
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure
    (c := (0 : EuclideanSpace ℝ (Fin d))) zero_le_one
  let E := EuclideanSpace ℝ (Fin d)
  let V₁ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hle := isBoundedBallDensity_measure_le hd hP S
  have htop : volume (Metric.ball (0 : E) 1 ∩ S) ≠ ⊤ :=
    (measure_mono Set.inter_subset_left |>.trans_lt measure_ball_lt_top).ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hle
  rw [← measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hC (inv_nonneg.2 hV₁_pos.le))] at hreal
  rw [measureReal_def (μ := TauCeti.Probability.uniformBallMeasure (0 : E) 1),
    TauCeti.Probability.uniformBallMeasure_apply one_ne_zero S, ENNReal.toReal_div]
  exact hreal.trans_eq (by dsimp [V₁]; ring)

private lemma isBoundedBallDensity_conv_real_le {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedBallDensity d C Q)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hVA : volume A ≠ ⊤) :
    (Q ∗ ρ).real A ≤
      C * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹ *
        (volume A).toReal := by
  have := hQ.1; let E := EuclideanSpace ℝ (Fin d)
  let qmax := C * (volume (Metric.ball (0 : E) 1)).toReal⁻¹
  have hpt (z : E) : Q ((fun y : E ↦ y + z) ⁻¹' A) ≤ ENNReal.ofReal qmax * volume A := by
    refine (isBoundedBallDensity_measure_le hd hQ ((fun y : E ↦ y + z) ⁻¹' A)).trans ?_
    refine mul_le_mul_of_nonneg_left ((measure_mono Set.inter_subset_right).trans ?_) zero_le
    rw [measure_preimage_add_right]
  have hconv : (Q ∗ ρ) A ≤ ENNReal.ofReal qmax * volume A := by
    rw [Measure.conv, Measure.map_apply measurable_add hA,
      Measure.prod_apply_symm (hA.preimage measurable_add)]
    exact (lintegral_mono hpt).trans_eq (by simp)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVA) hconv
  rw [← measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hC (inv_nonneg.2 ENNReal.toReal_nonneg))] at hreal
  exact hreal

private lemma conv_real_eq_integral {E : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (P ρ : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {A : Set E} (hA : MeasurableSet A) :
    (P ∗ ρ).real A = ∫ x, ρ.real ((x + ·) ⁻¹' A) ∂P := by
  have hfeq (x : E) : ρ.real ((x + ·) ⁻¹' A) = ∫ y, A.indicator (1 : E → ℝ) (x + y) ∂ρ := by
    have hind : ((x + ·) ⁻¹' A).indicator (1 : E → ℝ) =
        fun y ↦ A.indicator (1 : E → ℝ) (x + y) := by
      ext y; by_cases hy : x + y ∈ A <;> simp [hy]
    rw [← integral_indicator_one (hA.preimage (measurable_const_add x)), hind]
  have hjoint : Integrable (fun q : E × E ↦ A.indicator (1 : E → ℝ) (q.1 + q.2)) (P.prod ρ) :=
    Integrable.of_bound ((measurable_one.indicator hA).comp measurable_add).aestronglyMeasurable 1
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; by_cases hq : q.1 + q.2 ∈ A <;> simp [hq])
  rw [← integral_indicator_one hA, Measure.conv,
    integral_map measurable_add.aemeasurable (measurable_one.indicator hA).aestronglyMeasurable,
    integral_prod _ hjoint]
  exact integral_congr_ae (.of_forall fun x ↦ (hfeq x).symm)

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  have hnorm := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hnorm
  rw [(by rw [← hnorm, integral_map (f := fun r : ℝ ↦ r ^ 2) measurable_norm.aemeasurable
      (continuous_pow 2).aestronglyMeasurable] :
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫ r : ℝ, r ^ 2 ∂TauCeti.Probability.chiMeasure (d : ℝ) 1),
    TauCeti.Probability.integral_sq_chiMeasure (Nat.cast_nonneg d) one_pos, one_pow, one_mul]

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hnorm := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hnorm
  exact (hnorm ▸ TauCeti.Probability.integrable_pow_chiMeasure (d : ℝ) 1 2).comp_measurable
    measurable_norm

private lemma gaussian_inner_tail {d : ℕ} {h : ℝ} (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {ξ | 1 / 4 ≤ h * ⟪u, ξ⟫_ℝ} ≤
      Real.exp (-1 / (32 * h ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : StrongDual ℝ E := h • innerSL ℝ u
  have hL_apply (ξ : E) : L ξ = h * ⟪u, ξ⟫_ℝ := by simp [L]
  have hL_norm : ‖L‖ ≤ h := by
    refine ContinuousLinearMap.opNorm_le_bound L hh.le fun ξ ↦ ?_
    rw [hL_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |⟪u, ξ⟫_ℝ| ≤ h * (‖u‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hh.le
      _ ≤ h * (1 * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) hh.le
      _ = h * ‖ξ‖ := by ring
  let v : ℝ≥0 := (‖L‖ ^ 2).toNNReal
  have hv_le : (v : ℝ) ≤ h ^ 2 := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
  have hmap : (stdGaussian E).map L = gaussianReal 0 v := by
    have hG := (isGaussian_stdGaussian (E := E)).map_eq_gaussianReal L
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hG
    exact hG
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) ⟨h ^ 2, sq_nonneg h⟩ (gaussianReal 0 v) :=
    { integrable_exp_mul := fun t ↦ integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by
        rw [mgf_id_gaussianReal]
        simp only [zero_mul, zero_add]
        exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hv_le (sq_nonneg _)) zero_le_two) }
  have hpre : {ξ : E | 1 / 4 ≤ h * ⟪u, ξ⟫_ℝ} = L ⁻¹' Set.Ici (1 / 4 : ℝ) := by
    ext ξ; simp [hL_apply]
  have hmeas_eq : (stdGaussian E).real {ξ | 1 / 4 ≤ h * ⟪u, ξ⟫_ℝ} =
      (gaussianReal 0 v).real (Set.Ici (1 / 4 : ℝ)) := by
    rw [hpre, ← hmap, measureReal_def, measureReal_def,
      Measure.map_apply L.continuous.measurable measurableSet_Ici]
  rw [hmeas_eq]
  have htail := hsubg.measure_ge_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hexp : -(1 / 4 : ℝ) ^ 2 / (2 * ((⟨h ^ 2, sq_nonneg h⟩ : ℝ≥0) : ℝ)) = -1 / (32 * h ^ 2) := by
    change -(1 / 4 : ℝ) ^ 2 / (2 * h ^ 2) = -1 / (32 * h ^ 2); ring
  rw [← hexp]
  exact htail

private lemma uniformBall_inner_tail {d : ℕ} (_hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv1 : ‖v‖ ≤ 1) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1).real
        {y | 1 / 4 ≤ ⟪v, y⟫_ℝ} ≤
      2 * Real.exp (-(d : ℝ) / 2048) := by
  let E := EuclideanSpace ℝ (Fin d)
  have := TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  by_cases hv : v = 0
  · subst hv; rw [show {y : E | 1 / 4 ≤ ⟪(0 : E), y⟫_ℝ} = ∅ by ext y; simp, measureReal_empty]
    positivity
  let u : E := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hv_pos.ne'
  let c : E := (1 / 4 : ℝ) • u
  let r : ℝ := √(15 / 16)
  have hsub : Metric.ball (0 : E) 1 ∩ {y : E | 1 / 4 ≤ ⟪v, y⟫_ℝ} ⊆ Metric.closedBall c r := by
    intro y ⟨hyb, hvy⟩
    have hy1 : ‖y‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hyb; exact hyb.le
    have hvy' : 1 / 4 ≤ ⟪v, y⟫_ℝ := hvy
    have huy : 1 / 4 ≤ ⟪u, y⟫_ℝ := by
      have hinv : 1 ≤ ‖v‖⁻¹ := one_le_inv_iff₀.2 ⟨hv_pos, hv1⟩
      rw [show ⟪u, y⟫_ℝ = ‖v‖⁻¹ * ⟪v, y⟫_ℝ by simp [u, inner_smul_left]]
      nlinarith
    have hsq : ‖y - c‖ ^ 2 ≤ 15 / 16 := by
      rw [norm_sub_sq_real]
      have hinner : ⟪y, c⟫_ℝ = (1 / 4 : ℝ) * ⟪u, y⟫_ℝ := by
        rw [real_inner_comm]; simp [c, inner_smul_left]
      have hc_norm : ‖c‖ = 1 / 4 := by
        simp [c, norm_smul, hu_norm]
      rw [hinner, hc_norm]
      nlinarith [norm_nonneg y]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hsq
  have hvol_le : (TauCeti.Probability.uniformBallMeasure (0 : E) 1).real
      {y : E | 1 / 4 ≤ ⟪v, y⟫_ℝ} ≤ r ^ d := by
    have hvol_ball_pos : 0 < volume (Metric.ball (0 : E) 1) :=
      Metric.measure_ball_pos volume (0 : E) one_pos
    have hvol_ball_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hle_enn : TauCeti.Probability.uniformBallMeasure (0 : E) 1
        {y : E | 1 / 4 ≤ ⟪v, y⟫_ℝ} ≤ ENNReal.ofReal (r ^ d) := by
      rw [TauCeti.Probability.uniformBallMeasure_apply one_ne_zero]
      calc volume (Metric.ball (0 : E) 1 ∩ {y : E | 1 / 4 ≤ ⟪v, y⟫_ℝ}) /
            volume (Metric.ball (0 : E) 1)
          ≤ volume (Metric.closedBall c r) / volume (Metric.ball (0 : E) 1) :=
            ENNReal.div_le_div_right (measure_mono hsub) _
        _ = (ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : E) 1)) /
              volume (Metric.ball (0 : E) 1) := by
            rw [Measure.addHaar_closedBall volume c (Real.sqrt_nonneg _),
              finrank_euclideanSpace_fin]
        _ = ENNReal.ofReal (r ^ d) :=
            ENNReal.mul_div_cancel_right hvol_ball_pos.ne' hvol_ball_top
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [← measureReal_def, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg _) d)] at hreal
  have hr_exp : r ≤ Real.exp (-1 / 32) := by
    have h15 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hsq_exp : Real.exp (-1 / 16) = Real.exp (-1 / 32) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, hsq_exp ▸ h15⟩
  calc (TauCeti.Probability.uniformBallMeasure (0 : E) 1).real {y | 1 / 4 ≤ ⟪v, y⟫_ℝ}
      ≤ r ^ d := hvol_le
    _ ≤ Real.exp (-1 / 32) ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_exp d
    _ = Real.exp (-(d : ℝ) / 32) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(d : ℝ) / 2048) := by
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
    _ ≤ 2 * Real.exp (-(d : ℝ) / 2048) := by
        linarith [Real.exp_pos (-(d : ℝ) / 2048)]

private lemma measureReal_iUnion_fin_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {N : ℕ} (S : Fin N → Set Ω) :
    μ.real (⋃ i : Fin N, S i) ≤ ∑ i : Fin N, μ.real (S i) := by
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ measure_ne_top μ (S i))
    ((by simp : (⋃ i : Fin N, S i) = ⋃ i ∈ (Finset.univ : Finset (Fin N)), S i) ▸
      measure_biUnion_finset_le Finset.univ S)
  rw [← measureReal_def, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (S i))] at hr
  simpa only [measureReal_def] using hr

private lemma hardness_case1_conc {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {h C ε : ℝ} (hh : 0 < h)
    (hε0 : 0 < ε) (hC : 0 ≤ C) {Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedBallDensity d C Q)
    (hvol_bnd : C * (N : ℝ) * (h * √(2 * (d : ℝ) / ε)) ^ d ≤ ε / 2)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h := by
  let E := EuclideanSpace ℝ (Fin d)
  have := nontrivial_euclideanSpace_fin hd; have := isProbabilityMeasure_empMeasure hN xs
  have := hQ.1; have hψ := isKernel_gaussianKernel d
  let ρ := scaledKernelMeasure (gaussianKernel d) h
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  let t : ℝ := √(2 * (d : ℝ) / ε)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  let A : Set E := ⋃ i : Fin N, Metric.closedBall (xs i) (h * t)
  have hA : MeasurableSet A := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have hvol_i (i : Fin N) : volume (Metric.closedBall (xs i) (h * t)) =
      ENNReal.ofReal ((h * t) ^ d) * volume (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball volume (xs i) (mul_pos hh ht_pos).le, finrank_euclideanSpace_fin]
  have hvol_le : volume A ≤ ∑ i : Fin N, volume (Metric.closedBall (xs i) (h * t)) :=
    (by simp [A] : A = ⋃ i ∈ (Finset.univ : Finset (Fin N)),
      Metric.closedBall (xs i) (h * t)) ▸ measure_biUnion_finset_le _ _
  have hsum_ne_top : ∑ i : Fin N, volume (Metric.closedBall (xs i) (h * t)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦
      hvol_i i ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hQ_upper : (Q ∗ ρ).real A ≤ ε / 2 := by
    let V₁ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
    have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    have hvolA_real : (volume A).toReal ≤ (N : ℝ) * (h * t) ^ d * V₁ := by
      have hr := ENNReal.toReal_mono hsum_ne_top hvol_le
      rw [ENNReal.toReal_sum (fun i _ ↦ (hvol_i i ▸
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))] at hr
      refine hr.trans_eq ?_
      simp_rw [hvol_i, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (mul_pos hh ht_pos).le d)]
      simp [V₁, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    calc (Q ∗ ρ).real A
        ≤ C * V₁⁻¹ * (volume A).toReal := isBoundedBallDensity_conv_real_le hd hC hQ ρ hA
          (hvol_le.trans_lt hsum_ne_top.lt_top).ne
      _ ≤ C * V₁⁻¹ * ((N : ℝ) * (h * t) ^ d * V₁) :=
          mul_le_mul_of_nonneg_left hvolA_real (mul_nonneg hC (inv_nonneg.2 hV₁_pos.le))
      _ = C * (N : ℝ) * (h * t) ^ d := by field_simp [hV₁_pos.ne']
      _ ≤ ε / 2 := hvol_bnd
  have hgauss_tail : (stdGaussian E).real (Metric.closedBall (0 : E) t)ᶜ ≤ ε / 2 := by
    have hsub : (Metric.closedBall (0 : E) t)ᶜ ⊆ {ξ : E | t ^ 2 ≤ ‖ξ‖ ^ 2} := fun ξ hξ ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
      simp only [Set.mem_ofPred_eq]; nlinarith [ht_pos.le, norm_nonneg ξ]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ξ : E ↦ sq_nonneg ‖ξ‖) (integrable_norm_sq_stdGaussian d) (t ^ 2)
    rw [integral_norm_sq_stdGaussian d] at hmarkov
    have ht2 : t ^ 2 = 2 * (d : ℝ) / ε := Real.sq_sqrt (by positivity)
    exact (measureReal_mono hsub).trans (((le_div_iff₀' (by rw [ht2]; positivity)).2
      hmarkov).trans_eq (by rw [ht2]; field_simp [hd_pos.ne', hε0.ne']))
  have hρ_ball : 1 - ε / 2 ≤ ρ.real (Metric.closedBall (0 : E) (h * t)) := by
    have hpre : (h • ·) ⁻¹' Metric.closedBall (0 : E) (h * t) = Metric.closedBall (0 : E) t := by
      ext ξ; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hh.le]; exact mul_le_mul_iff_right₀ hh
    have heq : ρ.real (Metric.closedBall (0 : E) (h * t)) =
        (stdGaussian E).real (Metric.closedBall (0 : E) t) := by
      dsimp only [ρ]; rw [measureReal_def, measureReal_def, scaledKernelMeasure_def,
        kernelMeasure_gaussianKernel, Measure.map_apply (continuous_const_smul h).measurable
          measurableSet_closedBall, hpre]
    have hcomp :=
      measureReal_compl (μ := stdGaussian E) (measurableSet_closedBall (x := 0) (ε := t))
    rw [probReal_univ] at hcomp; linarith
  have hemp_lower : 1 - ε / 2 ≤ (empMeasure xs ∗ ρ).real A := by
    rw [conv_real_eq_integral (empMeasure xs) ρ hA, integral_empMeasure]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hi (i : Fin N) : 1 - ε / 2 ≤ ρ.real ((xs i + ·) ⁻¹' A) :=
      hρ_ball.trans (measureReal_mono fun y hy ↦ by
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hy ⊢
        exact Set.mem_iUnion.2 ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy⟩)
    have hsum1 : (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 - ε / 2) = 1 - ε / 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
    exact hsum1.symm.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i)
      (inv_nonneg.2 hN_pos.le))
  have htv := measureReal_sub_le_probTvDist (empMeasure xs ∗ ρ) (Q ∗ ρ) hA
  rw [blurredTvDist_of_pos _ _ _ hh]; linarith

private lemma hardness_case2_conc {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {h C ε δ : ℝ} (hh : 0 < h)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hC : 0 ≤ C) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsBoundedBallDensity d C P) (hQ : IsBoundedBallDensity d C Q)
    (hd_tail : C * (N : ℝ) * 2 * Real.exp (-(d : ℝ) / 2048) ≤ ε / 4)
    (hh_tail : (N : ℝ) * Real.exp (-1 / (32 * h ^ 2)) ≤ ε / 4)
    (hd_prob : C * (√(3 / 4)) ^ d ≤ ε / 8)
    (hN_hoeff : 32 * Real.log (2 / δ) / ε ^ 2 ≤ (N : ℝ)) :
    1 - δ / 2 ≤
      (iidLaw N P).real {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h} := by
  let E := EuclideanSpace ℝ (Fin d)
  have := nontrivial_euclideanSpace_fin hd; have := hP.1; have := hQ.1
  have hψ := isKernel_gaussianKernel d
  let ρ := scaledKernelMeasure (gaussianKernel d) h
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hgood_pt (xs : Fin N → E) (hnorm : ∀ i, ‖xs i‖ ≤ 1)
      (hcnt : (∑ i : Fin N, if ‖xs i‖ ^ 2 < 3 / 4 then (1 : ℝ) else 0) < (N : ℝ) * (ε / 4)) :
      1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h := by
    have := isProbabilityMeasure_empMeasure hN xs
    let A : Set E := ⋃ j : Fin N, {x : E | 1 / 2 ≤ ⟪xs j, x⟫_ℝ}
    have hA : MeasurableSet A := MeasurableSet.iUnion fun j ↦
      (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
    have hQ_upper : (Q ∗ ρ).real A ≤ ε / 2 := by
      let B₁ : Fin N → Set (E × E) := fun j ↦ {p : E × E | 1 / 4 ≤ ⟪xs j, p.1⟫_ℝ}
      let B₂ : Fin N → Set (E × E) := fun j ↦ {p : E × E | 1 / 4 ≤ ⟪xs j, p.2⟫_ℝ}
      have hsub : (fun p : E × E ↦ p.1 + p.2) ⁻¹' A ⊆ (⋃ j, B₁ j) ∪ (⋃ j, B₂ j) := by
        intro p hp; rcases Set.mem_iUnion.1 hp with ⟨j, hj⟩
        change 1 / 2 ≤ ⟪xs j, p.1 + p.2⟫_ℝ at hj; rw [inner_add_right] at hj
        by_cases h1 : 1 / 4 ≤ ⟪xs j, p.1⟫_ℝ
        · exact Or.inl (Set.mem_iUnion.2 ⟨j, h1⟩)
        · exact Or.inr (Set.mem_iUnion.2 ⟨j, by change 1 / 4 ≤ ⟪xs j, p.2⟫_ℝ; linarith⟩)
      have hB₁ (j : Fin N) : (Q.prod ρ).real (B₁ j) ≤ C * (2 * Real.exp (-(d : ℝ) / 2048)) := by
        rw [show B₁ j = {y : E | 1 / 4 ≤ ⟪xs j, y⟫_ℝ} ×ˢ (Set.univ : Set E) by
            ext ⟨y, z⟩; simp [B₁],
          measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
        exact (isBoundedBallDensity_real_le_uniformBall hd hC hQ _).trans
          (mul_le_mul_of_nonneg_left (uniformBall_inner_tail hd (hnorm j)) hC)
      have hB₂ (j : Fin N) : (Q.prod ρ).real (B₂ j) ≤ Real.exp (-1 / (32 * h ^ 2)) := by
        rw [show B₂ j = (Set.univ : Set E) ×ˢ {z : E | 1 / 4 ≤ ⟪xs j, z⟫_ℝ} by
            ext ⟨y, z⟩; simp [B₂],
          measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
        have hpre : (h • ·) ⁻¹' {z : E | 1 / 4 ≤ ⟪xs j, z⟫_ℝ} =
            {ξ : E | 1 / 4 ≤ h * ⟪xs j, ξ⟫_ℝ} := by ext ξ; simp [inner_smul_right]
        have hm_z : MeasurableSet {z : E | 1 / 4 ≤ ⟪xs j, z⟫_ℝ} :=
          (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
        dsimp only [ρ]; rw [measureReal_def, scaledKernelMeasure_def, kernelMeasure_gaussianKernel,
          Measure.map_apply (continuous_const_smul h).measurable hm_z, hpre, ← measureReal_def]
        exact gaussian_inner_tail hh (hnorm j)
      have hconv_eq : (Q ∗ ρ).real A = (Q.prod ρ).real ((fun p : E × E ↦ p.1 + p.2) ⁻¹' A) := by
        rw [measureReal_def, Measure.conv, Measure.map_apply measurable_add hA, measureReal_def]
      calc (Q ∗ ρ).real A
          ≤ (Q.prod ρ).real (⋃ j, B₁ j) + (Q.prod ρ).real (⋃ j, B₂ j) :=
            (hconv_eq ▸ measureReal_mono hsub).trans (measureReal_union_le _ _)
        _ ≤ (∑ j : Fin N, (Q.prod ρ).real (B₁ j)) + ∑ j : Fin N, (Q.prod ρ).real (B₂ j) :=
            add_le_add (measureReal_iUnion_fin_le _ _) (measureReal_iUnion_fin_le _ _)
        _ ≤ (∑ _j : Fin N, C * (2 * Real.exp (-(d : ℝ) / 2048))) +
              ∑ _j : Fin N, Real.exp (-1 / (32 * h ^ 2)) :=
            add_le_add (Finset.sum_le_sum fun j _ ↦ hB₁ j) (Finset.sum_le_sum fun j _ ↦ hB₂ j)
        _ = C * (N : ℝ) * 2 * Real.exp (-(d : ℝ) / 2048) +
              (N : ℝ) * Real.exp (-1 / (32 * h ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ε / 2 := by linarith
    have hexp_le : Real.exp (-1 / (32 * h ^ 2)) ≤ ε / 4 :=
      (le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hN)).trans hh_tail
    have hemp_lower : 1 - ε / 2 ≤ (empMeasure xs ∗ ρ).real A := by
      rw [conv_real_eq_integral (empMeasure xs) ρ hA, integral_empMeasure]
      have hi (i : Fin N) : (if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0) -
          Real.exp (-1 / (32 * h ^ 2)) ≤ ρ.real ((xs i + ·) ⁻¹' A) := by
        split_ifs with hnorm_i
        · have hsub_ξ : {ξ : E | 1 / 4 ≤ h * ⟪-xs i, ξ⟫_ℝ}ᶜ ⊆
              (h • ·) ⁻¹' ((xs i + ·) ⁻¹' A) := fun ξ hξ ↦ by
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hξ
            refine Set.mem_preimage.2 (Set.mem_preimage.2 (Set.mem_iUnion.2 ⟨i, ?_⟩))
            change 1 / 2 ≤ ⟪xs i, xs i + h • ξ⟫_ℝ
            rw [inner_neg_left] at hξ
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
            linarith
          have htail := gaussian_inner_tail hh (u := -xs i) (by simpa [norm_neg] using hnorm i)
          have hm_ξ : MeasurableSet {ξ : E | 1 / 4 ≤ h * ⟪-xs i, ξ⟫_ℝ} :=
            (isClosed_le continuous_const
              (continuous_const.mul (continuous_const.inner continuous_id))).measurableSet
          have hcomp := measureReal_compl (μ := stdGaussian E) hm_ξ
          rw [probReal_univ] at hcomp
          have hpre_eq : ρ.real ((xs i + ·) ⁻¹' A) =
              (stdGaussian E).real ((h • ·) ⁻¹' ((xs i + ·) ⁻¹' A)) := by
            dsimp only [ρ]; rw [measureReal_def, scaledKernelMeasure_def,
              kernelMeasure_gaussianKernel, Measure.map_apply (continuous_const_smul h).measurable
                (hA.preimage (measurable_const_add _)), measureReal_def]
          rw [hpre_eq]; exact le_trans (by linarith) (measureReal_mono hsub_ξ)
        · linarith [measureReal_nonneg (μ := ρ) (s := (xs i + ·) ⁻¹' A),
            (Real.exp_pos (-1 / (32 * h ^ 2))).le]
      have hsum_split : (∑ i : Fin N, if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0) +
          (∑ i : Fin N, if ‖xs i‖ ^ 2 < 3 / 4 then (1 : ℝ) else 0) = (N : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have heach (i : Fin N) : (if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0) +
            (if ‖xs i‖ ^ 2 < 3 / 4 then (1 : ℝ) else 0) = 1 := by split_ifs <;> linarith
        simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have havg : 1 - ε / 4 ≤
          (N : ℝ)⁻¹ * ∑ i : Fin N, if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0 := by
        calc 1 - ε / 4 = (N : ℝ)⁻¹ * ((N : ℝ) * (1 - ε / 4)) := by field_simp [hN_pos.ne']
          _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0 :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hN_pos.le)
      calc 1 - ε / 2 ≤ (1 - ε / 4) - Real.exp (-1 / (32 * h ^ 2)) := by linarith
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
              ((if 3 / 4 ≤ ‖xs i‖ ^ 2 then (1 : ℝ) else 0) - Real.exp (-1 / (32 * h ^ 2))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; linarith
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ρ.real ((xs i + ·) ⁻¹' A) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (inv_nonneg.2 hN_pos.le)
    have htv := measureReal_sub_le_probTvDist (empMeasure xs ∗ ρ) (Q ∗ ρ) hA
    rw [blurredTvDist_of_pos _ _ _ hh]; linarith
  let g : E → ℝ := fun x ↦ if ‖x‖ ^ 2 < 3 / 4 then 1 else 0
  have hg_meas : Measurable g := Measurable.ite
    (measurableSet_lt (measurable_norm.pow_const 2) measurable_const)
    measurable_const measurable_const
  have hP_ball : ∫ x, g x ∂P ≤ ε / 8 := by
    have heq : g = (Metric.ball (0 : E) (√(3 / 4))).indicator (1 : E → ℝ) := by
      ext x; dsimp only [g]
      have hiff : ‖x‖ < √(3 / 4) ↔ ‖x‖ ^ 2 < 3 / 4 := Real.lt_sqrt (norm_nonneg _)
      split_ifs with hx
      · exact (Set.indicator_of_mem (s := Metric.ball (0 : E) (√(3 / 4)))
          (by rw [Metric.mem_ball, dist_zero_right]; exact hiff.2 hx) (1 : E → ℝ)).symm
      · exact (Set.indicator_of_notMem (s := Metric.ball (0 : E) (√(3 / 4)))
          (by rw [Metric.mem_ball, dist_zero_right]; exact mt hiff.1 hx) (1 : E → ℝ)).symm
    rw [heq, integral_indicator_one measurableSet_ball]
    have hr34 : 0 ≤ √(3 / 4 : ℝ) := Real.sqrt_nonneg _
    have hle := isBoundedBallDensity_measure_le hd hP (Metric.ball (0 : E) (√(3 / 4)))
    rw [Set.inter_eq_self_of_subset_right
      (Metric.ball_subset_ball ((Real.sqrt_le_one).2 (by norm_num))),
      Measure.addHaar_ball volume (0 : E) hr34, finrank_euclideanSpace_fin] at hle
    have hV₁_pos : 0 < (volume (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) hle
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hC (inv_nonneg.2 hV₁_pos.le)),
      ENNReal.toReal_ofReal (pow_nonneg hr34 d)] at hreal
    have halg : C * (volume (Metric.ball (0 : E) 1)).toReal⁻¹ *
        ((√(3 / 4)) ^ d * (volume (Metric.ball (0 : E) 1)).toReal) = C * (√(3 / 4)) ^ d := by
      field_simp [hV₁_pos.ne']
    exact (halg ▸ hreal).trans hd_prob
  let X : Fin N → (Fin N → E) → ℝ := fun i xs ↦ g (xs i) - ∫ y, g y ∂P
  have hX_ind : iIndepFun X (iidLaw N P) :=
    iidLaw_def N P ▸ iIndepFun_pi (X := fun _ x ↦ g x - ∫ y, g y ∂P)
      fun _ ↦ (hg_meas.sub_const _).aemeasurable
  have hX_subg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) (iidLaw N P) := by
    intro i _
    have hint_g : (iidLaw N P)[fun xs : Fin N → E ↦ g (xs i)] = ∫ y, g y ∂P := by
      rw [iidLaw_def]; nth_rw 2 [← (measurePreserving_eval (fun _ : Fin N ↦ P) i).map_eq]
      rw [integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]
    have hsub := hasSubgaussianMGF_of_mem_Icc (μ := iidLaw N P) (X := fun xs ↦ g (xs i))
      (a := 0) (b := 1) (hg_meas.comp (measurable_pi_apply i)).aemeasurable
      (.of_forall fun xs ↦ by dsimp [g]; split_ifs <;> norm_num)
    rw [show (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) by ext; norm_num] at hsub
    simpa only [X, hint_g] using hsub
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_ind hX_subg
    (show 0 ≤ (N : ℝ) * (ε / 8) by positivity)
  rw [show ((∑ _i : Fin N, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (N : ℝ) / 4 by
    push_cast; simp [Finset.sum_const, nsmul_eq_mul]; ring] at hhoeff
  have hexp_hoeff : Real.exp (-((N : ℝ) * (ε / 8)) ^ 2 / (2 * ((N : ℝ) / 4))) ≤ δ / 2 := by
    rw [show -((N : ℝ) * (ε / 8)) ^ 2 / (2 * ((N : ℝ) / 4)) = -(N : ℝ) * ε ^ 2 / 32 by
        field_simp [hN_pos.ne']; ring,
      ← Real.exp_log (show 0 < δ / 2 by positivity), Real.exp_le_exp]
    have hlog2 : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
    have hdiv : Real.log (2 / δ) ≤ (N : ℝ) * ε ^ 2 / 32 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
      calc Real.log (2 / δ) * 32 = (32 * Real.log (2 / δ) / ε ^ 2) * ε ^ 2 := by
            field_simp [hε0.ne']
        _ ≤ (N : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hN_hoeff (sq_nonneg ε)
    linarith
  have hbad_hoeff : (iidLaw N P).real
      {xs : Fin N → E | (N : ℝ) * (ε / 4) ≤ ∑ i : Fin N, g (xs i)} ≤ δ / 2 := by
    refine (measureReal_mono fun xs hx ↦ ?_).trans (hhoeff.trans hexp_hoeff)
    have hsum_exp : ∑ _i : Fin N, ∫ y, g y ∂P ≤ (N : ℝ) * (ε / 8) := by
      simpa [Finset.sum_const] using mul_le_mul_of_nonneg_left hP_ball hN_pos.le
    calc (N : ℝ) * (ε / 8) ≤ (∑ i : Fin N, g (xs i)) - ∑ _i : Fin N, ∫ y, g y ∂P := by
          linarith [show (N : ℝ) * (ε / 4) ≤ ∑ i : Fin N, g (xs i) from hx]
      _ = ∑ i : Fin N, X i xs := by simp [X, Finset.sum_sub_distrib]
  have hnorm_null (i : Fin N) : (iidLaw N P).real {xs : Fin N → E | ¬ ‖xs i‖ ≤ 1} = 0 := by
    have hpre : {xs : Fin N → E | ¬ ‖xs i‖ ≤ 1} = (fun xs : Fin N → E ↦ xs i) ⁻¹'
        (Metric.closedBall (0 : E) 1)ᶜ := by ext xs; simp [Metric.mem_closedBall, dist_zero_right]
    rw [iidLaw_def, hpre, measureReal_def, (measurePreserving_eval _ i).measure_preimage
      measurableSet_closedBall.compl.nullMeasurableSet, hP.2.1, ENNReal.toReal_zero]
  let E_good : Set (Fin N → E) :=
    {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h}
  have hE_meas : MeasurableSet E_good :=
    measurableSet_le measurable_const (measurable_blurredTvDist_emp_measure hN Q hψ hh)
  have hcompl_sub : E_goodᶜ ⊆ (⋃ i : Fin N, {xs : Fin N → E | ¬ ‖xs i‖ ≤ 1}) ∪
      {xs : Fin N → E | (N : ℝ) * (ε / 4) ≤ ∑ i : Fin N, g (xs i)} := by
    intro xs hxs; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at hnot
    exact hxs (hgood_pt xs hnot.1 (not_le.1 hnot.2))
  have hbad_le : (iidLaw N P).real E_goodᶜ ≤ δ / 2 :=
    (measureReal_mono hcompl_sub).trans ((measureReal_union_le _ _).trans ((add_le_add
      (measureReal_iUnion_fin_le _ _) hbad_hoeff).trans_eq
        (by simp only [hnorm_null, Finset.sum_const_zero, zero_add])))
  have hcomp := measureReal_compl (μ := iidLaw N P) hE_meas
  rw [probReal_univ] at hcomp; linarith

private def hardnessC₀ (ε δ C : ℝ) : ℝ := min ((ε * δ / (2 * C)) / √(2 / ε)) (√96)⁻¹
private def hardnessC₁ : ℝ := max 6144 (1 / (-Real.log (√(3 / 4))))
private def hardnessC₂ (ε δ C : ℝ) : ℝ :=
  max 2 (max (8 * C / (ε * δ)) (√(64 * δ * Real.log (2 / δ) / ε ^ 2)))

private lemma hardnessC₀_pos {ε δ C : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hC : 1 ≤ C) :
    0 < hardnessC₀ ε δ C := by dsimp [hardnessC₀]; positivity
private lemma hardnessC₁_pos : 0 < hardnessC₁ := by dsimp [hardnessC₁]; positivity
private lemma hardnessC₂_pos {ε δ C : ℝ} : 0 < hardnessC₂ ε δ C := by dsimp [hardnessC₂]; positivity

private lemma thm_hardness_lowdim_highdim_le {d n m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (_hnm : n ≤ m) {h α : ℝ} (hh : 0 < h)
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ)
    (hU : IsDFUCB (fun P Q ↦ blurredTvDist P Q (gaussianKernel d) h) α U)
    {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 1 ≤ C)
    (hn_c₂ : hardnessC₂ ε δ C ≤ (n : ℝ))
    (hh_bnd : h ≤ hardnessC₀ ε δ C * (if (d : ℝ) ≤ hardnessC₁ * Real.log (n : ℝ)
      then ((n : ℝ) ^ (2 / (d : ℝ)) * √(d : ℝ))⁻¹
      else (√(Real.log (n : ℝ)))⁻¹))
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (hP : IsBoundedBallDensity d C P) (hQ : IsBoundedBallDensity d C Q) :
    1 - α - δ ≤ (randomizedSampleLaw n m P Q).real {z | 1 - ε ≤ U z} := by
  have := hP.1; have := hQ.1; have hψ := isKernel_gaussianKernel d
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn_c₂
  have hn_8C : 8 * C / (ε * δ) ≤ (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn_c₂
  have hn_hoeff : √(64 * δ * Real.log (2 / δ) / ε ^ 2) ≤ (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn_c₂
  let N : ℕ := Nat.ceil ((n : ℝ) * ((n : ℝ) - 1) / δ)
  have hN_ge : (n : ℝ) * ((n : ℝ) - 1) / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_2 : (2 : ℝ) ≤ (N : ℝ) := ((le_div_iff₀ hδ0).2 (by nlinarith)).trans hN_ge
  have hN_pos_nat : 1 ≤ N :=
    Nat.one_le_iff_ne_zero.2 fun h0 ↦ by rw [h0, Nat.cast_zero] at hN_2; linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos_nat
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 / δ := by
    have hceil : (N : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) hδ0.le)
    have hnd : (1 : ℝ) ≤ (n : ℝ) / δ := (one_le_div hδ0).2 (by linarith)
    have hdiff : (n : ℝ) ^ 2 / δ - ((n : ℝ) * ((n : ℝ) - 1) / δ + 1) = (n : ℝ) / δ - 1 := by
      field_simp [hδ0.ne']; ring
    linarith
  have hcol_le : (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) ≤ δ / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [(div_le_iff₀ hδ0).1 hN_ge]
  have hconc : 1 - δ / 2 ≤ (iidLaw N P).real
      {xs | 1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h} := by
    split_ifs at hh_bnd with hcase
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have h1 : h ≤ ((ε * δ / (2 * C)) / √(2 / ε)) *
          ((n : ℝ) ^ (2 / (d : ℝ)) * √(d : ℝ))⁻¹ :=
        hh_bnd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      have hsqrt_eq : √(2 / ε) * √(d : ℝ) = √(2 * (d : ℝ) / ε) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hht : h * √(2 * (d : ℝ) / ε) ≤ (ε * δ / (2 * C)) * ((n : ℝ) ^ (2 / (d : ℝ)))⁻¹ := by
        refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq ?_
        rw [← hsqrt_eq]
        field_simp [(Real.sqrt_ne_zero'.2 (by positivity)), (Real.sqrt_ne_zero'.2 hd_pos)]
      have hed_pow : (ε * δ / (2 * C)) ^ d ≤ ε * δ / (2 * C) := by
        simpa using pow_le_pow_of_le_one (by positivity)
          ((div_le_one (by positivity)).2 (by nlinarith)) hd
      have hnd_pow : ((n : ℝ) ^ (2 / (d : ℝ))) ^ d = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ _ hd_pos.ne',
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hvol_bnd : C * (N : ℝ) * (h * √(2 * (d : ℝ) / ε)) ^ d ≤ ε / 2 := by
        have hpow : (h * √(2 * (d : ℝ) / ε)) ^ d ≤ (ε * δ / (2 * C)) * ((n : ℝ) ^ 2)⁻¹ :=
          (pow_le_pow_left₀ (by positivity) hht d).trans (by
            rw [mul_pow, inv_pow, hnd_pow]
            exact mul_le_mul_of_nonneg_right hed_pow (inv_nonneg.2 (sq_nonneg _)))
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hN_le (by positivity)) hpow
          (by positivity) (by positivity)).trans_eq ?_
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        have hC0 : C ≠ 0 := by linarith
        field_simp [hC0, hδ0.ne', hn0]
      rw [show {xs : Fin N → EuclideanSpace ℝ (Fin d) |
          1 - ε ≤ blurredTvDist (empMeasure xs) Q (gaussianKernel d) h} = Set.univ from
          Set.eq_univ_iff_forall.2 fun xs ↦
            hardness_case1_conc hd hN_pos_nat hh hε0 (by positivity) hQ hvol_bnd xs,
        probReal_univ]
      linarith
    · push Not at hcase
      have hh_sqrt : h ≤ (√96)⁻¹ * (√(Real.log (n : ℝ)))⁻¹ :=
        hh_bnd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hn3_bnd1 : 8 * C * (N : ℝ) / ε ≤ (n : ℝ) ^ 3 := by
        calc 8 * C * (N : ℝ) / ε ≤ 8 * C * ((n : ℝ) ^ 2 / δ) / ε :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le (by positivity)) hε0.le
          _ = (8 * C / (ε * δ)) * (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 3 := (mul_le_mul_of_nonneg_right hn_8C (sq_nonneg _)).trans_eq (by ring)
      have hn3_bnd2 : 4 * (N : ℝ) / ε ≤ (n : ℝ) ^ 3 :=
        (div_le_div_of_nonneg_right (by nlinarith) hε0.le).trans hn3_bnd1
      have hlog3 : 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      have hd_tail : C * (N : ℝ) * 2 * Real.exp (-(d : ℝ) / 2048) ≤ ε / 4 := by
        have hd_big : 2048 * Real.log (8 * C * (N : ℝ) / ε) ≤ (d : ℝ) := by
          have hl := Real.log_le_log (by positivity : 0 < 8 * C * (N : ℝ) / ε) hn3_bnd1
          rw [← hlog3] at hl
          exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (le_trans (by linarith)
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_n_pos.le).trans hcase.le))
        have hexp : Real.exp (-(d : ℝ) / 2048) ≤ ε / (8 * C * (N : ℝ)) := by
          rw [← Real.exp_log (show 0 < ε / (8 * C * (N : ℝ)) by positivity), Real.exp_le_exp,
            show Real.log (ε / (8 * C * (N : ℝ))) = -Real.log (8 * C * (N : ℝ) / ε) by
              rw [← Real.log_inv, inv_div]]
          linarith
        refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
        have hC0 : C ≠ 0 := by linarith
        field_simp [hC0, hN_pos.ne']; ring
      have hh_tail : (N : ℝ) * Real.exp (-1 / (32 * h ^ 2)) ≤ ε / 4 := by
        have hh_sq : h ^ 2 ≤ 1 / (96 * Real.log (n : ℝ)) := by
          have := pow_le_pow_left₀ hh.le hh_sqrt 2
          rwa [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt hlog_n_pos.le, ← mul_inv, inv_eq_one_div] at this
        have h96 : Real.log (4 * (N : ℝ) / ε) ≤ 1 / (32 * h ^ 2) := by
          have hmul : 96 * Real.log (n : ℝ) * h ^ 2 ≤ 1 := by
            nlinarith [(le_div_iff₀ (by positivity : 0 < 96 * Real.log (n : ℝ))).1 hh_sq]
          have hinv : 96 * Real.log (n : ℝ) ≤ 1 / h ^ 2 :=
            (le_div_iff₀ (sq_pos_of_pos hh)).2 hmul
          calc Real.log (4 * (N : ℝ) / ε) ≤ Real.log ((n : ℝ) ^ 3) :=
                Real.log_le_log (by positivity) hn3_bnd2
            _ = (96 * Real.log (n : ℝ)) / 32 := by rw [← hlog3]; ring
            _ ≤ (1 / h ^ 2) / 32 := div_le_div_of_nonneg_right hinv (by norm_num)
            _ = 1 / (32 * h ^ 2) := by ring
        have hexp : Real.exp (-1 / (32 * h ^ 2)) ≤ ε / (4 * (N : ℝ)) := by
          rw [← Real.exp_log (show 0 < ε / (4 * (N : ℝ)) by positivity), Real.exp_le_exp,
            show Real.log (ε / (4 * (N : ℝ))) = -Real.log (4 * (N : ℝ) / ε) by
              rw [← Real.log_inv, inv_div]]
          linarith [show -1 / (32 * h ^ 2) = -(1 / (32 * h ^ 2)) by ring]
        exact (mul_le_mul_of_nonneg_left hexp hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
      have hd_prob : C * (√(3 / 4)) ^ d ≤ ε / 8 := by
        have hlog_34_neg : Real.log (√(3 / 4)) < 0 :=
          Real.log_neg (Real.sqrt_pos.2 (by norm_num)) ((Real.sqrt_lt' one_pos).2 (by norm_num))
        have hn_8Ce : 8 * C / ε ≤ (n : ℝ) :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).trans hn_8C
        have hd_log : Real.log (8 * C / ε) / (-Real.log (√(3 / 4))) ≤ (d : ℝ) := by
          rw [div_eq_inv_mul, ← one_div]
          exact ((mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hn_8Ce)
            (div_nonneg zero_le_one (by linarith))).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_n_pos.le)).trans hcase.le
        have hmul_log : (d : ℝ) * Real.log (√(3 / 4)) ≤ Real.log (ε / (8 * C)) := by
          have h1 := mul_le_mul_of_nonneg_right hd_log (by linarith : 0 ≤ -Real.log (√(3 / 4)))
          rw [div_mul_cancel₀ _ (by linarith),
            show Real.log (8 * C / ε) = -Real.log (ε / (8 * C)) by
              rw [← Real.log_inv, inv_div]] at h1
          linarith
        have hpow_exp : (√(3 / 4)) ^ d ≤ ε / (8 * C) := by
          rw [← Real.rpow_natCast (√(3 / 4)) d,
            Real.rpow_def_of_pos (Real.sqrt_pos.2 (by norm_num)),
            ← Real.exp_log (show 0 < ε / (8 * C) by positivity), Real.exp_le_exp]
          simpa [mul_comm] using hmul_log
        have hC0 : C ≠ 0 := by linarith
        exact (mul_le_mul_of_nonneg_left hpow_exp (by linarith)).trans_eq (by field_simp [hC0])
      have hN_hoeff : 32 * Real.log (2 / δ) / ε ^ 2 ≤ (N : ℝ) := by
        have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).2 (by linarith))
        have hsq : 64 * δ * Real.log (2 / δ) / ε ^ 2 ≤ (n : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn_hoeff 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have h2 := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * δ)
        rw [show (64 * δ * Real.log (2 / δ) / ε ^ 2) / (2 * δ) =
          32 * Real.log (2 / δ) / ε ^ 2 by field_simp [hδ0.ne', hε0.ne']; ring] at h2
        have hnn : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
        exact h2.trans ((div_le_div_iff₀ (by positivity) hδ0).2 (by nlinarith [hnn]) |>.trans hN_ge)
      exact hardness_case2_conc hd hN_pos_nat hh hε0 hδ0 (by positivity) hP hQ
        hd_tail hh_tail hd_prob hN_hoeff
  have hres := lem_apply_sample_resample hd hn hm hN_pos_nat hψ hh U hU P Q hconc
  linarith

/-- Curse of dimensionality for Gaussian blurred total variation on `IsBoundedBallDensity d C`:
for any confidence bound `U` and `ε, δ ∈ (0, 1)`, `C ≥ 1`, there exist dimension- and
sample-size-independent constants `c₀, c₁, c₂ > 0` such that whenever `n, m ≥ c₂` and
`h ≤ c₀ · min(...)`, the UCB fails to rule out `1 - ε` with probability at least `1 - α - δ`
even for arbitrary bounded-density distributions on the unit ball. -/
theorem thm_hardness_lowdim_highdim {ε δ C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 1 ≤ C) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {d n m : ℕ}, 1 ≤ d → 1 ≤ n → 1 ≤ m → ∀ {h α : ℝ}, 0 < h →
        ∀ U : ((Fin n → EuclideanSpace ℝ (Fin d)) ×
          (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ,
          IsDFUCB (fun P Q ↦ blurredTvDist P Q (gaussianKernel d) h) α U →
          c₂ ≤ (n : ℝ) → c₂ ≤ (m : ℝ) →
          h ≤ c₀ * (if (d : ℝ) ≤ c₁ * Real.log ((min n m : ℕ) : ℝ)
            then ((min n m : ℝ) ^ (2 / (d : ℝ)) * √(d : ℝ))⁻¹
            else (√(Real.log ((min n m : ℕ) : ℝ)))⁻¹) →
          ∀ (P Q : Measure (EuclideanSpace ℝ (Fin d))),
            IsBoundedBallDensity d C P → IsBoundedBallDensity d C Q →
              1 - α - δ ≤ (randomizedSampleLaw n m P Q).real {z | 1 - ε ≤ U z} := by
  refine ⟨hardnessC₀ ε δ C, hardnessC₁, hardnessC₂ ε δ C,
    hardnessC₀_pos hε0 hδ0 hC, hardnessC₁_pos, hardnessC₂_pos, ?_⟩
  intro d n m hd hn hm h α hh U hU hnc₂ hmc₂ hh_bnd P Q hP hQ
  by_cases hnm : n ≤ m
  · rw [min_eq_left hnm, min_eq_left (Nat.cast_le.2 hnm)] at hh_bnd
    exact thm_hardness_lowdim_highdim_le hd hn hm hnm hh U hU hε0 hε1 hδ0 hδ1 hC hnc₂
      hh_bnd P Q hP hQ
  · have := hP.1; have := hQ.1
    have hmn : m ≤ n := (Nat.lt_of_not_ge hnm).le
    rw [min_eq_right hmn, min_eq_right (Nat.cast_le.2 hmn)] at hh_bnd
    let E := EuclideanSpace ℝ (Fin d)
    let e_swap : (((Fin m → E) × (Fin n → E)) × I) ≃ᵐ (((Fin n → E) × (Fin m → E)) × I) :=
      MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl I)
    let U_swap : ((Fin m → E) × (Fin n → E)) × I → ℝ := fun z ↦ U (e_swap z)
    have hmp_swap (A B : Measure E) [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
        MeasurePreserving e_swap (randomizedSampleLaw m n A B) (randomizedSampleLaw n m B A) := by
      have hcomm : MeasurePreserving (MeasurableEquiv.prodComm : (Fin m → E) × (Fin n → E) →
          (Fin n → E) × (Fin m → E)) (twoSampleLaw m n A B) (twoSampleLaw n m B A) :=
        ⟨MeasurableEquiv.prodComm.measurable,
          by rw [twoSampleLaw_def, twoSampleLaw_def]; exact Measure.prod_swap⟩
      rw [randomizedSampleLaw_def, randomizedSampleLaw_def]
      exact hcomm.prod (MeasurePreserving.id (volume : Measure I))
    have hU_swap : IsDFUCB (fun A B ↦ blurredTvDist A B (gaussianKernel d) h) α U_swap := by
      rw [isDFUCB_iff]; intro A B _ _
      have heq_set : {z | blurredTvDist A B (gaussianKernel d) h ≤ U_swap z} =
          e_swap ⁻¹' {z | blurredTvDist B A (gaussianKernel d) h ≤ U z} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, U_swap]; rw [blurredTvDist_comm A B]
      rw [heq_set, measureReal_def,
        (hmp_swap A B).measure_preimage_emb e_swap.measurableEmbedding, ← measureReal_def]
      exact (isDFUCB_iff _ _ _).1 hU B A
    have hswap_res := thm_hardness_lowdim_highdim_le hd hm hn hmn hh U_swap hU_swap hε0 hε1 hδ0 hδ1
      hC hmc₂ hh_bnd Q P hQ hP
    rwa [show {z | 1 - ε ≤ U_swap z} = e_swap ⁻¹' {z | 1 - ε ≤ U z} from rfl, measureReal_def,
      (hmp_swap Q P).measure_preimage_emb e_swap.measurableEmbedding,
      ← measureReal_def] at hswap_res

end CurseOfDimensionality

end Papers.arxiv_2602_05862
