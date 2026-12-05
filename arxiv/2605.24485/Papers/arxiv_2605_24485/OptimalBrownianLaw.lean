/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.OptimalBrownianCharFun

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Girsanov Brownian Law of `optBrownian` under `optWienerMeasure`

Extends the sub-horizon characteristic-function identity from `OptimalBrownianCharFun` to all
`0 ≤ s ≤ t` and proves that `optBrownian f β lam t₀ T₀ x` is an independent continuous
`d`-dimensional filtered Brownian motion with respect to `canonWienerFiltration d` under
`optWienerMeasure f β lam t₀ T₀ x`, using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `isIndepFilteredBrownian_optBrownian`: full `IsIndepFilteredBrownian` law of `optBrownian`
  under `optWienerMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace

section Helpers

private lemma continuous_sum_finset {X ι R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α ι R : Type*} {l : Filter α} [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) {f : ι → α → R} {b : ι → R}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma meas_prodMk {Ω α β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ (f ω, g ω)) := by
  let _ : MeasurableSpace Ω := m; exact hf.prodMk hg

private lemma meas_mul_complex {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℂ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ f ω * g ω) :=
  continuous_mul.measurable.comp (meas_prodMk hf hg)

private lemma meas_indicator_one_complex {Ω : Type*} {m : MeasurableSpace Ω}
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    Measurable[m] (A.indicator (fun _ : Ω ↦ (1 : ℂ))) :=
  (@measurable_const ℂ Ω _ m 1).indicator hA

private lemma norm_indicator_one_le {Ω : Type*} (A : Set Ω) (ω : Ω) :
    ‖A.indicator (fun _ ↦ (1 : ℂ)) ω‖ ≤ 1 := by
  by_cases hω : ω ∈ A <;> simp [hω]

private lemma norm_indicator_mul_cexp_I_le {Ω : Type*} (A : Set Ω) {ι : Type*} (s : Finset ι)
    (ξ g : ι → ℝ) (ω : Ω) :
    ‖A.indicator (fun _ ↦ (1 : ℂ)) ω *
      Complex.exp (Complex.I * ∑ j ∈ s, (ξ j : ℂ) * (g j : ℂ))‖ ≤ 1 := by
  have hsum : Complex.I * ∑ j ∈ s, (ξ j : ℂ) * (g j : ℂ) =
      ((∑ j ∈ s, ξ j * g j : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hsum, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_indicator_one_le A ω

end Helpers

/-! ### 4. Extension of the Characteristic-Function Identity to All `0 ≤ s ≤ t` -/

section Extension

variable {d : ℕ}

private lemma integral_cexp_gaussianPi (v : ℝ≥0) (ξ : Fin d → ℝ) :
    ∫ w : Fin d → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      Complex.exp (-(((v : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  have hch := MeasureTheory.charFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 v) (WithLp.toLp 2 ξ)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((inner ℝ y (WithLp.toLp 2 ξ) : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)
  rw [charFun_apply,
    integral_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable
    hcont.aestronglyMeasurable] at hch
  simp_rw [fun w : Fin d → ℝ ↦ show ((inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 ξ) : ℝ) : ℂ) *
      Complex.I = Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ) by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, mul_comm _ Complex.I, Complex.ofReal_sum, Complex.ofReal_mul]] at hch
  rw [hch]; simp_rw [ProbabilityTheory.charFun_gaussianReal]; rw [← Complex.exp_sum]
  congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]; push_cast; ring

private lemma integral_mul_cexp_canonBrownian_sub_optWiener
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ u t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hδu : T₀ - t₀ ≤ u) (hut : u ≤ t)
    (x : EuclideanSpace ℝ (Fin d))
    {Z : CanonWienerSpace d → ℂ} (hZ_m : Measurable[canonWienerFiltration d u] Z)
    (hZ_bd : ∀ ω, ‖Z ω‖ ≤ 1) (ξ : Fin d → ℝ) :
    ∫ ω, Z ω * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
        ((canonBrownian j t ω - canonBrownian j u ω : ℝ) : ℂ))
      ∂(optWienerMeasure f β lam t₀ T₀ x) =
      (∫ ω, Z ω ∂(optWienerMeasure f β lam t₀ T₀ x)) *
        Complex.exp (-((((t - u : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  have _ := isProbabilityMeasure_canonWienerMeasure d
  set P := canonWienerMeasure d; set δ : ℝ≥0 := T₀ - t₀
  have hRN_meas : Measurable (fun ω ↦ ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_optRadonNikodym hf β lam t₀ T₀ x)
  have hRN_filt : Measurable[canonWienerFiltration d u] (optRadonNikodym f β lam t₀ T₀ x) := by
    rw [show optRadonNikodym f β lam t₀ T₀ x = fun ω ↦
        gibbsDensity f (T₀ : ℝ) β lam (optProcess β t₀ x ((t₀ : ℝ) + (δ : ℝ)) ω) /
          hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x from
      funext fun ω ↦ by rw [optRadonNikodym_of_lt f β lam htT, show (t₀ : ℝ) + (δ : ℝ) = (T₀ : ℝ)
        by rw [NNReal.coe_sub htT.le]; ring]]
    exact ((((Real.continuous_exp.comp
      (continuous_const.mul hf.contDiff.continuous)).div_const _).div_const _).measurable.comp
      (measurable_optProcess_filtration β t₀ x δ)).mono ((canonWienerFiltration d).mono hδu) le_rfl
  let Y : CanonWienerSpace d → ℂ := fun ω ↦ Z ω * (optRadonNikodym f β lam t₀ T₀ x ω : ℂ)
  have hY_m : Measurable[canonWienerFiltration d u] Y :=
    meas_mul_complex hZ_m (Complex.continuous_ofReal.measurable.comp hRN_filt)
  set B : ℝ := Real.exp (-invTemp (T₀ : ℝ) β lam * minVal f) / partitionFunc f (T₀ : ℝ) β lam
  let Φ : ℂ → (Fin d → ℝ) → ℂ := fun y w ↦
    y * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (w j : ℂ))
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    continuous_fst.mul (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_sum_finset _ fun j _ ↦ continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))))
  have hInt : Integrable (fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j t ω - canonBrownian j u ω)) P :=
    (integrable_const (B / hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x)).mono'
      (hΦ_cont.measurable.comp ((hY_m.mono ((canonWienerFiltration d).le u) le_rfl).prodMk
        (measurable_pi_iff.mpr fun j ↦
          (measurable_canonBrownian j t).sub (measurable_canonBrownian j u)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Φ, Y]
        have hsum : Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
              ((canonBrownian j t ω - canonBrownian j u ω : ℝ) : ℂ) =
            ((∑ j : Fin d, ξ j * (canonBrownian j t ω - canonBrownian j u ω) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        have hRN_le : optRadonNikodym f β lam t₀ T₀ x ω ≤
            B / hLambda f (T₀ : ℝ) β lam (t₀ : ℝ) x := by
          rw [optRadonNikodym_of_lt f β lam htT]
          exact div_le_div_of_nonneg_right (gibbsDensity_le hf hT hβ hlam _)
            (hLambda_pos hf hT hβ hlam (NNReal.coe_lt_coe.2 htT) x).le
        rw [norm_mul, norm_mul, hsum, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (optRadonNikodym_pos hf hT hβ hlam x ω).le]
        simpa using mul_le_mul (hZ_bd ω) hRN_le
          (optRadonNikodym_pos hf hT hβ hlam x ω).le zero_le_one)
  rw [optWienerMeasure_def, integral_withDensity_eq_integral_toReal_smul hRN_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hRN_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun ω ↦ (ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)).toReal •
        (Z ω * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((canonBrownian j t ω - canonBrownian j u ω : ℝ) : ℂ)))) =
      fun ω ↦ Φ (Y ω) (fun j ↦ canonBrownian j t ω - canonBrownian j u ω) from funext fun ω ↦ by
        dsimp only [Φ, Y]
        rw [ENNReal.toReal_ofReal (optRadonNikodym_pos hf hT hβ hlam x ω).le,
          Complex.real_smul]; ring,
    show (fun ω ↦ (ENNReal.ofReal (optRadonNikodym f β lam t₀ T₀ x ω)).toReal • Z ω) = Y from
      funext fun ω ↦ by
        dsimp only [Y]
        rw [ENNReal.toReal_ofReal (optRadonNikodym_pos hf hT hβ hlam x ω).le,
          Complex.real_smul]; ring,
    integral_comp_indep_canonBrownian hut hY_m hΦ_cont.stronglyMeasurable hInt]
  simp_rw [fun ω ↦ show (∫ w : Fin d → ℝ, Φ (Y ω) w
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - u))) =
      Y ω * Complex.exp (-((((t - u : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) by
    dsimp only [Φ]; rw [integral_const_mul, integral_cexp_gaussianPi]]
  rw [integral_mul_const]

private lemma optBrownian_sub_eq_canon_of_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (β lam : ℝ) {t₀ T₀ u t : ℝ≥0} (hδu : T₀ - t₀ ≤ u) (hut : u ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (ω : CanonWienerSpace d) :
    optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j u ω =
      canonBrownian j t ω - canonBrownian j u ω := by
  rw [optBrownian_apply, optBrownian_apply, min_eq_right (hδu.trans hut), min_eq_right hδu]; ring

private lemma integral_indicator_cexp_optBrownian_sub_at_delta
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hsδ : s < T₀ - t₀) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (CanonWienerSpace d)} (hA : MeasurableSet[canonWienerFiltration d s] A)
    (ξ : Fin d → ℝ) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j (T₀ - t₀) ω -
            optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))
      ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ((optWienerMeasure f β lam t₀ T₀ x).real A : ℂ) *
        Complex.exp (-((((T₀ - t₀ - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  set Q := optWienerMeasure f β lam t₀ T₀ x; set δ : ℝ≥0 := T₀ - t₀
  let tn : ℕ → ℝ≥0 := fun n ↦ s + (δ - s) * (1 - 1 / ((n + 2 : ℕ) : ℝ≥0))
  have htn_coe : ∀ n : ℕ, (tn n : ℝ) = (s : ℝ) + ((δ : ℝ) - (s : ℝ)) *
      (1 - 1 / ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
    have hn1 : (1 : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ≥0) < ((n + 2 : ℕ) : ℝ≥0))).2
        (by exact_mod_cast (by omega : 1 ≤ n + 2))
    dsimp only [tn]
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hsδ.le, NNReal.coe_sub hn1,
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  have htn_gt : ∀ n : ℕ, s < tn n := fun n ↦ by
    rw [← NNReal.coe_lt_coe, htn_coe n]
    have hsub : 0 < (δ : ℝ) - (s : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hsδ)
    have hlt1 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : 1 < n + 2))
    nlinarith
  have htn_lt : ∀ n : ℕ, tn n < δ := fun n ↦ by
    rw [← NNReal.coe_lt_coe, htn_coe n]
    have hsub : 0 < (δ : ℝ) - (s : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hsδ)
    have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  have htn_tend : Tendsto tn atTop (𝓝 δ) := by
    rw [← NNReal.tendsto_coe, show (fun n ↦ (tn n : ℝ)) = _ from funext htn_coe]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)).comp
        (tendsto_add_atTop_nat 1)
    simpa [sub_zero, mul_one, add_sub_cancel] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)) :
        Tendsto (fun n : ℕ ↦ (s : ℝ) + ((δ : ℝ) - (s : ℝ)) * (1 - 1 / ((n + 2 : ℕ) : ℝ)))
          atTop (𝓝 ((s : ℝ) + ((δ : ℝ) - (s : ℝ)) * (1 - 0))))
  have hlhs_tend : Tendsto (fun n : ℕ ↦
      ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j (tn n) ω -
            optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ)) ∂Q)
      atTop (𝓝 (∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j δ ω -
            optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ)) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦
        ((measurable_indicator_cexp_optBrownian hf hT hβ hlam htT.le (htn_gt n).le x hA ξ).mono
          ((canonWienerFiltration d).le _) le_rfl).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ norm_indicator_mul_cexp_I_le A Finset.univ ξ _ ω) ?_
    filter_upwards [ae_all_iff.2 fun j ↦ ae_continuous_optBrownian hf hT hβ hlam htT.le x j] with
      ω hω
    exact tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul (tendsto_sum_finset _ fun j _ ↦ tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((((hω j).tendsto δ).comp htn_tend).sub tendsto_const_nhds)))))
  have hrhs_tend : Tendsto (fun n : ℕ ↦ (Q.real A : ℂ) *
        Complex.exp (-((((tn n - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)))
      atTop (𝓝 ((Q.real A : ℂ) *
        Complex.exp (-((((δ - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)))) :=
    tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((NNReal.continuous_coe.continuousAt.tendsto.comp
          (htn_tend.sub tendsto_const_nhds)).mul tendsto_const_nhds).div_const 2)).neg))
  have hstep : ∀ n : ℕ, ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j (tn n) ω -
            optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) *
        Complex.exp (-((((tn n - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) :=
    fun n ↦ integral_indicator_cexp_optBrownian_sub_of_lt_delta hf hT hβ hlam htT
      (htn_gt n) (htn_lt n) x hA ξ
  simp_rw [hstep] at hlhs_tend
  exact (tendsto_nhds_unique hrhs_tend hlhs_tend).symm

private lemma integral_indicator_cexp_optBrownian_sub
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (CanonWienerSpace d)} (hA : MeasurableSet[canonWienerFiltration d s] A)
    (ξ : Fin d → ℝ) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
          ((optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))
      ∂(optWienerMeasure f β lam t₀ T₀ x) =
      ((optWienerMeasure f β lam t₀ T₀ x).real A : ℂ) *
        Complex.exp (-((((t - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
  set δ : ℝ≥0 := T₀ - t₀
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp only [sub_self, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
      mul_one, tsub_self, NNReal.coe_zero, zero_mul, zero_div, neg_zero]
    rw [integral_indicator ((canonWienerFiltration d).le s A hA), setIntegral_const,
      Complex.real_smul, mul_one]
  · by_cases htδ : t < δ
    · exact integral_indicator_cexp_optBrownian_sub_of_lt_delta hf hT hβ hlam htT hst_lt htδ x hA ξ
    · push Not at htδ
      rcases htδ.eq_or_lt with rfl | hδt
      · exact integral_indicator_cexp_optBrownian_sub_at_delta hf hT hβ hlam htT hst_lt x hA ξ
      · by_cases hsδ : δ ≤ s
        · simp_rw [fun ω ↦ show A.indicator (fun _ ↦ (1 : ℂ)) ω *
              Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
                ((optBrownian f β lam t₀ T₀ x j t ω -
                  optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ)) =
              A.indicator (fun _ ↦ (1 : ℂ)) ω *
                Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
                  ((canonBrownian j t ω - canonBrownian j s ω : ℝ) : ℂ)) by
            simp_rw [optBrownian_sub_eq_canon_of_le β lam hsδ hst_lt.le x _ ω]]
          rw [integral_mul_cexp_canonBrownian_sub_optWiener hf hT hβ hlam htT hsδ hst_lt.le x
              (meas_indicator_one_complex hA) (norm_indicator_one_le A) ξ,
            integral_indicator ((canonWienerFiltration d).le s A hA), setIntegral_const,
            Complex.real_smul, mul_one]
        · push Not at hsδ
          let Z : CanonWienerSpace d → ℂ := fun ω ↦ A.indicator (fun _ ↦ (1 : ℂ)) ω *
            Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
              ((optBrownian f β lam t₀ T₀ x j δ ω - optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ))
          simp_rw [fun ω ↦ show A.indicator (fun _ ↦ (1 : ℂ)) ω *
              Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
                ((optBrownian f β lam t₀ T₀ x j t ω -
                  optBrownian f β lam t₀ T₀ x j s ω : ℝ) : ℂ)) =
              Z ω * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) *
                ((canonBrownian j t ω - canonBrownian j δ ω : ℝ) : ℂ)) by
            dsimp only [Z]; rw [mul_assoc, ← Complex.exp_add]; congr 2
            rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← optBrownian_sub_eq_canon_of_le (f := f) β lam le_rfl hδt.le x j ω]
            push_cast; ring]
          rw [integral_mul_cexp_canonBrownian_sub_optWiener hf hT hβ hlam htT le_rfl hδt.le x
              (measurable_indicator_cexp_optBrownian hf hT hβ hlam htT.le hsδ.le x hA ξ)
              (fun ω ↦ norm_indicator_mul_cexp_I_le A Finset.univ ξ _ ω) ξ,
            integral_indicator_cexp_optBrownian_sub_at_delta hf hT hβ hlam htT hsδ x hA ξ,
            mul_assoc, ← Complex.exp_add]
          congr 2
          rw [NNReal.coe_sub hsδ.le, NNReal.coe_sub hδt.le, NNReal.coe_sub hst_lt.le]
          push_cast; ring

end Extension

/-! ### 5. Assembly of `IsIndepFilteredBrownian` for `optBrownian` under `optWienerMeasure` -/

section BrownianLaw

variable {d : ℕ}

private lemma map_restrict_optBrownian_sub_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ s t : ℝ≥0}
    (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ < T₀) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (CanonWienerSpace d)} (hA : MeasurableSet[canonWienerFiltration d s] A) :
    ((optWienerMeasure f β lam t₀ T₀ x).restrict A).map
        (fun ω (j : Fin d) ↦ optBrownian f β lam t₀ T₀ x j t ω -
          optBrownian f β lam t₀ T₀ x j s ω) =
      (optWienerMeasure f β lam t₀ T₀ x A) •
        Measure.pi (fun _ : Fin d ↦ gaussianReal 0 (t - s)) := by
  have _ := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
  set Q := optWienerMeasure f β lam t₀ T₀ x
  set V : CanonWienerSpace d → (Fin d → ℝ) := fun ω j ↦
    optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω
  have hV_m : Measurable V := measurable_pi_iff.mpr fun j ↦
    ((adapted_optBrownian hf hT hβ hlam htT.le x j t).mono ((canonWienerFiltration d).le _)
      le_rfl).sub
    ((adapted_optBrownian hf hT hβ hlam htT.le x j s).mono ((canonWienerFiltration d).le _) le_rfl)
  have htoLp_m : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hofLp_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  set μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := (Q.restrict A).map (WithLp.toLp 2 ∘ V)
  set μ₂ : Measure (EuclideanSpace ℝ (Fin d)) :=
    Q A • (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2)
  have _ : IsFiniteMeasure μ₁ := by dsimp only [μ₁]; infer_instance
  have _ : IsFiniteMeasure μ₂ := ⟨by
    dsimp only [μ₂]
    rw [smul_apply, smul_eq_mul, Measure.map_apply htoLp_m MeasurableSet.univ,
      preimage_univ, measure_univ, mul_one]
    exact measure_lt_top Q A⟩
  have hch_eq : charFun μ₁ = charFun μ₂ := by
    funext ξ_lp; set ξ : Fin d → ℝ := ξ_lp.ofLp
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (((inner ℝ y ξ_lp : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)
    have h1 : charFun μ₁ ξ_lp = (Q.real A : ℂ) *
        Complex.exp (-((((t - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
      dsimp only [μ₁]
      rw [charFun_apply, integral_map (htoLp_m.comp hV_m).aemeasurable hcont.aestronglyMeasurable,
        ← integral_indicator ((canonWienerFiltration d).le s A hA)]
      dsimp only [Function.comp_apply]
      simp_rw [fun ω ↦ show A.indicator (fun ω ↦
            Complex.exp (((inner ℝ (WithLp.toLp 2 (V ω)) ξ_lp : ℝ) : ℂ) * Complex.I)) ω =
          A.indicator (fun _ ↦ (1 : ℂ)) ω *
            Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * ((V ω j : ℝ) : ℂ)) by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
          congr 1; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp only [star_trivial, mul_comm _ Complex.I, Complex.ofReal_sum,
            Complex.ofReal_mul]; rfl
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]]
      exact integral_indicator_cexp_optBrownian_sub hf hT hβ hlam htT hst x hA ξ
    have h2 : charFun μ₂ ξ_lp = (Q.real A : ℂ) *
        Complex.exp (-((((t - s : ℝ≥0) : ℝ) * (∑ j : Fin d, (ξ j) ^ 2) / 2 : ℝ) : ℂ)) := by
      dsimp only [μ₂]
      rw [charFun_apply, integral_smul_measure, Complex.real_smul, ← Measure.real_def,
        ← charFun_apply, MeasureTheory.charFun_pi]
      congr 1; simp_rw [ProbabilityTheory.charFun_gaussianReal]; rw [← Complex.exp_sum]; congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]; push_cast; rfl
    rw [h1, h2]
  have hmap := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)))
    (Measure.ext_of_charFun hch_eq)
  dsimp only [μ₁, μ₂] at hmap
  rw [Measure.map_map hofLp_m (htoLp_m.comp hV_m), Measure.map_smul _ hofLp_m.aemeasurable,
    Measure.map_map hofLp_m htoLp_m,
    show (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ (WithLp.toLp 2 ∘ V) = V from
      funext fun _ ↦ rfl,
    show (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2 = id from
      funext fun _ ↦ rfl, Measure.map_id] at hmap
  exact hmap

/-- The Girsanov-shifted Brownian motion `optBrownian f β lam t₀ T₀ x` is an independent
continuous `d`-dimensional filtered Brownian motion with respect to `canonWienerFiltration d`
under the tilted Wiener measure `optWienerMeasure f β lam t₀ T₀ x`. -/
theorem isIndepFilteredBrownian_optBrownian
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : BasicAssumptions f)
    {β lam : ℝ} {t₀ T₀ : ℝ≥0} (hT : 0 < (T₀ : ℝ)) (hβ : 0 < β) (hlam : 0 < lam)
    (htT : t₀ ≤ T₀) (x : EuclideanSpace ℝ (Fin d)) :
    IsIndepFilteredBrownian (canonWienerFiltration d)
      (optBrownian f β lam t₀ T₀ x) (optWienerMeasure f β lam t₀ T₀ x) := by
  rcases htT.eq_or_lt with rfl | htT_lt
  · have hQ : optWienerMeasure f β lam t₀ t₀ x = canonWienerMeasure d := by
      rw [optWienerMeasure_def, show (fun ω ↦ ENNReal.ofReal (optRadonNikodym f β lam t₀ t₀ x ω)) =
        1 by ext ω; simp [optRadonNikodym_def], withDensity_one]
    have hB : optBrownian f β lam t₀ t₀ x = canonBrownian := by
      funext i r ω; simp [optBrownian_apply]
    rw [hQ, hB]; exact isIndepFilteredBrownian_canonBrownian d
  · have hprob := isProbabilityMeasure_optWienerMeasure hf t₀ hT hβ hlam x
    set Q := optWienerMeasure f β lam t₀ T₀ x
    have hV_m : ∀ s t : ℝ≥0, Measurable (fun ω (j : Fin d) ↦
        optBrownian f β lam t₀ T₀ x j t ω - optBrownian f β lam t₀ T₀ x j s ω) := fun s t ↦
      measurable_pi_iff.mpr fun j ↦
        ((adapted_optBrownian hf hT hβ hlam htT x j t).mono ((canonWienerFiltration d).le _)
          le_rfl).sub
        ((adapted_optBrownian hf hT hβ hlam htT x j s).mono ((canonWienerFiltration d).le _) le_rfl)
    have hlaw_vec : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Q.map (fun ω (j : Fin d) ↦ optBrownian f β lam t₀ T₀ x j t ω -
          optBrownian f β lam t₀ T₀ x j s ω) =
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) := fun s t hst ↦ by
      simpa [Measure.restrict_univ, measure_univ] using
        map_restrict_optBrownian_sub_eq hf hT hβ hlam htT_lt hst x MeasurableSet.univ
    have hlaw_coord : ∀ (i : Fin d) ⦃s t : ℝ≥0⦄, s ≤ t →
        HasLaw (optBrownian f β lam t₀ T₀ x i t - optBrownian f β lam t₀ T₀ x i s)
          (gaussianReal 0 (t - s)) Q := fun i s t hst ↦ by
      refine ⟨((measurable_pi_apply i).comp (hV_m s t)).aemeasurable.congr
        (ae_of_all _ fun _ ↦ rfl), ?_⟩
      rw [show optBrownian f β lam t₀ T₀ x i t - optBrownian f β lam t₀ T₀ x i s =
          Function.eval i ∘ (fun ω (j : Fin d) ↦ optBrownian f β lam t₀ T₀ x j t ω -
            optBrownian f β lam t₀ T₀ x j s ω) from funext fun _ ↦ rfl,
        ← Measure.map_map (measurable_pi_apply i) (hV_m s t), hlaw_vec hst]
      exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 (t - s)) i).map_eq
    have hindep_past : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω (j : Fin d) ↦ optBrownian f β lam t₀ T₀ x j t ω -
          optBrownian f β lam t₀ T₀ x j s ω) inferInstance) (canonWienerFiltration d s) Q :=
      fun s t hst ↦ by
        rw [Indep_iff]; rintro _ A ⟨E, hE, rfl⟩ hA
        have h1 := congrArg (fun μ : Measure (Fin d → ℝ) ↦ μ E)
          (map_restrict_optBrownian_sub_eq hf hT hβ hlam htT_lt hst x hA)
        rw [Measure.map_apply (hV_m s t) hE, Measure.restrict_apply (hV_m s t hE), smul_apply,
          smul_eq_mul, ← hlaw_vec hst, Measure.map_apply (hV_m s t) hE, mul_comm] at h1
        exact h1
    refine
      { isProbability := hprob
        coord := fun i ↦ (adapted_optBrownian hf hT hβ hlam htT x i).isFilteredPreBrownianReal
          (ae_of_all _ (optBrownian_zero f β lam t₀ T₀ x i))
          (fun s t hst ↦ hlaw_coord i hst)
          (fun s t hst ↦ indep_of_indep_of_le_left (hindep_past hst) (by
            rw [show optBrownian f β lam t₀ T₀ x i t - optBrownian f β lam t₀ T₀ x i s =
                Function.eval i ∘ (fun ω (j : Fin d) ↦ optBrownian f β lam t₀ T₀ x j t ω -
                  optBrownian f β lam t₀ T₀ x j s ω) from funext fun _ ↦ rfl,
              ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le))
        ae_continuous := fun i ↦ ae_continuous_optBrownian hf hT hβ hlam htT x i
        iIndep_sub := fun s t hst ↦ by
          change iIndepFun (fun j ↦ optBrownian f β lam t₀ T₀ x j t -
            optBrownian f β lam t₀ T₀ x j s) Q
          rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hlaw_coord j hst).aemeasurable)]
          change Q.map (fun ω j ↦ optBrownian f β lam t₀ T₀ x j t ω -
            optBrownian f β lam t₀ T₀ x j s ω) = _
          rw [hlaw_vec hst]; congr 1; funext j; exact (hlaw_coord j hst).map_eq.symm
        indep_sub_past := hindep_past }

end BrownianLaw

end Papers.arxiv_2605_24485

end
