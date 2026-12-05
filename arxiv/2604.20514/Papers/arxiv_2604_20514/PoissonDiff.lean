module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopPointProcess
public import Papers.arxiv_2604_20514.LoopMeasure

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.CompoundPoisson.Basic

/-!
# Differentiation Formula for Finite-Intensity Poisson Point Processes

Establishes the finite-intensity Poisson differentiation formula (`lem:poisson-diff`), generalized
to observables with at most exponential growth in total configuration mass so that both bounded
functionals (`lem:poisson-diff`) and unbounded loop-count observables `θ ^ measLoopCount` and
`measLoopCount` apply directly.

## Main declarations

- `Papers.arxiv_2604_20514.hasDerivWithinAt_integral_finitePoissonLawOf`:
  right-differentiability on `[0, ∞)` for exponentially bounded measurable observables.
- `Papers.arxiv_2604_20514.hasDerivAt_integral_finitePoissonLawOf`:
  two-sided differentiability on `(0, ∞)` for exponentially bounded measurable observables.
- `Papers.arxiv_2604_20514.hasDerivWithinAt_integral_finitePoissonLawOf_of_bdd`,
  `Papers.arxiv_2604_20514.hasDerivAt_integral_finitePoissonLawOf_of_bdd`:
  differentiation formula (`lem:poisson-diff`) for bounded measurable functionals.

## Source correspondence

- `main.tex`: Section 3.2 (`lem:poisson-diff`, `932–991`).
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_20514

public section

lemma finitePoissonLawOf_smul_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    let r0 : ℝ≥0 := (ν univ).toNNReal
    let Q : Measure X := (ν univ)⁻¹ • ν
    (ENNReal.ofReal s • ν).finitePoissonLawOf =
      finitePoissonLaw ⟨s * r0, mul_nonneg hs r0.2⟩ Q := by
  intro r0 Q
  by_cases hν : ν = 0
  · subst hν
    have hr0 : r0 = 0 := by simp [r0]
    rw [smul_zero, Measure.finitePoissonLawOf_zero]
    symm
    exact (congrArg (fun r ↦ finitePoissonLaw r Q)
      (show (⟨s * (r0 : ℝ), mul_nonneg hs r0.2⟩ : ℝ≥0) = 0 from by ext; simp [hr0])).trans
      (TauCeti.Probability.finitePoissonLaw_zero Q)
  · have hν_univ_ne0 : ν univ ≠ 0 := fun h ↦ hν (Measure.measure_univ_eq_zero.mp h)
    have hν_univ_lt_top : ν univ ≠ ⊤ := measure_ne_top ν univ
    by_cases hs0 : s = 0
    · subst hs0
      rw [ENNReal.ofReal_zero, zero_smul, Measure.finitePoissonLawOf_zero]
      symm
      exact (congrArg (fun r ↦ finitePoissonLaw r Q)
        (show (⟨0 * (r0 : ℝ), mul_nonneg hs r0.2⟩ : ℝ≥0) = 0 from by ext; simp)).trans
        (TauCeti.Probability.finitePoissonLaw_zero Q)
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have htot : (ENNReal.ofReal s • ν) univ = ENNReal.ofReal (s * r0) := by
        rw [smul_apply, smul_eq_mul, ← ENNReal.coe_toNNReal hν_univ_lt_top,
          ENNReal.ofReal_mul hs, ENNReal.ofReal_coe_nnreal]
      have hnn : ((ENNReal.ofReal s • ν) univ).toNNReal =
          (⟨s * r0, mul_nonneg hs r0.2⟩ : ℝ≥0) := by
        ext
        rw [htot]
        exact ENNReal.toReal_ofReal (mul_nonneg hs r0.2)
      have hnorm : (((ENNReal.ofReal s • ν) univ)⁻¹ • (ENNReal.ofReal s • ν)) = Q := by
        rw [smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl (by simp [hspos]))
          (Or.inl ENNReal.ofReal_ne_top), smul_smul, mul_assoc, mul_left_comm (ENNReal.ofReal s)⁻¹,
          ENNReal.inv_mul_cancel (by simp [hspos]) ENNReal.ofReal_ne_top, mul_one]
      rw [Measure.finitePoissonLawOf_def, hnn, hnorm]

private lemma ae_univ_convolutionPower_dirac {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (n : ℕ) :
    ∀ᵐ ξ ∂(Q.map Measure.dirac).convolutionPower n, ξ univ = (n : ℝ≥0∞) := by
  have hQ : ∀ᵐ η ∂Q.map Measure.dirac, η univ = 1 := by
    refine (ae_map_iff Measure.measurable_dirac.aemeasurable ?_).2
      (Filter.Eventually.of_forall fun x ↦ by simp)
    exact (measurableSet_singleton (1 : ℝ≥0∞)).preimage (Measure.measurable_coe MeasurableSet.univ)
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, ae_dirac_iff]
    · simp
    · exact (measurableSet_singleton ((0 : ℕ) : ℝ≥0∞)).preimage
        (Measure.measurable_coe MeasurableSet.univ)
  | succ n ih =>
    have hs : MeasurableSet {ξ : Measure X | ξ univ = ((n + 1 : ℕ) : ℝ≥0∞)} :=
      (measurableSet_singleton ((n + 1 : ℕ) : ℝ≥0∞)).preimage
        (Measure.measurable_coe MeasurableSet.univ)
    rw [Measure.convolutionPower_succ, Measure.conv,
      ae_map_iff measurable_add.aemeasurable hs, ae_iff]
    refine Measure.measure_prod_null_of_ae_null (hs.preimage measurable_add).compl ?_
    filter_upwards [ih] with ξ hξ
    change (Q.map Measure.dirac) {η | ¬(ξ + η) univ = ((n + 1 : ℕ) : ℝ≥0∞)} = 0
    rw [← ae_iff]
    filter_upwards [hQ] with η hη
    simp [add_apply, hξ, hη]

private lemma ae_isFiniteMeasure_convolutionPower_dirac {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (n : ℕ) :
    ∀ᵐ ξ ∂(Q.map Measure.dirac).convolutionPower n, IsFiniteMeasure ξ := by
  filter_upwards [ae_univ_convolutionPower_dirac Q n] with ξ hξ
  exact ⟨by rw [hξ]; exact (ENNReal.natCast_ne_top n).lt_top⟩

private lemma integrable_convolutionPower_dirac_of_bound {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    Integrable F ((Q.map Measure.dirac).convolutionPower n) := by
  refine Integrable.of_bound hFm.aestronglyMeasurable (C * R ^ n) ?_
  filter_upwards [ae_univ_convolutionPower_dirac Q n,
    ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
  have hle := hF ξ hfin
  rw [hξ, ENNReal.toReal_natCast, Nat.floor_natCast] at hle
  simpa [Real.norm_eq_abs] using hle

private lemma integral_norm_convolutionPower_dirac_le {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    ∫ ξ, ‖F ξ‖ ∂(Q.map Measure.dirac).convolutionPower n ≤ C * R ^ n := by
  have hint := (integrable_convolutionPower_dirac_of_bound Q n hFm C R hF).norm
  have hle : ∀ᵐ ξ ∂(Q.map Measure.dirac).convolutionPower n, ‖F ξ‖ ≤ C * R ^ n := by
    filter_upwards [ae_univ_convolutionPower_dirac Q n,
      ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
    have h1 := hF ξ hfin
    rw [hξ, ENNReal.toReal_natCast, Nat.floor_natCast] at h1
    simpa [Real.norm_eq_abs] using h1
  calc ∫ ξ, ‖F ξ‖ ∂(Q.map Measure.dirac).convolutionPower n
      ≤ ∫ _ξ, C * R ^ n ∂(Q.map Measure.dirac).convolutionPower n :=
        integral_mono_ae hint (integrable_const _) hle
    _ = C * R ^ n := by simp

private lemma integrable_finitePoissonLaw_of_bound {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    Integrable F (finitePoissonLaw r Q) := by
  rw [finitePoissonLaw_eq_compoundPoissonMeasure, compoundPoissonMeasure_eq_sum]
  refine integrable_sum_measure ?_ ?_
  · intro n
    exact (integrable_convolutionPower_dirac_of_bound Q n hFm C R hF).smul_measure
      ENNReal.ofReal_ne_top
  · have hterm : ∀ n : ℕ,
        ∫ ξ, ‖F ξ‖ ∂(ENNReal.ofReal (Real.exp (-r) * r ^ n / (Nat.factorial n : ℝ)) •
          (Q.map Measure.dirac).convolutionPower n) ≤
          C * Real.exp (-r) * ((r : ℝ) * R) ^ n / (Nat.factorial n : ℝ) := fun n ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hle := integral_norm_convolutionPower_dirac_le Q n hFm C R hF
      calc (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) *
            ∫ ξ, ‖F ξ‖ ∂(Q.map Measure.dirac).convolutionPower n
          ≤ (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (C * R ^ n) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C * Real.exp (-r) * ((r : ℝ) * R) ^ n / (Nat.factorial n : ℝ) := by
            rw [mul_pow]; ring
    have hsum : Summable fun n : ℕ ↦
        C * Real.exp (-r) * ((r : ℝ) * R) ^ n / (Nat.factorial n : ℝ) := by
      have hs := (Real.summable_pow_div_factorial ((r : ℝ) * R)).mul_left (C * Real.exp (-r))
      simpa only [mul_div_assoc'] using hs
    exact Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm hsum

private lemma integral_finitePoissonLaw_eq_tsum {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    ∫ ξ, F ξ ∂finitePoissonLaw r Q =
      Real.exp (-r) * ∑' n : ℕ,
        ((∫ ξ, F ξ ∂(Q.map Measure.dirac).convolutionPower n) * (r : ℝ) ^ n /
          (Nat.factorial n : ℝ)) := by
  have hint := integrable_finitePoissonLaw_of_bound r Q hFm C R hF
  rw [finitePoissonLaw_eq_compoundPoissonMeasure, compoundPoissonMeasure_eq_sum] at hint ⊢
  rw [integral_sum_measure hint, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

private lemma convolutionPower_succ_integral_dirac_swap {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (n : ℕ) {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    ∫ ξ, F ξ ∂(Q.map Measure.dirac).convolutionPower (n + 1) =
      ∫ z : X, (∫ ξ, F (ξ + Measure.dirac z) ∂(Q.map Measure.dirac).convolutionPower n) ∂Q := by
  let Pn := (Q.map Measure.dirac).convolutionPower n
  have hint_succ : Integrable F ((Q.map Measure.dirac).convolutionPower (n + 1)) :=
    integrable_convolutionPower_dirac_of_bound Q (n + 1) hFm C R hF
  rw [Measure.convolutionPower_succ] at hint_succ ⊢
  rw [integral_conv hint_succ]
  have hm2 : Measurable fun p : Measure X × X ↦ F (p.1 + Measure.dirac p.2) :=
    hFm.comp (measurable_add.comp (measurable_fst.prodMk
      (Measure.measurable_dirac.comp measurable_snd)))
  have hint_prod : Integrable (fun p : Measure X × X ↦ F (p.1 + Measure.dirac p.2))
      (Pn.prod Q) := by
    refine Integrable.of_bound hm2.aestronglyMeasurable (C * R ^ (n + 1)) ?_
    have hae_fst : ∀ᵐ p : Measure X × X ∂Pn.prod Q, p.1 univ = (n : ℝ≥0∞) :=
      (Measure.quasiMeasurePreserving_fst (μ := Pn) (ν := Q)).tendsto_ae.eventually
        (ae_univ_convolutionPower_dirac Q n)
    have hae_fin : ∀ᵐ p : Measure X × X ∂Pn.prod Q, IsFiniteMeasure p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := Pn) (ν := Q)).tendsto_ae.eventually
        (ae_isFiniteMeasure_convolutionPower_dirac Q n)
    filter_upwards [hae_fst, hae_fin] with ⟨ξ, z⟩ hξ hfin
    have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
    have h1 := hF (ξ + Measure.dirac z) hfin'
    have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
      rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one, ENNReal.toReal_natCast]
    rw [huniv, Nat.floor_natCast] at h1
    simpa [Real.norm_eq_abs] using h1
  have hstep : ∀ ξ : Measure X,
      ∫ η, F (ξ + η) ∂Q.map Measure.dirac = ∫ z : X, F (ξ + Measure.dirac z) ∂Q := fun ξ ↦ by
    have hm1 : StronglyMeasurable fun η : Measure X ↦ F (ξ + η) :=
      (hFm.comp (measurable_const_add ξ)).stronglyMeasurable
    rw [integral_map Measure.measurable_dirac.aemeasurable hm1.aestronglyMeasurable]
  calc ∫ ξ, ∫ η, F (ξ + η) ∂Q.map Measure.dirac ∂Pn
      = ∫ ξ, ∫ z : X, F (ξ + Measure.dirac z) ∂Q ∂Pn :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = ∫ z : X, ∫ ξ, F (ξ + Measure.dirac z) ∂Pn ∂Q :=
        integral_integral_swap hint_prod

private lemma integrable_shift_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) (z : X) :
    Integrable (fun ξ ↦ F (ξ + Measure.dirac z)) (finitePoissonLaw r Q) := by
  have hm_shift : Measurable fun ξ : Measure X ↦ F (ξ + Measure.dirac z) :=
    hFm.comp (measurable_add_const _)
  refine integrable_finitePoissonLaw_of_bound r Q hm_shift (C * R) R ?_
  intro ξ hfin
  have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
  have h1 := hF (ξ + Measure.dirac z) hfin'
  have huniv : ((ξ + Measure.dirac z) univ).toReal = (ξ univ).toReal + 1 := by
    rw [add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, ENNReal.toReal_add hfin.measure_univ_lt_top.ne ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hfl : Nat.floor ((ξ + Measure.dirac z) univ).toReal = Nat.floor (ξ univ).toReal + 1 := by
    rw [huniv]
    exact Nat.floor_add_one ENNReal.toReal_nonneg
  calc |F (ξ + Measure.dirac z)| ≤ C * R ^ Nat.floor ((ξ + Measure.dirac z) univ).toReal := h1
    _ = (C * R) * R ^ Nat.floor (ξ univ).toReal := by rw [hfl, pow_succ']; ring

/-- Product-measure integrability of `(ξ, z) ↦ F (ξ + δ_z) - F ξ` under exponential mass
growth. -/
lemma integrable_prod_shift_sub_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {F : Measure X → ℝ}
    (hFm : Measurable F) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    Integrable (fun p : Measure X × X ↦ F (p.1 + Measure.dirac p.2) - F p.1)
      ((finitePoissonLaw r Q).prod Q) := by
  have hm : Measurable fun p : Measure X × X ↦ F (p.1 + Measure.dirac p.2) - F p.1 :=
    (hFm.comp (measurable_add.comp (measurable_fst.prodMk
      (Measure.measurable_dirac.comp measurable_snd)))).sub (hFm.comp measurable_fst)
  have hpow : Integrable
      (fun p : Measure X × X ↦ C * (R + 1) * R ^ Nat.floor (p.1 univ).toReal)
      ((finitePoissonLaw r Q).prod Q) := by
    let g : Measure X → ℝ := fun ξ ↦ C * (R + 1) * R ^ Nat.floor (ξ univ).toReal
    have hg : Integrable g (finitePoissonLaw r Q) :=
      (integrable_pow_mass_finitePoissonLaw r Q hR).const_mul _
    exact hg.comp_fst (ν := Q)
  refine hpow.mono hm.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : Measure X × X ∂(finitePoissonLaw r Q).prod Q, IsFiniteMeasure p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := finitePoissonLaw r Q) (ν := Q)).tendsto_ae.eventually
      (ae_isFiniteMeasure_finitePoissonLaw r Q)
  filter_upwards [hae] with ⟨ξ, z⟩ hfin
  have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
  have h1 := hF (ξ + Measure.dirac z) hfin'
  have h0 := hF ξ hfin
  have huniv : ((ξ + Measure.dirac z) univ).toReal = (ξ univ).toReal + 1 := by
    rw [add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, ENNReal.toReal_add hfin.measure_univ_lt_top.ne ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hfl : Nat.floor ((ξ + Measure.dirac z) univ).toReal = Nat.floor (ξ univ).toReal + 1 := by
    rw [huniv]
    exact Nat.floor_add_one ENNReal.toReal_nonneg
  rw [hfl, pow_succ'] at h1
  have habs : |F (ξ + Measure.dirac z) - F ξ| ≤
      C * (R + 1) * R ^ Nat.floor (ξ univ).toReal := by
    calc |F (ξ + Measure.dirac z) - F ξ|
        ≤ |F (ξ + Measure.dirac z)| + |F ξ| := abs_sub _ _
      _ ≤ C * (R * R ^ Nat.floor (ξ univ).toReal) + C * R ^ Nat.floor (ξ univ).toReal :=
          add_le_add h1 h0
      _ = C * (R + 1) * R ^ Nat.floor (ξ univ).toReal := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (by positivity))
    (pow_nonneg hR _))]
  exact habs

/-- General finite-intensity Poisson differentiation formula on `[0, ∞)` (`lem:poisson-diff`
extended to observables with at most exponential growth in total mass): for `t ≥ 0`,
`s ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf` has derivative within `[0, ∞)` at `t`
equal to `∫ z, ∫ ξ, (F (ξ + δ_z) - F ξ) ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν`. -/
theorem hasDerivWithinAt_integral_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {F : Measure X → ℝ} (hFm : Measurable F)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf)
      (∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
        ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν)
      (Set.Ici 0) t := by
  by_cases hν : ν = 0
  · subst hν
    have hconst : (fun s : ℝ ↦
        ∫ ξ, F ξ ∂(ENNReal.ofReal s • (0 : Measure X)).finitePoissonLawOf) =
        fun _ ↦ F 0 := by
      ext s
      rw [smul_zero, Measure.finitePoissonLawOf_zero,
        integral_dirac' (f := F) 0 hFm.stronglyMeasurable]
    rw [hconst]
    simpa using hasDerivWithinAt_const t (Set.Ici 0) (F 0)
  · have hν_univ_ne0 : ν univ ≠ 0 := fun h ↦ hν (Measure.measure_univ_eq_zero.mp h)
    have hν_univ_lt_top : ν univ ≠ ⊤ := measure_ne_top ν univ
    let r0 : ℝ≥0 := (ν univ).toNNReal
    let Q : Measure X := (ν univ)⁻¹ • ν
    have hr0_pos : (0 : ℝ) < r0 := ENNReal.toReal_pos hν_univ_ne0 hν_univ_lt_top
    have hQ : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν_univ_ne0 hν_univ_lt_top]
    let a : ℕ → ℝ := fun n ↦ ∫ ξ, F ξ ∂(Q.map Measure.dirac).convolutionPower n
    have ha_norm : ∀ n : ℕ, ‖a n‖ ≤ C * R ^ n := fun n ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ ξ, F ξ ∂(Q.map Measure.dirac).convolutionPower n|
          ≤ ∫ ξ, ‖F ξ‖ ∂(Q.map Measure.dirac).convolutionPower n :=
            norm_integral_le_integral_norm F
        _ ≤ C * R ^ n := integral_norm_convolutionPower_dirac_le Q n hFm C R hF
    let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    let c : ℕ → ℝ := fun n ↦ a n * (r0 : ℝ) ^ n / (Nat.factorial n : ℝ)
    let g_term : ℕ → ℝ → ℝ := fun n s ↦ c n * s ^ n
    let g'_term : ℕ → ℝ → ℝ := fun n s ↦
      match n with
      | 0 => 0
      | k + 1 => (a (k + 1) * (r0 : ℝ) ^ (k + 1) / (Nat.factorial k : ℝ)) * s ^ k
    let u : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | k + 1 => (C * R ^ (k + 1) * (r0 : ℝ) ^ (k + 1) / (Nat.factorial k : ℝ)) * T ^ k
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      have hs : Summable fun k : ℕ ↦
          (C * R * (r0 : ℝ)) * ((R * (r0 : ℝ) * T) ^ k / (Nat.factorial k : ℝ)) :=
        (Real.summable_pow_div_factorial (R * (r0 : ℝ) * T)).mul_left (C * R * (r0 : ℝ))
      refine hs.congr fun k ↦ ?_
      dsimp only [u]
      rw [pow_succ', pow_succ', mul_pow, mul_pow]
      ring
    have hg_deriv : ∀ n y, y ∈ Set.Ioo (-T) T → HasDerivAt (g_term n) (g'_term n y) y := by
      intro n y _
      cases n with
      | zero =>
        simpa [g_term, g'_term] using hasDerivAt_const y (c 0)
      | succ k =>
        have hd : HasDerivAt (fun s : ℝ ↦ c (k + 1) * s ^ (k + 1))
            (c (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k)) y :=
          (hasDerivAt_pow (k + 1) y).const_mul (c (k + 1))
        refine hd.congr_deriv ?_
        dsimp only [g'_term, c]
        rw [Nat.factorial_succ]
        push_cast
        have hk0 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    have hg'_bound : ∀ n y, y ∈ Set.Ioo (-T) T → ‖g'_term n y‖ ≤ u n := by
      intro n y hy
      cases n with
      | zero => simp [g'_term, u]
      | succ k =>
        have hy_abs : |y| ≤ T := (abs_lt.2 hy).le
        dsimp only [g'_term, u]
        rw [norm_mul, norm_div, Real.norm_natCast, norm_mul, norm_pow, norm_pow,
          Real.norm_of_nonneg hr0_pos.le, Real.norm_eq_abs]
        calc (|a (k + 1)| * (r0 : ℝ) ^ (k + 1) / (Nat.factorial k : ℝ)) * |y| ^ k
            ≤ ((C * R ^ (k + 1)) * (r0 : ℝ) ^ (k + 1) / (Nat.factorial k : ℝ)) * T ^ k := by
              gcongr
              exact ha_norm (k + 1)
          _ = (C * R ^ (k + 1) * (r0 : ℝ) ^ (k + 1) / (Nat.factorial k : ℝ)) * T ^ k := by ring
    have hg0_sum : Summable fun n ↦ g_term n 0 := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [g_term, zero_pow hn0]
    let g : ℝ → ℝ := fun s ↦ ∑' n : ℕ, g_term n s
    have ht_mem : t ∈ Set.Ioo (-T) T := ⟨by linarith, by linarith⟩
    have hdg : HasDerivAt g (∑' n : ℕ, g'_term n t) t :=
      hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
        hg_deriv hg'_bound ⟨neg_lt_zero.mpr hT, hT⟩ hg0_sum ht_mem
    have hsum_g : Summable fun n : ℕ ↦ g_term n t :=
      summable_of_summable_hasDerivAt_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
        hg_deriv hg'_bound ⟨neg_lt_zero.mpr hT, hT⟩ hg0_sum ht_mem
    have hsum_g' : Summable fun n : ℕ ↦ g'_term n t :=
      Summable.of_norm_bounded hu_sum fun n ↦ hg'_bound n t ht_mem
    have hsum_shift : Summable fun n : ℕ ↦ g'_term (n + 1) t :=
      (summable_nat_add_iff 1).2 hsum_g'
    have hdg_shift : HasDerivAt g (∑' n : ℕ, g'_term (n + 1) t) t := by
      convert hdg using 1
      rw [Summable.tsum_eq_zero_add hsum_g']
      simp [g'_term]
    have hdexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * (r0 : ℝ))))
        (-(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ)))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s * (r0 : ℝ))) (-(r0 : ℝ)) t := by
        convert ((hasDerivAt_id' t).mul_const (r0 : ℝ)).neg using 1
        ring
      convert hlin.exp using 1
      ring
    have hdprod : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * (r0 : ℝ))) * g s)
        (-(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))) * g t +
          Real.exp (-(t * (r0 : ℝ))) * ∑' n : ℕ, g'_term (n + 1) t) t := by
      convert hdexp.mul hdg_shift using 1
    have heq_on : ∀ s ∈ Set.Ici (0 : ℝ),
        (fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf) s =
          (fun s : ℝ ↦ Real.exp (-(s * (r0 : ℝ))) * g s) s := by
      intro s hs
      have hs0 : 0 ≤ s := hs
      let rs : ℝ≥0 := ⟨s * r0, mul_nonneg hs0 r0.2⟩
      dsimp only
      rw [finitePoissonLawOf_smul_eq ν hs0]
      change ∫ ξ, F ξ ∂finitePoissonLaw rs Q = _
      rw [integral_finitePoissonLaw_eq_tsum rs Q hFm C R hF]
      congr 1
      refine tsum_congr fun n ↦ ?_
      dsimp only [g_term, c, a]
      have hrs : (rs : ℝ) = s * (r0 : ℝ) := rfl
      rw [hrs, mul_pow]
      ring
    have hdw := (hdprod.hasDerivWithinAt (s := Set.Ici 0)).congr heq_on (heq_on t ht)
    have hderiv_eq :
        -(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))) * g t +
          Real.exp (-(t * (r0 : ℝ))) * ∑' n : ℕ, g'_term (n + 1) t =
        ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
          ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν := by
      let rt : ℝ≥0 := ⟨t * r0, mul_nonneg ht r0.2⟩
      rw [finitePoissonLawOf_smul_eq ν ht]
      change _ = ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂finitePoissonLaw rt Q ∂ν
      have hν_eq : ν = (r0 : ℝ≥0∞) • Q := by
        dsimp only [Q, r0]
        rw [ENNReal.coe_toNNReal hν_univ_lt_top, smul_smul,
          ENNReal.mul_inv_cancel hν_univ_ne0 hν_univ_lt_top, one_smul]
      have hν_int :
          ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂finitePoissonLaw rt Q ∂ν =
          (r0 : ℝ) *
            ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂finitePoissonLaw rt Q ∂Q := by
        conv_lhs => rw [hν_eq]
        rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
      rw [hν_int]
      have hterm_diff : ∀ n : ℕ,
          a (n + 1) - a n =
            ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
              ∂(Q.map Measure.dirac).convolutionPower n ∂Q := fun n ↦ by
        let Pn := (Q.map Measure.dirac).convolutionPower n
        have ha_succ : a (n + 1) =
            ∫ z : X, ∫ ξ, F (ξ + Measure.dirac z) ∂Pn ∂Q :=
          convolutionPower_succ_integral_dirac_swap Q n hFm C R hF
        have ha_curr : a n = ∫ _z : X, ∫ ξ, F ξ ∂Pn ∂Q := by
          simp [a, Pn]
        have hint1 : Integrable (fun z : X ↦ ∫ ξ, F (ξ + Measure.dirac z) ∂Pn) Q := by
          refine Integrable.of_bound ?_ (C * R ^ (n + 1)) ?_
          · have hm_prod : Measurable fun p : X × Measure X ↦ F (p.2 + Measure.dirac p.1) :=
              hFm.comp (measurable_add.comp (measurable_snd.prodMk
                (Measure.measurable_dirac.comp measurable_fst)))
            exact (stronglyMeasurable_iff_measurable.mpr
              hm_prod).integral_prod_right'.aestronglyMeasurable
          · refine Filter.Eventually.of_forall fun z ↦ ?_
            have hm_z : Measurable fun ξ : Measure X ↦ F (ξ + Measure.dirac z) :=
              hFm.comp (measurable_add_const _)
            have hint_z : Integrable (fun ξ ↦ ‖F (ξ + Measure.dirac z)‖) Pn := by
              refine Integrable.of_bound hm_z.norm.aestronglyMeasurable (C * R ^ (n + 1)) ?_
              filter_upwards [ae_univ_convolutionPower_dirac Q n,
                ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
              have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
              have h1 := hF (ξ + Measure.dirac z) hfin'
              have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
                rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
                  Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one, ENNReal.toReal_natCast]
              rw [huniv, Nat.floor_natCast] at h1
              simpa [Real.norm_eq_abs] using h1
            have hle_z : ∀ᵐ ξ ∂Pn, ‖F (ξ + Measure.dirac z)‖ ≤ C * R ^ (n + 1) := by
              filter_upwards [ae_univ_convolutionPower_dirac Q n,
                ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
              have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
              have h1 := hF (ξ + Measure.dirac z) hfin'
              have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
                rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
                  Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one, ENNReal.toReal_natCast]
              rw [huniv, Nat.floor_natCast] at h1
              simpa [Real.norm_eq_abs] using h1
            calc ‖∫ ξ, F (ξ + Measure.dirac z) ∂Pn‖
                ≤ ∫ ξ, ‖F (ξ + Measure.dirac z)‖ ∂Pn := norm_integral_le_integral_norm _
              _ ≤ ∫ _ξ, C * R ^ (n + 1) ∂Pn :=
                  integral_mono_ae hint_z (integrable_const _) hle_z
              _ = C * R ^ (n + 1) := by simp
        have hint2 : Integrable (fun _z : X ↦ ∫ ξ, F ξ ∂Pn) Q := integrable_const _
        rw [ha_succ, ha_curr, ← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        have hm_z : Measurable fun ξ : Measure X ↦ F (ξ + Measure.dirac z) :=
          hFm.comp (measurable_add_const _)
        have hint_z1 : Integrable (fun ξ ↦ F (ξ + Measure.dirac z)) Pn := by
          refine Integrable.of_bound hm_z.aestronglyMeasurable (C * R ^ (n + 1)) ?_
          filter_upwards [ae_univ_convolutionPower_dirac Q n,
            ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
          have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
          have h1 := hF (ξ + Measure.dirac z) hfin'
          have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
            rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
              Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one, ENNReal.toReal_natCast]
          rw [huniv, Nat.floor_natCast] at h1
          simpa [Real.norm_eq_abs] using h1
        have hint_z0 : Integrable F Pn :=
          integrable_convolutionPower_dirac_of_bound Q n hFm C R hF
        exact (integral_sub hint_z1 hint_z0).symm
      let w : ℕ → ℝ := fun n ↦ Real.exp (-rt) * (rt : ℝ) ^ n / (Nat.factorial n : ℝ)
      have hlhs :
          -(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))) * g t +
            Real.exp (-(t * (r0 : ℝ))) * ∑' n : ℕ, g'_term (n + 1) t =
          (r0 : ℝ) * ∑' n : ℕ, w n * (a (n + 1) - a n) := by
        have hg'_mul :
            Real.exp (-(t * (r0 : ℝ))) * ∑' n : ℕ, g'_term (n + 1) t =
              ∑' n : ℕ, Real.exp (-(t * (r0 : ℝ))) * g'_term (n + 1) t :=
          tsum_mul_left.symm
        have hg_mul :
            -(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))) * g t =
              ∑' n : ℕ, -(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))) * g_term n t :=
          tsum_mul_left.symm
        rw [hg'_mul, hg_mul, ← (hsum_g.mul_left (-(r0 : ℝ) * Real.exp (-(t * (r0 : ℝ))))).tsum_add
          (hsum_shift.mul_left (Real.exp (-(t * (r0 : ℝ))))), ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp only [w, g'_term, g_term, c]
        have hrt : (rt : ℝ) = t * (r0 : ℝ) := rfl
        rw [hrt, mul_pow]
        ring
      have hrhs_z : ∀ z : X,
          ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂finitePoissonLaw rt Q =
            ∑' n : ℕ, w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
              ∂(Q.map Measure.dirac).convolutionPower n := fun z ↦ by
        have hint_z1 := integrable_shift_finitePoissonLaw rt Q hFm C R hF z
        have hint_z0 := integrable_finitePoissonLaw_of_bound rt Q hFm C R hF
        have hint_sub := hint_z1.sub hint_z0
        rw [finitePoissonLaw_eq_compoundPoissonMeasure, compoundPoissonMeasure_eq_sum] at hint_sub ⊢
        change ∫ ξ, ((fun ξ ↦ F (ξ + Measure.dirac z)) - F) ξ ∂_ = _
        rw [integral_sum_measure hint_sub]
        refine tsum_congr fun n ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        rfl
      have hterm_pt : ∀ (n : ℕ) (z : X),
          ‖w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
            ∂(Q.map Measure.dirac).convolutionPower n‖ ≤
            C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n /
              (Nat.factorial n : ℝ) := fun n z ↦ by
        let Pn := (Q.map Measure.dirac).convolutionPower n
        have hw_nn : 0 ≤ w n := by dsimp [w]; positivity
        have hint_z1 : Integrable (fun ξ ↦ F (ξ + Measure.dirac z)) Pn := by
          refine Integrable.of_bound (hFm.comp (measurable_add_const _)).aestronglyMeasurable
            (C * R ^ (n + 1)) ?_
          filter_upwards [ae_univ_convolutionPower_dirac Q n,
            ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
          have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
          have h1 := hF (ξ + Measure.dirac z) hfin'
          have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
            rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
              Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one, ENNReal.toReal_natCast]
          rw [huniv, Nat.floor_natCast] at h1
          simpa [Real.norm_eq_abs] using h1
        have hint_z0 : Integrable F Pn :=
          integrable_convolutionPower_dirac_of_bound Q n hFm C R hF
        have hnorm_in : ‖∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂Pn‖ ≤
            C * (R + 1) * R ^ n := by
          rw [integral_sub hint_z1 hint_z0]
          have hle_z : ∀ᵐ ξ ∂Pn, ‖F (ξ + Measure.dirac z)‖ ≤ C * R ^ (n + 1) := by
            filter_upwards [ae_univ_convolutionPower_dirac Q n,
              ae_isFiniteMeasure_convolutionPower_dirac Q n] with ξ hξ hfin
            have hfin' : IsFiniteMeasure (ξ + Measure.dirac z) := inferInstance
            have h1 := hF (ξ + Measure.dirac z) hfin'
            have huniv : ((ξ + Measure.dirac z) univ).toReal = (n + 1 : ℕ) := by
              rw [add_apply, hξ, Measure.dirac_apply' _ MeasurableSet.univ,
                Set.indicator_univ, Pi.one_apply, ← Nat.cast_add_one,
                ENNReal.toReal_natCast]
            rw [huniv, Nat.floor_natCast] at h1
            simpa [Real.norm_eq_abs] using h1
          calc ‖(∫ ξ, F (ξ + Measure.dirac z) ∂Pn) - ∫ ξ, F ξ ∂Pn‖
              ≤ ‖∫ ξ, F (ξ + Measure.dirac z) ∂Pn‖ + ‖∫ ξ, F ξ ∂Pn‖ := norm_sub_le _ _
            _ ≤ (∫ ξ, ‖F (ξ + Measure.dirac z)‖ ∂Pn) + ∫ ξ, ‖F ξ‖ ∂Pn :=
                add_le_add (norm_integral_le_integral_norm _)
                  (norm_integral_le_integral_norm _)
            _ ≤ C * R ^ (n + 1) + C * R ^ n := by
                refine add_le_add ?_
                  (integral_norm_convolutionPower_dirac_le Q n hFm C R hF)
                calc ∫ ξ, ‖F (ξ + Measure.dirac z)‖ ∂Pn
                    ≤ ∫ _ξ, C * R ^ (n + 1) ∂Pn :=
                      integral_mono_ae hint_z1.norm (integrable_const _) hle_z
                  _ = C * R ^ (n + 1) := by simp
            _ = C * (R + 1) * R ^ n := by rw [pow_succ']; ring
        calc ‖w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂Pn‖
            = w n * ‖∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂Pn‖ := by
              rw [norm_mul, Real.norm_of_nonneg hw_nn]
          _ ≤ w n * (C * (R + 1) * R ^ n) := mul_le_mul_of_nonneg_left hnorm_in hw_nn
          _ = C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n /
                (Nat.factorial n : ℝ) := by
              dsimp only [w]; rw [mul_pow]; ring
      have hterm_meas : ∀ n : ℕ, AEStronglyMeasurable
          (fun z : X ↦ w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
            ∂(Q.map Measure.dirac).convolutionPower n) Q := fun n ↦ by
        have hm_prod : Measurable fun p : X × Measure X ↦ F (p.2 + Measure.dirac p.1) - F p.2 :=
          (hFm.comp (measurable_add.comp (measurable_snd.prodMk
            (Measure.measurable_dirac.comp measurable_fst)))).sub (hFm.comp measurable_snd)
        exact ((stronglyMeasurable_iff_measurable.mpr hm_prod).integral_prod_right'.const_mul
          (w n)).aestronglyMeasurable
      have hterm_int : ∀ n : ℕ, Integrable
          (fun z : X ↦ w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
            ∂(Q.map Measure.dirac).convolutionPower n) Q := fun n ↦
        Integrable.of_bound (hterm_meas n) _ (Filter.Eventually.of_forall (hterm_pt n))
      have hterm_bound : Summable fun n : ℕ ↦
          ∫ z : X, ‖w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
            ∂(Q.map Measure.dirac).convolutionPower n‖ ∂Q := by
        have hle_n : ∀ n : ℕ,
            ∫ z : X, ‖w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
              ∂(Q.map Measure.dirac).convolutionPower n‖ ∂Q ≤
              C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n /
                (Nat.factorial n : ℝ) := fun n ↦ by
          calc ∫ z : X, ‖w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
                  ∂(Q.map Measure.dirac).convolutionPower n‖ ∂Q
              ≤ ∫ _z : X, C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n /
                  (Nat.factorial n : ℝ) ∂Q :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall (hterm_pt n))
            _ = C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n /
                  (Nat.factorial n : ℝ) := by simp
        have hsum_bd : Summable fun n : ℕ ↦
            C * (R + 1) * Real.exp (-rt) * ((rt : ℝ) * R) ^ n / (Nat.factorial n : ℝ) := by
          have hs := (Real.summable_pow_div_factorial ((rt : ℝ) * R)).mul_left
            (C * (R + 1) * Real.exp (-rt))
          simpa only [mul_div_assoc'] using hs
        exact Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle_n hsum_bd
      have hint_tsum := integral_tsum_of_summable_integral_norm hterm_int hterm_bound
      rw [hlhs]
      congr 1
      calc ∑' n : ℕ, w n * (a (n + 1) - a n)
          = ∑' n : ℕ, ∫ z : X, (w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
              ∂(Q.map Measure.dirac).convolutionPower n) ∂Q := by
            refine tsum_congr fun n ↦ ?_
            rw [hterm_diff n, integral_const_mul]
        _ = ∫ z : X, (∑' n : ℕ, w n * ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
              ∂(Q.map Measure.dirac).convolutionPower n) ∂Q := hint_tsum
        _ = ∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ) ∂finitePoissonLaw rt Q ∂Q :=
            integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (hrhs_z z).symm)
    exact hdw.congr_deriv hderiv_eq

/-- General finite-intensity Poisson differentiation formula on `(0, ∞)` (`lem:poisson-diff`
extended to observables with at most exponential growth in total mass): for `t > 0`,
`s ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf` has `HasDerivAt` at `t` equal to
`∫ z, ∫ ξ, (F (ξ + δ_z) - F ξ) ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν`. -/
theorem hasDerivAt_integral_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {F : Measure X → ℝ} (hFm : Measurable F)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ →
      |F ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf)
      (∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
        ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν) t :=
  (hasDerivWithinAt_integral_finitePoissonLawOf ν hFm hC hR hF ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Differentiation formula for a finite-intensity Poisson process** (`lem:poisson-diff`,
`main.tex:932–991`): right-differentiability on `[0, ∞)` (including the right derivative at
`t = 0`) for any bounded measurable functional `F` on measures. -/
theorem hasDerivWithinAt_integral_finitePoissonLawOf_of_bdd {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {F : Measure X → ℝ} (hFm : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ → |F ξ| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf)
      (∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
        ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν)
      (Set.Ici 0) t :=
  hasDerivWithinAt_integral_finitePoissonLawOf ν hFm hC zero_le_one
    (fun ξ hfin ↦ by simpa only [one_pow, mul_one] using hF ξ hfin) ht

/-- **Differentiation formula for a finite-intensity Poisson process** (`lem:poisson-diff`,
`main.tex:932–991`): differentiability on `(0, ∞)` for any bounded measurable functional `F`. -/
theorem hasDerivAt_integral_finitePoissonLawOf_of_bdd {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {F : Measure X → ℝ} (hFm : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ ξ : Measure X, IsFiniteMeasure ξ → |F ξ| ≤ C)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ ξ, F ξ ∂(ENNReal.ofReal s • ν).finitePoissonLawOf)
      (∫ z : X, ∫ ξ, (F (ξ + Measure.dirac z) - F ξ)
        ∂(ENNReal.ofReal t • ν).finitePoissonLawOf ∂ν) t :=
  hasDerivAt_integral_finitePoissonLawOf ν hFm hC zero_le_one
    (fun ξ hfin ↦ by simpa only [one_pow, mul_one] using hF ξ hfin) ht

end

end Papers.arxiv_2604_20514
