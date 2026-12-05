module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TradeOffFunction
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Privacy-Profile, $(\varepsilon, \delta)$-DP, and $f$-DP Tail Reductions

This module formalizes Subsection 3.2 and Appendix B of Su, Su, and Wang (*A Sieve-Accelerated
Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial Census*,
`arXiv:2606.29835v1`), reducing both the $(\varepsilon, \delta)$-DP hockey-stick profile and the
$f$-DP trade-off curve for composed discrete Gaussian mechanisms to weighted tail probabilities:

1. **`censusNullMeasure`, `censusAltMeasure`**: the product discrete Gaussian distributions
   $\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ and
   $\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)$.
2. **`lemma_privacy_profile`**: log-likelihood-ratio hockey-stick divergence representation
   (`lemma:privacy-profile`) and reflection symmetry.
3. **`prop_eps_delta_curve`**: exact $(\varepsilon, \delta)$-DP curve reduction
   (`prop:eps_delta_curve`).
4. **`alphaCurve`, `betaCurve`, `prop_f_dp_curve`, `prop_f_dp_curve_interior`**: exact
   Neyman–Pearson parametric formulation and completeness of the $f$-DP curve (`prop:f_dp_curve`).

## Main declarations

- `Papers.arxiv_2606_29835.censusNullMeasure`, `Papers.arxiv_2606_29835.censusAltMeasure`
- `Papers.arxiv_2606_29835.lemma_privacy_profile`,
  `Papers.arxiv_2606_29835.prop_eps_delta_curve`
- `Papers.arxiv_2606_29835.alphaCurve`, `Papers.arxiv_2606_29835.betaCurve`,
  `Papers.arxiv_2606_29835.prop_f_dp_curve`,
  `Papers.arxiv_2606_29835.prop_f_dp_curve_interior`

## Source correspondence

- `arxiv_sections/03_foundation.tex` (`lemma:privacy-profile`, `prop:eps_delta_curve`,
  `prop:f_dp_curve`) and `arxiv_sections/08_appendix.tex` (`sec:proof_foundation`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-- Null-hypothesis product discrete Gaussian measure
$\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ on $\mathbb{Z}^m$. -/
def censusNullMeasure {m : ℕ} (σ : Fin m → ℝ) : Measure (Fin m → ℤ) :=
  Measure.pi fun i ↦ discreteGaussianMeasure 0 (σ i)

/-- Alternative-hypothesis product discrete Gaussian measure
$\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)$ on $\mathbb{Z}^m$. -/
def censusAltMeasure {m : ℕ} (σ : Fin m → ℝ) : Measure (Fin m → ℤ) :=
  Measure.pi fun i ↦ discreteGaussianMeasure 1 (σ i)

private lemma pi_discreteGaussian_singleton_pos {m : ℕ} (c : ℝ) (σ : Fin m → ℝ)
    (hσ : ∀ i, 0 < σ i) (x : Fin m → ℤ) :
    0 < (Measure.pi fun i ↦ discreteGaussianMeasure c (σ i)) {x} := by
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure c (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure c (hσ i)
  rw [Measure.pi_singleton, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (discreteGaussianMeasure_singleton_pos c (hσ i) (x i)).ne'

private lemma pi_discreteGaussian_ac {m : ℕ} (c₁ c₂ : ℝ) (σ : Fin m → ℝ) (hσ : ∀ i, 0 < σ i) :
    (Measure.pi fun i ↦ discreteGaussianMeasure c₁ (σ i)) ≪
      (Measure.pi fun i ↦ discreteGaussianMeasure c₂ (σ i)) := by
  intro s hs
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs
    exact absurd h0 (pi_discreteGaussian_singleton_pos c₂ σ hσ x).ne'
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma isProbabilityMeasure_censusNull {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsProbabilityMeasure (censusNullMeasure σ) := by
  unfold censusNullMeasure
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  infer_instance

private lemma isProbabilityMeasure_censusAlt {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsProbabilityMeasure (censusAltMeasure σ) := by
  unfold censusAltMeasure
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 1 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 1 (hσ i)
  infer_instance

private lemma discreteGaussian_llr_one_zero (k : ℤ) {s : ℝ} (hs : 0 < s) :
    llr (discreteGaussianMeasure 1 s) (discreteGaussianMeasure 0 s) k =
      ((k : ℝ) - 1 / 2) / s ^ 2 := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  have := isProbabilityMeasure_discreteGaussianMeasure 1 hs
  have h0_ne : discreteGaussianMeasure 0 s {k} ≠ 0 :=
    (discreteGaussianMeasure_singleton_pos 0 hs k).ne'
  rw [Measure.llr_eq_log_real_div_real_singleton _ _ k h0_ne (measure_ne_top _ _),
    discreteGaussianMeasure_real_singleton 1 hs k,
    discreteGaussianMeasure_real_singleton 0 hs k,
    discreteGaussianWeightReal_def, discreteGaussianWeightReal_def]
  have hZ : Real.gaussianLatticeSum 1 s = Real.gaussianLatticeSum 0 s := by
    simpa [zero_add] using Real.gaussianLatticeSum_add_intCast 0 1 s
  have hZpos : 0 < Real.gaussianLatticeSum 0 s := Real.gaussianLatticeSum_pos 0 hs.ne'
  rw [hZ, div_div_div_cancel_right₀ hZpos.ne', ← Real.exp_sub, Real.log_exp]
  field_simp [hs.ne']; ring

private lemma census_llr_eq_sum {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (x : Fin m → ℤ) :
    llr (censusAltMeasure σ) (censusNullMeasure σ) x = ∑ i : Fin m,
      llr (discreteGaussianMeasure 1 (σ i)) (discreteGaussianMeasure 0 (σ i)) (x i) := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 1 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 1 (hσ i)
  have hP_pos : 0 < censusNullMeasure σ {x} := pi_discreteGaussian_singleton_pos 0 σ hσ x
  rw [Measure.llr_eq_log_real_div_real_singleton _ _ x hP_pos.ne' (measure_ne_top _ _)]
  have hpiQ : (censusAltMeasure σ).real {x} =
      ∏ i : Fin m, (discreteGaussianMeasure 1 (σ i)).real {x i} := by
    unfold censusAltMeasure
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  have hpiP : (censusNullMeasure σ).real {x} =
      ∏ i : Fin m, (discreteGaussianMeasure 0 (σ i)).real {x i} := by
    unfold censusNullMeasure
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  have hne1 (i : Fin m) : (discreteGaussianMeasure 1 (σ i)).real {x i} ≠ 0 := by
    rw [discreteGaussianMeasure_real_singleton 1 (hσ i)]
    exact (discreteGaussianWeightReal_pos 1 (hσ i).ne' (x i)).ne'
  have hne0 (i : Fin m) : (discreteGaussianMeasure 0 (σ i)).real {x i} ≠ 0 := by
    rw [discreteGaussianMeasure_real_singleton 0 (hσ i)]
    exact (discreteGaussianWeightReal_pos 0 (hσ i).ne' (x i)).ne'
  rw [hpiQ, hpiP, ← Finset.prod_div_distrib,
    Real.log_prod fun i _ ↦ div_ne_zero (hne1 i) (hne0 i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Measure.llr_eq_log_real_div_real_singleton _ _ (x i)
    (discreteGaussianMeasure_singleton_pos 0 (hσ i) (x i)).ne' (measure_ne_top _ _)).symm

private lemma census_llr_formula {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2) (x : Fin m → ℤ) :
    llr (censusAltMeasure σ) (censusNullMeasure σ) x =
      ρ * ((∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)) - 1) := by
  rw [census_llr_eq_sum hσ x]
  simp_rw [discreteGaussian_llr_one_zero _ (hσ _)]
  have h1 : ∑ i : Fin m, ((x i : ℝ) - 1 / 2) / σ i ^ 2 =
      ρ * (∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)) -
        (ρ / 2) * (∑ i : Fin m, 1 / (ρ * σ i ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hρ.ne', (hσ i).ne']
  rw [h1, hsum]; ring

private lemma census_map_reflect {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    (censusNullMeasure σ).map (fun x i ↦ 1 - x i) = censusAltMeasure σ := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 1 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 1 (hσ i)
  let T : (Fin m → ℤ) → (Fin m → ℤ) := fun x i ↦ 1 - x i
  have hT_meas : Measurable T :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hT_inv : Function.Involutive T := fun x ↦ by ext i; dsimp [T]; ring
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hpre : T ⁻¹' {y} = {T y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, hT_inv x], fun h ↦ by rw [h, hT_inv y]⟩
  rw [Measure.map_apply hT_meas (measurableSet_singleton y), hpre]
  unfold censusNullMeasure censusAltMeasure
  rw [Measure.pi_singleton, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [discreteGaussianMeasure_singleton 0 (hσ i), discreteGaussianMeasure_singleton 1 (hσ i),
    discreteGaussianWeight_def, discreteGaussianWeight_def]
  congr 1
  rw [discreteGaussianWeightReal_def, discreteGaussianWeightReal_def]
  have hZ : Real.gaussianLatticeSum 1 (σ i) = Real.gaussianLatticeSum 0 (σ i) := by
    simpa [zero_add] using Real.gaussianLatticeSum_add_intCast 0 1 (σ i)
  rw [hZ]; congr 2; dsimp [T]; push_cast; ring

private lemma census_map_add_one {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    (censusNullMeasure σ).map (fun x i ↦ x i + 1) = censusAltMeasure σ := by
  have (i : Fin m) : IsProbabilityMeasure (discreteGaussianMeasure 0 (σ i)) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 (hσ i)
  have hmap : Measure.pi (fun i : Fin m ↦ (discreteGaussianMeasure 0 (σ i)).map (· + 1)) =
      (Measure.pi fun i : Fin m ↦ discreteGaussianMeasure 0 (σ i)).map (fun x i ↦ x i + 1) :=
    (Measure.pi_map_pi fun i ↦ (measurable_id.add_const (1 : ℤ)).aemeasurable).symm
  unfold censusNullMeasure censusAltMeasure
  rw [← hmap]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  exact (map_add_const_discreteGaussianMeasure 0 (σ i) 1).trans (by norm_num)

private lemma census_hockeyStick_symm {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (ε : ℝ) :
    expHockeyStickDiv (censusNullMeasure σ) (censusAltMeasure σ) ε =
      expHockeyStickDiv (censusAltMeasure σ) (censusNullMeasure σ) ε := by
  let T : (Fin m → ℤ) → (Fin m → ℤ) := fun x i ↦ 1 - x i
  have hT_meas : Measurable T :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hT_inv : Function.Involutive T := fun x ↦ by ext i; dsimp [T]; ring
  have hmap1 : (censusNullMeasure σ).map T = censusAltMeasure σ := census_map_reflect hσ
  have hmap2 : (censusAltMeasure σ).map T = censusNullMeasure σ := by
    rw [← hmap1, Measure.map_map hT_meas hT_meas]
    have hid : T ∘ T = id := funext hT_inv
    rw [hid, Measure.map_id]
  rw [expHockeyStickDiv_def, expHockeyStickDiv_def]
  congr 1; ext r; constructor <;> rintro ⟨E, hE, rfl⟩ <;> refine ⟨T ⁻¹' E, hE.preimage hT_meas, ?_⟩
  · simp only [measureReal_def]
    rw [← Measure.map_apply hT_meas hE, ← Measure.map_apply hT_meas hE, hmap1, hmap2]
  · simp only [measureReal_def]
    rw [← Measure.map_apply hT_meas hE, ← Measure.map_apply hT_meas hE, hmap1, hmap2]

/-- **Log-likelihood-ratio privacy-profile identity (`lemma:privacy-profile`)**: for positive noise
parameters $\sigma_1, \dots, \sigma_m > 0$, the hockey-stick divergence between
$\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(1, \sigma_i^2)$ and
$\prod_{i=1}^m \mathcal{N}_{\mathbb{Z}}(0, \sigma_i^2)$ equals
$$Q(\{\sum_i \ell_i > \varepsilon\}) - e^\varepsilon P(\{\sum_i \ell_i > \varepsilon\}),$$
and by reflection symmetry equals
`expHockeyStickDiv (censusNullMeasure σ) (censusAltMeasure σ) ε`. -/
theorem lemma_privacy_profile {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (ε : ℝ) :
    expHockeyStickDiv (censusAltMeasure σ) (censusNullMeasure σ) ε =
        (censusAltMeasure σ).real
          {x | ε < ∑ i : Fin m,
            llr (discreteGaussianMeasure 1 (σ i)) (discreteGaussianMeasure 0 (σ i)) (x i)} -
        Real.exp ε * (censusNullMeasure σ).real
          {x | ε < ∑ i : Fin m,
            llr (discreteGaussianMeasure 1 (σ i)) (discreteGaussianMeasure 0 (σ i)) (x i)} ∧
      expHockeyStickDiv (censusNullMeasure σ) (censusAltMeasure σ) ε =
        expHockeyStickDiv (censusAltMeasure σ) (censusNullMeasure σ) ε := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  refine ⟨?_, census_hockeyStick_symm hσ ε⟩
  rw [expHockeyStickDiv_eq_llr_tail (censusAltMeasure σ) (censusNullMeasure σ)
    (pi_discreteGaussian_ac 1 0 σ hσ) (pi_discreteGaussian_ac 0 1 σ hσ) ε]
  have hset : {x : Fin m → ℤ | ε < llr (censusAltMeasure σ) (censusNullMeasure σ) x} =
      {x | ε < ∑ i : Fin m,
        llr (discreteGaussianMeasure 1 (σ i)) (discreteGaussianMeasure 0 (σ i)) (x i)} := by
    ext x; simp [census_llr_eq_sum hσ x]
  rw [hset]

/-- **Exact $(\varepsilon, \delta)$-DP curve (`prop:eps_delta_curve`)**: for
$a_i = 1 / (\rho \sigma_i^2)$ with $\sum_{i=1}^m a_i = 2$, the hockey-stick profile between
`censusNullMeasure σ` and `censusAltMeasure σ` equals
$$\mathbb{P}\!\left(\sum_{i=1}^m a_i X_i > \frac{\varepsilon}{\rho} - 1\right) - e^\varepsilon
\mathbb{P}\!\left(\sum_{i=1}^m a_i X_i > \frac{\varepsilon}{\rho} + 1\right).$$ -/
theorem prop_eps_delta_curve {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2) (ε : ℝ) :
    expHockeyStickDiv (censusAltMeasure σ) (censusNullMeasure σ) ε =
      (censusNullMeasure σ).real
          {x | ε / ρ - 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)} -
        Real.exp ε * (censusNullMeasure σ).real
          {x | ε / ρ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)} := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  let a : Fin m → ℝ := fun i ↦ 1 / (ρ * σ i ^ 2)
  rw [(lemma_privacy_profile hσ ε).1]
  have hset1 : {x : Fin m → ℤ | ε < ∑ i : Fin m,
      llr (discreteGaussianMeasure 1 (σ i)) (discreteGaussianMeasure 0 (σ i)) (x i)} =
      {x : Fin m → ℤ | ε / ρ + 1 < ∑ i : Fin m, a i * (x i : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← census_llr_eq_sum hσ x, census_llr_formula hσ hρ hsum x]
    constructor <;> intro h <;> nlinarith [div_mul_cancel₀ ε hρ.ne']
  rw [hset1]
  congr 1
  let f : (Fin m → ℤ) → (Fin m → ℤ) := fun x i ↦ x i + 1
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const
  have hS : MeasurableSet {x : Fin m → ℤ | ε / ρ + 1 < ∑ i : Fin m, a i * (x i : ℝ)} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_from_top.comp (measurable_pi_apply i)))
  rw [← census_map_add_one hσ, measureReal_def, Measure.map_apply hf_meas hS, ← measureReal_def]
  congr 1; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
  have hshift : ∑ i : Fin m, a i * ((x i + 1 : ℤ) : ℝ) =
      (∑ i : Fin m, a i * (x i : ℝ)) + 2 := by
    calc
      ∑ i : Fin m, a i * ((x i + 1 : ℤ) : ℝ)
          = ∑ i : Fin m, (a i * (x i : ℝ) + a i) :=
        Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      _ = (∑ i : Fin m, a i * (x i : ℝ)) + ∑ i : Fin m, a i := Finset.sum_add_distrib
      _ = (∑ i : Fin m, a i * (x i : ℝ)) + 2 := by rw [hsum]
  rw [hshift]; constructor <;> intro h <;> linarith

/-- Parametric Type I error curve $\alpha_{kl}(\zeta)$ for the discrete Gaussian product test
(`prop:f_dp_curve`). -/
def alphaCurve {m : ℕ} (σ : Fin m → ℝ) (ρ ζ c : ℝ) : ℝ :=
  (censusNullMeasure σ).real {x | ζ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)} +
    c * (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ + 1}

/-- Definitional unfolding of `alphaCurve`. -/
lemma alphaCurve_def {m : ℕ} (σ : Fin m → ℝ) (ρ ζ c : ℝ) :
    alphaCurve σ ρ ζ c =
      (censusNullMeasure σ).real {x | ζ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)} +
        c * (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ + 1} :=
  rfl

/-- Parametric Type II error curve $\beta_{kl}(\zeta)$ for the discrete Gaussian product test
(`prop:f_dp_curve`). -/
def betaCurve {m : ℕ} (σ : Fin m → ℝ) (ρ ζ c : ℝ) : ℝ :=
  (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) ≤ ζ - 1} -
    c * (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ - 1}

/-- Definitional unfolding of `betaCurve`. -/
lemma betaCurve_def {m : ℕ} (σ : Fin m → ℝ) (ρ ζ c : ℝ) :
    betaCurve σ ρ ζ c =
      (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) ≤ ζ - 1} -
        c * (censusNullMeasure σ).real {x | ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ - 1} :=
  rfl

private lemma census_npTest_eq_threshold {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2) (ζ c : ℝ) :
    npTest (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp (ρ * ζ)) c =
      fun x ↦ if ζ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) then 1
        else if ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ + 1 then c else 0 := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  ext x
  let P₀ := censusNullMeasure σ
  let P₁ := censusAltMeasure σ
  have hP0_pos : 0 < P₀ {x} := pi_discreteGaussian_singleton_pos 0 σ hσ x
  have hP1_pos : 0 < P₁ {x} := pi_discreteGaussian_singleton_pos 1 σ hσ x
  have hP0_real : 0 < P₀.real {x} := ENNReal.toReal_pos hP0_pos.ne' (measure_ne_top _ _)
  have hP1_real : 0 < P₁.real {x} := ENNReal.toReal_pos hP1_pos.ne' (measure_ne_top _ _)
  have hsum_pos : 0 < (P₀ + P₁) {x} := by
    rw [add_apply]; exact lt_of_lt_of_le hP0_pos le_self_add
  have hsum_ne : (P₀ + P₁) {x} ≠ 0 := hsum_pos.ne'
  have hsum_top : (P₀ + P₁) {x} ≠ ∞ := measure_ne_top _ _
  have hden_pos : 0 < (P₀ + P₁).real {x} := ENNReal.toReal_pos hsum_ne hsum_top
  have hp0 : (P₀.rnDeriv (P₀ + P₁) x).toReal = P₀.real {x} / (P₀ + P₁).real {x} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hsum_ne hsum_top, ENNReal.toReal_div,
      measureReal_def, measureReal_def]
  have hp1 : (P₁.rnDeriv (P₀ + P₁) x).toReal = P₁.real {x} / (P₀ + P₁).real {x} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hsum_ne hsum_top, ENNReal.toReal_div,
      measureReal_def, measureReal_def]
  have hlog : P₁.real {x} / P₀.real {x} =
      Real.exp (ρ * ((∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)) - 1)) := by
    rw [← census_llr_formula hσ hρ hsum x]
    change P₁.real {x} / P₀.real {x} = Real.exp (llr P₁ P₀ x)
    rw [Measure.llr_eq_log_real_div_real_singleton P₁ P₀ x hP0_pos.ne' (measure_ne_top _ _),
      Real.exp_log (div_pos hP1_real hP0_real)]
  have hlt_iff : Real.exp (ρ * ζ) * (P₀.rnDeriv (P₀ + P₁) x).toReal <
      (P₁.rnDeriv (P₀ + P₁) x).toReal ↔
      ζ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) := by
    rw [hp0, hp1, mul_div_assoc', div_lt_div_iff_of_pos_right hden_pos,
      ← lt_div_iff₀ hP0_real, hlog, Real.exp_lt_exp]
    constructor <;> intro h <;> nlinarith
  have heq_iff : Real.exp (ρ * ζ) * (P₀.rnDeriv (P₀ + P₁) x).toReal =
      (P₁.rnDeriv (P₀ + P₁) x).toReal ↔
      ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ + 1 := by
    rw [hp0, hp1, mul_div_assoc', div_eq_div_iff hden_pos.ne' hden_pos.ne',
      mul_right_cancel_iff_of_pos hden_pos, ← eq_div_iff hP0_real.ne', hlog, Real.exp_eq_exp]
    constructor <;> intro h
    · have := mul_left_cancel₀ hρ.ne' h; linarith
    · rw [h]; ring
  dsimp only [P₀, P₁] at hlt_iff heq_iff
  rw [npTest_apply]
  by_cases hA : ζ + 1 < ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hlt_iff.mpr hA) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn)]
  · by_cases hB : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ) = ζ + 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hlt_iff.mp h) hA),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (heq_iff.mpr hB) hn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hlt_iff.mp h) hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd (heq_iff.mp h) hB),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hB)]

private lemma testPower_threshold_null_alt {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2) (ζ c : ℝ) :
    testPower (npTest (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp (ρ * ζ)) c)
        (censusNullMeasure σ) = alphaCurve σ ρ ζ c ∧
      1 - testPower (npTest (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp (ρ * ζ)) c)
        (censusAltMeasure σ) = betaCurve σ ρ ζ c := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  let S : (Fin m → ℤ) → ℝ := fun x ↦ ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * (x i : ℝ)
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_from_top.comp (measurable_pi_apply i))
  let A : Set (Fin m → ℤ) := {x | ζ + 1 < S x}
  let B : Set (Fin m → ℤ) := {x | S x = ζ + 1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hS_meas
  have hB : MeasurableSet B := measurableSet_eq_fun hS_meas measurable_const
  have hfun : npTest (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp (ρ * ζ)) c =
      fun x ↦ A.indicator (fun _ ↦ (1 : ℝ)) x + c * B.indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [census_npTest_eq_threshold hσ hρ hsum]
    ext x
    by_cases h1 : ζ + 1 < S x
    · have h2 : S x ≠ ζ + 1 := h1.ne'
      have hxA : x ∈ A := h1
      have hxB : x ∉ B := h2
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), Set.indicator_of_mem hxA,
        Set.indicator_of_notMem hxB]; ring
    · by_cases h2 : S x = ζ + 1
      · have hxA : x ∉ A := h1
        have hxB : x ∈ B := h2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
          Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB]; ring
      · have hxA : x ∉ A := h1
        have hxB : x ∉ B := h2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB]; ring
  have hpow (μ : Measure (Fin m → ℤ)) [IsProbabilityMeasure μ] :
      testPower (npTest (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp (ρ * ζ)) c) μ =
        μ.real A + c * μ.real B := by
    rw [testPower_def, hfun,
      integral_add (Integrable.indicator (integrable_const 1) hA)
        ((Integrable.indicator (integrable_const 1) hB).const_mul c),
      integral_const_mul, integral_indicator hA, integral_indicator hB, measureReal_def,
      measureReal_def]
    simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  constructor
  · exact hpow (censusNullMeasure σ)
  · rw [hpow (censusAltMeasure σ)]
    let f : (Fin m → ℤ) → (Fin m → ℤ) := fun x i ↦ x i + 1
    have hf_meas : Measurable f :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const
    have hshift : ∀ x, S (f x) = S x + 2 := fun x ↦ by
      dsimp [S, f]
      calc
        ∑ i : Fin m, 1 / (ρ * σ i ^ 2) * ((x i + 1 : ℤ) : ℝ)
            = ∑ i : Fin m, (1 / (ρ * σ i ^ 2) * (x i : ℝ) + 1 / (ρ * σ i ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        _ = S x + ∑ i : Fin m, 1 / (ρ * σ i ^ 2) := Finset.sum_add_distrib
        _ = S x + 2 := by rw [hsum]
    have hAltA : (censusAltMeasure σ).real A = (censusNullMeasure σ).real {x | ζ - 1 < S x} := by
      rw [← census_map_add_one hσ, measureReal_def, Measure.map_apply hf_meas hA,
        ← measureReal_def]
      congr 1; ext x; simp only [mem_preimage, mem_ofPred_eq, A, hshift]
      constructor <;> intro h <;> linarith
    have hAltB : (censusAltMeasure σ).real B = (censusNullMeasure σ).real {x | S x = ζ - 1} := by
      rw [← census_map_add_one hσ, measureReal_def, Measure.map_apply hf_meas hB,
        ← measureReal_def]
      congr 1; ext x; simp only [mem_preimage, mem_ofPred_eq, B, hshift]
      constructor <;> intro h <;> linarith
    have hcompl : 1 - (censusNullMeasure σ).real {x | ζ - 1 < S x} =
        (censusNullMeasure σ).real {x | S x ≤ ζ - 1} := by
      have hC : {x | S x ≤ ζ - 1} = {x | ζ - 1 < S x}ᶜ := by ext x; simp
      rw [hC, measureReal_compl (measurableSet_lt measurable_const hS_meas),
        show (censusNullMeasure σ).real Set.univ = 1 by simp [measureReal_def]]
    rw [hAltA, hAltB, betaCurve_def]; linarith

/-- **Numerical formulation of the exact $f$-DP curve (`prop:f_dp_curve`)**: for every threshold
$\zeta \in \mathbb{R}$ and tie-breaking weight $c \in [0, 1]$, the Neyman–Pearson test achieves
$T(P, Q)\bigl(\alpha_{kl}(\zeta, c)\bigr) = \beta_{kl}(\zeta, c)$. -/
theorem prop_f_dp_curve {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2)
    (ζ : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    tradeOff (censusNullMeasure σ) (censusAltMeasure σ) (alphaCurve σ ρ ζ c) =
      betaCurve σ ρ ζ c := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  obtain ⟨hα, hβ⟩ := testPower_threshold_null_alt hσ hρ hsum ζ c
  rw [← hα, ← hβ]
  exact tradeOff_npTest_eq (censusNullMeasure σ) (censusAltMeasure σ) (Real.exp_pos _).le hc

/-- **Completeness of the $f$-DP parametric curve (`prop:f_dp_curve`)**: every interior level
$\alpha \in (0, 1)$ is attained by some $(\zeta, c) \in \mathbb{R} \times [0, 1]$ with
$\alpha_{kl}(\zeta, c) = \alpha$ and $T(P, Q)(\alpha) = \beta_{kl}(\zeta, c)$, while at the
endpoints $T(P, Q)(0) = 1$ and $T(P, Q)(1) = 0$. -/
theorem prop_f_dp_curve_interior {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    {ρ : ℝ} (hρ : 0 < ρ) (hsum : ∑ i : Fin m, 1 / (ρ * σ i ^ 2) = 2) :
    (∀ α ∈ Ioo (0 : ℝ) 1, ∃ ζ : ℝ, ∃ c ∈ Icc (0 : ℝ) 1,
      alphaCurve σ ρ ζ c = α ∧
      tradeOff (censusNullMeasure σ) (censusAltMeasure σ) α = betaCurve σ ρ ζ c) ∧
    tradeOff (censusNullMeasure σ) (censusAltMeasure σ) 0 = 1 ∧
    tradeOff (censusNullMeasure σ) (censusAltMeasure σ) 1 = 0 := by
  have := isProbabilityMeasure_censusNull hσ
  have := isProbabilityMeasure_censusAlt hσ
  refine ⟨fun α hα ↦ ?_, ?_, tradeOff_one _ _⟩
  · let P₀ := censusNullMeasure σ
    let P₁ := censusAltMeasure σ
    let k := npQuantileThreshold P₀ P₁ α
    let c := npQuantileWeight P₀ P₁ α
    have hk_nonneg : 0 ≤ k := npQuantileThreshold_nonneg P₀ P₁ hα
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := npQuantileWeight_mem_Icc P₀ P₁ hα
    have hpow : testPower (npTest P₀ P₁ k c) P₀ = α := testPower_npTest_npQuantile_eq P₀ P₁ hα
    have hk_pos : 0 < k := by
      refine lt_of_le_of_ne hk_nonneg (fun hk0 ↦ ?_)
      have hnp : npTest P₀ P₁ 0 c = 1 := by
        ext x
        have hP0_pos : 0 < P₀ {x} := pi_discreteGaussian_singleton_pos 0 σ hσ x
        have hP1_pos : 0 < P₁ {x} := pi_discreteGaussian_singleton_pos 1 σ hσ x
        have hsum_pos : 0 < (P₀ + P₁) {x} := by
          rw [add_apply]; exact lt_of_lt_of_le hP0_pos le_self_add
        have hsum_ne : (P₀ + P₁) {x} ≠ 0 := hsum_pos.ne'
        have hp1_pos : 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
          rw [Measure.rnDeriv_eq_measure_singleton_div hsum_ne (measure_ne_top _ _),
            ENNReal.toReal_div]
          exact div_pos (ENNReal.toReal_pos hP1_pos.ne' (measure_ne_top _ _))
            (ENNReal.toReal_pos hsum_ne (measure_ne_top _ _))
        simp [npTest_apply, hp1_pos]
      have h1 : testPower (npTest P₀ P₁ k c) P₀ = 1 := by
        rw [← hk0, hnp, testPower_one_left, show P₀.real Set.univ = 1 by simp [measureReal_def]]
      linarith [hα.2]
    refine ⟨Real.log k / ρ, c, hc_mem, ?_⟩
    have hexp : Real.exp (ρ * (Real.log k / ρ)) = k := by
      rw [mul_div_cancel₀ _ hρ.ne', Real.exp_log hk_pos]
    obtain ⟨hα_eq, hβ_eq⟩ := testPower_threshold_null_alt hσ hρ hsum (Real.log k / ρ) c
    rw [hexp] at hα_eq hβ_eq
    refine ⟨hα_eq.symm.trans hpow, ?_⟩
    rw [tradeOff_npQuantile_eq P₀ P₁ hα]
    exact hβ_eq
  · rw [tradeOff_zero_eq]
    have hsing : npSingularTest (censusNullMeasure σ) (censusAltMeasure σ) = 0 := by
      ext x
      have hP0_pos : 0 < censusNullMeasure σ {x} := pi_discreteGaussian_singleton_pos 0 σ hσ x
      have hsum_pos : 0 < (censusNullMeasure σ + censusAltMeasure σ) {x} := by
        rw [add_apply]; exact lt_of_lt_of_le hP0_pos le_self_add
      have hsum_ne : (censusNullMeasure σ + censusAltMeasure σ) {x} ≠ 0 := hsum_pos.ne'
      have hp0_pos : 0 < ((censusNullMeasure σ).rnDeriv
          (censusNullMeasure σ + censusAltMeasure σ) x).toReal := by
        rw [Measure.rnDeriv_eq_measure_singleton_div hsum_ne (measure_ne_top _ _),
          ENNReal.toReal_div]
        exact div_pos (ENNReal.toReal_pos hP0_pos.ne' (measure_ne_top _ _))
          (ENNReal.toReal_pos hsum_ne (measure_ne_top _ _))
      simp [npSingularTest_apply, hp0_pos.ne']
    rw [hsing, testPower_zero_left]; ring

end Papers.arxiv_2606_29835

end
