module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.Defs

import PaperLib.Analysis.Asymptotics.KaramataInverse
import PaperLib.Analysis.Asymptotics.RegularVariation
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Statistics.Survival.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Order.Lattice
import Papers.arxiv_2602_18756.EVTQuantiles
import Papers.arxiv_2602_18756.ProphetBasic
import Papers.arxiv_2602_18756.Recursions
import Papers.arxiv_2602_18756.RecursionsBasic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Finite-Mean `γ = 1` Dynamic-Programming Asymptotic Competitive Ratio

Tail-integral Karamata bounds, Beta order-statistic estimates, and proof that
`dpValue μ n k / prophetValue μ n k → 1` whenever `γ = 1` and `Integrable id μ`
(`thm:acr-dp`, `arXiv:2602.18756`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators

private lemma one_sub_pow_le_nat_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    1 - y ^ n ≤ (n : ℝ) * (1 - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_le : y ^ n ≤ 1 := pow_le_one₀ hy0 hy1
    have h2 : y * (1 - y ^ n) ≤ 1 * ((n : ℝ) * (1 - y)) :=
      mul_le_mul hy1 ih (sub_nonneg.mpr hpow_le) zero_le_one
    push_cast; linarith [show 1 - y ^ (n + 1) = (1 - y) + y * (1 - y ^ n) by ring]

private lemma prophetValue_one_le_add_mul_tailIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) :
    prophetValue μ n 1 ≤ a + (n : ℝ) * ∫ u in Set.Ioi a, survivalFun μ u := by
  rw [prophetValue_one_eq_integral_survivalFun μ h0 hint hn]
  let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
  have hg_meas : Measurable g :=
    measurable_const.sub ((measurable_const.sub (measurable_survivalFun μ)).pow_const n)
  have hm_int0 : IntegrableOn (survivalFun μ) (Set.Ioi 0) :=
    integrableOn_survivalFun_Ioi_zero hint
  have hg_le_mul : ∀ x : ℝ, g x ≤ (n : ℝ) * survivalFun μ x := fun x ↦ by
    have hS0 : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
    have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
    simpa only [g, sub_sub_cancel] using one_sub_pow_le_nat_mul (sub_nonneg.mpr hS1) (by linarith) n
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    have hS0 : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
    have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hS1) (by linarith))
  have hg_int0 : IntegrableOn g (Set.Ioi 0) := by
    refine (hm_int0.const_mul (n : ℝ)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
    exact hg_le_mul x
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a :=
    (Set.Ioc_union_Ioi_eq_Ioi ha).symm
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg_int0.mono_set Set.Ioc_subset_Ioi_self)
    (hg_int0.mono_set (Set.Ioi_subset_Ioi ha))]
  have hI1 : ∫ x in Set.Ioc (0 : ℝ) a, g x ≤ a := by
    have hle : ∫ x in Set.Ioc (0 : ℝ) a, g x ≤ ∫ _ in Set.Ioc (0 : ℝ) a, (1 : ℝ) := by
      refine setIntegral_mono_on (hg_int0.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ ↦ ?_
      have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
      have hpow0 : 0 ≤ (1 - survivalFun μ x) ^ n := pow_nonneg (sub_nonneg.mpr hS1) n
      dsimp [g]; linarith
    simpa only [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le ha, sub_zero] using hle
  have hI2 : ∫ x in Set.Ioi a, g x ≤ (n : ℝ) * ∫ u in Set.Ioi a, survivalFun μ u := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hg_int0.mono_set (Set.Ioi_subset_Ioi ha))
      ((hm_int0.mono_set (Set.Ioi_subset_Ioi ha)).const_mul (n : ℝ)) measurableSet_Ioi
      fun x _ ↦ hg_le_mul x
  exact add_le_add hI1 hI2

private lemma integrable_orderStatistic_pi_cr (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n : ℕ} (idx : Fin n) :
    Integrable (TauCeti.orderStatistic idx) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hdom : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i|)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hint.abs
  refine hdom.mono' (TauCeti.measurable_orderStatistic idx).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [TauCeti.orderStatistic_def, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ _)

private lemma integral_quantile_one_sub_betaMeasure_eq_orderStatistic (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) =
      ∫ x, TauCeti.orderStatistic ⟨n - r, by omega⟩ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let idx : Fin n := ⟨n - r, by omega⟩
  have hmap1 : ∫ x, TauCeti.orderStatistic idx x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ y, y ∂((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic idx)) :=
    (integral_map (TauCeti.measurable_orderStatistic idx).aemeasurable
      aestronglyMeasurable_id).symm
  rw [hmap1, TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  have hpar1 : ((idx : ℕ) : ℝ) + 1 = ((n - r + 1 : ℕ) : ℝ) := by
    change ((n - r : ℕ) : ℝ) + 1 = ((n - r + 1 : ℕ) : ℝ); exact_mod_cast rfl
  have hpar2 : (n : ℝ) - ((idx : ℕ) : ℝ) = (r : ℝ) := by
    change (n : ℝ) - ((n - r : ℕ) : ℝ) = (r : ℝ)
    have hsub : n - (n - r) = r := by omega
    rw [← Nat.cast_sub (by omega : n - r ≤ n)]; exact_mod_cast hsub
  have hm_sub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  rw [hpar1, hpar2, ← TauCeti.Probability.betaMeasure_map_one_sub (r : ℝ) ((n - r + 1 : ℕ) : ℝ),
    Measure.map_map μ.measurable_quantile hm_sub]
  exact (integral_map (μ.measurable_quantile.comp hm_sub).aemeasurable
    aestronglyMeasurable_id).symm

private lemma integral_betaMeasure_r_le_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) ≤
      ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) := by
  have hn2 : 2 ≤ n := hr.trans hrn
  rw [integral_quantile_one_sub_betaMeasure_eq_orderStatistic μ (by omega) hrn,
    show n - 1 = n - 2 + 1 by omega, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    integral_quantile_one_sub_betaMeasure_eq_orderStatistic μ (by omega : 1 ≤ 2) hn2]
  refine integral_mono (integrable_orderStatistic_pi_cr μ hint _)
    (integrable_orderStatistic_pi_cr μ hint _) fun x ↦ ?_
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (by change n - r ≤ n - 2; omega)

private lemma integrableOn_quantile_one_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IntegrableOn (fun u : ℝ ↦ μ.quantile (1 - u)) (Set.Ioo (0 : ℝ) 1) := by
  have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  have himg : (fun u : ℝ ↦ 1 - u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, ⟨_, _⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) (Set.Ioo (0 : ℝ) 1) u := fun u _ ↦
    ((hasDerivAt_id' u).const_sub (1 : ℝ)).hasDerivWithinAt
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
    (f := fun u : ℝ ↦ 1 - u) (f' := fun _ ↦ (-1 : ℝ)) measurableSet_Ioo hderiv
    (fun _ _ _ _ huv ↦ by linarith) μ.quantile
  rw [himg] at hiff
  exact (hiff.mp hq_int).congr_fun (fun u _ ↦ by simp [smul_eq_mul]) measurableSet_Ioo

private lemma integral_betaMeasure_two_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (hSa : survivalFun μ a ≤ 1 / 2) :
    ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) ≤
      a + 2 * (n : ℝ) * survivalFun μ a * prophetValue μ n 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hbeta1 : 1 / ProbabilityTheory.beta ((1 : ℕ) : ℝ) ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
    rw [beta_nat_add_one one_pos hn1, Nat.cast_one, Real.Gamma_one, one_mul, one_div_div,
      show (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm]
    field_simp [(by positivity : (Nat.factorial (n - 1) : ℝ) ≠ 0)]
  have hbeta2 : 1 / ProbabilityTheory.beta ((2 : ℕ) : ℝ) ((n - 2 + 1 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    rw [beta_nat_add_one (by omega) hn, Nat.cast_ofNat, Real.Gamma_two, one_mul, one_div_div,
      show (Nat.factorial n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) by
        have h1 : Nat.factorial n = n * Nat.factorial (n - 1) :=
          (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
        have h2 : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) :=
          (Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)).symm
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
        calc (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast h1
          _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (Nat.factorial (n - 2) : ℝ)) := by
              congr 1; exact_mod_cast h2
          _ = (n : ℝ) * ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by rw [hcast]; ring]
    field_simp [(by positivity : (Nat.factorial (n - 2) : ℝ) ≠ 0)]
  have hprob2 : IsProbabilityMeasure (betaMeasure ((2 : ℕ) : ℝ) ((n - 2 + 1 : ℕ) : ℝ)) :=
    isProbabilityMeasureBeta (by norm_num) (by positivity)
  have ha_eq : a = ((n : ℝ) * ((n : ℝ) - 1)) *
      ∫ u in Set.Ioo (0 : ℝ) 1, u * (1 - u) ^ (n - 2) * a := by
    have h1 : a = ∫ _u, a ∂betaMeasure ((2 : ℕ) : ℝ) ((n - 2 + 1 : ℕ) : ℝ) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nth_rw 1 [h1]
    rw [integral_betaMeasure_eq_one_div_beta_smul (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((n - 2 + 1 : ℕ) : ℝ)), smul_eq_mul, hbeta2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [smul_eq_mul]
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (((n - 2 + 1 : ℕ) : ℝ) - 1) = ((n - 2 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring,
      Real.rpow_natCast]
  have hlhs_eq : ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1)) *
        ∫ u in Set.Ioo (0 : ℝ) 1, u * (1 - u) ^ (n - 2) * μ.quantile (1 - u) := by
    have hsub : n - 1 = n - 2 + 1 := by omega
    rw [hsub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      integral_betaMeasure_eq_one_div_beta_smul (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))
        (by positivity : (0 : ℝ) < ((n - 2 + 1 : ℕ) : ℝ)), smul_eq_mul, hbeta2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [smul_eq_mul]
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (((n - 2 + 1 : ℕ) : ℝ) - 1) = ((n - 2 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring,
      Real.rpow_natCast]
  have hpv_eq : prophetValue μ n 1 =
      (n : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u) ^ (n - 1) * μ.quantile (1 - u) := by
    rw [prophetValue_eq_sum_betaMeasure μ hint hn1, Finset.Icc_self, Finset.sum_singleton,
      integral_betaMeasure_eq_one_div_beta_smul (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ))
        (by positivity : (0 : ℝ) < ((n - 1 + 1 : ℕ) : ℝ)),
      smul_eq_mul, hbeta1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [smul_eq_mul]
    rw [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
      show (((n - 1 + 1 : ℕ) : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]; ring,
      Real.rpow_natCast]
  have hq_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ μ.quantile (1 - u) := fun u hu ↦ by
    have hμs : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := by
      rw [ae_iff]; convert h0 using 2; ext x; simp
    exact Set.ordConnected_Ici.quantile_mem hμs (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)
  have hq_int := integrableOn_quantile_one_sub μ hint
  have hmeas_q : Measurable (fun u : ℝ ↦ μ.quantile (1 - u)) :=
    μ.measurable_quantile.comp (measurable_const.sub measurable_id)
  have hn1_ge : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hn1_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg hn_pos.le hn1_ge
  have hint_lhs : IntegrableOn (fun u : ℝ ↦
      ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * μ.quantile (1 - u)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine (hq_int.const_mul ((n : ℝ) * ((n : ℝ) - 1))).mono' ?_ ?_
    · exact ((measurable_id.mul ((measurable_const.sub measurable_id).pow_const _)).mul
        hmeas_q).const_mul _ |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1u0 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
      have hpow_le : (1 - u) ^ (n - 2) ≤ 1 := pow_le_one₀ h1u0 (by linarith [hu.1])
      have hprod_le : |u * (1 - u) ^ (n - 2)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hu.1.le (pow_nonneg h1u0 _))]
        exact (mul_le_mul hu.2.le hpow_le (pow_nonneg h1u0 _) zero_le_one).trans_eq (mul_one 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn1_nn, abs_mul,
        abs_of_nonneg (hq_nn u hu), ← mul_assoc]
      calc (n : ℝ) * ((n : ℝ) - 1) * |u * (1 - u) ^ (n - 2)| * μ.quantile (1 - u)
          ≤ (n : ℝ) * ((n : ℝ) - 1) * 1 * μ.quantile (1 - u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le hn1_nn) (hq_nn u hu)
        _ = (n : ℝ) * ((n : ℝ) - 1) * μ.quantile (1 - u) := by ring
  have hint_a : IntegrableOn (fun u : ℝ ↦
      ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a))
      (Set.Ioo (0 : ℝ) 1) := by
    refine (integrableOn_const (C := (n : ℝ) * ((n : ℝ) - 1) * a)
      (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
    · exact ((measurable_id.mul ((measurable_const.sub measurable_id).pow_const _)).mul_const
        a).const_mul _ |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1u0 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
      have hpow_le : (1 - u) ^ (n - 2) ≤ 1 := pow_le_one₀ h1u0 (by linarith [hu.1])
      have hnn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a) :=
        mul_nonneg hn1_nn (mul_nonneg (mul_nonneg hu.1.le (pow_nonneg h1u0 _)) ha)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hbd1 : u * (1 - u) ^ (n - 2) ≤ 1 :=
        (mul_le_mul hu.2.le hpow_le (pow_nonneg h1u0 _) zero_le_one).trans_eq (mul_one 1)
      calc ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a)
          = ((n : ℝ) * ((n : ℝ) - 1) * a) * (u * (1 - u) ^ (n - 2)) := by ring
        _ ≤ ((n : ℝ) * ((n : ℝ) - 1) * a) * 1 :=
            mul_le_mul_of_nonneg_left hbd1 (mul_nonneg hn1_nn ha)
        _ = (n : ℝ) * ((n : ℝ) - 1) * a := mul_one _
  have hint_rhs2 : IntegrableOn (fun u : ℝ ↦
      (2 * (n : ℝ) * survivalFun μ a) *
        ((n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile (1 - u))))
      (Set.Ioo (0 : ℝ) 1) := by
    have hc_nn : 0 ≤ 2 * (n : ℝ) * survivalFun μ a * (n : ℝ) := by
      have := survivalFun_nonneg μ a; positivity
    refine (hq_int.const_mul (2 * (n : ℝ) * survivalFun μ a * (n : ℝ))).mono' ?_ ?_
    · exact ((((measurable_const.sub measurable_id).pow_const _).mul hmeas_q).const_mul
        _).const_mul _ |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1u0 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
      have hpow_le : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ h1u0 (by linarith [hu.1])
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by have := survivalFun_nonneg μ a; positivity), abs_mul,
        abs_of_nonneg hn_pos.le, abs_mul, abs_of_nonneg (pow_nonneg h1u0 _),
        abs_of_nonneg (hq_nn u hu)]
      calc (2 * (n : ℝ) * survivalFun μ a) *
              ((n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile (1 - u)))
          = (2 * (n : ℝ) * survivalFun μ a * (n : ℝ)) * (1 - u) ^ (n - 1) *
              μ.quantile (1 - u) := by ring
        _ ≤ (2 * (n : ℝ) * survivalFun μ a * (n : ℝ)) * 1 * μ.quantile (1 - u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc_nn) (hq_nn u hu)
        _ = (2 * (n : ℝ) * survivalFun μ a * (n : ℝ)) * μ.quantile (1 - u) := by ring
  have hint_mono :
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * μ.quantile (1 - u)) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a) +
         (2 * (n : ℝ) * survivalFun μ a) *
           ((n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile (1 - u)))) := by
    refine setIntegral_mono_on hint_lhs (hint_a.add hint_rhs2) measurableSet_Ioo fun u hu ↦ ?_
    have h1u0 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
    have hqu0 : 0 ≤ μ.quantile (1 - u) := hq_nn u hu
    have hS_nn : 0 ≤ survivalFun μ a := survivalFun_nonneg μ a
    have hterm1_nn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a) :=
      mul_nonneg hn1_nn (mul_nonneg (mul_nonneg hu.1.le (pow_nonneg h1u0 _)) ha)
    have hterm2_nn : 0 ≤ (2 * (n : ℝ) * survivalFun μ a) *
        ((n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile (1 - u))) := by positivity
    rcases le_or_gt (survivalFun μ a) u with hle | hlt
    · have hcdf_le : 1 - u ≤ cdf μ a := by
        have h1 := hle; rw [survivalFun_def] at h1; linarith
      have hq_le : μ.quantile (1 - u) ≤ a :=
        (Measure.quantile_le_iff μ (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)).mpr hcdf_le
      have hmul : ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * μ.quantile (1 - u)) ≤
          ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * a) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq_le (mul_nonneg hu.1.le (pow_nonneg h1u0 _))) hn1_nn
      linarith
    · have hu_half : u ≤ 1 / 2 := hlt.le.trans hSa
      have h12u : 1 ≤ 2 * (1 - u) := by linarith
      have hpow_eq : (1 - u) ^ (n - 1) = (1 - u) * (1 - u) ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have hstep : ((n : ℝ) * ((n : ℝ) - 1)) * (u * (1 - u) ^ (n - 2) * μ.quantile (1 - u)) ≤
          ((n : ℝ) * (n : ℝ)) *
            (survivalFun μ a * ((2 * (1 - u)) * (1 - u) ^ (n - 2)) * μ.quantile (1 - u)) := by
        have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        have h2 : u * (1 - u) ^ (n - 2) ≤
            survivalFun μ a * ((2 * (1 - u)) * (1 - u) ^ (n - 2)) := by
          have h2a : u * (1 - u) ^ (n - 2) ≤ survivalFun μ a * (1 - u) ^ (n - 2) :=
            mul_le_mul_of_nonneg_right hlt.le (pow_nonneg h1u0 _)
          have h2b : survivalFun μ a * (1 - u) ^ (n - 2) ≤
              survivalFun μ a * (2 * (1 - u) * (1 - u) ^ (n - 2)) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (pow_nonneg h1u0 _) h12u) hS_nn
          exact h2a.trans (h2b.trans_eq (by ring))
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hqu0)
          (mul_nonneg (mul_nonneg hu.1.le (pow_nonneg h1u0 _)) hqu0)
          (mul_nonneg hn_pos.le hn_pos.le)
      have hrhs_eq : ((n : ℝ) * (n : ℝ)) *
            (survivalFun μ a * ((2 * (1 - u)) * (1 - u) ^ (n - 2)) * μ.quantile (1 - u)) =
          (2 * (n : ℝ) * survivalFun μ a) *
            ((n : ℝ) * ((1 - u) ^ (n - 1) * μ.quantile (1 - u))) := by
        rw [hpow_eq]; ring
      linarith
  rw [integral_add hint_a hint_rhs2] at hint_mono
  simp only [integral_const_mul] at hint_mono
  rw [← hpv_eq, ← ha_eq] at hint_mono
  rwa [hlhs_eq]

private lemma tailIntegral_frechet_one_ratio_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 1)) :
    let m : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi (max x 0), survivalFun μ u
    let L : ℝ → ℝ := fun x ↦ x * survivalFun μ x
    Asymptotics.IsSlowlyVarying m ∧
    Tendsto (fun x ↦ L x / m x) atTop (𝓝 0) ∧
    (∀ x : ℝ, 0 < m x) ∧
    Antitone m ∧
    ∃ T > 0, (∀ x ≥ T, 0 < L x / m x) ∧
      ∀ x ≥ T, ∀ y : ℝ, x ≤ y →
        1 - m y / m x ≤ 4 * (L x / m x) * (y / x) ^ (1 / 2 : ℝ) := by
  let m : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi (max x 0), survivalFun μ u
  let L : ℝ → ℝ := fun x ↦ x * survivalFun μ x
  have htop := rightEndpoint_eq_top_of_frechet μ one_pos hdoa
  have hS_pos : ∀ t : ℝ, 0 < survivalFun μ t := fun t ↦
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have hrvS := isRegularlyVarying_survivalFun_frechet μ one_pos hdoa
  have hL0 := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrvS
  have hL : Asymptotics.IsSlowlyVarying L := by
    refine hL0.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [L]; rw [show -(-1 / (1 : ℝ)) = (1 : ℝ) by norm_num, Real.rpow_one]
  have hm_int0 : IntegrableOn (survivalFun μ) (Set.Ioi 0) :=
    integrableOn_survivalFun_Ioi_zero hint
  have hint_L : IntegrableOn (fun t ↦ L t / t) (Set.Ioi (1 : ℝ)) := by
    refine (hm_int0.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    dsimp [L]; field_simp [(zero_lt_one.trans ht).ne']
  have hK := hL.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying
    (measurable_id.mul (measurable_survivalFun μ)) one_pos hint_L
  have hm_eq : ∀ x ≥ (0 : ℝ), ∫ t in Set.Ioi x, L t / t = m x := fun x hx ↦ by
    dsimp [m]; rw [max_eq_left hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
    dsimp [L]; field_simp [(hx.trans_lt ht).ne']
  have hm_sv : Asymptotics.IsSlowlyVarying m :=
    hK.2.congr ((eventually_ge_atTop (0 : ℝ)).mono hm_eq)
  have hf_lim : Tendsto (fun x ↦ L x / m x) atTop (𝓝 0) :=
    hK.1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by rw [hm_eq x hx])
  have hm_pos : ∀ x : ℝ, 0 < m x := fun x ↦ by
    have hsub := hm_int0.mono_set (Set.Ioi_subset_Ioi (le_max_right x 0))
    refine (integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ (hS_pos t).le) hsub).mpr ?_
    rw [Measure.restrict_apply' measurableSet_Ioi]
    have hsupp : Set.Ioi (max x 0) ⊆ Function.support (survivalFun μ) :=
      fun t _ ↦ (hS_pos t).ne'
    rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioi]
    simp
  have hm_anti : Antitone m := fun x y hxy ↦
    setIntegral_mono_set (hm_int0.mono_set (Set.Ioi_subset_Ioi (le_max_right x 0)))
      (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
      (Eventually.of_forall (Set.Ioi_subset_Ioi (max_le_max hxy le_rfl)))
  let f : ℝ → ℝ := fun x ↦ L x / m x
  have hf_sv : Asymptotics.IsSlowlyVarying f := hL.div hm_sv
  have hf_meas : Measurable f :=
    (measurable_id.mul (measurable_survivalFun μ)).div hm_anti.measurable
  obtain ⟨T, hT_pos, hf_pos, hpot⟩ :=
    hf_sv.exists_potter_bound hf_meas (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hm_sv, hf_lim, hm_pos, hm_anti, T, hT_pos, hf_pos, fun x hx y hxy ↦ ?_⟩
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hm_sub : m x - m y = ∫ u in Set.Ioc x y, survivalFun μ u := by
    have hsplit : Set.Ioi x = Set.Ioc x y ∪ Set.Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hxy).symm
    have hi := hm_int0.mono_set (Set.Ioi_subset_Ioi hx_pos.le)
    have hi_sub := hm_int0.mono_set (Set.Ioi_subset_Ioi hy_pos.le)
    have heq : m x = (∫ u in Set.Ioc x y, survivalFun μ u) + m y := by
      dsimp [m]; rw [max_eq_left hx_pos.le, max_eq_left hy_pos.le, hsplit,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hi.mono_set Set.Ioc_subset_Ioi_self) hi_sub]
    linarith
  have hint_S : IntegrableOn (survivalFun μ) (Set.Ioc x y) :=
    (hm_int0.mono_set (Set.Ioi_subset_Ioi hx_pos.le)).mono_set Set.Ioc_subset_Ioi_self
  let C : ℝ := 2 * m x * f x * x ^ (-1 / 2 : ℝ)
  have hC_nn : 0 ≤ C := by
    have := (hm_pos x).le; have := (hf_pos x hx).le; positivity
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ C * u ^ (-1 / 2 : ℝ)) (Set.Ioc x y) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ C * u ^ (-1 / 2 : ℝ)) (Set.Icc x y) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hx_pos.trans_le hu.1).ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ u ∈ Set.Ioc x y, survivalFun μ u ≤ C * u ^ (-1 / 2 : ℝ) := fun u hu ↦ by
    have hu_pos : 0 < u := hx_pos.trans hu.1
    have hfx := hf_pos x hx
    have hmu := hm_pos u
    have hpot_u := hpot x hx u (hx.trans hu.1.le)
    have h1ux : 1 ≤ u / x := (one_le_div hx_pos).mpr hu.1.le
    have hrpow_le : (u / x) ^ (-(1 / 2 : ℝ)) ≤ (u / x) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_one_of_one_le_of_nonpos h1ux (by norm_num)).trans
        (Real.one_le_rpow h1ux (by norm_num))
    rw [max_eq_left hrpow_le] at hpot_u
    have hfu_le : f u ≤ 2 * f x * (u / x) ^ (1 / 2 : ℝ) := by
      have := (div_le_iff₀ hfx).mp hpot_u; linarith
    have hmu_le : m u ≤ m x := hm_anti hu.1.le
    have hSu_eq : survivalFun μ u = f u * m u / u := by
      dsimp [f, L]; field_simp [hmu.ne', hu_pos.ne']
    have hrhs_eq : (2 * f x * (u / x) ^ (1 / 2 : ℝ)) * m x / u = C * u ^ (-1 / 2 : ℝ) := by
      have h1 : (u / x) ^ (1 / 2 : ℝ) / u = x ^ (-1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) := by
        calc (u / x) ^ (1 / 2 : ℝ) / u
            = x ^ (-1 / 2 : ℝ) * (u ^ (1 / 2 : ℝ) * u ^ (-1 : ℝ)) := by
              rw [Real.div_rpow hu_pos.le hx_pos.le, div_eq_mul_inv, div_eq_mul_inv,
                ← Real.rpow_neg hx_pos.le, ← Real.rpow_neg_one,
                show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
              ring
          _ = x ^ (-1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) := by
              rw [← Real.rpow_add hu_pos]; norm_num
      calc (2 * f x * (u / x) ^ (1 / 2 : ℝ)) * m x / u
          = 2 * m x * f x * ((u / x) ^ (1 / 2 : ℝ) / u) := by ring
        _ = 2 * m x * f x * (x ^ (-1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) := by rw [h1]
        _ = C * u ^ (-1 / 2 : ℝ) := by dsimp [C]; ring
    rw [hSu_eq, ← hrhs_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hfu_le hmu_le hmu.le (by have := hfx.le; positivity)) hu_pos.le
  have hint_le : ∫ u in Set.Ioc x y, survivalFun μ u ≤
      C * ∫ u in x..y, u ^ (-1 / 2 : ℝ) := by
    calc ∫ u in Set.Ioc x y, survivalFun μ u
        ≤ ∫ u in Set.Ioc x y, C * u ^ (-1 / 2 : ℝ) :=
          setIntegral_mono_on hint_S hint_rpow measurableSet_Ioc hpt
      _ = C * ∫ u in x..y, u ^ (-1 / 2 : ℝ) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hxy]
  have hrpow_val : ∫ u in x..y, u ^ (-1 / 2 : ℝ) ≤ 2 * y ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    have hpow_nn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx_pos.le _
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    linarith
  have hmul_le : m x - m y ≤ 4 * m x * f x * (y / x) ^ (1 / 2 : ℝ) := by
    have hpow_eq : C * (2 * y ^ (1 / 2 : ℝ)) = 4 * m x * f x * (y / x) ^ (1 / 2 : ℝ) := by
      have hdiv : (y / x) ^ (1 / 2 : ℝ) = y ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) := by
        rw [Real.div_rpow hy_pos.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
          show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      dsimp [C]; rw [hdiv]; ring
    exact (hm_sub ▸ hint_le.trans (mul_le_mul_of_nonneg_left hrpow_val hC_nn)).trans_eq hpow_eq
  rw [show 1 - m y / m x = (m x - m y) / m x by field_simp [(hm_pos x).ne']]
  exact (div_le_div_of_nonneg_right hmul_le (hm_pos x).le).trans_eq (by
    field_simp [(hm_pos x).ne']; ring)

private lemma tendsto_prophetValue_one_frechet_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 1)) :
    let m : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi (max x 0), survivalFun μ u
    Tendsto (fun n : ℕ ↦ evtQuantile μ n / ((n : ℝ) * m (evtQuantile μ n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ prophetValue μ n 1 / ((n : ℝ) * m (evtQuantile μ n))) atTop (𝓝 1) := by
  let m : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi (max x 0), survivalFun μ u
  obtain ⟨hm_sv, hf_lim, hm_pos, hm_anti, _, _, _, _⟩ :=
    tailIntegral_frechet_one_ratio_bound μ hint hdoa
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ one_pos hdoa).comp tendsto_natCast_atTop_atTop
  have hS1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n)) atTop (𝓝 1) :=
    tendsto_mul_survivalFun_evtQuantile_frechet_one μ one_pos hdoa
  have hq_div :
      Tendsto (fun n : ℕ ↦ evtQuantile μ n / ((n : ℝ) * m (evtQuantile μ n))) atTop (𝓝 0) := by
    have h1 := (hf_lim.comp hq_top).div hS1 one_ne_zero
    rw [zero_div] at h1
    refine h1.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_ne : m (evtQuantile μ n) ≠ 0 := (hm_pos _).ne'
    have htop := rightEndpoint_eq_top_of_frechet μ one_pos hdoa
    have hSn_ne : survivalFun μ (evtQuantile μ n) ≠ 0 :=
      (survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop _)).ne'
    change ((evtQuantile μ n * survivalFun μ (evtQuantile μ n)) / m (evtQuantile μ n)) /
        ((n : ℝ) * survivalFun μ (evtQuantile μ n)) =
      evtQuantile μ n / ((n : ℝ) * m (evtQuantile μ n))
    field_simp [hn_pos.ne', hm_ne, hSn_ne]
  refine ⟨hq_div, ?_⟩
  have hK_lim : ∀ K : ℝ, 1 ≤ K →
      Tendsto (fun n : ℕ ↦ m (evtQuantile μ (K * n)) / m (evtQuantile μ n)) atTop (𝓝 1) :=
    fun K hK1 ↦ by
    have hq_rv := isRegularlyVarying_evtQuantile_frechet μ one_pos hdoa
    have hqK : Tendsto (fun n : ℕ ↦ evtQuantile μ (K * n) / evtQuantile μ n) atTop (𝓝 K) := by
      have h1 := (hq_rv.tendsto_div (by linarith : 0 < K)).comp tendsto_natCast_atTop_atTop
      rw [Real.rpow_one] at h1
      exact h1.congr fun _ ↦ rfl
    have hm_2K :
        Tendsto (fun n : ℕ ↦ m ((2 * K) * evtQuantile μ n) / m (evtQuantile μ n)) atTop (𝓝 1) :=
      (hm_sv.tendsto_div (by linarith : 0 < 2 * K)).comp hq_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm_2K tendsto_const_nhds ?_ ?_
    · filter_upwards [hq_top.eventually (eventually_gt_atTop (0 : ℝ)),
        hqK.eventually (Iio_mem_nhds (by linarith : K < 2 * K))] with n hqn hlt
      have harg : evtQuantile μ (K * n) ≤ (2 * K) * evtQuantile μ n :=
        (div_le_iff₀ hqn).mp hlt.le
      exact div_le_div_of_nonneg_right (hm_anti harg) (hm_pos _).le
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hn_le : (n : ℝ) ≤ K * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hK1
      have hn_gt1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega)
      have hmono := monotoneOn_evtQuantile μ hn_gt1 (hn_gt1.trans_le hn_le) hn_le
      exact (div_le_one (hm_pos _)).mpr (hm_anti hmono)
  have hlow_K : ∀ K : ℝ, 1 ≤ K →
      ∀ᶠ n : ℕ in atTop,
        ((1 / (1 + 1 / K)) * (m (evtQuantile μ (K * n)) / m (evtQuantile μ n))) ≤
          prophetValue μ n 1 / ((n : ℝ) * m (evtQuantile μ n)) := fun K hK1 ↦ by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hKn_gt1 : 1 < K * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hqK_nn : 0 ≤ evtQuantile μ (K * n) := evtQuantile_nonneg μ h0 hKn_gt1.le
    have hSK : survivalFun μ (evtQuantile μ (K * n)) ≤ 1 / (K * n) := by
      have hcdf := Measure.le_cdf_quantile μ
        (sub_lt_self (1 : ℝ) (one_div_pos.mpr (zero_lt_one.trans hKn_gt1)))
      rw [← evtQuantile_def] at hcdf
      rw [survivalFun_def]; linarith
    let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
    have hg_int0 : IntegrableOn g (Set.Ioi 0) := by
      have hm_meas : Measurable g :=
        measurable_const.sub ((measurable_const.sub (measurable_survivalFun μ)).pow_const n)
      refine ((integrableOn_survivalFun_Ioi_zero hint).const_mul (n : ℝ)).mono'
        hm_meas.aestronglyMeasurable ?_
      filter_upwards with x
      have hS0 := survivalFun_nonneg μ x
      have hS1 := survivalFun_le_one μ x
      have hgnn : 0 ≤ g x := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hS1) (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg hgnn]
      simpa only [g, sub_sub_cancel] using one_sub_pow_le_nat_mul (sub_nonneg.mpr hS1)
        (by linarith) n
    have hpv_ge : ((n : ℝ) / (1 + 1 / K)) * m (evtQuantile μ (K * n)) ≤ prophetValue μ n 1 := by
      rw [prophetValue_one_eq_integral_survivalFun μ h0 hint hn1]
      have hI_eq : ((n : ℝ) / (1 + 1 / K)) * m (evtQuantile μ (K * n)) =
          ∫ x in Set.Ioi (evtQuantile μ (K * n)),
            ((n : ℝ) / (1 + 1 / K)) * survivalFun μ x := by
        dsimp [m]; rw [max_eq_left hqK_nn, integral_const_mul]
      rw [hI_eq]
      refine (setIntegral_mono_on
        ((integrableOn_survivalFun_Ioi hint _).const_mul ((n : ℝ) / (1 + 1 / K)))
        (hg_int0.mono_set (Set.Ioi_subset_Ioi hqK_nn)) measurableSet_Ioi
        fun x (hx : evtQuantile μ (K * n) < x) ↦ ?_).trans
        (setIntegral_mono_set hg_int0 (ae_of_all _ fun x ↦
          sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (survivalFun_le_one μ x))
            (sub_le_self 1 (survivalFun_nonneg μ x))))
          (Eventually.of_forall (Set.Ioi_subset_Ioi hqK_nn)))
      have hSx : survivalFun μ x ≤ 1 / (K * n) := (antitone_survivalFun μ hx.le).trans hSK
      have hnSx : (n : ℝ) * survivalFun μ x ≤ 1 / K := by
        calc (n : ℝ) * survivalFun μ x ≤ (n : ℝ) * (1 / (K * n)) :=
              mul_le_mul_of_nonneg_left hSx hn_pos.le
          _ = 1 / K := by field_simp [hn_pos.ne']
      have hSx_nn : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
      have h_pow : (1 - survivalFun μ x) ^ n ≤ (1 + (n : ℝ) * survivalFun μ x)⁻¹ := by
        have h1 : (1 - survivalFun μ x) ^ n ≤ (Real.exp (-survivalFun μ x)) ^ n :=
          pow_le_pow_left₀ (sub_nonneg.mpr (survivalFun_le_one μ x))
            (by rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-survivalFun μ x)) n
        rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg] at h1
        have h2 := Real.add_one_le_exp ((n : ℝ) * survivalFun μ x)
        rw [add_comm] at h2
        exact h1.trans (inv_anti₀ (by positivity) h2)
      have hratio : ((n : ℝ) * survivalFun μ x) / (1 + 1 / K) ≤
          ((n : ℝ) * survivalFun μ x) / (1 + (n : ℝ) * survivalFun μ x) :=
        div_le_div_of_nonneg_left (mul_nonneg hn_pos.le hSx_nn) (by positivity) (by linarith)
      have h_eq : ((n : ℝ) * survivalFun μ x) / (1 + (n : ℝ) * survivalFun μ x) =
          1 - (1 + (n : ℝ) * survivalFun μ x)⁻¹ := by
        field_simp [(by positivity : 0 < 1 + (n : ℝ) * survivalFun μ x).ne']; ring
      dsimp [g]; linarith [show ((n : ℝ) / (1 + 1 / K)) * survivalFun μ x =
        ((n : ℝ) * survivalFun μ x) / (1 + 1 / K) by ring]
    have hden_pos : 0 < (n : ℝ) * m (evtQuantile μ n) := mul_pos hn_pos (hm_pos _)
    calc (1 / (1 + 1 / K)) * (m (evtQuantile μ (K * n)) / m (evtQuantile μ n))
        = (((n : ℝ) / (1 + 1 / K)) * m (evtQuantile μ (K * n))) /
            ((n : ℝ) * m (evtQuantile μ n)) := by field_simp [hn_pos.ne', (hm_pos _).ne']
      _ ≤ prophetValue μ n 1 / ((n : ℝ) * m (evtQuantile μ n)) :=
          div_le_div_of_nonneg_right hpv_ge hden_pos.le
  rw [Metric.tendsto_atTop]; intro ε hε
  let K : ℝ := max 1 (2 / ε + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_eps : 1 - ε / 2 < 1 / (1 + 1 / K) := by
    have hK_gt : 2 / ε < K := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have h1K : 1 / K < ε / 2 := (div_lt_iff₀ (by positivity : 0 < K)).mpr
      (by have := (div_lt_iff₀ hε).mp hK_gt; linarith)
    rw [lt_div_iff₀ (by positivity : 0 < 1 + 1 / K)]
    have h2 : (1 - ε / 2) * (1 + 1 / K) = 1 - (ε / 2 - 1 / K) - (ε / 2) * (1 / K) := by ring
    have h3 : 0 < (ε / 2) * (1 / K) := by positivity
    linarith
  have hlow_lim :
      Tendsto (fun n : ℕ ↦ (1 / (1 + 1 / K)) * (m (evtQuantile μ (K * n)) / m (evtQuantile μ n)))
        atTop (𝓝 (1 / (1 + 1 / K))) := by
    simpa only [mul_one] using (hK_lim K hK1).const_mul (1 / (1 + 1 / K))
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlow_K K hK1,
    hlow_lim.eventually (Ioi_mem_nhds hK_eps),
    hq_div.eventually (Iio_mem_nhds hε)] with n hn1 hlow hlim_lo hq_hi
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_nn : 0 ≤ evtQuantile μ n := evtQuantile_nonneg μ h0 (by exact_mod_cast hn1)
  have hup := prophetValue_one_le_add_mul_tailIntegral μ h0 hint hn1 hq_nn
  have hden_pos : 0 < (n : ℝ) * m (evtQuantile μ n) := mul_pos hn_pos (hm_pos _)
  have hup_div :
      prophetValue μ n 1 / ((n : ℝ) * m (evtQuantile μ n)) ≤
        evtQuantile μ n / ((n : ℝ) * m (evtQuantile μ n)) + 1 := by
    refine (div_le_div_of_nonneg_right hup hden_pos.le).trans_eq ?_
    dsimp [m] at hden_pos ⊢; rw [max_eq_left hq_nn] at hden_pos ⊢
    rw [add_div, div_self hden_pos.ne']
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For finite-mean nonnegative distributions in the `γ = 1` Fréchet domain of attraction,
the DP asymptotic competitive ratio equals `1` for every `k ≥ 1` (`thm:acr-dp`). -/
theorem tendsto_dpValue_div_prophetValue_gamma_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 1))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ dpValue μ n k / prophetValue μ n k) atTop (𝓝 1) := by
  let m : ℝ → ℝ := fun x ↦ ∫ u in Set.Ioi (max x 0), survivalFun μ u
  let L : ℝ → ℝ := fun x ↦ x * survivalFun μ x
  obtain ⟨_, hf_lim, hm_pos, hm_anti, T, hT_pos, _, hratio⟩ :=
    tailIntegral_frechet_one_ratio_bound μ hint hdoa
  obtain ⟨hq_div, hpv1_lim⟩ := tendsto_prophetValue_one_frechet_one μ h0 hint hdoa
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ one_pos hdoa).comp tendsto_natCast_atTop_atTop
  have hS1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n)) atTop (𝓝 1) :=
    tendsto_mul_survivalFun_evtQuantile_frechet_one μ one_pos hdoa
  have hm_pv_lim :
      Tendsto (fun n : ℕ ↦ m (prophetValue μ n 1) / m (evtQuantile μ n)) atTop (𝓝 1) := by
    have hlow_seq :
        Tendsto (fun n : ℕ ↦
          1 - 4 * (L (evtQuantile μ n) / m (evtQuantile μ n)) *
            (4 / (L (evtQuantile μ n) / m (evtQuantile μ n))) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
      have hf_q : Tendsto (fun n : ℕ ↦ L (evtQuantile μ n) / m (evtQuantile μ n)) atTop (𝓝 0) :=
        hf_lim.comp hq_top
      have hsq_lim :
          Tendsto (fun n : ℕ ↦ 8 * (L (evtQuantile μ n) / m (evtQuantile μ n)) ^ (1 / 2 : ℝ))
            atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ 8 * x ^ (1 / 2 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
          have hc : Continuous (fun x : ℝ ↦ 8 * x ^ (1 / 2 : ℝ)) :=
            continuous_const.mul
              (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
          simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using
            (hc.continuousWithinAt (s := Set.Ici 0) (x := 0)).tendsto
        refine h1.comp (tendsto_nhdsWithin_iff.mpr ⟨hf_q, ?_⟩)
        filter_upwards [hq_top.eventually (eventually_ge_atTop (0 : ℝ))] with n hqn
        have hS0 := survivalFun_nonneg μ (evtQuantile μ n)
        exact div_nonneg (mul_nonneg hqn hS0) (hm_pos _).le
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq_lim
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hq_top.eventually (eventually_ge_atTop T)] with n hqn
      have hf_pos : 0 < L (evtQuantile μ n) / m (evtQuantile μ n) := by
        have htop := rightEndpoint_eq_top_of_frechet μ one_pos hdoa
        have hSn : 0 < survivalFun μ (evtQuantile μ n) :=
          survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop _)
        exact div_pos (mul_pos (hT_pos.trans_le hqn) hSn) (hm_pos _)
      have h8 : 8 * (L (evtQuantile μ n) / m (evtQuantile μ n)) ^ (1 / 2 : ℝ) =
          4 * (L (evtQuantile μ n) / m (evtQuantile μ n)) *
            (4 / (L (evtQuantile μ n) / m (evtQuantile μ n))) ^ (1 / 2 : ℝ) := by
        set f := L (evtQuantile μ n) / m (evtQuantile μ n)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
        have hfp : 0 < f ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hf_pos _
        have hff : (f ^ (1 / 2 : ℝ)) ^ 2 = f := by
          rw [sq, ← Real.rpow_add hf_pos]; norm_num
        rw [Real.div_rpow (by norm_num) hf_pos.le, h4]
        field_simp [hfp.ne']
        linear_combination 8 * hff
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_seq tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ), hq_top.eventually (eventually_ge_atTop T),
        hpv1_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hS1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hS1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        (hf_lim.comp hq_top).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with n hn1 hqn hpv_lt hS1_gt hS1_lt hf_lt
      have hn_pos : (0 : ℝ) < n := by positivity
      have hq_pos : 0 < evtQuantile μ n := hT_pos.trans_le hqn
      have hm_pos_n : 0 < m (evtQuantile μ n) := hm_pos _
      have hpv_le : prophetValue μ n 1 ≤ 2 * (n : ℝ) * m (evtQuantile μ n) := by
        have := (div_le_iff₀ (mul_pos hn_pos hm_pos_n)).mp hpv_lt.le; linarith
      let y : ℝ := 2 * (n : ℝ) * m (evtQuantile μ n)
      have hL_pos : 0 < L (evtQuantile μ n) := by
        have hSn_pos : 0 < survivalFun μ (evtQuantile μ n) :=
          pos_of_mul_pos_right (by linarith) hn_pos.le
        exact mul_pos hq_pos hSn_pos
      have hy_div_le : y / evtQuantile μ n ≤ 4 / (L (evtQuantile μ n) / m (evtQuantile μ n)) := by
        have hn_le : (n : ℝ) ≤ 2 * evtQuantile μ n / L (evtQuantile μ n) := by
          have h1 : (n : ℝ) * (L (evtQuantile μ n) / evtQuantile μ n) ≤ 2 := by
            simpa only [L, mul_div_cancel_left₀ _ hq_pos.ne'] using hS1_lt.le
          rw [← mul_div_assoc, div_le_iff₀ hq_pos] at h1
          exact (le_div_iff₀ hL_pos).mpr (by linarith)
        calc y / evtQuantile μ n
            = 2 * ((n : ℝ) * (m (evtQuantile μ n) / evtQuantile μ n)) := by dsimp [y]; ring
          _ ≤ 2 * ((2 * evtQuantile μ n / L (evtQuantile μ n)) *
                (m (evtQuantile μ n) / evtQuantile μ n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn_le
                (div_nonneg hm_pos_n.le hq_pos.le)) zero_le_two
          _ = 4 / (L (evtQuantile μ n) / m (evtQuantile μ n)) := by
              field_simp [hq_pos.ne', hm_pos_n.ne', hL_pos.ne']; norm_num
      have hqn_le_y : evtQuantile μ n ≤ y := by
        have h1 : L (evtQuantile μ n) ≤ m (evtQuantile μ n) := (div_le_one hm_pos_n).mp hf_lt.le
        have h2 := mul_le_mul_of_nonneg_left hS1_gt.le hq_pos.le
        have h3 : 1 / 2 * evtQuantile μ n ≤ (n : ℝ) * L (evtQuantile μ n) := by
          dsimp [L]; linarith
        have h4 : (n : ℝ) * L (evtQuantile μ n) ≤ (n : ℝ) * m (evtQuantile μ n) :=
          mul_le_mul_of_nonneg_left h1 hn_pos.le
        dsimp [y]; linarith
      have hrat := hratio (evtQuantile μ n) hqn y hqn_le_y
      have hanti : m y / m (evtQuantile μ n) ≤ m (prophetValue μ n 1) / m (evtQuantile μ n) :=
        div_le_div_of_nonneg_right (hm_anti hpv_le) hm_pos_n.le
      have hrpow_bd : (y / evtQuantile μ n) ^ (1 / 2 : ℝ) ≤
          (4 / (L (evtQuantile μ n) / m (evtQuantile μ n))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg (hq_pos.trans_le hqn_le_y).le hq_pos.le) hy_div_le
          (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hrpow_bd
        (by positivity : 0 ≤ 4 * (L (evtQuantile μ n) / m (evtQuantile μ n)))
      linarith
    · filter_upwards [hq_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hpv1_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        eventually_ge_atTop (1 : ℕ)] with n hqd hpv_gt hn1
      have hden_pos : 0 < (n : ℝ) * m (evtQuantile μ n) := mul_pos (by positivity) (hm_pos _)
      have hq_lt_pv : evtQuantile μ n ≤ prophetValue μ n 1 := by
        have h1 : evtQuantile μ n ≤ (1 / 2 : ℝ) * ((n : ℝ) * m (evtQuantile μ n)) :=
          (div_le_iff₀ hden_pos).mp hqd.le
        have h2 : (1 / 2 : ℝ) * ((n : ℝ) * m (evtQuantile μ n)) ≤ prophetValue μ n 1 :=
          (le_div_iff₀ hden_pos).mp hpv_gt.le
        exact h1.trans h2
      exact (div_le_one (hm_pos _)).mpr (hm_anti hq_lt_pv)
  have hdp_ge_mul : ∀ n t : ℕ, t ≤ n →
      (t : ℝ) * m (prophetValue μ n 1) ≤ dpValue μ t 1 := by
    intro n t htn
    induction t with
    | zero => simp
    | succ t ih =>
        have htn' : t ≤ n := Nat.le_of_succ_le htn
        have ih' := ih htn'
        have hdp_mono : dpValue μ t 1 ≤ dpValue μ n 1 := by
          clear ih ih' htn
          induction n, htn' using Nat.le_induction with
          | base => exact le_rfl
          | succ n _ ihn => exact ihn.trans (dpValue_mono_left μ n 1)
        have hdp_le : dpValue μ t 1 ≤ prophetValue μ n 1 :=
          hdp_mono.trans (dpValue_le_prophetValue μ h0 hint n 1)
        have hm_le : m (prophetValue μ n 1) ≤ m (dpValue μ t 1) := hm_anti hdp_le
        have hrec := dpValue_rec_tailIntegral μ hint t 0
        rw [dpThreshold_succ_succ, dpValue_zero_right, sub_zero] at hrec
        simp only [Nat.zero_add] at hrec
        have hm_eq : ∫ u in Set.Ioi (dpValue μ t 1), survivalFun μ u = m (dpValue μ t 1) := by
          dsimp [m]; rw [max_eq_left (dpValue_nonneg μ t 1)]
        rw [hrec, hm_eq]
        push_cast; linarith
  have hpv1_pos : ∀ n : ℕ, 1 ≤ n → 0 < prophetValue μ n 1 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 := hdp_ge_mul n n le_rfl
    have h2 := dpValue_le_prophetValue μ h0 hint n 1
    exact lt_of_lt_of_le (mul_pos hn_pos (hm_pos _)) (h1.trans h2)
  have hdp1_lim : Tendsto (fun n : ℕ ↦ dpValue μ n 1 / prophetValue μ n 1) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * m (evtQuantile μ n) / prophetValue μ n 1) *
          (m (prophetValue μ n 1) / m (evtQuantile μ n))) atTop (𝓝 1) := by
      simpa only [inv_one, mul_one] using
        ((hpv1_lim.inv₀ one_ne_zero).congr (fun n ↦ inv_div _ _)).mul hm_pv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hpv_pos := hpv1_pos n hn1
      have hm_ne := (hm_pos (evtQuantile μ n)).ne'
      have h_eq : ((n : ℝ) * m (evtQuantile μ n) / prophetValue μ n 1) *
            (m (prophetValue μ n 1) / m (evtQuantile μ n)) =
          (n : ℝ) * m (prophetValue μ n 1) / prophetValue μ n 1 := by
        dsimp only [m] at hm_ne ⊢
        field_simp [hpv_pos.ne', hm_ne]
      rw [h_eq]
      exact div_le_div_of_nonneg_right (hdp_ge_mul n n le_rfl) hpv_pos.le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      exact div_le_one_of_le₀ (dpValue_le_prophetValue μ h0 hint n 1) (hpv1_pos n hn1).le
  have hdp_mono_k : ∀ n : ℕ, dpValue μ n 1 ≤ dpValue μ n k := by
    intro n
    clear hdp1_lim hpv1_pos hdp_ge_mul hm_pv_lim hS1 hq_top hpv1_lim hq_div hratio hT_pos
      hm_anti hm_pos hf_lim
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact ih.trans (dpValue_mono_right μ hint n j)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact hdp1_lim
  have hbeta_nn : ∀ r n : ℕ, 1 ≤ r → r ≤ n →
      0 ≤ ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
    intro r n hr hrn
    rw [integral_quantile_one_sub_betaMeasure_eq_orderStatistic μ hr hrn]
    refine integral_nonneg_of_ae ?_
    have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i : Fin n, 0 ≤ x i := by
      rw [ae_all_iff]; intro i; rw [ae_iff]
      rw [show {x : Fin n → ℝ | ¬ (0 ≤ x i)} = Function.eval i ⁻¹' Set.Iio 0 by ext x; simp,
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
          measurableSet_Iio.nullMeasurableSet, h0]
    filter_upwards [hae] with x hx
    rw [TauCeti.orderStatistic_def]
    exact hx _
  have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hpv_k_split : ∀ n : ℕ, k ≤ n → prophetValue μ n k =
      prophetValue μ n 1 + ∑ r ∈ Finset.Icc 2 k,
        ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
    intro n hkn
    rw [prophetValue_eq_sum_betaMeasure μ hint hkn,
      prophetValue_eq_sum_betaMeasure μ hint (by omega : 1 ≤ n), Finset.Icc_self,
      Finset.sum_singleton, hIcc, Finset.sum_insert (by simp)]
  have hpv1_le_k : ∀ n : ℕ, k ≤ n → prophetValue μ n 1 ≤ prophetValue μ n k := by
    intro n hkn
    rw [hpv_k_split n hkn]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun r hr ↦
      hbeta_nn r n (by have := (Finset.mem_Icc.mp hr).1; omega)
        ((Finset.mem_Icc.mp hr).2.trans hkn))
  have hpvk_rat :
      Tendsto (fun n : ℕ ↦ prophetValue μ n k / prophetValue μ n 1) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := 4 * (k : ℝ) / ε + 2
    have hM2 : 2 ≤ M := by dsimp [M]; linarith [show 0 ≤ 4 * (k : ℝ) / ε by positivity]
    have hM_pos : 0 < M := by positivity
    have hM_eps : 2 * (k : ℝ) / M < ε / 2 := by
      have h1 : 4 * (k : ℝ) / ε < M := by dsimp [M]; linarith
      have h2 : 4 * (k : ℝ) < ε * M := by have := (div_lt_iff₀ hε).mp h1; linarith
      exact (div_lt_iff₀ hM_pos).mpr (by linarith)
    have ha_rat : Tendsto (fun n : ℕ ↦ evtQuantile μ (M * n) / evtQuantile μ n) atTop (𝓝 M) := by
      have h1 := ((isRegularlyVarying_evtQuantile_frechet μ one_pos hdoa).tendsto_div hM_pos).comp
        tendsto_natCast_atTop_atTop
      rw [Real.rpow_one] at h1
      exact h1.congr fun _ ↦ rfl
    have ha_pv :
        Tendsto (fun n : ℕ ↦ (k : ℝ) * (evtQuantile μ (M * n) / prophetValue μ n 1))
          atTop (𝓝 0) := by
      have h_inv :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) * m (evtQuantile μ n)) / prophetValue μ n 1)
            atTop (𝓝 1) := by
        simpa only [inv_one] using (hpv1_lim.inv₀ one_ne_zero).congr (fun n ↦ inv_div _ _)
      have h_prod := ((ha_rat.mul hq_div).mul h_inv).const_mul (k : ℝ)
      rw [mul_zero, zero_mul, mul_zero] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        hq_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hn1 hqn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hm_ne : m (evtQuantile μ n) ≠ 0 := (hm_pos _).ne'
      have hpv_ne : prophetValue μ n 1 ≠ 0 := (hpv1_pos n hn1).ne'
      dsimp only [m] at hm_ne ⊢
      field_simp [hqn.ne', hn_pos.ne', hm_ne, hpv_ne]
    refine eventually_atTop.mp ?_
    filter_upwards [eventually_ge_atTop (max k 2),
      ha_pv.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))] with n hn hka
    have hkn : k ≤ n := (le_max_left _ _).trans hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpv_pos := hpv1_pos n hn1
    have hMn_gt : 1 < M * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    let a : ℝ := evtQuantile μ (M * n)
    have ha_nn : 0 ≤ a := evtQuantile_nonneg μ h0 hMn_gt.le
    have hSa_bd : survivalFun μ a ≤ 1 / (M * n) := by
      have hcdf := Measure.le_cdf_quantile μ
        (sub_lt_self (1 : ℝ) (one_div_pos.mpr (zero_lt_one.trans hMn_gt)))
      rw [← evtQuantile_def] at hcdf; rw [survivalFun_def]; linarith
    have hSa_half : survivalFun μ a ≤ 1 / 2 :=
      hSa_bd.trans (one_div_le_one_div_of_le two_pos (by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith))
    have h2_bd := integral_betaMeasure_two_le μ h0 hint hn2 ha_nn hSa_half
    have hsum_le : ∑ r ∈ Finset.Icc 2 k,
          ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) ≤
        (k : ℝ) * ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) := by
      have hle1 : ∑ r ∈ Finset.Icc 2 k,
            ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) ≤
          ∑ _r ∈ Finset.Icc 2 k,
            ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun r hr ↦
          integral_betaMeasure_r_le_two μ hint (Finset.mem_Icc.mp hr).1
            ((Finset.mem_Icc.mp hr).2.trans hkn)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hle1
      have hcard : ((k + 1 - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k + 1 - 2 ≤ k)
      have h2_nn : 0 ≤ ∫ u, μ.quantile (1 - u) ∂betaMeasure (2 : ℝ) ((n - 1 : ℕ) : ℝ) := by
        have h1 := hbeta_nn 2 n (by omega) ((Nat.succ_le_of_lt hk2).trans hkn)
        rwa [show n - 2 + 1 = n - 1 by omega] at h1
      exact hle1.trans (mul_le_mul_of_nonneg_right hcard h2_nn)
    have hpv_k_le : prophetValue μ n k ≤
        prophetValue μ n 1 +
          (k : ℝ) * (a + 2 * (n : ℝ) * survivalFun μ a * prophetValue μ n 1) := by
      rw [hpv_k_split n hkn]
      exact add_le_add le_rfl (hsum_le.trans (mul_le_mul_of_nonneg_left h2_bd (by positivity)))
    have hrat_hi : prophetValue μ n k / prophetValue μ n 1 ≤
        1 + (k : ℝ) * (a / prophetValue μ n 1) + 2 * (k : ℝ) * ((n : ℝ) * survivalFun μ a) := by
      refine (div_le_div_of_nonneg_right hpv_k_le hpv_pos.le).trans_eq ?_
      field_simp [hpv_pos.ne']; ring
    have hSa_tail : 2 * (k : ℝ) * ((n : ℝ) * survivalFun μ a) ≤ 2 * (k : ℝ) / M := by
      calc 2 * (k : ℝ) * ((n : ℝ) * survivalFun μ a)
          ≤ 2 * (k : ℝ) * ((n : ℝ) * (1 / (M * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSa_bd hn_pos.le) (by positivity)
        _ = 2 * (k : ℝ) / M := by field_simp [hn_pos.ne', hM_pos.ne']
    have hrat_ge : 1 ≤ prophetValue μ n k / prophetValue μ n 1 :=
      (one_le_div hpv_pos).mpr (hpv1_le_k n hkn)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrat_ge)]
    linarith
  have hlo_lim : Tendsto
      (fun n : ℕ ↦ (dpValue μ n 1 / prophetValue μ n 1) / (prophetValue μ n k / prophetValue μ n 1))
      atTop (𝓝 1) := by
    have h1 := hdp1_lim.div hpvk_rat one_ne_zero
    rw [div_one] at h1
    exact h1.congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hkn : k ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hpv1 := hpv1_pos n hn1
    have hpvk : 0 < prophetValue μ n k := lt_of_lt_of_le hpv1 (hpv1_le_k n hkn)
    rw [div_div_div_cancel_right₀ hpv1.ne']
    exact div_le_div_of_nonneg_right (hdp_mono_k n) hpvk.le
  · filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hkn : k ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hpvk : 0 < prophetValue μ n k := lt_of_lt_of_le (hpv1_pos n hn1) (hpv1_le_k n hkn)
    exact div_le_one_of_le₀ (dpValue_le_prophetValue μ h0 hint n k) hpvk.le

end Papers.arxiv_2602_18756
