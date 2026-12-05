module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.TotalBias

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples and Joint Continuous-Time Witnesses for Total Bias Regimes

This module formalizes concrete counterexamples to the literal total-bias asymptotic dichotomy in
Section 4 (`_main.tex:645-652`) together with strict extrapolation and joint intended-domain
continuous-time QCD witnesses for Theorems 4.1, 4.2, and asymptotic unbiasedness.

## Main declarations

- `counterexample_totalBias_asymptotic_regime_and_rate`: Case-1 erratum verification showing that
  for i.i.d. $\tau_i \sim \mathrm{Uniform}(0, 1)$ and $C_i \sim \mathrm{Uniform}(0, 2)$,
  $t_F = t_H = 1 < 2 = t_G$, so the literal $t_F < t_H$ fails, the $[t_H, t_F]$ boundary integrals
  vanish, total bias at $a = t_F$ still converges to `0` (`Tendsto ... atTop (𝓝 0)`), and the
  $[0, t_F]$ upper-bound integral decays only as $\Omega(1 / N)$ (while exponential decay holds
  on $[0, a]$ for any $0 \le a < t_H$).
- `exists_strict_extrapolation_nonvanishing_kmArl_totalBias`: witness with $t_H = 1 < 2 = t_F$
  where the $N$-independent extrapolation integrals over `[t_H, t_F]` are strictly positive.
- `exists_strict_joint_kmArl_and_kmAdd_totalBias`: unified continuous-time online-QCD witness on a
  single probability space with mixed pre-change ($\nu = \infty$) and post-change ($\nu < \infty$)
  streams simultaneously satisfying Theorems 4.1 (`kmArlFiniteSampleBias_bounds_online`), 4.2, and
  asymptotic total-bias unbiasedness for both KM-ARL and KM-ADD with nontrivial censoring.

## Source correspondence

- `_main.tex` (Section 4, lines 556 and 645–652),
  `arXiv:2605.18798v1`.

## Formalization Notes

- `_main.tex:645-652` (`arXiv:2605.18798v1`): verified by
  `counterexample_totalBias_asymptotic_regime_and_rate` and logged in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Private Uniform-Measure, Continuity, and Product Helpers -/

section Helpers

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have heq : ⇑(ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b)) =
      fun x ↦ max 0 (min 1 ((x - a) / (b - a))) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure hab]
    have hba : 0 < b - a := sub_pos.mpr hab
    split_ifs with h1 h2
    · have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hba.le
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    · have hge : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      rw [min_eq_left hge, max_eq_right zero_le_one]
    · have hgt : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
      have hlt : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      rw [min_eq_right hlt, max_eq_right hgt]
  rw [heq]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

private lemma cdf_bdd_and_upperEdge_uniformMeasure {a b : ℝ} (hab : a < b) :
    {t : ℝ | ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b) t = 1}.Nonempty ∧
      cdfUpperEdge (TauCeti.Probability.uniformMeasure a b) = b := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hb_cdf : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b) b = 1 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hab]
    simp [hab.not_ge]
  refine ⟨⟨b, hb_cdf⟩, ?_⟩
  rw [cdfUpperEdge_def]
  refine le_antisymm (csInf_le (bddBelow_setOf_cdf_eq_one _) hb_cdf)
    (le_csInf ⟨b, hb_cdf⟩ fun t ht ↦ ?_)
  by_contra hlt
  have ht_lt : t < b := not_le.mp hlt
  have hcdf_lt : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b) t < 1 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right ht_lt.not_ge]
    split_ifs
    · exact zero_lt_one
    · exact (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)
  exact hcdf_lt.ne ht

private lemma continuous_cdf_map_min_of_continuous {μF μG : Measure ℝ} [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hF : Continuous (ProbabilityTheory.cdf μF))
    (hG : Continuous (ProbabilityTheory.cdf μG)) :
    Continuous (ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)) := by
  have h_eq : ⇑(ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)) =
      fun t ↦ 1 - (1 - ProbabilityTheory.cdf μF t) * (1 - ProbabilityTheory.cdf μG t) := by
    ext t; exact ProbabilityTheory.cdf_map_min_prod μF μG t
  rw [h_eq]
  exact continuous_const.sub ((continuous_const.sub hF).mul (continuous_const.sub hG))

private lemma continuous_cdf_map_sub_of_continuous_fst {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX : Continuous (ProbabilityTheory.cdf μX)) :
    Continuous (ProbabilityTheory.cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ p.1 - p.2)) := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ p.1 - p.2
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.sub measurable_snd).aemeasurable).mpr
      inferInstance
  have hrep : ∀ t : ℝ, ProbabilityTheory.cdf μZ t = ∫ y, ProbabilityTheory.cdf μX (t + y) ∂μY := by
    intro t
    have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, Measure.map_apply hm measurableSet_Iic,
      ← Measure.real_def, ← integral_indicator_one (measurableSet_Iic.preimage hm)]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p)
        (μX.prod μY) :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_Iic.preimage hm)
    change ∫ p : ℝ × ℝ,
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) p ∂(μX.prod μY) =
      _
    rw [integral_prod_symm _ hint]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hset : (fun x ↦ ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic t).indicator
        (fun _ ↦ (1 : ℝ)) (x, y)) = (Set.Iic (t + y)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ≤ t + y
      · simp [Set.indicator_of_mem, hx]
      · simp [Set.indicator_of_notMem, hx]
    dsimp only
    rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      ← ProbabilityTheory.cdf_eq_real]
  have hfun : (ProbabilityTheory.cdf μZ : ℝ → ℝ) =
      fun t ↦ ∫ y, ProbabilityTheory.cdf μX (t + y) ∂μY := by
    ext t; exact hrep t
  rw [hfun]
  refine continuous_of_dominated
    (F := fun t y ↦ ProbabilityTheory.cdf μX (t + y)) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · intro t
    exact (hX.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · intro t
    filter_upwards with y
    rw [Real.norm_of_nonneg (ProbabilityTheory.cdf_nonneg μX _)]
    exact ProbabilityTheory.cdf_le_one μX _
  · filter_upwards with y
    exact hX.comp (continuous_id.add continuous_const)

private lemma setIntegral_Icc_eq_Ioc_of_singleton_zero (μ : Measure ℝ)
    (h0 : μ {0} = 0) (b : ℝ) (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc 0 b, f t ∂μ = ∫ t in Set.Ioc 0 b, f t ∂μ := by
  have hunion : Set.Icc 0 b = {0} ∪ Set.Ioc 0 b := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨hx0, hxb⟩
      rcases eq_or_lt_of_le hx0 with rfl | hgt
      · left; rfl
      · right; exact ⟨hgt, hxb⟩
    · rintro (rfl | ⟨hgt, hxb⟩)
      · exact ⟨le_rfl, hb⟩
      · exact ⟨hgt.le, hxb⟩
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc 0 b) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_singleton_iff] at hx1; linarith [hx2.1]
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc,
    Measure.restrict_eq_zero.mpr h0, zero_add]

private lemma integrableOn_const_mul_cdf_Icc_witness (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] {c a : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    IntegrableOn
      (fun t ↦ c * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n)
      (Set.Icc 0 a) μF := by
  let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have _ : IsProbabilityMeasure μH :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
      inferInstance
  refine IntegrableOn.of_bound (measure_lt_top μF _)
    (((measurable_const.mul (ProbabilityTheory.monotone_cdf μG).measurable).mul
      ((ProbabilityTheory.monotone_cdf μH).measurable.pow_const n)).aestronglyMeasurable.restrict)
    c (Filter.Eventually.of_forall fun t ↦ ?_)
  have hG_nn := ProbabilityTheory.cdf_nonneg μG t
  have hH_nn := ProbabilityTheory.cdf_nonneg μH t
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc hG_nn) (pow_nonneg hH_nn n))]
  calc c * ProbabilityTheory.cdf μG t * ProbabilityTheory.cdf μH t ^ n
      ≤ c * 1 * 1 ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (ProbabilityTheory.cdf_le_one μG t) hc)
          (pow_le_pow_left₀ hH_nn (ProbabilityTheory.cdf_le_one μH t) n)
          (pow_nonneg hH_nn n) (mul_nonneg hc zero_le_one)
    _ = c := by simp

private lemma bernoulliHalf_isProbabilityMeasure :
    IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

private lemma bernoulliHalf_singleton (b : Bool) :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) {b} = 2⁻¹ := by
  cases b <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

end Helpers

/-! ### Case-1 Counterexample (`_main.tex:645-652`) and Extrapolation Regime -/

section Counterexamples

/-- **Counterexample to `_main.tex:645-651` (Case-1 erratum verification)**:
taking i.i.d. $\tau_i \sim \mathrm{Uniform}(0, 1)$ and $C_i \sim \mathrm{Uniform}(0, 2)$ satisfies
all hypotheses of Theorem 4.1 (`t_F = 1`, `t_G = 2`, `t_H = 1`) and has:
1. $t_F \ge t_H$ (so the literal $t_F < t_H$ of `_main.tex:645` fails),
2. both `[t_H, t_F]` boundary terms vanish (`= 0`, refuting `_main.tex:646-651`),
3. KM-ARL at $a = t_F$ still converges to `0` (`Tendsto ... atTop (𝓝 0)`),
4. yet the $[0, t_F]$ upper-bound integral decays only polynomially ($\ge \frac{1}{2(n + 2)}$ for
   every $n \in \mathbb{N}$), not exponentially (while exponential decay $O(H(a)^n)$ holds on
   $[0, a]$ for any $0 \le a < t_H$). -/
theorem counterexample_totalBias_asymptotic_regime_and_rate :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μG : Measure ℝ) (_ : IsProbabilityMeasure μG)
      (τ_s C_s : ℕ → Ω → ℝ) (τ : Ω → ℝ) (ν : Ω → WithTop ℝ),
      P {ω | ν ω = ⊤} ≠ 0 ∧
      Measurable τ ∧ (∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) ∧
      Integrable τ (preChangeCond P ν) ∧
      iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P ∧
      (∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P) ∧
      (∀ i, HasLaw (C_s i) μG P) ∧ (∀ i, τ_s i ⟂ᵢ[P] C_s i) ∧
      Continuous (ProbabilityTheory.cdf
        ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)) ∧
      {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty ∧
      cdfUpperEdge ((preChangeCond P ν).map τ) = 1 ∧
      cdfUpperEdge μG = 2 ∧
      cdfUpperEdge
        ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) = 1 ∧
      ¬ cdfUpperEdge ((preChangeCond P ν).map τ) <
          cdfUpperEdge
            ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) ∧
      (∫ t in Set.Icc (cdfUpperEdge ((((preChangeCond P ν).map τ).prod μG).map
          fun p : ℝ × ℝ ↦ min p.1 p.2)) (cdfUpperEdge ((preChangeCond P ν).map τ)),
          t * ProbabilityTheory.cdf μG t ∂((preChangeCond P ν).map τ)) = 0 ∧
      (∫ t in Set.Icc (cdfUpperEdge ((((preChangeCond P ν).map τ).prod μG).map
          fun p : ℝ × ℝ ↦ min p.1 p.2)) (cdfUpperEdge ((preChangeCond P ν).map τ)),
          cdfUpperEdge ((preChangeCond P ν).map τ) *
            ProbabilityTheory.cdf μG t ∂((preChangeCond P ν).map τ)) = 0 ∧
      Tendsto (fun n : ℕ ↦
        kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_s i) (fun i : Fin (n + 1) ↦ C_s i)
          τ ν (cdfUpperEdge ((preChangeCond P ν).map τ))) atTop (𝓝 0) ∧
      (∀ n : ℕ,
        (1 : ℝ) / (2 * ((n : ℝ) + 2)) ≤
          ∫ t in Set.Icc 0 (cdfUpperEdge ((preChangeCond P ν).map τ)),
            cdfUpperEdge ((preChangeCond P ν).map τ) * ProbabilityTheory.cdf μG t *
              ProbabilityTheory.cdf ((((preChangeCond P ν).map τ).prod μG).map
                fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n ∂((preChangeCond P ν).map τ)) ∧
      (∀ (a : ℝ), 0 ≤ a → a < 1 → ∀ n : ℕ,
        |kmArlFiniteSampleBias P (fun i : Fin (n + 1) ↦ τ_s i)
          (fun i : Fin (n + 1) ↦ C_s i) τ ν a| ≤
          a * ProbabilityTheory.cdf ((((preChangeCond P ν).map τ).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) a ^ n ∧
        ProbabilityTheory.cdf ((((preChangeCond P ν).map τ).prod μG).map
          fun p : ℝ × ℝ ↦ min p.1 p.2) a < 1) := by
  let μF : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μG : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  have _ : IsProbabilityMeasure μF := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have _ : IsProbabilityMeasure μG := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let νp : Measure (ℝ × ℝ) := μF.prod μG
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ νp
  have _ : IsProbabilityMeasure P := inferInstance
  let τ : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).1
  let ν : (ℕ → ℝ × ℝ) → WithTop ℝ := fun _ ↦ ⊤
  let τ_s : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let C_s : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := by
    rw [show {ω : ℕ → ℝ × ℝ | ν ω = ⊤} = Set.univ from Set.eq_univ_of_forall fun _ ↦ rfl,
      measure_univ]
    exact one_ne_zero
  have hpre_eq : preChangeCond P ν = P := by
    rw [preChangeCond_def,
      show {ω : ℕ → ℝ × ℝ | ν ω = ⊤} = Set.univ from Set.eq_univ_of_forall fun _ ↦ rfl, cond_univ]
  have hτ_m : Measurable τ := measurable_fst.comp (measurable_pi_apply 0)
  have heval : ∀ i, HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω i) νp P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ νp) i⟩
  have hτ_law : ∀ i, HasLaw (τ_s i) μF P := fun i ↦ by
    refine ⟨(measurable_fst.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [show τ_s i = Prod.fst ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply i), (heval i).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hC_law : ∀ i, HasLaw (C_s i) μG P := fun i ↦ by
    refine ⟨(measurable_snd.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [show C_s i = Prod.snd ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply i), (heval i).map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_τ : (preChangeCond P ν).map τ = μF := by rw [hpre_eq]; exact (hτ_law 0).map_eq
  have hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω := by
    rw [hpre_eq]
    have hae : ∀ᵐ x ∂μF, 0 ≤ x :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hx.1.le
    exact (ae_map_iff hτ_m.aemeasurable measurableSet_Ici).mp (by rwa [(hτ_law 0).map_eq])
  have hτ_int : Integrable τ (preChangeCond P ν) := by
    rw [hpre_eq]
    exact (hτ_law 0).integrable (TauCeti.Probability.integrable_uniformMeasure
      (a := (0 : ℝ)) (b := 1)
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i := fun i ↦
    (indepFun_iff_map_prod_eq_prod_map_map (hτ_law i).aemeasurable
      (hC_law i).aemeasurable).mpr
      (by rw [(heval i).map_eq, (hτ_law i).map_eq, (hC_law i).map_eq])
  have hF_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hG_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
  have hH := continuous_cdf_map_min_of_continuous hF_cont hG_cont
  have ⟨hbddF, htF⟩ := cdf_bdd_and_upperEdge_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have ⟨hbddG, htG⟩ := cdf_bdd_and_upperEdge_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
  have htH : cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) = 1 := by
    rw [cdfUpperEdge_min_eq_min μF μG hbddF hbddG, htF, htG]; norm_num
  have hsingle0 : μF {0} = 0 := (Measure.continuousAt_cdf_iff μF 0).mp hF_cont.continuousAt
  have hsingle1 : μF {1} = 0 := (Measure.continuousAt_cdf_iff μF 1).mp hF_cont.continuousAt
  have hIcc1 : ∀ g : ℝ → ℝ, ∫ t in Set.Icc (1 : ℝ) 1, g t ∂μF = 0 := fun g ↦ by
    rw [Set.Icc_self, Measure.restrict_eq_zero.mpr hsingle1, integral_zero_measure]
  have hrate : ∀ n : ℕ, (1 : ℝ) / (2 * ((n : ℝ) + 2)) ≤
      ∫ t in Set.Icc 0 (1 : ℝ), 1 * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n ∂μF := by
    intro n
    have hpoly : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (t ^ (n + 1)) / 2 ≤ 1 * ProbabilityTheory.cdf μG t *
          ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n := by
      intro t ⟨ht0, ht1⟩
      have hGt : ProbabilityTheory.cdf μG t = t / 2 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
        rcases eq_or_lt_of_le ht0 with rfl | hgt
        · simp
        · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (by linarith : ¬ (2 : ℝ) ≤ t)]; ring
      have hFt : ProbabilityTheory.cdf μF t = t := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
        rcases eq_or_lt_of_le ht0 with rfl | hgt
        · simp
        · rcases eq_or_lt_of_le ht1 with rfl | hlt
          · simp
          · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_le_of_gt hlt)]; ring
      have hHt_ge :
          t ≤ ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t := by
        rw [ProbabilityTheory.cdf_map_min_prod, hFt, hGt]
        nlinarith
      calc (t ^ (n + 1)) / 2 = 1 * (t / 2) * t ^ n := by rw [pow_succ]; ring
        _ ≤ 1 * ProbabilityTheory.cdf μG t *
            ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ n := by
          rw [hGt]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 hHt_ge n)
            (mul_nonneg zero_le_one (div_nonneg ht0 (by norm_num)))
    have hLHS : ∫ t in Set.Icc (0 : ℝ) 1, (t ^ (n + 1)) / 2 ∂μF = 1 / (2 * ((n : ℝ) + 2)) := by
      rw [setIntegral_Icc_eq_Ioc_of_singleton_zero μF hsingle0 1 zero_le_one]
      have hcongr : μF.restrict (Set.Ioc 0 1) = volume.restrict (Set.Ioc 0 1) := by
        rw [show μF = TauCeti.Probability.uniformMeasure 0 1 from rfl,
          TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_smul,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
        norm_num
      rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_div, integral_pow]
      norm_num; ring
    have h_int_L : IntegrableOn (fun t : ℝ ↦ t ^ (n + 1) / 2) (Set.Icc 0 1) μF :=
      (continuous_pow (n + 1) |>.div_const 2).continuousOn.integrableOn_Icc
    have h_int_R := integrableOn_const_mul_cdf_Icc_witness μF μG (c := (1 : ℝ)) (a := 1)
      zero_le_one n
    calc 1 / (2 * ((n : ℝ) + 2)) = ∫ t in Set.Icc (0 : ℝ) 1, t ^ (n + 1) / 2 ∂μF := hLHS.symm
      _ ≤ _ := setIntegral_mono_on h_int_L h_int_R measurableSet_Icc hpoly
  refine ⟨ℕ → ℝ × ℝ, inferInstance, P, inferInstance, μG, inferInstance, τ_s, C_s, τ, ν,
    hP_pre, hτ_m, hτ_nn, hτ_int, hindep, fun i ↦ by rw [hmap_τ]; exact hτ_law i, hC_law, hτC,
    by rw [hmap_τ]; exact hH, by rw [hmap_τ]; exact hbddF, by rw [hmap_τ]; exact htF, htG,
    by rw [hmap_τ]; exact htH, by rw [hmap_τ, htF, htH]; exact lt_irrefl _,
    by rw [hmap_τ, htF, htH]; exact hIcc1 _, by rw [hmap_τ, htF, htH]; exact hIcc1 _, ?_, ?_, ?_⟩
  · exact kmArlTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor hP_pre hτ_m.aemeasurable hτ_nn
      hτ_int hindep (fun i ↦ by rw [hmap_τ]; exact hτ_law i) hC_law hτC
      (by rw [hmap_τ]; exact hH) (by rw [hmap_τ]; exact hbddF)
      (by rw [hmap_τ, htF, htG]; norm_num)
  · intro n; rw [hmap_τ, htF]; exact hrate n
  · intro a ha0 ha1 n
    have haH : a < cdfUpperEdge
        ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) := by
      rw [hmap_τ, htH]; exact ha1
    have hbound := abs_kmArlFiniteSampleBias_le_of_lt_cdfUpperEdge_min hP_pre hτ_m.aemeasurable
      hτ_nn (hindep.precomp (Fin.val_injective : Function.Injective (Fin.val : Fin (n + 1) → ℕ)))
      (fun i ↦ by rw [hmap_τ]; exact hτ_law i) (fun i ↦ hC_law i) (fun i ↦ hτC i)
      (by rw [hmap_τ]; exact hH) ha0 haH
    have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
    rwa [hcard] at hbound

/-- **Extrapolation non-vanishing regime (`t_H < t_F`)**: for $\tau \sim \mathrm{Uniform}(0, 2)$
and $C \sim \mathrm{Uniform}(0, 1)$, $t_H = 1 < 2 = t_F$ and both residual extrapolation integrals
over `[t_H, t_F]` are strictly positive. -/
theorem exists_strict_extrapolation_nonvanishing_kmArl_totalBias :
    ∃ (μF μG : Measure ℝ) (_ : IsProbabilityMeasure μF) (_ : IsProbabilityMeasure μG),
      let μH := (μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2
      let tF := cdfUpperEdge μF
      let tH := cdfUpperEdge μH
      Continuous (ProbabilityTheory.cdf μH) ∧ tH < tF ∧
      0 < (∫ t in Set.Icc tH tF, t * ProbabilityTheory.cdf μG t ∂μF) ∧
      0 < (∫ t in Set.Icc tH tF, tF * ProbabilityTheory.cdf μG t ∂μF) := by
  let μF : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  let μG : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure μF := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have _ : IsProbabilityMeasure μG := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have hF_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
  have hG_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hH := continuous_cdf_map_min_of_continuous hF_cont hG_cont
  have ⟨hbddF, htF⟩ := cdf_bdd_and_upperEdge_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
  have ⟨hbddG, htG⟩ := cdf_bdd_and_upperEdge_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have htH : cdfUpperEdge ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) = 1 := by
    rw [cdfUpperEdge_min_eq_min μF μG hbddF hbddG, htF, htG]; norm_num
  have hIcc_Ioc : μF (Set.Icc (1 : ℝ) 2) = μF (Set.Ioc 1 2) := by
    have hunion : Set.Icc (1 : ℝ) 2 = {1} ∪ Set.Ioc 1 2 := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · left; rfl
        · right; exact ⟨hgt, hx2⟩
      · rintro (rfl | ⟨hgt, hx2⟩)
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨hgt.le, hx2⟩
    have hdisj : Disjoint ({1} : Set ℝ) (Set.Ioc 1 2) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        simp only [Set.mem_singleton_iff] at hx1; linarith [hx2.1]
    have h1 : μF {1} = 0 := (Measure.continuousAt_cdf_iff μF 1).mp hF_cont.continuousAt
    rw [hunion, measure_union hdisj measurableSet_Ioc, h1, zero_add]
  have hI_pos : (0 : ℝ) < ∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) ∂μF := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hIcc_Ioc,
      TauCeti.Probability.uniformMeasure_apply,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by norm_num) le_rfl), Real.volume_Ioc]
    norm_num
  have hpos1 : 0 < ∫ t in Set.Icc (1 : ℝ) 2, t * ProbabilityTheory.cdf μG t ∂μF := by
    refine lt_of_lt_of_le hI_pos (setIntegral_mono_on (integrable_const _).integrableOn ?_
      measurableSet_Icc fun t ht ↦ ?_)
    · exact IntegrableOn.of_bound (measure_lt_top μF _)
        (measurable_id.mul (ProbabilityTheory.monotone_cdf μG).measurable
          |>.aestronglyMeasurable.restrict)
        2 ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans ht.1)
            (ProbabilityTheory.cdf_nonneg μG t))]
          exact mul_le_mul_of_nonneg_left (ProbabilityTheory.cdf_le_one μG t)
            ((by norm_num : (0 : ℝ) ≤ 1).trans ht.1) |>.trans (by linarith [ht.2]))
    · have hGt : ProbabilityTheory.cdf μG t = 1 := by
        have ht_nle : ¬ t ≤ 0 := by linarith [ht.1]
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
        simp [ht.1, ht_nle]
      rw [hGt, mul_one]; exact ht.1
  have hpos2 : 0 < ∫ t in Set.Icc (1 : ℝ) 2, (2 : ℝ) * ProbabilityTheory.cdf μG t ∂μF := by
    refine lt_of_lt_of_le hI_pos (setIntegral_mono_on (integrable_const _).integrableOn ?_
      measurableSet_Icc fun t ht ↦ ?_)
    · exact IntegrableOn.of_bound (measure_lt_top μF _)
        (measurable_const.mul (ProbabilityTheory.monotone_cdf μG).measurable
          |>.aestronglyMeasurable.restrict)
        2 (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (ProbabilityTheory.cdf_nonneg μG t))]
          exact mul_le_of_le_one_right (by norm_num) (ProbabilityTheory.cdf_le_one μG t))
    · have hGt : ProbabilityTheory.cdf μG t = 1 := by
        have ht_nle : ¬ t ≤ 0 := by linarith [ht.1]
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
        simp [ht.1, ht_nle]
      rw [hGt, mul_one]; norm_num
  refine ⟨μF, μG, inferInstance, inferInstance, hH, ?_, ?_, ?_⟩
  · rw [htH, htF]; norm_num
  · rw [htH, htF]; exact hpos1
  · rw [htH, htF]; exact hpos2

end Counterexamples

/-! ### Joint Continuous-Time Online-QCD Non-Vacuity Witness -/

section JointWitness

private lemma infinitePi_coord0_cond_map_reordered
    (μ₀ μT : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μT]
    (μB : Measure Bool) [IsProbabilityMeasure μB]
    (μV : Measure ℝ) [IsProbabilityMeasure μV]
    (hB : ∀ b, μB {b} = 2⁻¹) (b₀ : Bool) :
    let ν₀ : Measure ((ℝ × ℝ) × (Bool × ℝ)) := (μ₀.prod μT).prod (μB.prod μV)
    let P : Measure (ℕ → (ℝ × ℝ) × (Bool × ℝ)) := Measure.infinitePi fun _ ↦ ν₀
    (P[| {ω | (ω 0).2.1 = b₀}]).map (fun ω ↦ ((ω 0).1, (ω 0).2.2)) = (μ₀.prod μT).prod μV := by
  intro ν₀ P
  let ψ : (ℝ × ℝ) × (Bool × ℝ) → (ℝ × ℝ) × ℝ := fun s ↦ (s.1, s.2.2)
  have hψ : Measurable ψ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hπ0 : Measurable (fun ω : ℕ → (ℝ × ℝ) × (Bool × ℝ) ↦ ω 0) := measurable_pi_apply 0
  have hb_meas_s : MeasurableSet {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton b₀)
  have hb_meas : MeasurableSet {ω : ℕ → (ℝ × ℝ) × (Bool × ℝ) | (ω 0).2.1 = b₀} :=
    hπ0 hb_meas_s
  have heval0 : P.map (fun ω : ℕ → (ℝ × ℝ) × (Bool × ℝ) ↦ ω 0) = ν₀ :=
    Measure.infinitePi_map_eval (fun _ ↦ ν₀) 0
  have hP_b₀ : P {ω | (ω 0).2.1 = b₀} = 2⁻¹ := by
    have hpre : {ω : ℕ → (ℝ × ℝ) × (Bool × ℝ) | (ω 0).2.1 = b₀} =
        (fun ω ↦ ω 0) ⁻¹' {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀} := rfl
    rw [hpre, ← Measure.map_apply hπ0 hb_meas_s, heval0]
    have hset : {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀} =
        Set.univ ×ˢ ({b₀} ×ˢ Set.univ) := by
      ext ⟨xt, b, v⟩; simp
    rw [hset, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, hB b₀]
    simp
  ext E hE
  change ((P[| {ω | (ω 0).2.1 = b₀}]).map (ψ ∘ fun ω ↦ ω 0)) E = ((μ₀.prod μT).prod μV) E
  rw [Measure.map_apply (hψ.comp hπ0) hE, cond_apply hb_meas, hP_b₀]
  have hinter : {ω : ℕ → (ℝ × ℝ) × (Bool × ℝ) | (ω 0).2.1 = b₀} ∩
      (ψ ∘ fun ω ↦ ω 0) ⁻¹' E =
      (fun ω ↦ ω 0) ⁻¹' {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀ ∧ ψ s ∈ E} := rfl
  have hS_meas : MeasurableSet {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀ ∧ ψ s ∈ E} :=
    hb_meas_s.inter (hψ hE)
  rw [hinter, ← Measure.map_apply hπ0 hS_meas, heval0]
  have hν_val : ν₀ {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀ ∧ ψ s ∈ E} =
      2⁻¹ * ((μ₀.prod μT).prod μV) E := by
    rw [Measure.prod_apply hS_meas]
    have hinner : ∀ xt : ℝ × ℝ, (μB.prod μV)
        (Prod.mk xt ⁻¹' {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀ ∧ ψ s ∈ E}) =
        2⁻¹ * μV {v : ℝ | (xt, v) ∈ E} := by
      intro xt
      have hset : Prod.mk xt ⁻¹' {s : (ℝ × ℝ) × (Bool × ℝ) | s.2.1 = b₀ ∧ ψ s ∈ E} =
          ({b₀} : Set Bool) ×ˢ {v : ℝ | (xt, v) ∈ E} := by
        ext ⟨b, v⟩; simp [ψ]
      rw [hset, Measure.prod_prod, hB b₀]
    simp_rw [hinner]
    change (∫⁻ xt : ℝ × ℝ, 2⁻¹ * μV (Prod.mk xt ⁻¹' E) ∂(μ₀.prod μT)) = _
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hE), ← Measure.prod_apply hE]
  rw [hν_val, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Joint continuous-time online-QCD non-vacuity witness**: on a single probability space
$(\Omega, P)$ with continuous pre-change detection time $\tau \mid (\nu = \infty) \sim
\mathrm{Uniform}(0, 1)$, mixed changepoint $\nu$ ($\nu = \infty$ and finite $\nu \sim
\mathrm{Uniform}(0, 1)$ each with probability $1/2$), sequence horizon $T \sim
\mathrm{Uniform}(0, 2)$, and online observed alarm time $\tau_{\mathrm{obs}, i}$ matching
$\tau_{\mathrm{pre}, i}$ before censoring:
- both pre-change and post-change conditioning events have nonzero probability,
- $(\tau_{\mathrm{pre}, i}, T_i, \nu_i)$ satisfy the mutual independence hypotheses of Theorem
  4.1 (`kmArlFiniteSampleBias_bounds_online`),
- post-change detection delay $\Delta\tau$ and censoring horizon $T - \nu$ are independent under
  `postChangeDelayCond P τ ν` and satisfy Theorem 4.2,
- censoring is genuinely active ($0 < G^{\mathrm{ARL}}(t_F^{\mathrm{ARL}}) < 1$ and
  $0 < G^{\mathrm{ADD}}(t_F^{\mathrm{ADD}}) < 1$), and
- total biases of both KM-ARL and KM-ADD converge to `0` as sample size $n + 1 \to \infty$. -/
theorem exists_strict_joint_kmArl_and_kmAdd_totalBias :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μG_arl μG_add : Measure ℝ) (_ : IsProbabilityMeasure μG_arl)
      (_ : IsProbabilityMeasure μG_add)
      (τ T : Ω → ℝ) (ν : Ω → WithTop ℝ)
      (τ_obs_s τ_pre_s T_s Δτ_s C_add_s : ℕ → Ω → ℝ) (ν_s : ℕ → Ω → WithTop ℝ),
      Measurable τ ∧ Measurable T ∧ Measurable ν ∧
      P {ω | ν ω = ⊤} ≠ 0 ∧
      P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0 ∧
      (∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) ∧
      Integrable τ (preChangeCond P ν) ∧
      Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν) ∧
      HasLaw (delayHorizon T ν) μG_add (postChangeDelayCond P τ ν) ∧
      detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν ∧
      (∀ i, Measurable (τ_pre_s i) ∧ Measurable (T_s i) ∧ Measurable (ν_s i)) ∧
      iIndepFun (fun i ω ↦ (τ_pre_s i ω, (ν_s i ω, T_s i ω))) P ∧
      (∀ i, HasLaw (τ_pre_s i) ((preChangeCond P ν).map τ) P) ∧
      (∀ i, HasLaw (fun ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)) μG_arl P) ∧
      (∀ i, τ_pre_s i ⟂ᵢ[P] T_s i) ∧
      (∀ i, (fun ω ↦ (τ_pre_s i ω, T_s i ω)) ⟂ᵢ[P] ν_s i) ∧
      (∀ i ω,
        (τ_obs_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω) ↔
          τ_pre_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω)) ∧
        (τ_obs_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω) → τ_obs_s i ω = τ_pre_s i ω)) ∧
      Continuous (ProbabilityTheory.cdf
        ((((preChangeCond P ν).map τ).prod μG_arl).map fun p : ℝ × ℝ ↦ min p.1 p.2)) ∧
      {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map τ) t = 1}.Nonempty ∧
      0 < ProbabilityTheory.cdf μG_arl (cdfUpperEdge ((preChangeCond P ν).map τ)) ∧
      cdfUpperEdge ((preChangeCond P ν).map τ) < cdfUpperEdge μG_arl ∧
      iIndepFun (fun i ω ↦ (Δτ_s i ω, C_add_s i ω)) P ∧
      (∀ i, HasLaw (Δτ_s i) ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P) ∧
      (∀ i, HasLaw (C_add_s i) μG_add P) ∧
      (∀ i, Δτ_s i ⟂ᵢ[P] C_add_s i) ∧
      Continuous (ProbabilityTheory.cdf
        ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG_add).map
          fun p : ℝ × ℝ ↦ min p.1 p.2)) ∧
      {t : ℝ | ProbabilityTheory.cdf
        ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) t = 1}.Nonempty ∧
      0 < ProbabilityTheory.cdf μG_add
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))) ∧
      cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) <
        cdfUpperEdge μG_add ∧
      Tendsto (fun n : ℕ ↦
        kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_obs_s i)
          (fun i : Fin (n + 1) ↦ fun ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω))
          τ ν (cdfUpperEdge ((preChangeCond P ν).map τ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        kmAddTotalBias P (fun i : Fin (n + 1) ↦ Δτ_s i) (fun i : Fin (n + 1) ↦ C_add_s i)
          τ ν (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))))
        atTop (𝓝 0) := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μT : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  let μB : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  let μV : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure μ₀ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have _ : IsProbabilityMeasure μT := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have _ : IsProbabilityMeasure μB := bernoulliHalf_isProbabilityMeasure
  have _ : IsProbabilityMeasure μV := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let S := (ℝ × ℝ) × (Bool × ℝ)
  let ν₀ : Measure S := (μ₀.prod μT).prod (μB.prod μV)
  let Ω := ℕ → S
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν₀
  have _ : IsProbabilityMeasure P := inferInstance
  let τ : Ω → ℝ := fun ω ↦ if (ω 0).2.1 then (ω 0).1.1 else (ω 0).2.2 + max 0 (ω 0).1.1
  let ν : Ω → WithTop ℝ := fun ω ↦ if (ω 0).2.1 then ⊤ else ((ω 0).2.2 : WithTop ℝ)
  let T : Ω → ℝ := fun ω ↦ (ω 0).1.2
  let τ_pre_s : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.1
  let ν_s : ℕ → Ω → WithTop ℝ := fun i ω ↦ if (ω i).2.1 then ⊤ else ((ω i).2.2 : WithTop ℝ)
  let T_s : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.2
  let C_arl_s : ℕ → Ω → ℝ := fun i ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)
  let τ_obs_s : ℕ → Ω → ℝ := fun i ω ↦
    if τ_pre_s i ω < C_arl_s i ω then τ_pre_s i ω else C_arl_s i ω + 1
  let Δτ_s : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.1
  let C_add_s : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.2 - (ω i).2.2
  let g_arl : ℝ × (Bool × ℝ) → ℝ := fun q ↦ if q.2.1 then q.1 else min q.2.2 q.1
  let μG_arl : Measure ℝ := (μT.prod (μB.prod μV)).map g_arl
  let g_add : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  let μG_add : Measure ℝ := (μT.prod μV).map g_add
  have hm_arl : Measurable g_arl :=
    Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      measurable_fst ((measurable_snd.comp measurable_snd).min measurable_fst)
  have hm_add : Measurable g_add := measurable_fst.sub measurable_snd
  have _ : IsProbabilityMeasure μG_arl :=
    (Measure.isProbabilityMeasure_map_iff hm_arl.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μG_add :=
    (Measure.isProbabilityMeasure_map_iff hm_add.aemeasurable).mpr inferInstance
  have hπ : ∀ i, Measurable (fun ω : Ω ↦ ω i) := measurable_pi_apply
  have hb_meas : ∀ i, MeasurableSet {ω : Ω | (ω i).2.1 = true} := fun i ↦
    (measurable_fst.comp (measurable_snd.comp (hπ i))) (measurableSet_singleton true)
  have hτ_pre_m : ∀ i, Measurable (τ_pre_s i) := fun i ↦
    measurable_fst.comp (measurable_fst.comp (hπ i))
  have hT_m : ∀ i, Measurable (T_s i) := fun i ↦
    measurable_snd.comp (measurable_fst.comp (hπ i))
  have hν_m : ∀ i, Measurable (ν_s i) := fun i ↦
    Measurable.ite (hb_meas i) measurable_const
      (WithTop.continuous_coe.measurable.comp (measurable_snd.comp (measurable_snd.comp (hπ i))))
  have hτ_m : Measurable τ :=
    Measurable.ite (hb_meas 0) (hτ_pre_m 0)
      ((measurable_snd.comp (measurable_snd.comp (hπ 0))).add
        (measurable_const.max (hτ_pre_m 0)))
  have hTm : Measurable T := hT_m 0
  have hνm : Measurable ν := hν_m 0
  have heval : ∀ i, HasLaw (fun ω : Ω ↦ ω i) ν₀ P := fun i ↦
    ⟨(hπ i).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ ν₀) i⟩
  have hpre_set : {ω : Ω | ν ω = ⊤} = {ω : Ω | (ω 0).2.1 = true} := by
    ext ω; cases h : (ω 0).2.1 <;> simp [ν, h]
  have hpost_set : {ω : Ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} = {ω : Ω | (ω 0).2.1 = false} := by
    ext ω
    cases h : (ω 0).2.1
    · have hν_eq : ν ω = ((ω 0).2.2 : WithTop ℝ) := by simp [ν, h]
      have hτ_eq : τ ω = (ω 0).2.2 + max 0 (ω 0).1.1 := by simp [τ, h]
      simp [h, hν_eq, hτ_eq]
    · simp [ν, h]
  have hP_b : ∀ b₀ : Bool, P {ω : Ω | (ω 0).2.1 = b₀} = 2⁻¹ := fun b₀ ↦ by
    have hpre : {ω : Ω | (ω 0).2.1 = b₀} = (fun ω ↦ ω 0) ⁻¹' {s : S | s.2.1 = b₀} := rfl
    have hs : MeasurableSet {s : S | s.2.1 = b₀} :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton b₀)
    rw [hpre, ← Measure.map_apply (hπ 0) hs, (heval 0).map_eq]
    have hbox : {s : S | s.2.1 = b₀} = Set.univ ×ˢ ({b₀} ×ˢ Set.univ) := by
      dsimp only [S]
      ext ⟨xt, b, v⟩
      simp [eq_comm]
    rw [hbox, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      bernoulliHalf_singleton b₀]
    simp
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := by rw [hpre_set, hP_b true]; simp
  have hP_post : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0 := by
    rw [hpost_set, hP_b false]; simp
  have hcond_law : ∀ b₀ : Bool,
      (P[| {ω : Ω | (ω 0).2.1 = b₀}]).map (fun ω ↦ ((ω 0).1, (ω 0).2.2)) =
        (μ₀.prod μT).prod μV := fun b₀ ↦
    infinitePi_coord0_cond_map_reordered μ₀ μT μB μV bernoulliHalf_singleton b₀
  have hcond_prob : ∀ b₀ : Bool, IsProbabilityMeasure (P[| {ω : Ω | (ω 0).2.1 = b₀}]) := fun b₀ ↦
    cond_isProbabilityMeasure (by rw [hP_b b₀]; simp)
  have hpre_prob := hcond_prob true
  have hpost_prob := hcond_prob false
  have hmap_pre_triple :
      (preChangeCond P ν).map (fun ω ↦ ((ω 0).1, (ω 0).2.2)) = (μ₀.prod μT).prod μV := by
    rw [preChangeCond_def, hpre_set]; exact hcond_law true
  have hmap_post_triple :
      (postChangeDelayCond P τ ν).map (fun ω ↦ ((ω 0).1, (ω 0).2.2)) = (μ₀.prod μT).prod μV := by
    rw [postChangeDelayCond_def, hpost_set]; exact hcond_law false
  have hpre_eq_fst : ∀ᵐ ω ∂preChangeCond P ν, τ ω = (ω 0).1.1 := by
    rw [preChangeCond_def, hpre_set]
    refine ae_cond_of_forall_mem (hb_meas 0) fun ω hω ↦ ?_
    have hωt : (ω 0).2.1 = true := hω
    simp [τ, hωt]
  have hmap_pre : (preChangeCond P ν).map τ = μ₀ := by
    have hm1 : Measurable (fun ω : Ω ↦ ((ω 0).1, (ω 0).2.2)) :=
      (measurable_fst.comp (hπ 0)).prodMk (measurable_snd.comp (measurable_snd.comp (hπ 0)))
    rw [Measure.map_congr hpre_eq_fst]
    change (preChangeCond P ν).map ((Prod.fst ∘ Prod.fst) ∘ fun ω ↦ ((ω 0).1, (ω 0).2.2)) = μ₀
    rw [← Measure.map_map (measurable_fst.comp measurable_fst) hm1, hmap_pre_triple,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω := by
    have _ : IsProbabilityMeasure (preChangeCond P ν) := by
      rw [preChangeCond_def, hpre_set]; exact hpre_prob
    have hae0 : ∀ᵐ x ∂μ₀, 0 ≤ x :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hx.1.le
    exact (ae_map_iff hτ_m.aemeasurable measurableSet_Ici).mp (by rwa [hmap_pre])
  have hτ_int : Integrable τ (preChangeCond P ν) := by
    have _ : IsProbabilityMeasure (preChangeCond P ν) := by
      rw [preChangeCond_def, hpre_set]; exact hpre_prob
    have h_law : HasLaw τ μ₀ (preChangeCond P ν) := ⟨hτ_m.aemeasurable, hmap_pre⟩
    exact h_law.integrable (TauCeti.Probability.integrable_uniformMeasure
      (a := (0 : ℝ)) (b := 1)
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hpost_eq_Δ : ∀ᵐ ω ∂postChangeDelayCond P τ ν,
      detectionDelay τ ν ω = max 0 (ω 0).1.1 := by
    rw [postChangeDelayCond_def, hpost_set]
    refine ae_cond_of_forall_mem ((measurable_fst.comp (measurable_snd.comp (hπ 0)))
        (measurableSet_singleton false)) fun ω hω ↦ ?_
    have hωf : (ω 0).2.1 = false := hω
    have hν_eq : ν ω = ((ω 0).2.2 : WithTop ℝ) := by simp [ν, hωf]
    have hτ_eq : τ ω = (ω 0).2.2 + max 0 (ω 0).1.1 := by simp [τ, hωf]
    simp [detectionDelay_of_eq_coe hν_eq, hτ_eq]
  have hpost_eq_ΔT : ∀ᵐ ω ∂postChangeDelayCond P τ ν,
      delayHorizon T ν ω = (ω 0).1.2 - (ω 0).2.2 := by
    rw [postChangeDelayCond_def, hpost_set]
    refine ae_cond_of_forall_mem ((measurable_fst.comp (measurable_snd.comp (hπ 0)))
        (measurableSet_singleton false)) fun ω hω ↦ ?_
    have hωf : (ω 0).2.1 = false := hω
    have hν_eq : ν ω = ((ω 0).2.2 : WithTop ℝ) := by simp [ν, hωf]
    simp [delayHorizon_of_eq_coe hν_eq, T]
  have hm_triple : Measurable (fun ω : Ω ↦ ((ω 0).1, (ω 0).2.2)) :=
    (measurable_fst.comp (hπ 0)).prodMk (measurable_snd.comp (measurable_snd.comp (hπ 0)))
  have hmap_post_assoc :
      (postChangeDelayCond P τ ν).map
        (fun ω ↦ ((ω 0).1.1, ((ω 0).1.2, (ω 0).2.2))) = μ₀.prod (μT.prod μV) := by
    change (postChangeDelayCond P τ ν).map
        (MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((ω 0).1, (ω 0).2.2)) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable hm_triple, hmap_post_triple,
      Measure.prodAssoc_prod]
  have hm_post_assoc : Measurable (fun ω : Ω ↦ ((ω 0).1.1, ((ω 0).1.2, (ω 0).2.2))) :=
    (hτ_pre_m 0).prodMk ((hT_m 0).prodMk (measurable_snd.comp (measurable_snd.comp (hπ 0))))
  have hpost_x_nn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ (ω 0).1.1 := by
    have hae : ∀ᵐ q : ℝ × ℝ × ℝ ∂(μ₀.prod (μT.prod μV)), 0 ≤ q.1 := by
      have hae0 : ∀ᵐ x ∂μ₀, 0 ≤ x :=
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hx.1.le
      have h1 : ((μ₀.prod (μT.prod μV)).map Prod.fst) {x | ¬ 0 ≤ x} = 0 := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]; exact ae_iff.mp hae0
      have hs : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
      rw [show {x : ℝ | ¬ 0 ≤ x} = {x : ℝ | 0 ≤ x}ᶜ from rfl,
        Measure.map_apply measurable_fst hs.compl] at h1
      exact ae_iff.mpr (by simpa [Set.preimage] using h1)
    rw [← hmap_post_assoc] at hae
    exact (ae_map_iff hm_post_assoc.aemeasurable
      (measurableSet_le measurable_const measurable_fst)).mp hae
  have hpost_eq_x : ∀ᵐ ω ∂postChangeDelayCond P τ ν, detectionDelay τ ν ω = (ω 0).1.1 := by
    filter_upwards [hpost_eq_Δ, hpost_x_nn] with ω h1 h2
    rw [h1, max_eq_right h2]
  have hmap_post_Δ : (postChangeDelayCond P τ ν).map (detectionDelay τ ν) = μ₀ := by
    rw [Measure.map_congr hpost_eq_x]
    change (postChangeDelayCond P τ ν).map
        (Prod.fst ∘ fun ω ↦ ((ω 0).1.1, ((ω 0).1.2, (ω 0).2.2))) = μ₀
    rw [← Measure.map_map measurable_fst hm_post_assoc, hmap_post_assoc,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_post_ΔT : (postChangeDelayCond P τ ν).map (delayHorizon T ν) = μG_add := by
    rw [Measure.map_congr hpost_eq_ΔT]
    change (postChangeDelayCond P τ ν).map
        (g_add ∘ Prod.snd ∘ fun ω ↦ ((ω 0).1.1, ((ω 0).1.2, (ω 0).2.2))) = μG_add
    rw [← Measure.map_map hm_add (measurable_snd.comp hm_post_assoc),
      ← Measure.map_map measurable_snd hm_post_assoc, hmap_post_assoc,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hΔ_int : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν) := by
    have _ : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
      rw [postChangeDelayCond_def, hpost_set]; exact hpost_prob
    have h_law : HasLaw (detectionDelay τ ν) μ₀ (postChangeDelayCond P τ ν) :=
      ⟨(measurable_detectionDelay hτ_m hνm).aemeasurable, hmap_post_Δ⟩
    exact h_law.integrable (TauCeti.Probability.integrable_uniformMeasure
      (a := (0 : ℝ)) (b := 1)
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hΔT_law : HasLaw (delayHorizon T ν) μG_add (postChangeDelayCond P τ ν) :=
    ⟨(measurable_delayHorizon hTm hνm).aemeasurable, hmap_post_ΔT⟩
  have hpost_indep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν := by
    have _ : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
      rw [postChangeDelayCond_def, hpost_set]; exact hpost_prob
    have hind : (fun ω : Ω ↦ (ω 0).1.1) ⟂ᵢ[postChangeDelayCond P τ ν]
        (fun ω : Ω ↦ (ω 0).1.2 - (ω 0).2.2) := by
      have hm_f1 : Measurable (fun ω : Ω ↦ (ω 0).1.1) := hτ_pre_m 0
      have hm_f2 : Measurable (fun ω : Ω ↦ (ω 0).1.2 - (ω 0).2.2) :=
        (hT_m 0).sub (measurable_snd.comp (measurable_snd.comp (hπ 0)))
      rw [indepFun_iff_map_prod_eq_prod_map_map hm_f1.aemeasurable hm_f2.aemeasurable]
      have hlhs : (postChangeDelayCond P τ ν).map
          (fun ω ↦ ((ω 0).1.1, (ω 0).1.2 - (ω 0).2.2)) = μ₀.prod μG_add := by
        change (postChangeDelayCond P τ ν).map
            (Prod.map id g_add ∘ fun ω ↦ ((ω 0).1.1, ((ω 0).1.2, (ω 0).2.2))) = _
        rw [← Measure.map_map (measurable_id.prodMap hm_add) hm_post_assoc, hmap_post_assoc,
          ← Measure.map_prod_map _ _ measurable_id hm_add, Measure.map_id]
      have h1 : (postChangeDelayCond P τ ν).map (fun ω ↦ (ω 0).1.1) = μ₀ :=
        (Measure.map_congr (hpost_eq_x.mono fun _ h ↦ h.symm)).trans hmap_post_Δ
      have h2 : (postChangeDelayCond P τ ν).map (fun ω ↦ (ω 0).1.2 - (ω 0).2.2) = μG_add :=
        (Measure.map_congr (hpost_eq_ΔT.mono fun _ h ↦ h.symm)).trans hmap_post_ΔT
      rw [hlhs, h1, h2]
    exact hind.congr (hpost_eq_x.mono fun _ h ↦ h.symm) (hpost_eq_ΔT.mono fun _ h ↦ h.symm)
  have hτ_pre_law : ∀ i, HasLaw (τ_pre_s i) μ₀ P := fun i ↦ by
    refine ⟨(hτ_pre_m i).aemeasurable, ?_⟩
    change P.map ((Prod.fst ∘ Prod.fst) ∘ fun ω ↦ ω i) = μ₀
    rw [← Measure.map_map (measurable_fst.comp measurable_fst) (hπ i), (heval i).map_eq,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hC_arl_law : ∀ i, HasLaw (C_arl_s i) μG_arl P := fun i ↦ by
    have hmC : Measurable (C_arl_s i) :=
      measurable_arlCensoringTime.comp ((hν_m i).prodMk (hT_m i))
    refine ⟨hmC.aemeasurable, ?_⟩
    have hC_eq : C_arl_s i = g_arl ∘ (Prod.map Prod.snd id) ∘ (fun ω : Ω ↦ ω i) := by
      ext ω
      rcases hω : ω i with ⟨⟨x, t⟩, ⟨b, v⟩⟩
      cases b <;> simp [C_arl_s, ν_s, T_s, g_arl, hω]
    have h_ν₀ : ν₀.map (Prod.map Prod.snd id) = μT.prod (μB.prod μV) := by
      dsimp only [ν₀]
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_id]
    rw [hC_eq, ← Measure.map_map hm_arl ((measurable_snd.prodMap measurable_id).comp (hπ i)),
      ← Measure.map_map (measurable_snd.prodMap measurable_id) (hπ i), (heval i).map_eq, h_ν₀]
  have hτT : ∀ i, τ_pre_s i ⟂ᵢ[P] T_s i := fun i ↦ by
    have hmap1 : P.map (fun ω ↦ (ω i).1) = μ₀.prod μT := by
      change P.map (Prod.fst ∘ fun ω ↦ ω i) = _
      rw [← Measure.map_map measurable_fst (hπ i), (heval i).map_eq,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hmap2 : P.map (fun ω ↦ (τ_pre_s i ω, T_s i ω)) = μ₀.prod μT := hmap1
    have hmapT : P.map (T_s i) = μT := by
      have hm1 : Measurable (fun ω : Ω ↦ (ω i).1) := measurable_fst.comp (hπ i)
      change P.map (Prod.snd ∘ fun ω ↦ (ω i).1) = μT
      rw [← Measure.map_map measurable_snd hm1, hmap1,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hτ_pre_m i).aemeasurable (hT_m i).aemeasurable,
      hmap2, (hτ_pre_law i).map_eq, hmapT]
  have hτTν : ∀ i, (fun ω ↦ (τ_pre_s i ω, T_s i ω)) ⟂ᵢ[P] ν_s i := fun i ↦ by
    let hbv : Bool × ℝ → WithTop ℝ := fun p ↦ if p.1 then ⊤ else (p.2 : WithTop ℝ)
    have hbv_m : Measurable hbv :=
      Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
        (WithTop.continuous_coe.measurable.comp measurable_snd)
    have hlhs : P.map (fun ω ↦ ((τ_pre_s i ω, T_s i ω), ν_s i ω)) =
        (μ₀.prod μT).prod ((μB.prod μV).map hbv) := by
      change P.map (Prod.map id hbv ∘ fun ω ↦ ω i) = _
      rw [← Measure.map_map (measurable_id.prodMap hbv_m) (hπ i), (heval i).map_eq]
      dsimp only [ν₀]
      rw [← Measure.map_prod_map _ _ measurable_id hbv_m, Measure.map_id]
    have h1 : P.map (fun ω ↦ (τ_pre_s i ω, T_s i ω)) = μ₀.prod μT := by
      change P.map (Prod.fst ∘ fun ω ↦ ω i) = _
      rw [← Measure.map_map measurable_fst (hπ i), (heval i).map_eq,
        Measure.map_fst_prod, measure_univ, one_smul]
    have h2 : P.map (ν_s i) = (μB.prod μV).map hbv := by
      change P.map (hbv ∘ Prod.snd ∘ fun ω ↦ ω i) = _
      rw [← Measure.map_map hbv_m (measurable_snd.comp (hπ i)),
        ← Measure.map_map measurable_snd (hπ i), (heval i).map_eq,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [indepFun_iff_map_prod_eq_prod_map_map
      ((hτ_pre_m i).prodMk (hT_m i)).aemeasurable (hν_m i).aemeasurable, hlhs, h1, h2]
  have hindep_triples : iIndepFun (fun i ω ↦ (τ_pre_s i ω, (ν_s i ω, T_s i ω))) P :=
    (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id).comp
      (fun _ (s : S) ↦ (s.1.1, (if s.2.1 then ⊤ else (s.2.2 : WithTop ℝ), s.1.2)))
      fun _ ↦ (measurable_fst.comp measurable_fst).prodMk
        ((Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
            measurable_const (WithTop.continuous_coe.measurable.comp
              (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_fst))
  have hobs : ∀ i ω,
      (τ_obs_s i ω < C_arl_s i ω ↔ τ_pre_s i ω < C_arl_s i ω) ∧
      (τ_obs_s i ω < C_arl_s i ω → τ_obs_s i ω = τ_pre_s i ω) := fun i ω ↦ by
    dsimp only [τ_obs_s]
    split_ifs with hlt
    · exact ⟨Iff.rfl, fun _ ↦ rfl⟩
    · exact ⟨⟨fun h ↦ by linarith, fun h ↦ absurd h hlt⟩, fun h ↦ absurd h (by linarith)⟩
  have h0_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hT_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
  have hV_cont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have ⟨hbdd0, ht0⟩ := cdf_bdd_and_upperEdge_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hcdf_arl_eq : ∀ t : ℝ,
      ProbabilityTheory.cdf μG_arl t =
        (1 / 2 : ℝ) *
          ProbabilityTheory.cdf ((μV.prod μT).map fun p : ℝ × ℝ ↦ min p.1 p.2) t +
        (1 / 2 : ℝ) * ProbabilityTheory.cdf μT t := fun t ↦ by
    have hm_min : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
    have h_meas_set : MeasurableSet (g_arl ⁻¹' Set.Iic t) := measurableSet_Iic.preimage hm_arl
    have h_val : μG_arl (Set.Iic t) =
        2⁻¹ * ((μV.prod μT).map fun p : ℝ × ℝ ↦ min p.1 p.2) (Set.Iic t) +
        2⁻¹ * μT (Set.Iic t) := by
      rw [Measure.map_apply hm_arl measurableSet_Iic, Measure.prod_apply_symm h_meas_set]
      have hprod_bv :
          ∫⁻ bv : Bool × ℝ, μT ((fun x ↦ (x, bv)) ⁻¹' (g_arl ⁻¹' Set.Iic t)) ∂(μB.prod μV) =
          ∫⁻ b : Bool, ∫⁻ v : ℝ,
            μT {T | g_arl (T, (b, v)) ≤ t} ∂μV ∂μB := by
        refine lintegral_prod _ ?_
        exact (measurable_measure_prodMk_right h_meas_set).aemeasurable
      rw [hprod_bv, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      have hF : (∫⁻ v : ℝ, μT {T | g_arl (T, (false, v)) ≤ t} ∂μV) =
          ((μV.prod μT).map fun p : ℝ × ℝ ↦ min p.1 p.2) (Set.Iic t) := by
        rw [Measure.map_apply hm_min measurableSet_Iic,
          Measure.prod_apply (measurableSet_Iic.preimage hm_min)]
        refine lintegral_congr fun v ↦ ?_
        congr 1
      have hT : (∫⁻ v : ℝ, μT {T | g_arl (T, (true, v)) ≤ t} ∂μV) = μT (Set.Iic t) := by
        have hc : ∀ v : ℝ, μT {T | g_arl (T, (true, v)) ≤ t} = μT (Set.Iic t) := fun v ↦ by
          congr 1
        simp_rw [hc, lintegral_const, measure_univ, mul_one]
      rw [hF, hT]
      simp only [smul_eq_mul]
    have h_min_ne_top : ((μV.prod μT).map fun p : ℝ × ℝ ↦ min p.1 p.2) (Set.Iic t) ≠ ⊤ :=
      measure_ne_top _ _
    have h_T_ne_top : μT (Set.Iic t) ≠ ⊤ := measure_ne_top _ _
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      Measure.real_def, Measure.real_def, Measure.real_def, h_val,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) h_min_ne_top)
        (ENNReal.mul_ne_top (by simp) h_T_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have hG_arl_cont : Continuous (ProbabilityTheory.cdf μG_arl) := by
    have heq : (ProbabilityTheory.cdf μG_arl : ℝ → ℝ) = fun t ↦
        (1 / 2 : ℝ) *
          ProbabilityTheory.cdf ((μV.prod μT).map fun p : ℝ × ℝ ↦ min p.1 p.2) t +
        (1 / 2 : ℝ) * ProbabilityTheory.cdf μT t := by
      ext t; exact hcdf_arl_eq t
    rw [heq]
    exact (continuous_const.mul (continuous_cdf_map_min_of_continuous hV_cont hT_cont)).add
      (continuous_const.mul hT_cont)
  have hH_arl := continuous_cdf_map_min_of_continuous h0_cont hG_arl_cont
  have hG_arl_1 : ProbabilityTheory.cdf μG_arl 1 = 3 / 4 := by
    rw [hcdf_arl_eq, ProbabilityTheory.cdf_map_min_prod]
    have hV1 : ProbabilityTheory.cdf μV 1 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; simp
    have hT1 : ProbabilityTheory.cdf μT 1 = 1 / 2 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    rw [hV1, hT1]; norm_num
  have hG_arl_2 : ProbabilityTheory.cdf μG_arl 2 = 1 := by
    rw [hcdf_arl_eq, ProbabilityTheory.cdf_map_min_prod]
    have hV2 : ProbabilityTheory.cdf μV 2 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; simp
    have hT2 : ProbabilityTheory.cdf μT 2 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; simp
    rw [hV2, hT2]; norm_num
  have htG_arl : 1 < cdfUpperEdge μG_arl := by
    refine lt_of_not_ge fun hle ↦ ?_
    have h1 := (cdf_cdfUpperEdge_eq_one ⟨2, hG_arl_2⟩).symm.trans_le
      (ProbabilityTheory.monotone_cdf μG_arl hle)
    linarith [hG_arl_1]
  have hG_add_cont : Continuous (ProbabilityTheory.cdf μG_add) :=
    continuous_cdf_map_sub_of_continuous_fst hT_cont
  have hH_add := continuous_cdf_map_min_of_continuous h0_cont hG_add_cont
  have hG_add_pos1 : 0 < ProbabilityTheory.cdf μG_add 1 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, Measure.map_apply hm_add measurableSet_Iic]
    have hsub : Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 ⊆ g_add ⁻¹' Set.Iic 1 := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, _⟩⟩
      change x - y ≤ 1; linarith
    have h_low : (2⁻¹ : ℝ≥0∞) ≤ (μT.prod μV) (g_add ⁻¹' Set.Iic 1) := by
      calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
        _ = μT (Set.Ioc 0 1) * μV (Set.Ioc 0 1) := by
            rw [TauCeti.Probability.uniformMeasure_apply,
              Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl (by norm_num)), Real.volume_Ioc,
              TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]
            norm_num
        _ = (μT.prod μV) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) := (Measure.prod_prod _ _).symm
        _ ≤ (μT.prod μV) (g_add ⁻¹' Set.Iic 1) := measure_mono hsub
    exact lt_of_lt_of_le (by norm_num) (ENNReal.toReal_mono (measure_ne_top _ _) h_low)
  have hG_add_lt1 : ProbabilityTheory.cdf μG_add 1 < 1 := by
    have hsub : Set.Ioc (3 / 2 : ℝ) 2 ×ˢ Set.Ioc (0 : ℝ) (1 / 2) ⊆
        (g_add ⁻¹' Set.Iic 1)ᶜ := by
      rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨_, hy2⟩⟩
      change ¬ (x - y ≤ 1); linarith
    have h42 : (8⁻¹ : ℝ≥0∞) = 4⁻¹ * 2⁻¹ := by
      rw [show (8 : ℝ≥0∞) = 4 * 2 from by norm_num,
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_comm]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have h4_eq : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    have h_compl_ge : (8⁻¹ : ℝ≥0∞) ≤ μG_add (Set.Iic 1)ᶜ := by
      rw [Measure.map_apply hm_add measurableSet_Iic.compl]
      calc (8⁻¹ : ℝ≥0∞) = 4⁻¹ * 2⁻¹ := h42
        _ = μT (Set.Ioc (3 / 2) 2) * μV (Set.Ioc 0 (1 / 2)) := by
            rw [TauCeti.Probability.uniformMeasure_apply,
              Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by norm_num) le_rfl), Real.volume_Ioc,
              TauCeti.Probability.uniformMeasure_apply,
              Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl (by norm_num)), Real.volume_Ioc]
            norm_num
            rw [hhalf, h4_eq, mul_assoc]
        _ = (μT.prod μV) (Set.Ioc (3 / 2) 2 ×ˢ Set.Ioc 0 (1 / 2)) :=
            (Measure.prod_prod _ _).symm
        _ ≤ (μT.prod μV) (g_add ⁻¹' (Set.Iic 1)ᶜ) := measure_mono hsub
    have h_le : μG_add (Set.Iic 1) ≤ 1 - 8⁻¹ := by
      have hc := prob_compl_eq_one_sub (μ := μG_add)
        (measurableSet_Iic : MeasurableSet (Set.Iic (1 : ℝ))).compl
      rw [compl_compl] at hc
      exact hc ▸ tsub_le_tsub_left h_compl_ge 1
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def]
    have hsub_real : ((1 - 8⁻¹ : ℝ≥0∞)).toReal = 1 - 1 / 8 := by
      rw [ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
      norm_num
    calc (μG_add (Set.Iic 1)).toReal ≤ ((1 - 8⁻¹ : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono (by simp) h_le
      _ < 1 := by rw [hsub_real]; norm_num
  have hG_add_2 : ProbabilityTheory.cdf μG_add 2 = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, Measure.map_apply hm_add measurableSet_Iic]
    have hnull : (μT.prod μV) (g_add ⁻¹' Set.Iic 2)ᶜ = 0 := by
      have hsub : (g_add ⁻¹' Set.Iic 2)ᶜ ⊆
          (Set.Ioc (0 : ℝ) 2)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ := by
        rintro ⟨x, y⟩ hxy
        by_contra hmem
        simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true,
          true_and, not_or, not_not] at hmem
        exact hxy (by change x - y ≤ 2; linarith [hmem.1.1, hmem.1.2, hmem.2.1])
      have hT0 : μT (Set.Ioc 0 2)ᶜ = 0 :=
        ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      have hV0 : μV (Set.Ioc 0 1)ᶜ = 0 :=
        ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      exact measure_mono_null hsub (measure_union_null
        (by rw [Measure.prod_prod, hT0, zero_mul]) (by rw [Measure.prod_prod, hV0, mul_zero]))
    have h1 : (μT.prod μV) (g_add ⁻¹' Set.Iic 2) = 1 := by
      have hsum := prob_add_prob_compl (μ := μT.prod μV)
        ((measurableSet_Iic : MeasurableSet (Set.Iic (2 : ℝ))).preimage hm_add)
      rwa [hnull, add_zero] at hsum
    rw [h1]; simp
  have htG_add : 1 < cdfUpperEdge μG_add := by
    refine lt_of_not_ge fun hle ↦ ?_
    have h1 := (cdf_cdfUpperEdge_eq_one ⟨2, hG_add_2⟩).symm.trans_le
      (ProbabilityTheory.monotone_cdf μG_add hle)
    linarith [hG_add_lt1]
  have hΔτ_m : ∀ i, Measurable (Δτ_s i) := hτ_pre_m
  have hC_add_m : ∀ i, Measurable (C_add_s i) := fun i ↦
    (hT_m i).sub (measurable_snd.comp (measurable_snd.comp (hπ i)))
  have hindep_add : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_add_s i ω)) P :=
    (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id).comp
      (fun _ (s : S) ↦ (s.1.1, s.1.2 - s.2.2))
      fun _ ↦ (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  have hΔ_law_s : ∀ i, HasLaw (Δτ_s i) μ₀ P := hτ_pre_law
  have hC_add_law_s : ∀ i, HasLaw (C_add_s i) μG_add P := fun i ↦ by
    refine ⟨(hC_add_m i).aemeasurable, ?_⟩
    let q : S → (ℝ × ℝ) × ℝ := fun s ↦ (s.1, s.2.2)
    have hq_m : Measurable q := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hν_q : ν₀.map q = (μ₀.prod μT).prod μV := by
      change ν₀.map (Prod.map id Prod.snd) = _
      dsimp only [ν₀]
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    have h_eq : C_add_s i =
        (g_add ∘ Prod.snd) ∘ (MeasurableEquiv.prodAssoc ∘ (q ∘ fun ω ↦ ω i)) := by
      ext ω; rfl
    rw [h_eq, ← Measure.map_map (hm_add.comp measurable_snd)
        (MeasurableEquiv.prodAssoc.measurable.comp (hq_m.comp (hπ i))),
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hq_m.comp (hπ i)),
      ← Measure.map_map hq_m (hπ i), (heval i).map_eq, hν_q, Measure.prodAssoc_prod,
      ← Measure.map_map hm_add measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hΔC_add : ∀ i, Δτ_s i ⟂ᵢ[P] C_add_s i := fun i ↦ by
    let q : S → (ℝ × ℝ) × ℝ := fun s ↦ (s.1, s.2.2)
    have hq_m : Measurable q := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hν_q : ν₀.map q = (μ₀.prod μT).prod μV := by
      change ν₀.map (Prod.map id Prod.snd) = _
      dsimp only [ν₀]
      rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hlhs : P.map (fun ω ↦ (Δτ_s i ω, C_add_s i ω)) = μ₀.prod μG_add := by
      have h_eq : (fun ω : Ω ↦ (Δτ_s i ω, C_add_s i ω)) =
          (Prod.map id g_add) ∘ (MeasurableEquiv.prodAssoc ∘ (q ∘ fun ω ↦ ω i)) := by
        ext ω <;> rfl
      rw [h_eq, ← Measure.map_map (measurable_id.prodMap hm_add)
          (MeasurableEquiv.prodAssoc.measurable.comp (hq_m.comp (hπ i))),
        ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hq_m.comp (hπ i)),
        ← Measure.map_map hq_m (hπ i), (heval i).map_eq, hν_q, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_id hm_add, Measure.map_id]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hΔτ_m i).aemeasurable (hC_add_m i).aemeasurable,
      hlhs, (hΔ_law_s i).map_eq, (hC_add_law_s i).map_eq]
  have htend_arl : Tendsto (fun n : ℕ ↦
      kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_obs_s i)
        (fun i : Fin (n + 1) ↦ C_arl_s i) τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)))
      atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦
        kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_obs_s i)
          (fun i : Fin (n + 1) ↦ C_arl_s i) τ ν (cdfUpperEdge ((preChangeCond P ν).map τ))) =
        fun n : ℕ ↦ kmArlTotalBias P (fun i : Fin (n + 1) ↦ τ_pre_s i)
          (fun i : Fin (n + 1) ↦ C_arl_s i) τ ν (cdfUpperEdge ((preChangeCond P ν).map τ)) := by
      ext n
      rw [kmArlTotalBias_def, kmArlTotalBias_def]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact kmArlEstimator_congr_censored (fun i : Fin (n + 1) ↦ hobs i.val ω) _
    rw [h_eq]
    have hindep_arl : iIndepFun (fun i ω ↦ (τ_pre_s i ω, C_arl_s i ω)) P :=
      hindep_triples.comp
        (fun _ (q : ℝ × WithTop ℝ × ℝ) ↦ (q.1, arlCensoringTime q.2.1 q.2.2))
        (fun _ ↦ measurable_fst.prodMk (measurable_arlCensoringTime.comp measurable_snd))
    have hτC_arl : ∀ i, τ_pre_s i ⟂ᵢ[P] C_arl_s i := fun i ↦
      indepFun_arlCensoringTime_of_mutualIndep (hτ_pre_m i) (hT_m i) (hν_m i) (hτT i) (hτTν i)
    exact kmArlTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor hP_pre hτ_m.aemeasurable hτ_nn
      hτ_int hindep_arl (fun i ↦ by rw [hmap_pre]; exact hτ_pre_law i) hC_arl_law hτC_arl
      (by rw [hmap_pre]; exact hH_arl) (by rw [hmap_pre]; exact hbdd0)
      (by rw [hmap_pre, ht0]; exact htG_arl)
  have htend_add : Tendsto (fun n : ℕ ↦
      kmAddTotalBias P (fun i : Fin (n + 1) ↦ Δτ_s i) (fun i : Fin (n + 1) ↦ C_add_s i)
        τ ν (cdfUpperEdge ((postChangeDelayCond P τ ν).map (detectionDelay τ ν))))
      atTop (𝓝 0) :=
    kmAddTotalBias_tendsto_zero_of_lt_cdfUpperEdge_censor hτ_m hνm hP_post hΔ_int hindep_add
      (fun i ↦ by rw [hmap_post_Δ]; exact hΔ_law_s i) hC_add_law_s hΔC_add
      (by rw [hmap_post_Δ]; exact hH_add) (by rw [hmap_post_Δ]; exact hbdd0)
      (by rw [hmap_post_Δ, ht0]; exact htG_add)
  refine ⟨Ω, inferInstance, P, inferInstance, μG_arl, μG_add, inferInstance, inferInstance,
    τ, T, ν, τ_obs_s, τ_pre_s, T_s, Δτ_s, C_add_s, ν_s, hτ_m, hTm, hνm, hP_pre, hP_post, hτ_nn,
    hτ_int, hΔ_int, hΔT_law, hpost_indep, fun i ↦ ⟨hτ_pre_m i, hT_m i, hν_m i⟩, hindep_triples,
    fun i ↦ by rw [hmap_pre]; exact hτ_pre_law i, hC_arl_law, hτT, hτTν, hobs,
    by rw [hmap_pre]; exact hH_arl, by rw [hmap_pre]; exact hbdd0,
    by rw [hmap_pre, ht0]; rw [hG_arl_1]; norm_num, by rw [hmap_pre, ht0]; exact htG_arl,
    hindep_add, fun i ↦ by rw [hmap_post_Δ]; exact hΔ_law_s i, hC_add_law_s, hΔC_add,
    by rw [hmap_post_Δ]; exact hH_add, by rw [hmap_post_Δ]; exact hbdd0,
    by rw [hmap_post_Δ, ht0]; exact hG_add_pos1, by rw [hmap_post_Δ, ht0]; exact htG_add,
    htend_arl, htend_add⟩

end JointWitness

end Papers.arxiv_2605_18798
