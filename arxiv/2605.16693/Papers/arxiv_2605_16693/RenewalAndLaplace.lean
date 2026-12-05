module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aanjaneya Kumar, James Holehouse,
   "Branching under First-Passage Resetting", arXiv:2605.16693 (v1),
   https://arxiv.org/abs/2605.16693v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_16693/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.Probability.Renewal.Blackwell.NonLattice
import PaperLib.Probability.Renewal.VectorRadon.NonLattice
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# First-Passage Renewal Equation, Laplace Analysis, Euler–Lotka, and Asymptotics

Formalization of the fixed-yield setting and renewal-theoretic results of Kumar and Holehouse,
"Branching under First-Passage Resetting" (`arXiv:2605.16693v1`, Main Text Eqs. 1--6 and
Supplemental Material Eqs. S1--S2), using standard Lean axioms:

1. First-passage time `T_L = inf {t > 0 : x(t) ≥ L}` via `ProbabilityTheory.levelPassageTime`.
2. Causal convolution `causalConv`, `kernelMeasure`, `m = 1` mass conservation, and existence &
   uniqueness of locally bounded measurable solutions for the renewal equation.
3. Laplace convolution theorem and Laplace-domain fixed-yield renewal solution.
4. Fixed-yield Euler–Lotka equation, Jensen lower bound, and non-degenerate strictness.
5. Laplace pole-residue theorem, Key Renewal asymptotic, and explicit exponential witness.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_16693

open Filter LaplaceTransform MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal

private lemma meas_exp (c : ℝ) : Measurable fun t : ℝ ↦ Real.exp (c * t) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
private lemma meas_exp_coe (c : ℝ) : Measurable fun t : ℝ≥0 ↦ Real.exp (c * (t : ℝ)) :=
  (meas_exp c).comp NNReal.continuous_coe.measurable
private lemma aesm_exp_mul {μ : Measure ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun t ↦ Real.exp (c * t) * f t) μ :=
  ((meas_exp c).mul hf).aestronglyMeasurable
private lemma exp_neg_mul_exp (σ t x : ℝ) : Real.exp (-σ * t) * (Real.exp (σ * t) * x) = x := by
  rw [← mul_assoc, ← Real.exp_add, show -σ * t + σ * t = 0 by ring, Real.exp_zero, one_mul]
private lemma exp_split (c t s : ℝ) :
    Real.exp (c * t) = Real.exp (c * s) * Real.exp (c * (t - s)) := by
  rw [← Real.exp_add]; congr 1; ring
private lemma ite_lt_eq {α : Type*} {a b : ℝ} (h : b ≤ a) (x y : α) :
    (if a < b then x else y) = y := ite_eq_right (not_lt.mpr h)
private lemma emb_nnreal : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
private lemma ae_pos_Iic {μ : Measure ℝ} (h : μ (Iic 0) = 0) : ∀ᵐ t ∂μ, 0 < t :=
  ae_iff.mpr (by convert h using 2; ext t; simp [not_lt])
private lemma ae_nonneg_Iio {μ : Measure ℝ} (h : μ (Iio 0) = 0) : ∀ᵐ t ∂μ, 0 ≤ t :=
  ae_iff.mpr (by convert h using 2; ext t; simp [not_le])
private lemma exp_neg_mul_norm_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ‖Real.exp (-s * t) * y‖ ≤ |y| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
private lemma mul_exp_neg_le {a t : ℝ} (ha : 0 < a) : t * Real.exp (-a * t) ≤ a⁻¹ := by
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact (show t = a⁻¹ * (a * t) by field_simp [ha.ne']).trans_le
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a * t)]) (by positivity))
private lemma integrable_exp_of_le {μ : Measure ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t) {a b : ℝ} (hab : a ≤ b)
    (ha : Integrable (fun t ↦ Real.exp (-a * t)) μ) : Integrable (fun t ↦ Real.exp (-b * t)) μ :=
  ha.mono' (meas_exp (-b)).aestronglyMeasurable (hμ.mono fun _ ht ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith))
private lemma measure_support_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : ∀ᵐ t ∂μ, 0 < f t) :
    0 < μ (Function.support f) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (α := ℝ≥0∞) ?_
  have hc : μ (Function.support f)ᶜ = 0 := ae_iff.mp (hf.mono fun _ ht ↦ ht.ne')
  have hle := measure_union_le (μ := μ) (Function.support f) (Function.support f)ᶜ
  rw [union_compl_self, h0, hc, add_zero, measure_univ] at hle; exact le_antisymm hle bot_le
private lemma integral_exp_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}
    (hi : Integrable (fun t ↦ Real.exp (-s * t)) μ) : 0 < ∫ t, Real.exp (-s * t) ∂μ :=
  (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    hi).mpr (measure_support_pos_of_ae_pos (Eventually.of_forall fun _ ↦ Real.exp_pos _))
private lemma integral_exp_eq_inv {μ : Measure ℝ} {m lam : ℝ} (hm : 0 < m)
    (hel : m * ∫ t, Real.exp (-lam * t) ∂μ = 1) : ∫ t, Real.exp (-lam * t) ∂μ = m⁻¹ := by
  rw [← inv_mul_cancel_left₀ hm.ne' (∫ t, Real.exp (-lam * t) ∂μ), hel, mul_one]

/-! ### 1. First-passage time `T_L = inf {t > 0 : x(t) ≥ L}` -/
section FirstPassageSetting

/-- When `x 0 ω < L`, `levelPassageTime x L ω = ⊤` iff `x t ω < L` for all `t > 0`. -/
theorem levelPassageTime_eq_top_iff {Ω : Type*} (x : ℝ≥0 → Ω → ℝ) (L : ℝ) (ω : Ω)
    (h0 : x 0 ω < L) : levelPassageTime x L ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < t → x t ω < L := by
  classical
  rw [levelPassageTime_def, hittingAfter_def]; dsimp only; split_ifs with hex
  · refine ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun hall ↦ ?_⟩
    obtain ⟨t, _, htL⟩ := hex; exact absurd htL (by
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | h
      exacts [h0.not_ge, (hall t h).not_ge])
  · exact ⟨fun _ t _ ↦ not_le.mp fun htL ↦ hex ⟨t, bot_le, htL⟩, fun _ ↦ rfl⟩

/-- When `x 0 ω < L` and `L` is reached at some `t > 0`, `levelPassageTime x L ω` equals
`sInf {t : ℝ≥0 | 0 < t ∧ L ≤ x t ω}` coerced to `WithTop ℝ≥0`. -/
theorem levelPassageTime_eq_sInf_Ioi {Ω : Type*} (x : ℝ≥0 → Ω → ℝ) (L : ℝ) (ω : Ω)
    (h0 : x 0 ω < L) (hex : ∃ t : ℝ≥0, 0 < t ∧ L ≤ x t ω) :
    levelPassageTime x L ω = ((sInf {t : ℝ≥0 | 0 < t ∧ L ≤ x t ω} : ℝ≥0) : WithTop ℝ≥0) := by
  classical
  have hset : {t : ℝ≥0 | 0 ≤ t ∧ x t ω ∈ Ici L} = {t : ℝ≥0 | 0 < t ∧ L ≤ x t ω} := by
    ext t; simp only [mem_ofPred_eq, mem_Ici, zero_le, true_and]
    exact ⟨fun ht ↦ ⟨lt_of_le_of_ne bot_le (by rintro rfl; exact h0.not_ge ht), ht⟩, (·.2)⟩
  rw [levelPassageTime_def, hittingAfter_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (let ⟨t, _, htL⟩ := hex; ⟨t, bot_le, htL⟩) h, hset]

/-- On a continuous path starting strictly below `L`, `levelPassageTime x L ω > 0`. -/
theorem levelPassageTime_pos_of_lt {Ω : Type*} (x : ℝ≥0 → Ω → ℝ) (L : ℝ) (ω : Ω)
    (hcont : Continuous (x · ω)) (h0 : x 0 ω < L) : 0 < levelPassageTime x L ω := by
  cases hτ : levelPassageTime x L ω with
  | top => exact WithTop.coe_lt_top 0
  | coe u =>
    have hspec := (levelPassageTime_spec_of_lt_top hcont h0.le (hτ ▸ WithTop.coe_lt_top u)).1
    rw [show (levelPassageTime x L ω).untopD 0 = u by rw [hτ]; rfl] at hspec
    exact WithTop.coe_lt_coe.mpr (pos_iff_ne_zero.mpr fun hz ↦ h0.ne (hz ▸ hspec))

end FirstPassageSetting

/-! ### 2. Causal convolution, `m = 1` conservation, and fixed-yield renewal equation -/
section CausalRenewal

/-- Causal half-line convolution `(k * g)(t) = ∫_{0 < s ≤ t} k(s) g(t - s) ds`. -/
@[expose] def causalConv (k g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioc 0 t, k s * g (t - s)
/-- Definitional unfolding of `causalConv`. -/
theorem causalConv_def (k g : ℝ → ℝ) (t : ℝ) :
    causalConv k g t = ∫ s in Ioc 0 t, k s * g (t - s) := rfl
/-- For `t ≤ 0`, `Ioc 0 t` is empty, so `causalConv k g t = 0`. -/
@[simp] theorem causalConv_of_nonpos (k g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : causalConv k g t = 0 :=
  by rw [causalConv_def, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
/-- Causal convolution with the zero kernel vanishes identically. -/
@[simp] theorem causalConv_zero_left (g : ℝ → ℝ) (t : ℝ) : causalConv 0 g t = 0 := by
  simp [causalConv_def]
/-- Causal convolution of any kernel with the zero function vanishes identically. -/
@[simp] theorem causalConv_zero_right (k : ℝ → ℝ) (t : ℝ) : causalConv k 0 t = 0 := by
  simp [causalConv_def]
/-- Borel measure on `ℝ≥0` induced by density `k` on `(0, ∞)` with no atom at `0`. -/
@[expose] def kernelMeasure (k : ℝ → ℝ) : Measure ℝ≥0 :=
  (nnvolume.restrict (Ioi (0 : ℝ≥0))).withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (k (s : ℝ)))
/-- Definitional unfolding of `kernelMeasure`. -/
theorem kernelMeasure_def (k : ℝ → ℝ) : kernelMeasure k =
    (nnvolume.restrict (Ioi (0 : ℝ≥0))).withDensity
      (fun s : ℝ≥0 ↦ ENNReal.ofReal (k (s : ℝ))) := rfl
/-- Any `kernelMeasure k` assigns zero mass to `{0}`. -/
@[simp] theorem kernelMeasure_singleton_zero (k : ℝ → ℝ) : kernelMeasure k {0} = 0 := by
  rw [kernelMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_restrict (measurableSet_singleton 0),
    show ({0} : Set ℝ≥0) ∩ Ioi 0 = ∅ from by ext x; simp]; simp

/-- Bridge between `TauCeti.Probability.renewalConv` with `kernelMeasure k` and `causalConv k`. -/
theorem renewalConv_kernelMeasure (g : ℝ → ℝ) {k : ℝ → ℝ}
    (hk_meas : Measurable k) (hk_nn : ∀ s > 0, 0 ≤ k s) (t : ℝ≥0) :
    renewalConv (fun s : ℝ≥0 ↦ g (s : ℝ)) (kernelMeasure k) t = causalConv k g (t : ℝ) := by
  have hf_meas : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (k (s : ℝ)) :=
    (hk_meas.comp NNReal.continuous_coe.measurable).ennreal_ofReal
  rw [renewalConv_def, kernelMeasure_def, causalConv_def,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,
    show Iic t ∩ Ioi (0 : ℝ≥0) = Ioc 0 t from by ext s; simp [and_comm],
    show ∫ s in Ioc (0 : ℝ≥0) t,
      (ENNReal.ofReal (k (s : ℝ))).toReal • g ((t - s : ℝ≥0) : ℝ) ∂nnvolume =
      ∫ s in Ioc (0 : ℝ≥0) t, k (s : ℝ) * g ((t : ℝ) - (s : ℝ)) ∂nnvolume from
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hk_nn (s : ℝ) (NNReal.coe_pos.mpr hs.1)),
          NNReal.coe_sub hs.2],
    ← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t from by
      ext s; simp [NNReal.coe_le_coe],
    ← emb_nnreal.setIntegral_map (μ := nnvolume) (s := Ioc (0 : ℝ) (t : ℝ))
      (fun s ↦ k s * g ((t : ℝ) - s)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]

/-- **Mass conservation for `m = 1`**: for a probability law `μ_L` on `ℝ≥0` with `μ_L {0} < 1`,
any locally bounded measurable solution of `N t = μ_L.real (Ioi t) + renewalConv N μ_L t`
satisfies `N t = 1` for all `t : ℝ≥0`. -/
theorem firstPassageResetting_mass_conservation (μ_L : Measure ℝ≥0) [IsProbabilityMeasure μ_L]
    (hμ : μ_L {0} < 1) {N : ℝ≥0 → ℝ} (hN_meas : Measurable N)
    (hN_bdd : ∀ t, ∃ C, ∀ s ≤ t, |N s| ≤ C)
    (hN_eq : ∀ t, N t = μ_L.real (Ioi t) + renewalConv N μ_L t) (t : ℝ≥0) : N t = 1 := by
  have _ : IsLocallyFiniteMeasure μ_L.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ_L hμ
  rw [eq_renewalConv_renewalMeasure
    ((Antitone.measurable fun _ _ hab ↦ measureReal_mono (Ioi_subset_Ioi hab)).comp measurable_id)
    (fun _ ↦ ⟨1, fun _ _ ↦ (abs_of_nonneg measureReal_nonneg).symm ▸ measureReal_le_one⟩)
    hN_meas hN_bdd (funext hN_eq)]
  exact renewalConv_measureReal_Ioi_renewalMeasure hμ t

private lemma kernelMeasure_univ_eq {k : ℝ → ℝ}
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_int : IntegrableOn k (Ioi 0)) :
    kernelMeasure k Set.univ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), k t) := by
  rw [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_indicator measurableSet_Ioi,
    show (Ioi (0 : ℝ≥0)).indicator (fun s : ℝ≥0 ↦ ENNReal.ofReal (k (s : ℝ))) =
      fun s : ℝ≥0 ↦ (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ENNReal.ofReal (k t)) (s : ℝ) from
      funext fun s ↦ by by_cases hs : (0 : ℝ≥0) < s <;> simp [hs, NNReal.coe_pos],
    ← emb_nnreal.lintegral_map, map_coe_nnvolume, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr Ioi_subset_Ici_self]
  exact (ofReal_integral_eq_lintegral_ofReal hk_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hk_nn t ht)).symm
private lemma exists_exp_discount_lt_one {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk_int : IntegrableOn k (Ioi 0)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * k t < 1 := by
  have hlim : Tendsto (fun σ : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * k t) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun σ t ↦ Real.exp (-σ * t) * k t) (f := fun _ ↦ (0 : ℝ)) (bound := fun t ↦ |k t|)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun σ _ ↦ aesm_exp_mul (-σ) hk_meas)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun σ hσ ↦ (ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ exp_neg_mul_norm_le hσ ht.le (k t)) hk_int.norm
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simpa only [Function.comp_apply, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
          ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const ht)).mul_const (k t))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 1 zero_lt_one)
  exact ⟨max N 0, le_max_right N 0, hN (max N 0) (le_max_left N 0)⟩
private lemma renewalMeasure_lt_top_of_univ_lt_one {ν : Measure ℝ≥0} (hν : ν Set.univ < 1) :
    ν.renewalMeasure Set.univ < ∞ := by
  have _ : IsFiniteMeasure ν := ⟨hν.trans ENNReal.one_lt_top⟩
  have hpow : ∀ n : ℕ, ν.convolutionPower n Set.univ = (ν Set.univ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Measure.convolutionPower_succ, Measure.conv, Measure.map_apply
        measurable_add MeasurableSet.univ, preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
        ih, pow_succ]
  rw [Measure.renewalMeasure_apply]; simp_rw [hpow, ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hν)
private lemma exp_mul_causalConv {k g : ℝ → ℝ} (σ t : ℝ) : Real.exp (-σ * t) * causalConv k g t =
    causalConv (fun s ↦ Real.exp (-σ * s) * k s) (fun u ↦ Real.exp (-σ * u) * g u) t := by
  rw [causalConv_def, causalConv_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [exp_split (-σ) t s]; ring

/-- **Existence and uniqueness for the general causal renewal equation**: for any nonnegative
integrable kernel `k` on `(0, ∞)` and locally bounded measurable forcing `ρ₀` on `[0, ∞)`, there
is a unique measurable, locally bounded function `ρ` vanishing on `(-∞, 0)` satisfying
`ρ t = ρ₀ t + causalConv k ρ t` for all `t ≥ 0`. -/
theorem existsUnique_causalRenewal_solution {k ρ₀ : ℝ → ℝ} (hk_meas : Measurable k)
    (hk_nn : ∀ t > 0, 0 ≤ k t) (hk_int : IntegrableOn k (Ioi 0)) (hρ₀_meas : Measurable ρ₀)
    (hρ₀_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |ρ₀ t| ≤ C) :
    ∃! ρ : ℝ → ℝ, Measurable ρ ∧ (∀ t < 0, ρ t = 0) ∧
      (∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |ρ t| ≤ C) ∧ ∀ t ≥ 0, ρ t = ρ₀ t + causalConv k ρ t := by
  obtain ⟨σ, hσ0, hc_lt⟩ := exists_exp_discount_lt_one hk_meas hk_int
  let kσ : ℝ → ℝ := fun t ↦ Real.exp (-σ * t) * k t
  have hkσ_meas : Measurable kσ := (meas_exp (-σ)).mul hk_meas
  have hkσ_nn : ∀ t > 0, 0 ≤ kσ t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hk_nn t ht)
  have hkσ_int : IntegrableOn kσ (Ioi 0) := hk_int.norm.mono'
    (hkσ_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ exp_neg_mul_norm_le hσ0 ht.le (k t))
  let ν : Measure ℝ≥0 := kernelMeasure kσ
  have hν_lt : ν Set.univ < 1 :=
    (kernelMeasure_univ_eq hkσ_nn hkσ_int).symm ▸ ENNReal.ofReal_lt_one.mpr hc_lt
  have _ : IsFiniteMeasure ν := ⟨hν_lt.trans ENNReal.one_lt_top⟩
  have _ : IsFiniteMeasure ν.renewalMeasure := ⟨renewalMeasure_lt_top_of_univ_lt_one hν_lt⟩
  let h : ℝ≥0 → ℝ := fun t ↦ Real.exp (-σ * (t : ℝ)) * ρ₀ (t : ℝ)
  have hh_meas : Measurable h :=
    (meas_exp_coe (-σ)).mul (hρ₀_meas.comp NNReal.continuous_coe.measurable)
  have hdisc_bdd : ∀ {f : ℝ → ℝ}, (∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |f t| ≤ C) →
      ∀ T : ℝ≥0, ∃ C, ∀ s ≤ T, |Real.exp (-σ * (s : ℝ)) * f (s : ℝ)| ≤ C := fun {f} hf T ↦ by
    obtain ⟨C, hC⟩ := hf (T : ℝ) T.coe_nonneg; refine ⟨max C 0, fun s hs ↦ ?_⟩
    exact (exp_neg_mul_norm_le hσ0 s.coe_nonneg (f (s : ℝ))).trans
      ((hC (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩).trans (le_max_left C 0))
  have hh_bdd : ∀ T : ℝ≥0, ∃ C, ∀ s ≤ T, |h s| ≤ C := hdisc_bdd hρ₀_bdd
  let g_sol : ℝ≥0 → ℝ := renewalConv h ν.renewalMeasure
  let ρ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else Real.exp (σ * t) * g_sol t.toNNReal
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Iio measurable_const
    ((meas_exp σ).mul ((measurable_renewalConv hh_meas ν.renewalMeasure).comp
      measurable_real_toNNReal))
  have hρ_neg : ∀ t < 0, ρ t = 0 := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hρ_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |ρ t| ≤ C := fun T _ ↦ by
    obtain ⟨C, hC⟩ := hh_bdd T.toNNReal
    refine ⟨Real.exp (σ * T) * (max C 0 * ν.renewalMeasure.real (Iic T.toNNReal)), fun t ht ↦ ?_⟩
    dsimp only [ρ]; rw [ite_lt_eq ht.1, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hσ0))
      (abs_renewalConv_le (fun s hs ↦ (hC s hs).trans (le_max_left _ _))
        (measure_lt_top ν.renewalMeasure _).ne (Real.toNNReal_le_toNNReal ht.2))
      (abs_nonneg _) (Real.exp_pos _).le
  have hρ_eq : ∀ t ≥ 0, ρ t = ρ₀ t + causalConv k ρ t := fun t ht ↦ by
    let u : ℝ≥0 := t.toNNReal; have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
    have hsub : renewalConv g_sol ν u =
        renewalConv (fun s : ℝ≥0 ↦ Real.exp (-σ * (s : ℝ)) * ρ (s : ℝ)) ν u := by
      rw [renewalConv_def, renewalConv_def]; exact setIntegral_congr_fun measurableSet_Iic
        fun s _ ↦ by dsimp only [ρ]; rw [ite_lt_eq (u - s).coe_nonneg, Real.toNNReal_coe,
          exp_neg_mul_exp]
    have hbr : renewalConv g_sol ν u = causalConv kσ (fun v ↦ Real.exp (-σ * v) * ρ v) t := by
      rw [hsub, ← hu]
      exact renewalConv_kernelMeasure (fun v ↦ Real.exp (-σ * v) * ρ v) hkσ_meas hkσ_nn u
    have hleft : Real.exp (-σ * t) * ρ t = g_sol u := by
      dsimp only [ρ]; rw [ite_lt_eq ht, exp_neg_mul_exp]
    have hg_eq :=
      renewalConv_renewalMeasure_eq_add (μ := ν) hh_meas (hh_bdd u).choose_spec (t := u)
    dsimp only [g_sol] at hleft ⊢; refine mul_left_cancel₀ (Real.exp_pos (-σ * t)).ne' ?_
    rw [hleft, hg_eq]
    change h u + renewalConv g_sol ν u = Real.exp (-σ * t) * (ρ₀ t + causalConv k ρ t)
    rw [hbr, ← exp_mul_causalConv σ t]; dsimp only [h]; rw [hu, mul_add]
  refine ⟨ρ, ⟨hρ_meas, hρ_neg, hρ_bdd, hρ_eq⟩, fun ρ' ⟨hρ'_meas, hρ'_neg, hρ'_bdd, hρ'_eq⟩ ↦ ?_⟩
  let g' : ℝ≥0 → ℝ := fun u ↦ Real.exp (-σ * (u : ℝ)) * ρ' (u : ℝ)
  have hg'_eq : g' = h + renewalConv g' ν := by
    ext u; rw [Pi.add_apply]
    have heq := congrArg (fun y ↦ Real.exp (-σ * (u : ℝ)) * y) (hρ'_eq (u : ℝ) u.coe_nonneg)
    rw [mul_add, exp_mul_causalConv σ (u : ℝ)] at heq
    exact heq.trans (congrArg (h u + ·) (renewalConv_kernelMeasure _ hkσ_meas hkσ_nn u).symm)
  have hg'_sol := eq_renewalConv_renewalMeasure hh_meas hh_bdd
    ((meas_exp_coe (-σ)).mul (hρ'_meas.comp NNReal.continuous_coe.measurable))
    (hdisc_bdd hρ'_bdd) hg'_eq
  ext t; by_cases ht : t < 0
  · rw [hρ'_neg t ht, hρ_neg t ht]
  · push Not at ht
    have heq : Real.exp (-σ * t) * ρ' t = g_sol t.toNNReal := by
      simpa [g', Real.coe_toNNReal t ht] using congrFun hg'_sol t.toNNReal
    dsimp only [ρ]; rw [ite_lt_eq ht, ← heq]
    simpa [neg_neg] using (exp_neg_mul_exp (-σ) t (ρ' t)).symm

/-- **Existence and uniqueness for the fixed-yield renewal equation**:
`ρ t = ρ₀ t + m * causalConv f_L ρ t` for `t ≥ 0`. -/
theorem existsUnique_fixedYieldRenewal_solution {m : ℝ} (hm : 0 ≤ m) {f_L ρ₀ : ℝ → ℝ}
    (hf_meas : Measurable f_L) (hf_nn : ∀ t > 0, 0 ≤ f_L t) (hf_int : IntegrableOn f_L (Ioi 0))
    (hρ₀_meas : Measurable ρ₀) (hρ₀_bdd : ∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |ρ₀ t| ≤ C) :
    ∃! ρ : ℝ → ℝ, Measurable ρ ∧ (∀ t < 0, ρ t = 0) ∧
      (∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, |ρ t| ≤ C) ∧
      ∀ t ≥ 0, ρ t = ρ₀ t + m * causalConv f_L ρ t := by
  have hmul : ∀ ρ t, causalConv (fun s ↦ m * f_L s) ρ t = m * causalConv f_L ρ t := fun ρ t ↦ by
    rw [causalConv_def, causalConv_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  simpa only [hmul] using existsUnique_causalRenewal_solution (k := fun s ↦ m * f_L s)
    (measurable_const.mul hf_meas) (fun t ht ↦ mul_nonneg hm (hf_nn t ht))
    (hf_int.const_mul m) hρ₀_meas hρ₀_bdd

end CausalRenewal

/-! ### 3. Laplace convolution and Laplace-domain solution -/
section LaplaceConvolution

private lemma aesm_of_exp_mul_integrableOn {f : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable).congr (Eventually.of_forall fun t ↦ by
      simpa [neg_neg] using exp_neg_mul_exp (-s) t (f t))
private lemma causalConv_congr_Ioi {k k' g g' : ℝ → ℝ}
    (hk : k =ᵐ[volume.restrict (Ioi 0)] k') (hg : g =ᵐ[volume.restrict (Ioi 0)] g') (t : ℝ) :
    causalConv k g t = causalConv k' g' t := by
  by_cases ht : t ≤ 0
  · rw [causalConv_of_nonpos k g ht, causalConv_of_nonpos k' g' ht]
  · push Not at ht; rw [causalConv_def, causalConv_def]
    have hg_loc : ∀ᵐ u ∂volume.restrict (Ioc 0 t), g (t - u) = g' (t - u) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards
        [((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae
          ((ae_restrict_iff' measurableSet_Ioi).mp hg),
          ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ t} = 0)] with u h1 h2 hu
      exact h1 (sub_pos.mpr (lt_of_le_of_ne hu.2 h2))
    exact integral_congr_ae (((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hk).and
      hg_loc).mono fun u ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
private lemma lintegral_Ioi_mul_shift_swap (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ t, ∫⁻ u, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (Function.uncurry F) (t, u) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), F (u + v) u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  rw [lintegral_lintegral_swap (f := fun t u ↦ S.indicator (Function.uncurry F) (t, u))
    (hF.indicator hS).aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u ↦ ?_; by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu),
      show (fun t ↦ S.indicator (Function.uncurry F) (t, u)) =
        (Ioi u).indicator (fun t ↦ F t u) from funext fun t ↦ by
          by_cases ht : u < t <;> simp [S, hu, ht],
      ← lintegral_add_left_eq_self ((Ioi u).indicator fun t ↦ F t u) u,
      ← lintegral_indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi]
    exact lintegral_congr fun v ↦ by
      by_cases hv : 0 < v <;>
        simp [hv, show u < u + v ↔ 0 < v from by constructor <;> intro <;> linarith]
  · rw [indicator_of_notMem (mem_Ioi.not.mpr hu)]
    exact lintegral_eq_zero_iff' ((hF.indicator hS).comp
      (measurable_id.prodMk measurable_const)).aemeasurable |>.mpr
      (Eventually.of_forall fun t ↦ indicator_of_notMem (fun (h : (t, u) ∈ S) ↦ hu h.1) _)
private lemma laplace_causalConv_aux {k g : ℝ → ℝ} {s : ℝ}
    (hk : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * causalConv k g t) (Ioi 0) ∧
      realLaplaceTransform (causalConv k g) s =
        realLaplaceTransform k s * realLaplaceTransform g s := by
  have hk_m := aesm_of_exp_mul_integrableOn hk; have hg_m := aesm_of_exp_mul_integrableOn hg
  let k' := hk_m.mk k; let g' := hg_m.mk g
  have hk' : Measurable k' := hk_m.stronglyMeasurable_mk.measurable
  have hg' : Measurable g' := hg_m.stronglyMeasurable_mk.measurable
  have hk_eq : (fun t ↦ Real.exp (-s * t) * k t) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ Real.exp (-s * t) * k' t := hk_m.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht]
  have hg_eq : (fun t ↦ Real.exp (-s * t) * g t) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ Real.exp (-s * t) * g' t := hg_m.ae_eq_mk.mono fun t ht ↦ by dsimp only; rw [ht]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦ Real.exp (-s * p.1) * (k' p.2 * g' (p.1 - p.2))
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have hΦ_meas : Measurable Φ := ((meas_exp (-s)).comp measurable_fst |>.mul
    ((hk'.comp measurable_snd).mul (hg'.comp (measurable_fst.sub measurable_snd)))).indicator hS
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    have hF_meas : Measurable (Function.uncurry fun t u ↦
        ‖Real.exp (-s * t) * (k' u * g' (t - u))‖ₑ) := ((meas_exp (-s)).comp measurable_fst |>.mul
      ((hk'.comp measurable_snd).mul (hg'.comp (measurable_fst.sub measurable_snd)))).eNorm
    let hmk : Measurable fun u : ℝ ↦ ‖Real.exp (-s * u) * k' u‖ₑ :=
      ((meas_exp (-s)).mul hk').eNorm
    let hmg : Measurable fun v : ℝ ↦ ‖Real.exp (-s * v) * g' v‖ₑ :=
      ((meas_exp (-s)).mul hg').eNorm
    rw [HasFiniteIntegral, lintegral_prod _ hΦ_meas.eNorm.aemeasurable,
      show (∫⁻ t, ∫⁻ u, ‖Φ (t, u)‖ₑ) = ∫⁻ t, ∫⁻ u, S.indicator (Function.uncurry
        fun t u ↦ ‖Real.exp (-s * t) * (k' u * g' (t - u))‖ₑ) (t, u) from
        lintegral_congr fun t ↦ lintegral_congr fun u ↦ by
          by_cases h : (t, u) ∈ S <;> simp [Φ, h],
      lintegral_Ioi_mul_shift_swap _ hF_meas]
    simp_rw [add_sub_cancel_left, show ∀ u v : ℝ, ‖Real.exp (-s * (u + v)) * (k' u * g' v)‖ₑ =
      ‖Real.exp (-s * u) * k' u‖ₑ * ‖Real.exp (-s * v) * g' v‖ₑ from fun u v ↦ by
        rw [← eNorm_mul]; congr 1; rw [exp_split (-s) (u + v) u, add_sub_cancel_left]; ring]
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ lintegral_const_mul _ hmg),
      lintegral_mul_const _ hmk]
    exact ENNReal.mul_lt_top (hk.congr_fun_ae hk_eq).2 (hg.congr_fun_ae hg_eq).2
  have heq : ∀ t > 0, Real.exp (-s * t) * causalConv k g t = ∫ u, Φ (t, u) := fun t _ ↦ by
    rw [causalConv_congr_Ioi hk_m.ae_eq_mk hg_m.ae_eq_mk t, causalConv_def, ← integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      by_cases hu : 0 < u ∧ u < t <;> simp [Φ, S, k', g', hu])
  refine ⟨hΦ_int.integral_prod_left.integrableOn.congr_fun (fun t ht ↦ (heq t ht).symm)
      measurableSet_Ioi, ?_⟩
  have hlhs : realLaplaceTransform (causalConv k g) s = ∫ t, ∫ u, Φ (t, u) := by
    rw [realLaplaceTransform_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht), heq t ht]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr ht)]
      exact (integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
        have hnot : (t, u) ∉ S := fun h ↦ ht (h.1.trans h.2); simp [Φ, hnot])).symm
  have hrhs : realLaplaceTransform k s * realLaplaceTransform g s = ∫ u, ∫ t, Φ (t, u) := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, integral_congr_ae hk_eq,
      integral_congr_ae hg_eq, ← integral_indicator measurableSet_Ioi, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only; by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.mpr hu)]
      have hsub : (fun t ↦ Φ (t, u)) = (Ioi u).indicator
          (fun t ↦ (Real.exp (-s * u) * k' u) * (Real.exp (-s * (t - u)) * g' (t - u))) := by
        ext t; by_cases ht : u < t
        · simp only [Φ, S, mem_ofPred_eq, hu, ht, and_self, indicator_of_mem, mem_Ioi.mpr ht]
          rw [exp_split (-s) t u]; ring
        · rw [indicator_of_notMem (mem_Ioi.not.mpr ht)]; simp [Φ, S, ht]
      rw [hsub, ← integral_add_left_eq_self ((Ioi u).indicator fun t ↦
          (Real.exp (-s * u) * k' u) * (Real.exp (-s * (t - u)) * g' (t - u))) u,
        ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      exact (integral_congr_ae (Eventually.of_forall fun v ↦ by
        by_cases hv : 0 < v <;>
          simp [hv, show u < u + v ↔ 0 < v from by constructor <;> intro <;> linarith])).symm
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hu), zero_mul]
      exact (integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by simp [Φ, S, hu])).symm
  rw [hlhs, hrhs]; exact integral_integral_swap hΦ_int

/-- **Integrability of Laplace transform of causal convolution**. -/
theorem integrableOn_exp_mul_causalConv {k g : ℝ → ℝ} {s : ℝ}
    (hk : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * causalConv k g t) (Ioi 0) :=
  (laplace_causalConv_aux hk hg).1

/-- **Laplace convolution theorem**: for integrable Laplace transforms at `s`,
`realLaplaceTransform (causalConv k g) s` equals
`realLaplaceTransform k s * realLaplaceTransform g s`. -/
theorem realLaplaceTransform_causalConv {k g : ℝ → ℝ} {s : ℝ}
    (hk : IntegrableOn (fun t ↦ Real.exp (-s * t) * k t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    realLaplaceTransform (causalConv k g) s =
      realLaplaceTransform k s * realLaplaceTransform g s :=
  (laplace_causalConv_aux hk hg).2

/-- **Laplace-domain solution of the fixed-yield renewal equation**. -/
theorem realLaplaceTransform_fixedYieldRenewalEq {m s : ℝ} {f_L ρ₀ ρ : ℝ → ℝ}
    (hρ_eq : ∀ t > 0, ρ t = ρ₀ t + m * causalConv f_L ρ t)
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f_L t) (Ioi 0))
    (hρ₀ : IntegrableOn (fun t ↦ Real.exp (-s * t) * ρ₀ t) (Ioi 0))
    (hρ : IntegrableOn (fun t ↦ Real.exp (-s * t) * ρ t) (Ioi 0))
    (hne : 1 - m * realLaplaceTransform f_L s ≠ 0) :
    realLaplaceTransform ρ s =
      realLaplaceTransform ρ₀ s / (1 - m * realLaplaceTransform f_L s) := by
  have hsum : realLaplaceTransform ρ s = realLaplaceTransform ρ₀ s +
      m * (realLaplaceTransform f_L s * realLaplaceTransform ρ s) := by
    rw [realLaplaceTransform_def]
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ρ t
        = ∫ t in Ioi (0 : ℝ),
            (Real.exp (-s * t) * ρ₀ t + m * (Real.exp (-s * t) * causalConv f_L ρ t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hρ_eq t ht]; ring
      _ = realLaplaceTransform ρ₀ s +
            m * (realLaplaceTransform f_L s * realLaplaceTransform ρ s) := by
          rw [integral_add hρ₀ ((integrableOn_exp_mul_causalConv hf hρ).const_mul m),
            integral_const_mul, ← realLaplaceTransform_def, ← realLaplaceTransform_def,
            realLaplaceTransform_causalConv hf hρ]
  exact (eq_div_iff hne).mpr (by linear_combination hsum)

end LaplaceConvolution

/-! ### 4. Fixed-yield Euler–Lotka equation and Jensen lower bound -/
section EulerLotkaAndJensen

/-- Strict anti-monotonicity of `s ↦ ∫ t, exp (-s t) dμ_T` on its convergence domain whenever
`μ_T` is a probability measure supported on `(0, ∞)`. -/
theorem strictAntiOn_integral_exp_neg (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    (hμ : μ_T (Iic 0) = 0) : StrictAntiOn (fun s : ℝ ↦ ∫ t, Real.exp (-s * t) ∂μ_T)
      {s : ℝ | Integrable (fun t ↦ Real.exp (-s * t)) μ_T} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hpos : ∀ᵐ t ∂μ_T, 0 < Real.exp (-s₁ * t) - Real.exp (-s₂ * t) :=
    (ae_pos_Iic hμ).mono fun t ht ↦ sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have hint_pos := (integral_pos_iff_support_of_nonneg_ae
    (hpos.mono fun _ ht ↦ ht.le) (hs₁.sub hs₂)).mpr (measure_support_pos_of_ae_pos hpos)
  rw [integral_sub hs₁ hs₂] at hint_pos; linarith

/-- **Existence and uniqueness for the fixed-yield Euler–Lotka equation**: for any probability
law `μ_T` on `(0, ∞)` and yield `1 ≤ m`, there is a unique `λ ≥ 0` with
`m * ∫ t, exp (-λ t) dμ_T = 1`. -/
theorem existsUnique_fixedYieldEulerLotka (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    (hμ : μ_T (Iic 0) = 0) {m : ℝ} (hm : 1 ≤ m) :
    ∃! lam : ℝ, 0 ≤ lam ∧ m * ∫ t, Real.exp (-lam * t) ∂μ_T = 1 := by
  have hae := ae_pos_Iic hμ
  let F : ℝ → ℝ := fun s ↦ m * ∫ t, Real.exp (-s * t) ∂μ_T
  have hcont : ContinuousOn F (Ici 0) := ContinuousOn.mul continuousOn_const fun _ _ ↦
    continuousWithinAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (eventually_nhdsWithin_of_forall fun s _ ↦ (meas_exp (-s)).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun s hs ↦ hae.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hs, ht.le]))
      (integrable_const _) (Eventually.of_forall fun t ↦ by fun_prop)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ ∫ t, Real.exp (-s * t) ∂μ_T) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
        (F := fun s t ↦ Real.exp (-s * t)) (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
        (eventually_ge_atTop (0 : ℝ) |>.mono fun s _ ↦ (meas_exp (-s)).aestronglyMeasurable)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ hae.mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [ht.le])) (integrable_const _)
        (hae.mono fun t ht ↦ Real.tendsto_exp_atBot.comp
          ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const ht))
    simpa [F] using h0.const_mul m
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 1 zero_lt_one)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' (le_max_right R 0) (hcont.mono Icc_subset_Ici_self)
      ⟨(hR (max R 0) (le_max_left R 0)).le, by simpa [F] using hm⟩
  refine ⟨lam, ⟨hlam_mem.1, hlam_eq⟩, fun lam' ⟨hlam'0, hlam'eq⟩ ↦ ?_⟩
  have hint_nn : ∀ s ≥ 0, Integrable (fun t ↦ Real.exp (-s * t)) μ_T := fun s hs ↦
    integrable_exp_of_le (hae.mono fun _ ht ↦ ht.le) hs (by simp)
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictAntiOn_integral_exp_neg μ_T hμ
      (hint_nn lam' hlam'0) (hint_nn lam hlam_mem.1) hlt
    nlinarith [zero_lt_one.trans_le hm]
  · have := strictAntiOn_integral_exp_neg μ_T hμ
      (hint_nn lam hlam_mem.1) (hint_nn lam' hlam'0) hgt
    nlinarith [zero_lt_one.trans_le hm]

/-- Global uniqueness of the Euler–Lotka root across all `λ : ℝ` where `exp (-λ t)` is
integrable. -/
theorem fixedYieldEulerLotka_unique_of_integrable (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    (hμ : μ_T (Iic 0) = 0) {m lam₁ lam₂ : ℝ}
    (hi₁ : Integrable (fun t ↦ Real.exp (-lam₁ * t)) μ_T)
    (hi₂ : Integrable (fun t ↦ Real.exp (-lam₂ * t)) μ_T)
    (heq₁ : m * ∫ t, Real.exp (-lam₁ * t) ∂μ_T = 1)
    (heq₂ : m * ∫ t, Real.exp (-lam₂ * t) ∂μ_T = 1) : lam₁ = lam₂ := by
  have hm_pos : 0 < m := by
    by_contra hm_le; push Not at hm_le
    linarith [mul_nonpos_of_nonpos_of_nonneg hm_le (integral_exp_pos hi₁).le, heq₁]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictAntiOn_integral_exp_neg μ_T hμ hi₁ hi₂ hlt; nlinarith
  · have := strictAntiOn_integral_exp_neg μ_T hμ hi₂ hi₁ hgt; nlinarith

/-- **Jensen lower bound on the growth rate**: `ln m / ⟨T_L⟩ ≤ λ`. -/
theorem fixedYield_jensen_lower_bound (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    {m lam : ℝ} (hm : 0 < m) (hT_int : Integrable id μ_T)
    (hexp_int : Integrable (fun t ↦ Real.exp (-lam * t)) μ_T)
    (hmean : 0 < ∫ t, t ∂μ_T) (hel : m * ∫ t, Real.exp (-lam * t) ∂μ_T = 1) :
    Real.log m / (∫ t, t ∂μ_T) ≤ lam := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hT_int.const_mul (-lam)) hexp_int
  simp only [id_eq] at hj; rw [integral_const_mul, integral_exp_eq_inv hm hel] at hj
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp, Real.log_inv] at hlog; exact (div_le_iff₀ hmean).mpr (by linarith)

/-- **Strict Jensen inequality under non-degeneracy**: if `m ≠ 1` and `μ_T` is not a Dirac mass
at its mean, then `ln m / ⟨T_L⟩ < λ`. -/
theorem fixedYield_jensen_strict_of_nondegenerate (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    {m lam : ℝ} (hm : 0 < m) (hm1 : m ≠ 1) (hnd : μ_T ≠ Measure.dirac (∫ t, t ∂μ_T))
    (hT_int : Integrable id μ_T) (hexp_int : Integrable (fun t ↦ Real.exp (-lam * t)) μ_T)
    (hmean : 0 < ∫ t, t ∂μ_T) (hel : m * ∫ t, Real.exp (-lam * t) ∂μ_T = 1) :
    Real.log m / (∫ t, t ∂μ_T) < lam := by
  have hlam_ne : lam ≠ 0 := fun h ↦ hm1 (by simpa [h] using hel)
  rcases PaperLib.StrictConvexOn.ae_eq_const_or_map_integral_lt_real (μ := μ_T)
      strictConvexOn_exp (δ := fun t ↦ -lam * t) (Eventually.of_forall fun _ ↦ mem_univ _)
      (hT_int.const_mul (-lam)) hexp_int with hconst | hlt
  · exfalso
    have hae_eq : ∀ᵐ t ∂μ_T, t = ∫ u, u ∂μ_T := hconst.mono fun t ht ↦ by
      change -lam * t = ∫ u, -lam * u ∂μ_T at ht; rw [integral_const_mul] at ht
      exact mul_left_cancel₀ (neg_ne_zero.mpr hlam_ne) ht
    apply hnd; ext s hs; by_cases hmem : (∫ u, u ∂μ_T) ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
      have h1 := measure_add_measure_compl (μ := μ_T) hs
      rw [measure_mono_null (fun t (ht : t ∈ sᶜ) ↦ show ¬ t = ∫ u, u ∂μ_T from
        fun h ↦ ht (h ▸ hmem)) (ae_iff.mp hae_eq), add_zero, measure_univ] at h1; exact h1
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      exact measure_mono_null (fun t (ht : t ∈ s) ↦ show ¬ t = ∫ u, u ∂μ_T from
        fun h ↦ hmem (h ▸ ht)) (ae_iff.mp hae_eq)
  · rw [integral_const_mul, integral_exp_eq_inv hm hel] at hlt
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, Real.log_inv] at hlog; exact (div_lt_iff₀ hmean).mpr (by linarith)

end EulerLotkaAndJensen

/-! ### 5. Asymptotic growth behavior: pole-residue and Key Renewal Theorem -/
section Asymptotics

/-- Right-continuity of `realLaplaceTransform ρ₀` at `λ` when `t ↦ exp (-λ t) ρ₀ t` is
integrable on `(0, ∞)`. -/
theorem continuousWithinAt_Ici_realLaplaceTransform {ρ₀ : ℝ → ℝ} {lam : ℝ}
    (hρ₀ : IntegrableOn (fun t ↦ Real.exp (-lam * t) * ρ₀ t) (Ioi 0)) :
    ContinuousWithinAt (realLaplaceTransform ρ₀) (Ici lam) lam := by
  rw [show realLaplaceTransform ρ₀ = fun s ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * ρ₀ t from
    funext (realLaplaceTransform_def ρ₀)]
  refine continuousWithinAt_of_dominated (bound := fun t ↦ |Real.exp (-lam * t) * ρ₀ t|)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (aesm_of_exp_mul_integrableOn hρ₀))
    (eventually_nhdsWithin_of_forall fun s hs ↦ (ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul_of_nonneg_right
                      (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hs, ht.le])) (abs_nonneg _))
    hρ₀.norm (Eventually.of_forall fun t ↦ by fun_prop)

/-- **Laplace pole-residue theorem** at the dominant Euler–Lotka root `λ`. -/
theorem fixedYield_pole_residue (μ_T : Measure ℝ) [IsProbabilityMeasure μ_T]
    (hμ_nonneg : μ_T (Iio 0) = 0) (hμ_pos : 0 < μ_T (Ioi 0)) {m lam δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun t ↦ Real.exp (-(lam - δ) * t)) μ_T)
    (hel : m * ∫ t, Real.exp (-lam * t) ∂μ_T = 1) {ρ₀ : ℝ → ℝ}
    (hρ₀_cont : ContinuousWithinAt (realLaplaceTransform ρ₀) (Ici lam) lam) :
    Tendsto
      (fun s ↦ (s - lam) * (realLaplaceTransform ρ₀ s / (1 - m * ∫ t, Real.exp (-s * t) ∂μ_T)))
      (𝓝[>] lam)
      (𝓝 (realLaplaceTransform ρ₀ lam / (m * ∫ t, t * Real.exp (-lam * t) ∂μ_T))) := by
  have hae := ae_nonneg_Iio hμ_nonneg
  have hexp_lam_int := integrable_exp_of_le hae (by linarith : lam - δ ≤ lam) hint
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_T)
    (F := fun s t ↦ Real.exp (-s * t)) (F' := fun s t ↦ -t * Real.exp (-s * t))
    (s := Metric.ball lam (δ / 2)) (Metric.ball_mem_nhds lam (half_pos hδ))
    (Eventually.of_forall fun s ↦ (meas_exp (-s)).aestronglyMeasurable) hexp_lam_int
    ((measurable_id.neg.mul (meas_exp (-lam))).aestronglyMeasurable)
    ?_ (hint.const_mul (2 / δ)) ?_
  · have hD : HasDerivAt (fun s ↦ 1 - m * ∫ t, Real.exp (-s * t) ∂μ_T)
        (m * ∫ t, t * Real.exp (-lam * t) ∂μ_T) lam := by
      have h1 := (hasDerivAt_const lam (1 : ℝ)).sub (hderiv.2.const_mul m)
      convert h1 using 1
      rw [show ∫ t, -t * Real.exp (-lam * t) ∂μ_T = -(∫ t, t * Real.exp (-lam * t) ∂μ_T) from by
        simp_rw [neg_mul]; exact integral_neg _]; ring
    have hm_pos : 0 < m := by
      by_contra hm_le; push Not at hm_le
      linarith [mul_nonpos_of_nonpos_of_nonneg hm_le (integral_exp_pos hexp_lam_int).le]
    have hmom_pos : 0 < ∫ t, t * Real.exp (-lam * t) ∂μ_T :=
      (integral_pos_iff_support_of_nonneg_ae
        (hae.mono fun t ht ↦ mul_nonneg ht (Real.exp_pos _).le)
        (by simpa [neg_mul] using hderiv.1.neg)).mpr
        (hμ_pos.trans_le (measure_mono fun t ht ↦ (mul_pos ht (Real.exp_pos _)).ne'))
    have hslope : Tendsto (fun s ↦ (1 - m * ∫ t, Real.exp (-s * t) ∂μ_T) / (s - lam))
        (𝓝[≠] lam) (𝓝 (m * ∫ t, t * Real.exp (-lam * t) ∂μ_T)) :=
      (hasDerivAt_iff_tendsto_slope.mp hD).congr fun s ↦ by
        simp only [slope_def_field, hel, sub_self, sub_zero, div_eq_inv_mul]
    have hinv : Tendsto (fun s ↦ (s - lam) / (1 - m * ∫ t, Real.exp (-s * t) ∂μ_T))
        (𝓝[>] lam) (𝓝 ((m * ∫ t, t * Real.exp (-lam * t) ∂μ_T)⁻¹)) :=
      ((hslope.mono_left (nhdsWithin_mono lam fun _ hx ↦ (mem_Ioi.mp hx).ne')).inv₀
        (mul_pos hm_pos hmom_pos).ne').congr fun s ↦ by rw [inv_div]
    refine ((hρ₀_cont.tendsto.mono_left (nhdsWithin_mono lam Ioi_subset_Ici_self)).mul hinv).congr
      fun s ↦ by simp only [div_eq_mul_inv]; ring
  · filter_upwards [hae] with t ht s hs
    have hs_gt : lam - δ / 2 < s := by linarith [abs_lt.mp (Metric.mem_ball.mp hs)]
    rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_mul,
      abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
    calc t * Real.exp (-s * t)
        = (t * Real.exp (-(δ / 2) * t)) * Real.exp (-(s - δ / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (2 / δ) * Real.exp (-(lam - δ) * t) := by
          simpa [one_div, inv_div] using mul_le_mul (mul_exp_neg_le (half_pos hδ))
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
  · filter_upwards with t s _; simpa [mul_comm] using ((hasDerivAt_id s).neg.mul_const t).exp

private lemma conv_withDensity_exp (ν₁ ν₂ : Measure ℝ≥0) [SFinite ν₂] (lam : ℝ) :
    let w : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))
    (ν₁.withDensity w) ∗ (ν₂.withDensity w) = (ν₁ ∗ ν₂).withDensity w := by
  intro w; have hw_meas : Measurable w := (meas_exp_coe (-lam)).ennreal_ofReal
  have hw_add : ∀ x y : ℝ≥0, w x * w y = w (x + y) := fun x y ↦ by
    dsimp only [w]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have houter : Measurable fun x : ℝ≥0 ↦ ∫⁻ y : ℝ≥0, f (x + y) ∂(ν₂.withDensity w) :=
    (hf.comp measurable_add).lintegral_prod_right'
  rw [Measure.lintegral_conv hf, lintegral_withDensity_eq_lintegral_mul _ hw_meas hf,
    Measure.lintegral_conv (hw_meas.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ hw_meas houter]
  refine lintegral_congr fun x ↦ ?_; dsimp only [Pi.mul_apply]
  have hfy : Measurable fun y : ℝ≥0 ↦ f (x + y) := hf.comp (measurable_const_add x)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hfy,
    ← lintegral_const_mul _ (hw_meas.mul hfy)]
  exact lintegral_congr fun y ↦ by dsimp only [Pi.mul_apply]; rw [← mul_assoc, hw_add x y]
private lemma renewalMeasure_withDensity_exp (μ : Measure ℝ≥0) [SFinite μ] (lam : ℝ) :
    let w : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))
    (μ.withDensity w).renewalMeasure = μ.renewalMeasure.withDensity w := by
  intro w; have hw_meas : Measurable w := (meas_exp_coe (-lam)).ennreal_ofReal
  have hpow : ∀ n : ℕ, (μ.withDensity w).convolutionPower n =
      (μ.convolutionPower n).withDensity w := fun n ↦ by
    induction n with
    | zero =>
      rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero,
        dirac_withDensity' hw_meas]
      simp [w]
    | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ, ih]
      exact conv_withDensity_exp (μ.convolutionPower n) μ lam
  ext s hs; rw [Measure.renewalMeasure_def, Measure.sum_apply _ hs, withDensity_apply _ hs,
    Measure.renewalMeasure_def, Measure.restrict_sum _ hs, lintegral_sum_measure]
  exact tsum_congr fun n ↦ by rw [hpow n, withDensity_apply _ hs]

/-- **Time-domain Key Renewal asymptotic**: for a non-lattice probability law `F` on `ℝ≥0`
and growth rate `λ` solving `m * ∫ exp (-λ t) dF = 1`, `exp (-λ t) ρ t` converges to
`realLaplaceTransform ρ₀ λ / (m ∫ s exp (-λ s) dF)`. -/
theorem fixedYield_asymptotic_density (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF_nonlat : ¬ F.IsLattice) {m lam : ℝ} (hm : 0 < m)
    (hexp_int : Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))) F)
    (hmom_int : Integrable (fun t : ℝ≥0 ↦ (t : ℝ) * Real.exp (-lam * (t : ℝ))) F)
    (hel : m * ∫ t : ℝ≥0, Real.exp (-lam * (t : ℝ)) ∂F = 1) {ρ₀ : ℝ → ℝ}
    (hρ₀_meas : Measurable ρ₀)
    (hDRI : IsDirectlyRiemannIntegrable
      (fun t ↦ if t < 0 then 0 else Real.exp (-lam * t) * ρ₀ t)) :
    let ρ : ℝ≥0 → ℝ := renewalConv (fun s : ℝ≥0 ↦ ρ₀ (s : ℝ))
      (F.withDensity (fun _ ↦ ENNReal.ofReal m)).renewalMeasure
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ)) * ρ t) atTop
      (𝓝 (realLaplaceTransform ρ₀ lam /
        (m * ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-lam * (s : ℝ)) ∂F))) := by
  intro ρ
  let w : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-lam * (t : ℝ)))
  let μ : Measure ℝ≥0 := F.withDensity (fun _ ↦ ENNReal.ofReal m)
  let F_tilted : Measure ℝ≥0 :=
    F.withDensity (fun t ↦ ENNReal.ofReal (m * Real.exp (-lam * (t : ℝ))))
  have hw_meas : Measurable w := (meas_exp_coe (-lam)).ennreal_ofReal
  have hft_meas : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (m * Real.exp (-lam * (t : ℝ))) :=
    (measurable_const.mul (meas_exp_coe (-lam))).ennreal_ofReal
  have hF_tilted_eq : F_tilted = μ.withDensity w := by
    dsimp only [F_tilted, μ, w]; rw [← withDensity_mul F measurable_const hw_meas]
    congr 1; ext t; exact ENNReal.ofReal_mul hm.le
  have hF_tilted_prob : IsProbabilityMeasure F_tilted := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hexp_int.const_mul m)
        (Eventually.of_forall fun _ ↦ mul_nonneg hm.le (Real.exp_pos _).le),
      integral_const_mul, hel, ENNReal.ofReal_one]⟩
  have hF_tilted_nonlat : ¬ F_tilted.IsLattice := fun h ↦ by
    obtain ⟨a, ha⟩ := Measure.isLattice_iff.1 h
    exact hF_nonlat (ha.of_absolutelyContinuous (withDensity_absolutelyContinuous'
      hft_meas.aemeasurable (Eventually.of_forall fun _ ↦
        (ENNReal.ofReal_pos.mpr (mul_pos hm (Real.exp_pos _))).ne'))).isLattice
  have hF_tilted_zero : F_tilted {0} < 1 := by
    by_contra hge; push Not at hge
    have hae : ∀ᵐ x : ℝ≥0 ∂F_tilted, x = 0 := by
      rw [ae_iff, show {a : ℝ≥0 | a ≠ 0} = ({0} : Set ℝ≥0)ᶜ from rfl,
        measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
        measure_univ, le_antisymm prob_le_one hge, tsub_self]
    exact hF_tilted_nonlat (Measure.isLattice_iff.2
      ⟨1, ⟨one_pos, hae.mono fun _ hx ↦ ⟨0, by simp [hx]⟩⟩⟩)
  have hF_tilted_mean : ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂F_tilted =
      ENNReal.ofReal (m * ∫ u : ℝ≥0, (u : ℝ) * Real.exp (-lam * (u : ℝ)) ∂F) := by
    dsimp only [F_tilted]
    rw [lintegral_withDensity_eq_lintegral_mul _ hft_meas ENNReal.continuous_coe.measurable]
    simp_rw [Pi.mul_apply, show ∀ u : ℝ≥0, ENNReal.ofReal (m * Real.exp (-lam * (u : ℝ))) *
      (u : ℝ≥0∞) = ENNReal.ofReal (m * ((u : ℝ) * Real.exp (-lam * (u : ℝ)))) from fun u ↦ by
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (mul_nonneg hm.le (Real.exp_pos _).le)]; congr 1; ring]
    rw [← ofReal_integral_eq_lintegral_ofReal (hmom_int.const_mul m)
      (Eventually.of_forall fun u ↦ mul_nonneg hm.le
        (mul_nonneg u.coe_nonneg (Real.exp_pos _).le)), integral_const_mul]
  let W : Matrix Unit Unit (Measure ℝ) :=
    Matrix.of fun _ _ ↦ F_tilted.renewalMeasure.map ((↑) : ℝ≥0 → ℝ)
  let B : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ((∫⁻ u, (u : ℝ≥0∞) ∂F_tilted)⁻¹).toReal
  have hW_loc : ∀ i j : Unit, IsLocallyFiniteMeasure (W i j) := fun _ _ ↦
    ⟨fun x ↦ ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), by
      dsimp only [W]; rw [Matrix.of_apply, Measure.map_apply NNReal.continuous_coe.measurable
        measurableSet_Iio]
      let M : ℝ≥0 := ⟨max (x + 1) 0, le_max_right _ _⟩
      have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio (x + 1) ⊆ Iic M := fun _ hu ↦
        NNReal.coe_le_coe.mp ((mem_Iio.mp hu).le.trans (le_max_left _ _))
      exact (measure_mono hsub).trans_lt
        (Measure.renewalMeasure_Iic_lt_top F_tilted hF_tilted_zero M)⟩⟩
  have hW_lim : ∀ i j : Unit, ∀ h > 0,
      Tendsto (fun x : ℝ ↦ (W i j).real (Set.Ioc x (x + h))) atTop (𝓝 (h * B i j)) := by
    intro _ _ h hh; let d : ℝ≥0 := ⟨h, hh.le⟩
    have hcoe_top : Tendsto Real.toNNReal atTop atTop := tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨(b : ℝ), fun _ hx ↦ le_trans (by simp) (Real.toNNReal_le_toNNReal hx)⟩
    refine (((Measure.tendsto_renewalMeasure_Ioc_of_not_isLattice F_tilted hF_tilted_nonlat
      d).comp hcoe_top).congr' ?_).trans_eq
      (by dsimp only [B]; rw [Matrix.of_apply, mul_comm]; rfl)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, W, Matrix.of_apply, Measure.real_def]
    rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc]; congr 2; ext u
    rw [mem_preimage, mem_Ioc, mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal x hx]; rfl
  let z : ℝ → ℝ := fun t ↦ if t < 0 then 0 else Real.exp (-lam * t) * ρ₀ t
  have hz_meas : Measurable z :=
    Measurable.ite measurableSet_Iio measurable_const ((meas_exp (-lam)).mul hρ₀_meas)
  have hrad_nn := (tendsto_radonRenewal_nonLattice_of_blackwell hW_loc hW_lim (fun _ ↦ hDRI)
    (fun _ ↦ hz_meas) (fun _ _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h) ()).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hcongr : ∀ t : ℝ≥0, matrixConvVec W (fun _ ↦ z) () (t : ℝ) =
      Real.exp (-lam * (t : ℝ)) * ρ t := fun t ↦ by
    rw [matrixConvVec_apply, Finset.univ_unique, Finset.sum_singleton]
    dsimp only [W, Matrix.of_apply]
    have hzs : Measurable fun s : ℝ ↦ (Ici (0 : ℝ)).indicator (fun s ↦ z ((t : ℝ) - s)) s :=
      (hz_meas.comp (measurable_const.sub measurable_id)).indicator measurableSet_Ici
    have hmap_int : ∫ s in Ici (0 : ℝ), z ((t : ℝ) - s)
        ∂(F_tilted.renewalMeasure.map ((↑) : ℝ≥0 → ℝ)) =
        ∫ u : ℝ≥0, z ((t : ℝ) - (u : ℝ)) ∂F_tilted.renewalMeasure := by
      rw [← integral_indicator measurableSet_Ici,
        integral_map NNReal.continuous_coe.measurable.aemeasurable hzs.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp)
    have hind_u : (fun u : ℝ≥0 ↦ z ((t : ℝ) - (u : ℝ))) = (Iic t).indicator
        (fun u : ℝ≥0 ↦ Real.exp (-lam * ((t - u : ℝ≥0) : ℝ)) * ρ₀ ((t - u : ℝ≥0) : ℝ)) := by
      ext u; by_cases hu : u ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hu)]
        simp [z, not_lt.mpr (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu)), NNReal.coe_sub hu]
      · rw [indicator_of_notMem (mem_Iic.not.mpr hu)]
        simp [z, sub_neg.mpr (NNReal.coe_lt_coe.mpr (not_le.mp hu))]
    rw [hmap_int, hind_u, integral_indicator measurableSet_Iic, hF_tilted_eq,
      renewalMeasure_withDensity_exp μ lam, setIntegral_withDensity_eq_setIntegral_toReal_smul
        hw_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Iic]
    dsimp only [ρ]; rw [renewalConv_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, NNReal.coe_sub (mem_Iic.mp hu),
      exp_split (-lam) (t : ℝ) (u : ℝ)]; ring
  have hlim_eq : (∑ _ : Unit, B () () * ∫ s in Ioi (0 : ℝ), z s) =
      realLaplaceTransform ρ₀ lam / (m * ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-lam * (s : ℝ)) ∂F) := by
    have hz_lap : ∫ s in Ioi (0 : ℝ), z s = realLaplaceTransform ρ₀ lam := by
      rw [realLaplaceTransform_def]; exact setIntegral_congr_fun measurableSet_Ioi
        fun s hs ↦ by simp [z, not_lt.mpr (mem_Ioi.mp hs).le]
    rw [Finset.univ_unique, Finset.sum_singleton, hz_lap,
      show B () () = ((∫⁻ u, (u : ℝ≥0∞) ∂F_tilted)⁻¹).toReal from rfl, hF_tilted_mean,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (mul_nonneg hm.le
        (integral_nonneg fun s ↦ mul_nonneg s.coe_nonneg (Real.exp_pos _).le))]; ring
  rw [← hlim_eq]; exact hrad_nn.congr hcongr

/-- **Non-vacuity witness** for `fixedYield_asymptotic_density` and
`existsUnique_fixedYieldEulerLotka`: `F = nnrealExpMeasure 1`, `m = 2`, `λ = 1`, and
`ρ₀(t) = exp (-t)`. -/
theorem fixedYield_asymptotic_density_witness :
    let F : Measure ℝ≥0 := nnrealExpMeasure 1
    let ρ₀ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsProbabilityMeasure F ∧ ¬ F.IsLattice ∧
      Integrable (fun t : ℝ≥0 ↦ Real.exp (-1 * (t : ℝ))) F ∧
      Integrable (fun t : ℝ≥0 ↦ (t : ℝ) * Real.exp (-1 * (t : ℝ))) F ∧
      (2 : ℝ) * ∫ t : ℝ≥0, Real.exp (-1 * (t : ℝ)) ∂F = 1 ∧
      IsDirectlyRiemannIntegrable (fun t ↦ if t < 0 then 0 else Real.exp (-1 * t) * ρ₀ t) ∧
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-1 * (t : ℝ)) *
        renewalConv (fun s : ℝ≥0 ↦ ρ₀ (s : ℝ))
          (F.withDensity (fun _ ↦ ENNReal.ofReal 2)).renewalMeasure t) atTop (𝓝 1) := by
  intro F ρ₀
  have hprob : IsProbabilityMeasure F := isProbabilityMeasure_nnrealExpMeasure one_pos
  have _ : NullSingletonClass F := ⟨fun x ↦ by
    dsimp only [F]; rw [nnrealExpMeasure_def 1,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton x)]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ae_iff.mp (ae_pos_expMeasure 1) |> fun h ↦ by
        convert h using 2; ext t; simp [Real.toNNReal_eq_zero, not_lt]
    · rw [show Real.toNNReal ⁻¹' {x} = {(x : ℝ)} from by
        ext t; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, Real.coe_toNNReal t (le_of_not_gt fun ht ↦
          hx (h.symm.trans (Real.toNNReal_of_nonpos ht.le)))], fun h ↦ h ▸ Real.toNNReal_coe⟩]
      exact measure_singleton (x : ℝ)⟩
  have hnonlat : ¬ F.IsLattice := Measure.not_isLattice hprob.ne_zero
  have hint_nnreal : ∀ {g : ℝ → ℝ}, Continuous g →
      (∃ B : ℝ → ℝ, Integrable B (expMeasure 1) ∧ ∀ x > 0, |g x| ≤ B x) →
      Integrable (fun t : ℝ≥0 ↦ g (t : ℝ)) F := fun {g} hg ⟨B, hB, hle⟩ ↦ by
    dsimp only [F]; rw [nnrealExpMeasure_def 1,
      integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
    exact hB.mono' (by fun_prop) ((ae_pos_expMeasure 1).mono fun x hx ↦ by
      simpa [Real.norm_eq_abs, Real.coe_toNNReal x hx.le] using hle x hx)
  have hexp_int := hint_nnreal (g := fun x ↦ Real.exp (-1 * x)) (by fun_prop)
    ⟨_, (integrable_exp_mul_expMeasure_iff one_pos (t := -1)).mpr (by norm_num),
      fun _ _ ↦ (abs_of_pos (Real.exp_pos _)).le⟩
  have hmom_int := hint_nnreal (g := fun x ↦ x * Real.exp (-1 * x)) (by fun_prop)
    ⟨_, ((integrable_exp_mul_expMeasure_iff one_pos (t := -(1 / 2))).mpr
      (by norm_num)).const_mul 2, fun x hx ↦ by
      rw [abs_of_nonneg (mul_nonneg hx.le (Real.exp_pos _).le)]
      calc x * Real.exp (-1 * x)
          = (x * Real.exp (-(1 / 2 : ℝ) * x)) * Real.exp (-(1 / 2 : ℝ) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by
            simpa using mul_le_mul_of_nonneg_right
              (mul_exp_neg_le (by norm_num : (0 : ℝ) < 1 / 2)) (Real.exp_pos _).le⟩
  have hint_map : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ t : ℝ≥0, f (t : ℝ) ∂F = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * f x := fun {f} hf ↦ by
    dsimp only [F]; have hfc : Continuous fun t : ℝ≥0 ↦ f (t : ℝ) := hf.comp NNReal.continuous_coe
    have hae : ∫ x : ℝ, f (x.toNNReal : ℝ) ∂(expMeasure 1) = ∫ x : ℝ, f x ∂(expMeasure 1) :=
      integral_congr_ae ((ae_pos_expMeasure 1).mono fun x hx ↦ by
        dsimp only; rw [Real.coe_toNNReal x hx.le])
    rw [nnrealExpMeasure_def 1,
      integral_map measurable_real_toNNReal.aemeasurable hfc.aestronglyMeasurable, hae,
      integral_expMeasure_eq_integral_Ioi one_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [smul_eq_mul, one_mul, one_mul]
  have hexp2 : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  have hel : (2 : ℝ) * ∫ t : ℝ≥0, Real.exp (-1 * (t : ℝ)) ∂F = 1 := by
    rw [hint_map (f := fun t ↦ Real.exp (-1 * t)) (by fun_prop),
      show ∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.exp (-1 * x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-2 * x) from setIntegral_congr_fun measurableSet_Ioi
          fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring, hexp2]; norm_num
  have hDRI : IsDirectlyRiemannIntegrable
      (fun t ↦ if t < 0 then 0 else Real.exp (-1 * t) * ρ₀ t) := by
    rw [show (fun t ↦ if t < 0 then 0 else Real.exp (-1 * t) * ρ₀ t) =
        (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-2 * t)) from funext fun t ↦ by
      by_cases ht : t < 0
      · simp [ht]
      · push Not at ht; rw [ite_lt_eq ht, indicator_of_mem (mem_Ici.mpr ht)]
        dsimp only [ρ₀]; rw [← Real.exp_add]; congr 1; ring]
    refine isDirectlyRiemannIntegrable_of_exp_decay (t₀ := 0) (C := 1) (d := 2) (by norm_num)
      (fun a _ ↦ isRiemannIntegrableOn_indicator_of_measure_frontier_zero
        (by rw [frontier_Ici]; exact measure_singleton 0)
        ⟨Real.exp (-2 * a), fun _ hx ↦ by
          rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [hx.1])⟩
        (Eventually.of_forall fun _ ↦ by fun_prop))
      (fun _ ht ↦ indicator_of_notMem (not_le.mpr ht) _)
      (fun _ ht ↦ by rw [indicator_of_mem ht, abs_of_pos (Real.exp_pos _), one_mul])
  have hlim := fixedYield_asymptotic_density F hnonlat (by norm_num : (0 : ℝ) < 2) hexp_int
    hmom_int hel (by fun_prop) hDRI
  have hnum : realLaplaceTransform ρ₀ 1 = 1 / 2 := by
    rw [realLaplaceTransform_def,
      show ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * ρ₀ t =
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) from setIntegral_congr_fun measurableSet_Ioi
          fun _ _ ↦ by dsimp only [ρ₀]; rw [← Real.exp_add]; congr 1; ring, hexp2]
  have hden : (2 : ℝ) * ∫ s : ℝ≥0, (s : ℝ) * Real.exp (-1 * (s : ℝ)) ∂F = 1 / 2 := by
    rw [hint_map (f := fun s ↦ s * Real.exp (-1 * s)) (by fun_prop), ← integral_const_mul,
      show ∫ x in Ioi (0 : ℝ), 2 * (Real.exp (-x) * (x * Real.exp (-1 * x))) =
        ∫ x in Ioi (0 : ℝ), (2 * Real.exp (-(2 * x))) • id x from
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          rw [smul_eq_mul, id_eq, show (2 : ℝ) * (Real.exp (-x) * (x * Real.exp (-1 * x))) =
            2 * (Real.exp (-x) * Real.exp (-1 * x)) * x by ring, ← Real.exp_add,
            show -x + -1 * x = -(2 * x) by ring],
      ← integral_expMeasure_eq_integral_Ioi (by norm_num : (0 : ℝ) < 2) id]
    simp only [id_eq, integral_id_expMeasure (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [hnum, hden, div_self (by norm_num)] at hlim
  exact ⟨hprob, hnonlat, hexp_int, hmom_int, hel, hDRI, hlim⟩

end Asymptotics

end Papers.arxiv_2605_16693
