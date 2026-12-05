module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11973.SignPatternCriteria
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Example 2.10 (Cases (A)--(C)): Likelihood-Ratio Sign-Pattern Comparisons

Formalizes Cases `(A)`, `(B)`, and `(C)` of Example 2.10 in
Section 2.2 of Zakaria Derbazi, *"Stochastic Ordering under Weaker Likelihood-Ratio Shape
Conditions"* (`arXiv:2605.11973`):

* **Case (A)** (`ex_ylp_caseA_halfNormal_vs_exp`): `P = HN(1)` (`foldedNormalMeasure 0 1`) vs
  `Q = Exp(1/2)` (`expMeasure (1 / 2)`). Relative log-concavity and the two-root YLP condition
  both hold, `P ≤_lr Q` fails, and `P ≤_st Q` and `P ≤_hr Q` hold.
* **Case (B)** (`ex_ylp_caseB_foldedNormal_general`, `ex_ylp_caseB_foldedNormal_witness`):
  folded-normal comparison `|Z₁|` vs `|Z₂|` (`foldedNormalMeasure m₁ s₁` vs
  `foldedNormalMeasure m₂ s₂`). Relative log-concavity fails in general (witnessed by
  `(m₁, s₁) = (1/2, 1/2)` vs `(m₂, s₂) = (0, 1)`), while Proposition 2.8 (`prop_ylp_kernel_real`)
  yields `P ≤_st Q` and `P ≤_hr Q`.
* **Case (C)** (`ex_ylp_caseC_flat_middle_exp`): piecewise exponential-quadratic density `f_P`
  against `Q = Exp(1)` (`expMeasure 1`) with `ℓ ≡ 1` on `[0, a₁] ∪ [a₂, a₃]`, `ℓ > 1` on
  `(a₁, a₂)`, and `ℓ < 1` on `(a₃, ∞)`. The two-root YLP condition and `P ≤_lr Q` both fail,
  while Proposition 2.9 (`prop_ylp_one_sided_score_real`) yields `P ≤_st Q` and `P ≤_hr Q`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2605_11973

/-! ### Canonical `ℝ≥0` densities on `[0, ∞)` for `expMeasure` and `foldedNormalMeasure` -/

section CanonicalHalfLineDensities

/-- `ℝ≥0`-valued version of the exponential density supported on `[0, ∞)` (`Set.Ici 0`),
agreeing almost everywhere with `ProbabilityTheory.exponentialPDF r`. -/
noncomputable def expDensityNNReal (r x : ℝ) : ℝ≥0 :=
  if 0 ≤ x then Real.toNNReal (r * Real.exp (-(r * x))) else 0

lemma measurable_expDensityNNReal (r : ℝ) : Measurable (expDensityNNReal r) :=
  Measurable.ite measurableSet_Ici
    (by fun_prop : Measurable fun x : ℝ ↦ r * Real.exp (-(r * x))).real_toNNReal measurable_const

lemma expDensityNNReal_eq_zero_of_not_nonneg {r x : ℝ} (hx : ¬ 0 ≤ x) :
    expDensityNNReal r x = 0 :=
  ite_eq_right hx

lemma expDensityNNReal_pos {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    0 < expDensityNNReal r x := by
  simp only [expDensityNNReal, ite_eq_left hx, Real.toNNReal_pos]
  positivity

lemma expDensityNNReal_coe_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (expDensityNNReal r x : ℝ) = r * Real.exp (-(r * x)) := by
  simp only [expDensityNNReal, ite_eq_left hx]
  exact Real.coe_toNNReal _ (by positivity)

lemma withDensity_expDensityNNReal_eq {r : ℝ} (_hr : 0 < r) :
    (volume.withDensity fun x ↦ (expDensityNNReal r x : ℝ≥0∞)) = expMeasure r := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  simp only [mem_compl_iff] at hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [expDensityNNReal, ite_eq_right (not_le.mpr hx_neg), exponentialPDF_eq]
    split_ifs with hpos
    · linarith
    · simp
  · rw [expDensityNNReal, ite_eq_left hx_pos.le, exponentialPDF_eq]
    split_ifs with hpos
    · simp [ENNReal.ofReal]
    · exact False.elim (hpos hx_pos.le)

/-- `ℝ≥0`-valued version of the folded-normal density supported on `[0, ∞)` (`Set.Ici 0`),
extended continuously to `x = 0` and agreeing almost everywhere with
`TauCeti.Probability.foldedNormalPDF m s`. -/
noncomputable def foldedNormalDensityNNReal (m s x : ℝ) : ℝ≥0 :=
  if 0 ≤ x then
    Real.toNNReal (√(2 / Real.pi) / s * Real.exp (-(x ^ 2 + m ^ 2) / (2 * s ^ 2)) *
      Real.cosh (m * x / s ^ 2))
  else 0

lemma measurable_foldedNormalDensityNNReal (m s : ℝ) :
    Measurable (foldedNormalDensityNNReal m s) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Measurable.real_toNNReal ?_
  refine (measurable_const.mul ?_).mul ?_
  · exact (((measurable_id.pow_const 2).add measurable_const).neg.div_const _).exp
  · exact Real.continuous_cosh.measurable.comp ((measurable_const.mul measurable_id).div_const _)

lemma foldedNormalDensityNNReal_eq_zero_of_not_nonneg {m s x : ℝ} (hx : ¬ 0 ≤ x) :
    foldedNormalDensityNNReal m s x = 0 :=
  ite_eq_right hx

lemma foldedNormalDensityNNReal_pos {m s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    0 < foldedNormalDensityNNReal m s x := by
  simp only [foldedNormalDensityNNReal, ite_eq_left hx, Real.toNNReal_pos]
  have hpi : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hcosh : 0 < Real.cosh (m * x / s ^ 2) := Real.cosh_pos _
  positivity

lemma foldedNormalDensityNNReal_coe_of_nonneg {m s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (foldedNormalDensityNNReal m s x : ℝ) =
      √(2 / Real.pi) / s * Real.exp (-(x ^ 2 + m ^ 2) / (2 * s ^ 2)) *
        Real.cosh (m * x / s ^ 2) := by
  simp only [foldedNormalDensityNNReal, ite_eq_left hx]
  have hpi : 0 ≤ √(2 / Real.pi) := Real.sqrt_nonneg _
  have hcosh : 0 ≤ Real.cosh (m * x / s ^ 2) := (Real.cosh_pos _).le
  exact Real.coe_toNNReal _ (by positivity)

lemma withDensity_foldedNormalDensityNNReal_eq {m s : ℝ} (hs : 0 < s) :
    (volume.withDensity fun x ↦ (foldedNormalDensityNNReal m s x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure m s := by
  rw [TauCeti.Probability.foldedNormalMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  simp only [mem_compl_iff] at hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp [foldedNormalDensityNNReal, not_le.mpr hx_neg,
      TauCeti.Probability.foldedNormalPDF_of_nonpos hx_neg.le]
  · rw [foldedNormalDensityNNReal, ite_eq_left hx_pos.le,
      TauCeti.Probability.foldedNormalPDF_eq_ofReal,
      TauCeti.Probability.foldedNormalPDFReal_eq_cosh hs hx_pos]
    simp [ENNReal.ofReal]

end CanonicalHalfLineDensities

/-! ### Case (A): `HN(1)` vs `Exp(1/2)` -/

section CaseA

private lemma caseA_ratio_eq {x : ℝ} (hx : 0 ≤ x) :
    (foldedNormalDensityNNReal 0 1 x : ℝ) / (expDensityNNReal (1 / 2) x : ℝ) =
      √(8 / Real.pi) * Real.exp (-x ^ 2 / 2 + x / 2) := by
  rw [foldedNormalDensityNNReal_coe_of_nonneg zero_lt_one hx,
    expDensityNNReal_coe_of_nonneg (by norm_num) hx]
  have hsqrt : √(2 / Real.pi) / (1 / 2) = √(8 / Real.pi) := by
    have h8 : (8 : ℝ) / Real.pi = 2 ^ 2 * (2 / Real.pi) := by ring
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hexp :
      Real.exp (-(x ^ 2 + 0 ^ 2) / (2 * 1 ^ 2)) / Real.exp (-(1 / 2 * x)) =
        Real.exp (-x ^ 2 / 2 + x / 2) := by
    rw [← Real.exp_sub]
    ring_nf
  calc (√(2 / Real.pi) / 1 * Real.exp (-(x ^ 2 + 0 ^ 2) / (2 * 1 ^ 2)) *
          Real.cosh (0 * x / 1 ^ 2)) /
        (1 / 2 * Real.exp (-(1 / 2 * x)))
      = (√(2 / Real.pi) / (1 / 2)) *
          (Real.exp (-(x ^ 2 + 0 ^ 2) / (2 * 1 ^ 2)) / Real.exp (-(1 / 2 * x))) := by
        simp only [zero_mul, zero_div, Real.cosh_zero, mul_one]
        ring
    _ = √(8 / Real.pi) * Real.exp (-x ^ 2 / 2 + x / 2) := by rw [hsqrt, hexp]

private lemma caseA_log_ratio_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.log ((foldedNormalDensityNNReal 0 1 x : ℝ) / (expDensityNNReal (1 / 2) x : ℝ)) =
      Real.log (√(8 / Real.pi)) - x ^ 2 / 2 + x / 2 := by
  rw [caseA_ratio_eq hx]
  have hpi : 0 < √(8 / Real.pi) := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  rw [Real.log_mul hpi.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma one_lt_sqrt_eight_div_pi : 1 < √(8 / Real.pi) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one
    ((one_lt_div Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))

/-- **Half-normal `HN(1)` versus exponential `Exp(1/2)` comparison**: `log ℓ(x) =
log √(8/π) - x²/2 + x/2` on `[0, ∞)` is concave with a unique interior maximum at `x = 1/2`.
Thus `P ≤_lc Q` and `HasTwoRootsNegTail` hold, `P ≤_lr Q` fails, and `P ≤_st Q` and `P ≤_hr Q`
hold. -/
theorem ex_ylp_caseA_halfNormal_vs_exp :
    RelativeLogConcaveRealLe
        (foldedNormalDensityNNReal 0 1) (expDensityNNReal (1 / 2)) (Set.Ici 0) ∧
      HasTwoRootsNegTail
        (densityRatio (foldedNormalDensityNNReal 0 1) (expDensityNNReal (1 / 2)))
        (Set.Ici 0) ∧
      ¬ LikelihoodRatioOrderLe (foldedNormalDensityNNReal 0 1) (expDensityNNReal (1 / 2)) ∧
      StochLe (TauCeti.Probability.foldedNormalMeasure 0 1) (expMeasure (1 / 2)) ∧
      HazardRateOrderLe (TauCeti.Probability.foldedNormalMeasure 0 1) (expMeasure (1 / 2)) := by
  let fP := foldedNormalDensityNNReal 0 1
  let fQ := expDensityNNReal (1 / 2)
  have hP_eq : (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure 0 1 :=
    withDensity_foldedNormalDensityNNReal_eq zero_lt_one
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) = expMeasure (1 / 2) :=
    withDensity_expDensityNNReal_eq (by norm_num)
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 zero_lt_one
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact isProbabilityMeasure_expMeasure (by norm_num)
  let g : ℝ → ℝ := fun x ↦ Real.log (√(8 / Real.pi)) - x ^ 2 / 2 + x / 2
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hd1_g : ∀ x : ℝ, HasDerivAt g (-x + 1 / 2) x := fun x ↦ by
    dsimp only [g]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    exact (((hasDerivAt_const x (Real.log (√(8 / Real.pi)))).sub hd1).add hd2).congr_deriv
      (by ring)
  have hlc : RelativeLogConcaveRealLe fP fQ (Set.Ici 0) := by
    refine relativeLogConcaveRealLe_of_deriv2_log_nonpos (convex_Ici 0)
      (fun x hx ↦ ⟨foldedNormalDensityNNReal_pos zero_lt_one hx,
        expDensityNNReal_pos (by norm_num) hx⟩)
      (g' := fun x ↦ -x + 1 / 2) (g'' := fun _ ↦ -1)
      (hg_cont.continuousOn.congr fun x hx ↦ caseA_log_ratio_eq hx)
      (fun x hx ↦ ?_)
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t + 1 / 2) (-1) x := by
          simpa using (hasDerivAt_id x).neg.add_const (1 / 2 : ℝ)
        exact h1)
      (fun _ _ ↦ by norm_num)
    rw [interior_Ici] at hx
    refine (hd1_g x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact caseA_log_ratio_eq (Set.mem_Ioi.mp ht).le
  have hyip : HasTwoRootsNegTail (densityRatio fP fQ) (Set.Ici 0) := by
    have h0 : 0 < g 0 := by
      dsimp only [g]
      have := Real.log_pos one_lt_sqrt_eight_div_pi
      linarith
    have hlim : Tendsto g atTop atBot := by
      refine tendsto_atBot.mpr fun b ↦ ?_
      refine eventually_atTop.mpr ⟨max 3 (|b| + 2), fun x hx ↦ ?_⟩
      have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
      have hxb : |b| + 2 ≤ x := (le_max_right _ _).trans hx
      have hnegb : -|b| ≤ b := by linarith [neg_le_abs b]
      have hsq : x / 2 + (|b| + 2) ≤ x ^ 2 / 2 := by nlinarith
      dsimp only [g]
      have hlog_le : Real.log (√(8 / Real.pi)) ≤ 2 := by
        have hsqrt_le : √(8 / Real.pi) ≤ 4 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi]))
        have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hsq2 : Real.exp 2 = Real.exp 1 ^ 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
          nlinarith
        exact (Real.log_le_log (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos))
          (hsqrt_le.trans h4_le)).trans_eq (Real.log_exp 2)
      linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_atBot 0))
    set R := max M 1
    have hR0 : 0 ≤ R := zero_le_one.trans (le_max_right M 1)
    have hR : g R < 0 := hM R (le_max_left M 1)
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hR0
      (hg_cont.continuousOn.mono Set.Icc_subset_Ici_self) ⟨hR.le, h0.le⟩
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_mem.1 with rfl | hgt
      · linarith
      · exact hgt
    have hmono_right : StrictAntiOn g (Set.Ici (1 / 2)) := by
      intro x hx y hy hxy
      dsimp only [g]
      have hx' : 1 / 2 ≤ x := hx
      have hy' : 1 / 2 ≤ y := hy
      nlinarith
    have hr_gt_half : 1 / 2 < r := by
      by_contra hle
      push Not at hle
      have hg0_eq : g 0 = Real.log (√(8 / Real.pi)) := by
        dsimp only [g]
        ring
      have h0_le : 0 ≤ -r ^ 2 / 2 + r / 2 := by nlinarith
      have hgr : g 0 ≤ g r := by
        rw [hg0_eq]
        dsimp only [g]
        linarith
      linarith
    have hlt1_iff : ∀ x : ℝ, 0 ≤ x → (densityRatio fP fQ x < 1 ↔ g x < 0) := fun x hx ↦ by
      have hpos_rat : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one hx))
          (NNReal.coe_pos.mpr (expDensityNNReal_pos (by norm_num) hx))
      rw [densityRatio_of_pos (expDensityNNReal_pos (by norm_num) hx), ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ← Real.log_neg_iff hpos_rat,
        caseA_log_ratio_eq hx]
    have hgt1_iff : ∀ x : ℝ, 0 ≤ x → (1 < densityRatio fP fQ x ↔ 0 < g x) := fun x hx ↦ by
      have hpos_rat : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one hx))
          (NNReal.coe_pos.mpr (expDensityNNReal_pos (by norm_num) hx))
      rw [densityRatio_of_pos (expDensityNNReal_pos (by norm_num) hx), ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff hpos_rat, ← Real.log_pos_iff hpos_rat.le,
        caseA_log_ratio_eq hx]
    refine ⟨0, r, hr_pos.le, fun x hx hlt ↦ False.elim (not_lt_of_ge hx hlt),
      fun x hx hrx ↦ (hlt1_iff x hx).mpr
        (hr_eq ▸ hmono_right hr_gt_half.le (hr_gt_half.le.trans hrx.le) hrx),
      fun x hx hx0 hxr ↦ (hgt1_iff x hx).mpr ?_⟩
    by_cases hx_half : x ≤ 1 / 2
    · have h0' : 0 < Real.log (√(8 / Real.pi)) := by simpa [g] using h0
      dsimp only [g]
      nlinarith
    · push Not at hx_half
      exact hr_eq ▸ hmono_right hx_half.le hr_gt_half.le hxr
  have hnot_lr : ¬ LikelihoodRatioOrderLe fP fQ := by
    intro hlr
    have hsupp : supportUnion fP fQ = Set.Ici 0 := by
      ext x
      simp only [mem_supportUnion_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (foldedNormalDensityNNReal_pos zero_lt_one hx)⟩
      by_contra hx
      dsimp only [fP, fQ] at h
      rw [foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx,
        expDensityNNReal_eq_zero_of_not_nonneg hx] at h
      simp at h
    rw [likelihoodRatioOrderLe_def, hsupp] at hlr
    have hle := hlr (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (show (1 / 2 : ℝ) ∈ Set.Ici 0 from by norm_num) (by norm_num)
    rw [densityRatio_of_pos (expDensityNNReal_pos (by norm_num) (by norm_num)),
      densityRatio_of_pos (expDensityNNReal_pos (by norm_num) le_rfl),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rw [caseA_ratio_eq (by norm_num), caseA_ratio_eq le_rfl] at hle
    have hpi : 0 < √(8 / Real.pi) := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
    have hexp_gt : 1 < Real.exp (-(1 / 2 : ℝ) ^ 2 / 2 + (1 / 2) / 2) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    have h0_eq : -(0 : ℝ) ^ 2 / 2 + 0 / 2 = 0 := by norm_num
    rw [h0_eq, Real.exp_zero, mul_one] at hle
    nlinarith
  have hlim_zero : Tendsto (densityRatio fP fQ) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (√(8 / Real.pi)))) := by
    have hcont_rhs :
        Continuous (fun x : ℝ ↦ ENNReal.ofReal (√(8 / Real.pi) * Real.exp (-x ^ 2 / 2 + x / 2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim' :
        Tendsto (fun x : ℝ ↦ ENNReal.ofReal (√(8 / Real.pi) * Real.exp (-x ^ 2 / 2 + x / 2)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (√(8 / Real.pi) * Real.exp (-0 ^ 2 / 2 + 0 / 2)))) :=
      hcont_rhs.continuousWithinAt
    have h0_eq : ENNReal.ofReal (√(8 / Real.pi) * Real.exp (-(0 : ℝ) ^ 2 / 2 + 0 / 2)) =
        ENNReal.ofReal (√(8 / Real.pi)) := by
      norm_num
    rw [h0_eq] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [densityRatio_of_pos (expDensityNNReal_pos (by norm_num) hx0), caseA_ratio_eq hx0]
  obtain ⟨hsto_hr, hsto_lim⟩ := cor_lc_endpoints_real
    (measurable_foldedNormalDensityNNReal 0 1) (measurable_expDensityNNReal (1 / 2))
    (J := Set.Ici 0)
    (fun x hx ↦ ⟨foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx,
      expDensityNNReal_eq_zero_of_not_nonneg hx⟩)
    (x₀ := 0) (fun _ hx ↦ hx) zero_lt_one (fun _ hx ↦ hx.1.le) hlc hlim_zero
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (√(8 / Real.pi)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    exact one_lt_sqrt_eight_div_pi.le
  have hsto_dens : StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) :=
    hsto_lim.mpr h1
  have hhr_dens : HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) :=
    hsto_hr.mp hsto_dens
  rw [hP_eq, hQ_eq] at hsto_dens hhr_dens
  exact ⟨hlc, hyip, hnot_lr, hsto_dens, hhr_dens⟩

end CaseA

/-! ### Case (B): Folded-Normal Comparison `|Z₁|` vs `|Z₂|` -/

section CaseB

private lemma foldedNormal_ratio_eq {m₁ s₁ m₂ s₂ x : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hx : 0 ≤ x) :
    (foldedNormalDensityNNReal m₁ s₁ x : ℝ) / (foldedNormalDensityNNReal m₂ s₂ x : ℝ) =
      (s₂ / s₁) * Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2) + (x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) *
        (Real.cosh (m₁ * x / s₁ ^ 2) / Real.cosh (m₂ * x / s₂ ^ 2)) := by
  rw [foldedNormalDensityNNReal_coe_of_nonneg hs₁ hx,
    foldedNormalDensityNNReal_coe_of_nonneg hs₂ hx]
  have hpi : √(2 / Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne'
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
  have hcosh₂_ne : Real.cosh (m₂ * x / s₂ ^ 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp :
      Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2)) /
          Real.exp (-(x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) =
        Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2) + (x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) := by
    rw [← Real.exp_sub]
    ring_nf
  calc (√(2 / Real.pi) / s₁ * Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2)) *
          Real.cosh (m₁ * x / s₁ ^ 2)) /
        (√(2 / Real.pi) / s₂ * Real.exp (-(x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) *
          Real.cosh (m₂ * x / s₂ ^ 2))
      = (s₂ / s₁) *
          (Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2)) /
            Real.exp (-(x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2))) *
          (Real.cosh (m₁ * x / s₁ ^ 2) / Real.cosh (m₂ * x / s₂ ^ 2)) := by
        field_simp [hpi, hs₁_ne, hs₂_ne, hcosh₂_ne]
    _ = (s₂ / s₁) *
          Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2) + (x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) *
          (Real.cosh (m₁ * x / s₁ ^ 2) / Real.cosh (m₂ * x / s₂ ^ 2)) := by
        rw [hexp]

private lemma foldedNormal_ratio_zero {m₁ s₁ m₂ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (foldedNormalDensityNNReal m₁ s₁ 0 : ℝ) / (foldedNormalDensityNNReal m₂ s₂ 0 : ℝ) =
      (s₂ * Real.exp (-m₁ ^ 2 / (2 * s₁ ^ 2))) / (s₁ * Real.exp (-m₂ ^ 2 / (2 * s₂ ^ 2))) := by
  rw [foldedNormal_ratio_eq hs₁ hs₂ le_rfl]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
    zero_div, Real.cosh_zero, div_one, mul_one]
  rw [Real.exp_add]
  have hexp_neg :
      Real.exp (m₂ ^ 2 / (2 * s₂ ^ 2)) = (Real.exp (-m₂ ^ 2 / (2 * s₂ ^ 2)))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hexp_neg]
  ring

/-- **Folded-normal general left-endpoint stochastic ordering criterion**: for folded-normal
laws `P = |Z₁|` (`foldedNormalMeasure m₁ s₁`) and `Q = |Z₂|` (`foldedNormalMeasure m₂ s₂`) with
`0 < s₁, s₂`, whenever `φ := f_P / f_Q - 1` has at most two sign changes on `[0, ∞)` with a
nonpositive right tail (and `φ(0) = 0 → φ > 0` near `0⁺`), `P ≤_st Q` holds if and only if
`s₁ * exp(-m₂²/(2 s₂²)) ≤ s₂ * exp(-m₁²/(2 s₁²))`. -/
theorem ex_ylp_caseB_foldedNormal_general {m₁ s₁ m₂ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hsign : HasTwoSignChangesNonposTail
      (fun x ↦ (foldedNormalDensityNNReal m₁ s₁ x : ℝ) /
        (foldedNormalDensityNNReal m₂ s₂ x : ℝ) - 1) (Set.Ici 0))
    (hzero_nhds :
      (foldedNormalDensityNNReal m₁ s₁ 0 : ℝ) / (foldedNormalDensityNNReal m₂ s₂ 0 : ℝ) - 1 = 0 →
        ∃ δ₁ > 0, ∀ z ∈ Set.Ici (0 : ℝ), 0 < z → z < 0 + δ₁ →
          0 < (foldedNormalDensityNNReal m₁ s₁ z : ℝ) /
            (foldedNormalDensityNNReal m₂ s₂ z : ℝ) - 1) :
    StochLe (TauCeti.Probability.foldedNormalMeasure m₁ s₁)
      (TauCeti.Probability.foldedNormalMeasure m₂ s₂) ↔
      s₁ * Real.exp (-m₂ ^ 2 / (2 * s₂ ^ 2)) ≤ s₂ * Real.exp (-m₁ ^ 2 / (2 * s₁ ^ 2)) := by
  let fP := foldedNormalDensityNNReal m₁ s₁
  let fQ := foldedNormalDensityNNReal m₂ s₂
  have hP_eq : (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure m₁ s₁ :=
    withDensity_foldedNormalDensityNNReal_eq hs₁
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure m₂ s₂ :=
    withDensity_foldedNormalDensityNNReal_eq hs₂
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure m₁ hs₁
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure m₂ hs₂
  have hcont : ContinuousWithinAt (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1) (Set.Ici 0) 0 := by
    have hcont_rhs :
        Continuous (fun x : ℝ ↦
          (s₂ / s₁) *
            Real.exp (-(x ^ 2 + m₁ ^ 2) / (2 * s₁ ^ 2) + (x ^ 2 + m₂ ^ 2) / (2 * s₂ ^ 2)) *
            (Real.cosh (m₁ * x / s₁ ^ 2) / Real.cosh (m₂ * x / s₂ ^ 2)) - 1) := by
      refine Continuous.sub (Continuous.mul ?_ ?_) continuous_const
      · fun_prop
      · exact (Real.continuous_cosh.comp (by fun_prop)).div
          (Real.continuous_cosh.comp (by fun_prop)) fun x ↦ (Real.cosh_pos _).ne'
    refine hcont_rhs.continuousWithinAt.congr ?_ ?_
    · intro x hx
      rw [foldedNormal_ratio_eq hs₁ hs₂ hx]
    · rw [foldedNormal_ratio_eq hs₁ hs₂ le_rfl]
  obtain ⟨hsto, _⟩ := prop_ylp_kernel_real (J := Set.Ici 0)
    (measurable_foldedNormalDensityNNReal m₁ s₁) (measurable_foldedNormalDensityNNReal m₂ s₂)
    (fun x hx ↦ ⟨foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx,
      foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx⟩)
    (fun x hx ↦ ⟨foldedNormalDensityNNReal_pos hs₁ hx, foldedNormalDensityNNReal_pos hs₂ hx⟩)
    (x₀ := 0) le_rfl (fun _ hx ↦ hx) zero_lt_one (fun _ hx ↦ hx.1.le)
    hcont hsign hzero_nhds
  rw [hP_eq, hQ_eq, densityRatio_of_pos (foldedNormalDensityNNReal_pos hs₂ le_rfl),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity),
    foldedNormal_ratio_zero hs₁ hs₂] at hsto
  exact hsto.trans (one_le_div (by positivity))

private lemma caseB_witness_ratio_eq {x : ℝ} (hx : 0 ≤ x) :
    (foldedNormalDensityNNReal (1 / 2) (1 / 2) x : ℝ) /
        (foldedNormalDensityNNReal 0 1 x : ℝ) =
      2 * Real.exp (-1 / 2 - 3 / 2 * x ^ 2) * Real.cosh (2 * x) := by
  rw [foldedNormal_ratio_eq (by norm_num) zero_lt_one hx]
  have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have h2 :
      -(x ^ 2 + (1 / 2 : ℝ) ^ 2) / (2 * (1 / 2) ^ 2) + (x ^ 2 + 0 ^ 2) / (2 * 1 ^ 2) =
        -1 / 2 - 3 / 2 * x ^ 2 := by ring
  have h3 : (1 / 2 : ℝ) * x / (1 / 2) ^ 2 = 2 * x := by ring
  have h4 : (0 : ℝ) * x / 1 ^ 2 = 0 := by ring
  rw [h1, h2, h3, h4, Real.cosh_zero, div_one]

private lemma caseB_witness_log_deriv {x : ℝ} :
    HasDerivAt (fun t : ℝ ↦ Real.log 2 - 1 / 2 - 3 / 2 * t ^ 2 + Real.log (Real.cosh (2 * t)))
      (-3 * x + 2 * Real.sinh (2 * x) / Real.cosh (2 * x)) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 3 / 2 * t ^ 2) (3 * x) x := by
    simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * t)) (Real.sinh (2 * x) * 2) x :=
    HasDerivAt.comp x (Real.hasDerivAt_cosh (2 * x)) (hasDerivAt_const_mul (2 : ℝ))
  have hd3 := hd2.log (Real.cosh_pos _).ne'
  exact (((hasDerivAt_const x (Real.log 2 - 1 / 2)).sub hd1).add hd3).congr_deriv (by ring)

private lemma cosh_ge_one_add_sq_half (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2))
      (Real.sinh t - t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) t t := by
      simpa using (((hasDerivAt_pow 2 t).div_const 2).const_add (1 : ℝ)).congr_deriv (by ring)
    exact (Real.hasDerivAt_cosh t).sub hsq
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hmono1 : MonotoneOn (fun s : ℝ ↦ Real.sinh s - s) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hd2 t).deriv]; linarith [Real.one_le_cosh t])
  have hmono2 : MonotoneOn (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cosh.sub (by fun_prop)).continuousOn
      (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hd1 t).deriv]
        have h0 : (fun s : ℝ ↦ Real.sinh s - s) 0 = 0 := by simp
        have hle := hmono1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)
          (Set.mem_Ioi.mp ht).le
        linarith)
  have heven : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t := fun t ht ↦ by
    have h0 : (fun s : ℝ ↦ Real.cosh s - (1 + s ^ 2 / 2)) 0 = 0 := by simp
    have hle := hmono2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    linarith
  rcases le_total 0 u with hu | hu
  · exact heven u hu
  · have hneg := heven (-u) (neg_nonneg.mpr hu)
    rw [Real.cosh_neg, neg_sq] at hneg
    exact hneg

private lemma cosh_monoOn_Ici : MonotoneOn Real.cosh (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
    (fun t _ ↦ (Real.hasDerivAt_cosh t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(Real.hasDerivAt_cosh t).deriv]
      exact (Real.sinh_pos_iff.mpr ht).le)

private lemma exp_le_inv_of_one_sub_le {t : ℝ} (ht : t < 1) :
    Real.exp t ≤ (1 - t)⁻¹ := by
  have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hinv : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [hinv]
  exact (inv_le_inv₀ (Real.exp_pos (-t)) (sub_pos.mpr ht)).mpr hneg

/-- **Folded-normal non-log-concave witness (`N(1/2, (1/2)²)` versus `N(0, 1)`)**: relative
log-concavity `P ≤_lc Q` fails (`log ℓ` is non-concave near `0`), while `φ = ℓ - 1` has a single
sign change `+` then `-` on `[0, ∞)` with `ℓ(0) = 2 exp(-1/2) > 1`, yielding `P ≤_st Q` and
`P ≤_hr Q`. -/
theorem ex_ylp_caseB_foldedNormal_witness :
    ¬ RelativeLogConcaveRealLe
        (foldedNormalDensityNNReal (1 / 2) (1 / 2))
        (foldedNormalDensityNNReal 0 1) (Set.Ici 0) ∧
      StochLe (TauCeti.Probability.foldedNormalMeasure (1 / 2) (1 / 2))
        (TauCeti.Probability.foldedNormalMeasure 0 1) ∧
      HazardRateOrderLe (TauCeti.Probability.foldedNormalMeasure (1 / 2) (1 / 2))
        (TauCeti.Probability.foldedNormalMeasure 0 1) := by
  let fP := foldedNormalDensityNNReal (1 / 2) (1 / 2)
  let fQ := foldedNormalDensityNNReal 0 1
  have hP_eq : (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure (1 / 2) (1 / 2) :=
    withDensity_foldedNormalDensityNNReal_eq (by norm_num)
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) =
      TauCeti.Probability.foldedNormalMeasure 0 1 :=
    withDensity_foldedNormalDensityNNReal_eq zero_lt_one
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure (1 / 2) (by norm_num)
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 zero_lt_one
  have hnot_lc : ¬ RelativeLogConcaveRealLe fP fQ (Set.Ici 0) := by
    intro hlc
    have hmid := hlc.2.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (show (1 / 4 : ℝ) ∈ Set.Ici 0 from by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h18 : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 / 4 : ℝ) = 1 / 8 := by
      simp only [smul_eq_mul]
      norm_num
    rw [h18] at hmid
    simp only [smul_eq_mul] at hmid
    have hlog_eq : ∀ x : ℝ, 0 ≤ x →
        Real.log ((fP x : ℝ) / (fQ x : ℝ)) =
          Real.log 2 - 1 / 2 - 3 / 2 * x ^ 2 + Real.log (Real.cosh (2 * x)) := fun x hx ↦ by
      rw [caseB_witness_ratio_eq hx,
        Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
        Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_eq 0 le_rfl, hlog_eq (1 / 4) (by norm_num), hlog_eq (1 / 8) (by norm_num)] at hmid
    have h2_14 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    have h2_18 : (2 : ℝ) * (1 / 8) = 1 / 4 := by norm_num
    rw [h2_14, h2_18] at hmid
    simp only [mul_zero, Real.cosh_zero, Real.log_one, add_zero] at hmid
    have hcosh_12 : Real.cosh (1 / 2) = 2 * Real.cosh (1 / 4) ^ 2 - 1 := by
      have h := Real.cosh_two_mul (1 / 4 : ℝ)
      have hsq := Real.cosh_sq_sub_sinh_sq (1 / 4 : ℝ)
      have h2 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
      rw [h2] at h
      linarith
    have hcosh_14_le : Real.cosh (1 / 4) ≤ 7 / 6 := by
      rw [Real.cosh_eq]
      have hneg_le1 : Real.exp (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have hpos_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
        (exp_le_inv_of_one_sub_le (by norm_num : (1 / 4 : ℝ) < 1)).trans (by norm_num)
      linarith
    have hexp_364 : Real.exp (3 / 64 : ℝ) ≤ 64 / 61 :=
      (exp_le_inv_of_one_sub_le (by norm_num : (3 / 64 : ℝ) < 1)).trans (by norm_num)
    have hcosh_14_lb : 33 / 32 ≤ Real.cosh (1 / 4) := by
      have h := cosh_ge_one_add_sq_half (1 / 4 : ℝ)
      linarith
    have hc_sq : (33 / 32 : ℝ) ^ 2 ≤ Real.cosh (1 / 4) ^ 2 := by nlinarith
    have hratio_lt : Real.exp (3 / 64 : ℝ) * Real.cosh (1 / 4) ^ 2 < Real.cosh (1 / 2) := by
      have h1 : Real.exp (3 / 64 : ℝ) * Real.cosh (1 / 4) ^ 2 ≤
          64 / 61 * Real.cosh (1 / 4) ^ 2 :=
        mul_le_mul_of_nonneg_right hexp_364 (sq_nonneg _)
      have h2 : (64 / 61 : ℝ) * Real.cosh (1 / 4) ^ 2 < 2 * Real.cosh (1 / 4) ^ 2 - 1 := by
        linarith
      linarith [hcosh_12]
    have hlog_ineq :
        3 / 64 + 2 * Real.log (Real.cosh (1 / 4)) < Real.log (Real.cosh (1 / 2)) := by
      have hlt := Real.log_lt_log (mul_pos (Real.exp_pos _) (sq_pos_of_pos (Real.cosh_pos _)))
        hratio_lt
      rw [Real.log_mul (Real.exp_pos _).ne' (sq_pos_of_pos (Real.cosh_pos _)).ne',
        Real.log_exp, Real.log_pow] at hlt
      norm_num at hlt
      linarith
    linarith
  let g : ℝ → ℝ := fun x ↦ Real.log 2 - 1 / 2 - 3 / 2 * x ^ 2 + Real.log (Real.cosh (2 * x))
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
        fun x ↦ (Real.cosh_pos _).ne')
  have hg_zero : 0 < g 0 := by
    dsimp only [g]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.cosh_zero, Real.log_one, add_zero]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log two_pos]
      have hlt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hg_pos_left : ∀ x : ℝ, 0 ≤ x → x ≤ 2 / 3 → 0 < g x := by
    intro x hx0 hx23
    by_cases hx12 : x ≤ 1 / 2
    · have h1_sub : 0 < 1 - 3 / 2 * x ^ 2 := by nlinarith
      have hexp_quad : Real.exp (3 / 2 * x ^ 2) ≤ (1 - 3 / 2 * x ^ 2)⁻¹ :=
        exp_le_inv_of_one_sub_le (by nlinarith)
      have hexp_half : Real.exp (1 / 2 : ℝ) < 165 / 100 := by
        have hlt : Real.exp 1 < (165 / 100 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hcosh_lb : 1 + 2 * x ^ 2 ≤ Real.cosh (2 * x) := by
        have h := cosh_ge_one_add_sq_half (2 * x)
        linarith
      have hexp_lt : Real.exp (1 / 2 + 3 / 2 * x ^ 2) < 2 * Real.cosh (2 * x) := by
        rw [Real.exp_add]
        have hmul_le : Real.exp (1 / 2 : ℝ) * Real.exp (3 / 2 * x ^ 2) <
            (165 / 100 : ℝ) * (1 - 3 / 2 * x ^ 2)⁻¹ :=
          mul_lt_mul_of_nonneg_of_pos hexp_half hexp_quad (Real.exp_pos _).le
            (inv_pos.mpr h1_sub)
        have hpoly : (165 / 100 : ℝ) < 2 * (1 + 2 * x ^ 2) * (1 - 3 / 2 * x ^ 2) := by
          have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
          nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
        have hdiv_lt : (165 / 100 : ℝ) * (1 - 3 / 2 * x ^ 2)⁻¹ < 2 * (1 + 2 * x ^ 2) := by
          rw [← div_eq_mul_inv, div_lt_iff₀ h1_sub]
          exact hpoly
        linarith
      have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp, Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] at hlog_lt
      dsimp only [g]
      linarith
    · push Not at hx12
      by_cases hx35 : x ≤ 3 / 5
      · have hexp_lt : Real.exp (1 / 2 + 3 / 2 * x ^ 2) < 2 * Real.cosh (2 * x) := by
          have harg : 1 / 2 + 3 / 2 * x ^ 2 ≤ 1 + 1 / 25 := by nlinarith
          have hexp1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have hexp_sm : Real.exp (1 / 25 : ℝ) ≤ 25 / 24 :=
            (exp_le_inv_of_one_sub_le (by norm_num : (1 / 25 : ℝ) < 1)).trans (by norm_num)
          have hexp_ub : Real.exp (1 / 2 + 3 / 2 * x ^ 2) < (272 / 100) * (25 / 24) := by
            calc Real.exp (1 / 2 + 3 / 2 * x ^ 2) ≤ Real.exp (1 + 1 / 25) :=
                  Real.exp_le_exp.mpr harg
              _ = Real.exp 1 * Real.exp (1 / 25) := Real.exp_add _ _
              _ < (272 / 100) * (25 / 24) :=
                  mul_lt_mul_of_nonneg_of_pos hexp1 hexp_sm (Real.exp_pos _).le (by norm_num)
          have hcosh1 : 307 / 100 < 2 * Real.cosh 1 := by
            rw [Real.cosh_eq]
            have he1 : 271 / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he_inv : 100 / 272 ≤ Real.exp (-1 : ℝ) := by
              rw [Real.exp_neg]
              have h1 := (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp1.le
              linarith
            linarith
          have hcosh_le : Real.cosh 1 ≤ Real.cosh (2 * x) :=
            cosh_monoOn_Ici (a := 1) (b := 2 * x)
              (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) (by linarith)
          linarith
        have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rw [Real.log_exp, Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] at hlog_lt
        dsimp only [g]
        linarith
      · push Not at hx35
        have hexp_lt : Real.exp (1 / 2 + 3 / 2 * x ^ 2) < 2 * Real.cosh (2 * x) := by
          have harg : 1 / 2 + 3 / 2 * x ^ 2 ≤ 1 + 1 / 6 := by nlinarith
          have hexp1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have hexp_sm : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 :=
            (exp_le_inv_of_one_sub_le (by norm_num : (1 / 6 : ℝ) < 1)).trans (by norm_num)
          have hexp_ub : Real.exp (1 / 2 + 3 / 2 * x ^ 2) < (272 / 100) * (6 / 5) := by
            calc Real.exp (1 / 2 + 3 / 2 * x ^ 2) ≤ Real.exp (1 + 1 / 6) :=
                  Real.exp_le_exp.mpr harg
              _ = Real.exp 1 * Real.exp (1 / 6) := Real.exp_add _ _
              _ < (272 / 100) * (6 / 5) :=
                  mul_lt_mul_of_nonneg_of_pos hexp1 hexp_sm (Real.exp_pos _).le (by norm_num)
          have hcosh65 : 34 / 10 < 2 * Real.cosh (6 / 5) := by
            rw [Real.cosh_eq]
            have he1 : 271 / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he15 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
              linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
            have he65 : (271 / 100) * (6 / 5) < Real.exp (6 / 5) := by
              have hsplit : (6 / 5 : ℝ) = 1 + 1 / 5 := by norm_num
              rw [hsplit, Real.exp_add]
              nlinarith
            have he65_neg : 1 / 4 ≤ Real.exp (-(6 / 5 : ℝ)) := by
              rw [Real.exp_neg]
              have hexp65_lt : Real.exp (6 / 5 : ℝ) ≤ 4 := by
                have hsplit : (6 / 5 : ℝ) = 1 + 1 / 5 := by norm_num
                have h15_le : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 :=
                  (exp_le_inv_of_one_sub_le (by norm_num : (1 / 5 : ℝ) < 1)).trans (by norm_num)
                rw [hsplit, Real.exp_add]
                nlinarith
              have h1 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp65_lt
              norm_num at h1
              exact h1
            linarith
          have hcosh_le : Real.cosh (6 / 5) ≤ Real.cosh (2 * x) :=
            cosh_monoOn_Ici (a := 6 / 5) (b := 2 * x)
              (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
          linarith
        have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rw [Real.log_exp, Real.log_mul two_ne_zero (Real.cosh_pos _).ne'] at hlog_lt
        dsimp only [g]
        linarith
  have hg_anti_right : StrictAntiOn g (Set.Ici (2 / 3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (2 / 3)) hg_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_gt : 2 / 3 < x := hx
    rw [caseB_witness_log_deriv.deriv]
    have hcosh_pos : 0 < Real.cosh (2 * x) := Real.cosh_pos _
    have hsinh_lt_cosh : Real.sinh (2 * x) < Real.cosh (2 * x) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(2 * x))]
    have hsinh_lt : 2 * Real.sinh (2 * x) < 3 * x * Real.cosh (2 * x) := by
      nlinarith
    have hdiv_lt : 2 * Real.sinh (2 * x) / Real.cosh (2 * x) < 3 * x := by
      rw [div_lt_iff₀ hcosh_pos]
      linarith
    linarith
  have hg_lim : Tendsto g atTop atBot := by
    have hcosh_bound : ∀ x : ℝ, 0 ≤ x → Real.cosh (2 * x) ≤ Real.exp (2 * x) := fun x hx ↦ by
      rw [Real.cosh_eq]
      have hneg_le : Real.exp (-(2 * x)) ≤ Real.exp (2 * x) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    refine tendsto_atBot.mpr fun b ↦ ?_
    refine eventually_atTop.mpr ⟨max 2 (|b| + 2), fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxb : |b| + 2 ≤ x := (le_max_right _ _).trans hx
    have hnegb : -|b| ≤ b := by linarith [neg_le_abs b]
    have hx0 : 0 ≤ x := by linarith
    have hsq : 3 * x ≤ 3 / 2 * x ^ 2 := by nlinarith
    dsimp only [g]
    have hlog_le : Real.log (Real.cosh (2 * x)) ≤ 2 * x :=
      (Real.log_le_log (Real.cosh_pos _) (hcosh_bound x hx0)).trans_eq (Real.log_exp _)
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [← Real.exp_le_exp, Real.exp_log two_pos]
      linarith [Real.exp_one_gt_d9]
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hg_lim.eventually (eventually_lt_atBot 0))
  set R := max M 1
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_right M 1)
  have hR : g R < 0 := hM R (le_max_left M 1)
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hR0
    (hg_cont.continuousOn.mono Set.Icc_subset_Ici_self) ⟨hR.le, hg_zero.le⟩
  have hr_gt_23 : 2 / 3 < r := by
    by_contra hle
    push Not at hle
    linarith [hg_pos_left r hr_mem.1 hle]
  have hr_nonneg : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 2 / 3).trans hr_gt_23.le
  have hφ_iff : ∀ x : ℝ, 0 ≤ x →
      (0 ≤ (fP x : ℝ) / (fQ x : ℝ) - 1 ↔ 0 ≤ g x) := fun x hx ↦ by
    have hpos_rat : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos (by norm_num) hx))
        (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one hx))
    have hlog : Real.log ((fP x : ℝ) / (fQ x : ℝ)) = g x := by
      rw [caseB_witness_ratio_eq hx,
        Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
        Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [g]
      ring
    rw [← hlog, Real.log_nonneg_iff hpos_rat]
    constructor <;> intro h <;> linarith
  have hsign : HasTwoSignChangesNonposTail
      (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1) (Set.Ici 0) := by
    refine ⟨0, r, hr_nonneg,
      fun x hx hlt ↦ False.elim (not_lt_of_ge hx hlt),
      fun x hx _ hxr ↦ (hφ_iff x hx).mpr ?_,
      fun x hx hrx ↦ ?_⟩
    · by_cases hx23 : x ≤ 2 / 3
      · exact (hg_pos_left x hx hx23).le
      · push Not at hx23
        exact (hr_eq ▸ hg_anti_right hx23.le hr_gt_23.le hxr).le
    · by_contra hpos_φ
      push Not at hpos_φ
      have hgx := (hφ_iff x hx).mp hpos_φ.le
      linarith [hg_anti_right hr_gt_23.le (hr_gt_23.le.trans hrx.le) hrx]
  have hcont : ContinuousWithinAt (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1) (Set.Ici 0) 0 := by
    have hcont_rhs :
        Continuous (fun x : ℝ ↦
          2 * Real.exp (-1 / 2 - 3 / 2 * x ^ 2) * Real.cosh (2 * x) - 1) :=
      ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).sub continuous_const
    refine hcont_rhs.continuousWithinAt.congr ?_ ?_
    · intro x hx
      rw [caseB_witness_ratio_eq hx]
    · rw [caseB_witness_ratio_eq le_rfl]
  have h1 : 1 ≤ densityRatio fP fQ 0 := by
    rw [densityRatio_of_pos (foldedNormalDensityNNReal_pos zero_lt_one le_rfl),
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have h0 := (hφ_iff 0 le_rfl).mpr hg_zero.le
    linarith
  have hanti_tail : AntitoneOn (densityRatio fP fQ)
      {x ∈ Set.Ici (0 : ℝ) | (fP x : ℝ) / (fQ x : ℝ) - 1 ≤ 0} := by
    intro x hx y hy hxy
    rw [densityRatio_of_pos (foldedNormalDensityNNReal_pos zero_lt_one hy.1),
      densityRatio_of_pos (foldedNormalDensityNNReal_pos zero_lt_one hx.1),
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hpos_x : 0 < (fP x : ℝ) / (fQ x : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos (by norm_num) hx.1))
          (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one hx.1))
      have hpos_y : 0 < (fP y : ℝ) / (fQ y : ℝ) :=
        div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos (by norm_num) hy.1))
          (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one hy.1))
      have hx_ge_r : r ≤ x := by
        by_contra hx_lt_r
        push Not at hx_lt_r
        have hgx_pos : 0 < g x := by
          by_cases hx23 : x ≤ 2 / 3
          · exact hg_pos_left x hx.1 hx23
          · push Not at hx23
            exact hr_eq ▸ hg_anti_right hx23.le hr_gt_23.le hx_lt_r
        have hlogx : Real.log ((fP x : ℝ) / (fQ x : ℝ)) = g x := by
          rw [caseB_witness_ratio_eq hx.1,
            Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
            Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
          dsimp only [g]
          ring
        have hgt1 : 1 < (fP x : ℝ) / (fQ x : ℝ) := (Real.log_pos_iff hpos_x.le).mp (hlogx ▸ hgx_pos)
        linarith [hx.2]
      have hx_ge_23 : 2 / 3 ≤ x := hr_gt_23.le.trans hx_ge_r
      have hy_ge_23 : 2 / 3 ≤ y := hx_ge_23.trans hxy
      rw [← Real.log_le_log_iff hpos_y hpos_x]
      have hlx : Real.log ((fP x : ℝ) / (fQ x : ℝ)) = g x := by
        rw [caseB_witness_ratio_eq hx.1,
          Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
          Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        dsimp only [g]
        ring
      have hly : Real.log ((fP y : ℝ) / (fQ y : ℝ)) = g y := by
        rw [caseB_witness_ratio_eq hy.1,
          Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
          Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        dsimp only [g]
        ring
      rw [hlx, hly]
      exact (hg_anti_right hx_ge_23 hy_ge_23 hlt).le
  obtain ⟨hsto, hhr⟩ := prop_ylp_kernel_real (J := Set.Ici 0)
    (measurable_foldedNormalDensityNNReal (1 / 2) (1 / 2))
    (measurable_foldedNormalDensityNNReal 0 1)
    (fun x hx ↦ ⟨foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx,
      foldedNormalDensityNNReal_eq_zero_of_not_nonneg hx⟩)
    (fun x hx ↦ ⟨foldedNormalDensityNNReal_pos (by norm_num) hx,
      foldedNormalDensityNNReal_pos zero_lt_one hx⟩)
    (x₀ := 0) le_rfl (fun _ hx ↦ hx) zero_lt_one (fun _ hx ↦ hx.1.le)
    hcont hsign (fun h0 ↦ False.elim (by
      have hgt0 : 0 < (fP 0 : ℝ) / (fQ 0 : ℝ) - 1 := by
        have hpos_rat : 0 < (fP 0 : ℝ) / (fQ 0 : ℝ) :=
          div_pos (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos (by norm_num) le_rfl))
            (NNReal.coe_pos.mpr (foldedNormalDensityNNReal_pos zero_lt_one le_rfl))
        have hlog_pos : 0 < Real.log ((fP 0 : ℝ) / (fQ 0 : ℝ)) := by
          rw [caseB_witness_ratio_eq le_rfl,
            Real.log_mul (mul_ne_zero two_ne_zero (Real.exp_pos _).ne') (Real.cosh_pos _).ne',
            Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
          have : g 0 = Real.log 2 - 1 / 2 - 3 / 2 * 0 ^ 2 + Real.log (Real.cosh (2 * 0)) := rfl
          linarith [hg_zero]
        have h1_lt : 1 < (fP 0 : ℝ) / (fQ 0 : ℝ) := (Real.log_pos_iff hpos_rat.le).mp hlog_pos
        linarith
      dsimp only [fP, fQ] at hgt0
      linarith))
  rw [hP_eq, hQ_eq] at hsto hhr
  exact ⟨hnot_lc, hsto.mpr h1, (hhr hanti_tail).mpr h1⟩

end CaseB

/-! ### Case (C): Piecewise-Exponential Density with Flat Middle Interval vs `Exp(1)` -/

section CaseC

/-- Normalization constant `c > 0` for the piecewise bump-and-tail-shift density on `[0, ∞)`:
`c = ((1 - 1/μ) * exp(-a₃)) / ∫_{a₁}^{a₂} (x - a₁)(a₂ - x) exp(-x) dx`. -/
noncomputable def caseCNormConst (a₁ a₂ a₃ μ : ℝ) : ℝ :=
  ((1 - 1 / μ) * Real.exp (-a₃)) /
    ∫ x in a₁..a₂, (x - a₁) * (a₂ - x) * Real.exp (-x)

lemma caseCNormConst_pos {a₁ a₂ a₃ μ : ℝ} (ha₁₂ : a₁ < a₂) (hμ : 1 < μ) :
    0 < caseCNormConst a₁ a₂ a₃ μ := by
  unfold caseCNormConst
  have hnum : 0 < (1 - 1 / μ) * Real.exp (-a₃) := by
    have : 1 / μ < 1 := (div_lt_one (zero_lt_one.trans hμ)).mpr hμ
    exact mul_pos (sub_pos.mpr this) (Real.exp_pos _)
  have hden : 0 < ∫ x in a₁..a₂, (x - a₁) * (a₂ - x) * Real.exp (-x) := by
    rw [intervalIntegral.integral_of_le ha₁₂.le]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a₁ a₂)]
        fun x : ℝ ↦ (x - a₁) * (a₂ - x) * Real.exp (-x) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun x hx ↦ by
        have h1 : 0 ≤ x - a₁ := sub_nonneg.mpr hx.1.le
        have h2 : 0 ≤ a₂ - x := sub_nonneg.mpr hx.2
        have h3 := Real.exp_pos (-x)
        positivity
    have hsupp : Function.support (fun x : ℝ ↦ (x - a₁) * (a₂ - x) * Real.exp (-x)) ∩
        Set.Ioc a₁ a₂ = Set.Ioo a₁ a₂ := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, ne_eq, mul_eq_zero, not_or, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩
        exact ⟨h3, lt_of_le_of_ne h4 (sub_ne_zero.mp h2).symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨sub_ne_zero.mpr h1.ne', sub_ne_zero.mpr h2.ne'⟩, (Real.exp_pos _).ne'⟩, h1, h2.le⟩
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg
      (by fun_prop : Continuous fun x : ℝ ↦ (x - a₁) * (a₂ - x) * Real.exp (-x)).integrableOn_Ioc,
      hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha₁₂)
  exact div_pos hnum hden

/-- Piecewise density `f_P` on `[0, ∞)` agreeing with `exp(-x)` on `[0, a₁] ∪ [a₂, a₃]`,
having a quadratic bump on `(a₁, a₂]`, and having a lighter `exp(-μ x)` tail on `(a₃, ∞)`. -/
noncomputable def caseCDensityNNReal (a₁ a₂ a₃ μ x : ℝ) : ℝ≥0 :=
  if x < 0 then 0
  else if x ≤ a₁ then Real.toNNReal (Real.exp (-x))
  else if x ≤ a₂ then
    Real.toNNReal ((1 + caseCNormConst a₁ a₂ a₃ μ * (x - a₁) * (a₂ - x)) * Real.exp (-x))
  else if x ≤ a₃ then Real.toNNReal (Real.exp (-x))
  else Real.toNNReal (Real.exp ((μ - 1) * a₃) * Real.exp (-(μ * x)))

lemma measurable_caseCDensityNNReal (a₁ a₂ a₃ μ : ℝ) :
    Measurable (caseCDensityNNReal a₁ a₂ a₃ μ) := by
  unfold caseCDensityNNReal
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iic (measurable_id.neg.exp.real_toNNReal) ?_
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · refine Measurable.real_toNNReal ?_
    fun_prop
  · refine Measurable.ite measurableSet_Iic (measurable_id.neg.exp.real_toNNReal) ?_
    refine Measurable.real_toNNReal ?_
    fun_prop

lemma caseCDensityNNReal_eq_zero_of_neg {a₁ a₂ a₃ μ x : ℝ} (hx : x < 0) :
    caseCDensityNNReal a₁ a₂ a₃ μ x = 0 :=
  ite_eq_left hx

lemma caseCDensityNNReal_pos {a₁ a₂ a₃ μ x : ℝ}
    (ha₁₂ : a₁ < a₂) (hμ : 1 < μ) (hx : 0 ≤ x) :
    0 < caseCDensityNNReal a₁ a₂ a₃ μ x := by
  have hc : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
  unfold caseCDensityNNReal
  rw [ite_eq_right (not_lt.mpr hx)]
  split_ifs with h1 h2 h3
  · exact Real.toNNReal_pos.mpr (Real.exp_pos _)
  · refine Real.toNNReal_pos.mpr ?_
    have hgt : a₁ < x := lt_of_not_ge h1
    have hsub1 : 0 < x - a₁ := sub_pos.mpr hgt
    have hsub2 : 0 ≤ a₂ - x := sub_nonneg.mpr h2
    have hexp := Real.exp_pos (-x)
    nlinarith [mul_nonneg (mul_nonneg hc.le hsub1.le) hsub2]
  · exact Real.toNNReal_pos.mpr (Real.exp_pos _)
  · exact Real.toNNReal_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))

lemma isProbabilityMeasure_caseCDensityNNReal {a₁ a₂ a₃ μ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (hμ : 1 < μ) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ≥0∞)) := by
  let c := caseCNormConst a₁ a₂ a₃ μ
  have hc : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
  let bump : ℝ → ℝ :=
    (Set.Ioc a₁ a₂).indicator fun x ↦ c * (x - a₁) * (a₂ - x) * Real.exp (-x)
  let tailDiff : ℝ → ℝ :=
    (Set.Ioi a₃).indicator fun x ↦ Real.exp (-x) - Real.exp ((μ - 1) * a₃) * Real.exp (-(μ * x))
  have hpointwise : ∀ x : ℝ,
      (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ) =
        (expDensityNNReal 1 x : ℝ) + bump x - tailDiff x := by
    intro x
    by_cases hx0 : x < 0
    · dsimp only [bump, tailDiff]
      simp only [caseCDensityNNReal, ite_eq_left hx0, NNReal.coe_zero,
        expDensityNNReal_eq_zero_of_not_nonneg (not_le.mpr hx0),
        Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc a₁ a₂) ↦ by linarith [h.1]),
        Set.indicator_of_notMem (fun (h : x ∈ Set.Ioi a₃) ↦ by linarith [Set.mem_Ioi.mp h])]
      ring
    · push Not at hx0
      rw [expDensityNNReal_coe_of_nonneg zero_lt_one hx0, one_mul, one_mul]
      unfold caseCDensityNNReal
      rw [ite_eq_right (not_lt.mpr hx0)]
      by_cases hx1 : x ≤ a₁
      · rw [ite_eq_left hx1, Real.coe_toNNReal _ (Real.exp_pos _).le]
        dsimp only [bump, tailDiff]
        simp only [Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc a₁ a₂) ↦ not_lt_of_ge hx1 h.1),
          Set.indicator_of_notMem (fun (h : x ∈ Set.Ioi a₃) ↦
            not_lt_of_ge (hx1.trans (ha₁₂.trans ha₂₃).le) h)]
        ring
      · rw [ite_eq_right hx1]
        have hx1' : a₁ < x := lt_of_not_ge hx1
        by_cases hx2 : x ≤ a₂
        · rw [ite_eq_left hx2]
          have hnonneg : 0 ≤ (1 + c * (x - a₁) * (a₂ - x)) * Real.exp (-x) := by
            have := sub_pos.mpr hx1'
            have := sub_nonneg.mpr hx2
            have := Real.exp_pos (-x)
            positivity
          rw [Real.coe_toNNReal _ hnonneg]
          dsimp only [bump, tailDiff, c]
          simp only [Set.indicator_of_mem (show x ∈ Set.Ioc a₁ a₂ from ⟨hx1', hx2⟩),
            Set.indicator_of_notMem (fun (h : x ∈ Set.Ioi a₃) ↦
              not_lt_of_ge (hx2.trans ha₂₃.le) h)]
          ring
        · rw [ite_eq_right hx2]
          have hx2' : a₂ < x := lt_of_not_ge hx2
          by_cases hx3 : x ≤ a₃
          · rw [ite_eq_left hx3, Real.coe_toNNReal _ (Real.exp_pos _).le]
            dsimp only [bump, tailDiff]
            simp only [
              Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc a₁ a₂) ↦ not_le_of_gt hx2' h.2),
              Set.indicator_of_notMem (fun (h : x ∈ Set.Ioi a₃) ↦ not_lt_of_ge hx3 h)]
            ring
          · rw [ite_eq_right hx3,
              Real.coe_toNNReal _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
            have hx3' : a₃ < x := lt_of_not_ge hx3
            dsimp only [bump, tailDiff]
            simp only [
              Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc a₁ a₂) ↦ not_le_of_gt hx2' h.2),
              Set.indicator_of_mem (show x ∈ Set.Ioi a₃ from hx3')]
            ring
  have hint_exp : Integrable (fun x ↦ (expDensityNNReal 1 x : ℝ)) volume := by
    have : IsProbabilityMeasure (volume.withDensity fun x ↦ (expDensityNNReal 1 x : ℝ≥0∞)) := by
      rw [withDensity_expDensityNNReal_eq zero_lt_one]
      exact isProbabilityMeasure_expMeasure zero_lt_one
    refine ⟨(measurable_expDensityNNReal 1).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ x, (expDensityNNReal 1 x : ℝ≥0∞)) < ⊤ := by
      simpa [withDensity_apply _ MeasurableSet.univ] using
        measure_lt_top (volume.withDensity fun x ↦ (expDensityNNReal 1 x : ℝ≥0∞)) Set.univ
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (NNReal.coe_nonneg _)] using hfin
  have hint_bump : Integrable bump volume := by
    dsimp only [bump]
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      c * (x - a₁) * (a₂ - x) * Real.exp (-x)).integrableOn_Ioc
  have hint_tail1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi a₃) volume := by
    simpa using (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) a₃)
  have hint_tail2 : IntegrableOn
      (fun x : ℝ ↦ Real.exp ((μ - 1) * a₃) * Real.exp (-(μ * x))) (Set.Ioi a₃) volume := by
    have hneg : -μ < 0 := by linarith
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-μ * x)) (Set.Ioi a₃) volume :=
      integrableOn_exp_mul_Ioi hneg a₃
    have h2 : IntegrableOn
        (fun x : ℝ ↦ Real.exp ((μ - 1) * a₃) * Real.exp (-μ * x)) (Set.Ioi a₃) volume :=
      h1.const_mul (Real.exp ((μ - 1) * a₃))
    simpa [neg_mul] using h2
  have hint_tail : Integrable tailDiff volume := by
    dsimp only [tailDiff]
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact hint_tail1.sub hint_tail2
  have hint_tot : Integrable (fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ)) volume := by
    have heq : (fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ)) =
        fun x ↦ (expDensityNNReal 1 x : ℝ) + bump x - tailDiff x := funext hpointwise
    rw [heq]
    exact (hint_exp.add hint_bump).sub hint_tail
  have hval_exp : ∫ x, (expDensityNNReal 1 x : ℝ) = 1 := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hint_exp.aestronglyMeasurable]
    have h1 : (∫⁻ x, ENNReal.ofReal (expDensityNNReal 1 x : ℝ)) =
        (volume.withDensity fun x ↦ (expDensityNNReal 1 x : ℝ≥0∞)) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      simp [ENNReal.ofReal]
    rw [h1, withDensity_expDensityNNReal_eq zero_lt_one, measure_univ, ENNReal.toReal_one]
  have hval_bump : ∫ x, bump x = (1 - 1 / μ) * Real.exp (-a₃) := by
    dsimp only [bump]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha₁₂.le]
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    dsimp only [c, caseCNormConst]
    have hden_ne : (∫ x in a₁..a₂, (x - a₁) * (a₂ - x) * Real.exp (-x)) ≠ 0 := by
      have hpos : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
      unfold caseCNormConst at hpos
      exact (div_pos_iff.mp hpos).elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
    simpa [mul_assoc] using div_mul_cancel₀ _ hden_ne
  have hval_tail : ∫ x, tailDiff x = (1 - 1 / μ) * Real.exp (-a₃) := by
    dsimp only [tailDiff]
    rw [integral_indicator measurableSet_Ioi, integral_sub hint_tail1 hint_tail2,
      integral_const_mul]
    have hi1 : ∫ x in Set.Ioi a₃, Real.exp (-x) = Real.exp (-a₃) := by
      simpa using integral_exp_neg_Ioi a₃
    have hi2 : ∫ x in Set.Ioi a₃, Real.exp (-(μ * x)) = Real.exp (-μ * a₃) / μ := by
      have hneg : -μ < 0 := by linarith
      simpa [neg_mul] using integral_exp_mul_Ioi hneg a₃
    rw [hi1, hi2]
    have hexp_comb : Real.exp ((μ - 1) * a₃) * (Real.exp (-μ * a₃) / μ) =
        (1 / μ) * Real.exp (-a₃) := by
      have : Real.exp ((μ - 1) * a₃) * Real.exp (-μ * a₃) = Real.exp (-a₃) := by
        rw [← Real.exp_add]
        ring_nf
      calc Real.exp ((μ - 1) * a₃) * (Real.exp (-μ * a₃) / μ)
          = (Real.exp ((μ - 1) * a₃) * Real.exp (-μ * a₃)) / μ := by ring
        _ = Real.exp (-a₃) / μ := by rw [this]
        _ = (1 / μ) * Real.exp (-a₃) := by ring
    rw [hexp_comb]
    ring
  have htot_one : ∫ x, (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ) = 1 := by
    have heq : (fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ)) =
        fun x ↦ (expDensityNNReal 1 x : ℝ) + bump x - tailDiff x := funext hpointwise
    rw [heq,
      integral_sub (f := fun x ↦ (expDensityNNReal 1 x : ℝ) + bump x) (g := tailDiff)
        (hint_exp.add hint_bump) hint_tail,
      integral_add hint_exp hint_bump, hval_exp, hval_bump, hval_tail]
    ring
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : (∫⁻ x, (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ≥0∞)) =
      ENNReal.ofReal (∫ x, (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tot
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    simp [ENNReal.ofReal]
  rw [hlint, htot_one, ENNReal.ofReal_one]

/-- **Piecewise flat-middle and light-tail density versus `Exp(1)`**: for `0 < a₁ < a₂ < a₃`,
`1 < μ`, `Q = Exp(1)` (`expMeasure 1`), and `P` with density `caseCDensityNNReal a₁ a₂ a₃ μ`,
`ℓ ≡ 1` on `[0, a₁] ∪ [a₂, a₃]`, `ℓ > 1` on `(a₁, a₂)`, and `ℓ < 1` on `(a₃, ∞)`. Thus
`HasTwoRootsNegTail` and `P ≤_lr Q` both fail, while `P ≤_st Q` and `P ≤_hr Q` hold. -/
theorem ex_ylp_caseC_flat_middle_exp {a₁ a₂ a₃ μ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (hμ : 1 < μ) :
    ¬ HasTwoRootsNegTail
        (densityRatio (caseCDensityNNReal a₁ a₂ a₃ μ) (expDensityNNReal 1)) (Set.Ici 0) ∧
      ¬ LikelihoodRatioOrderLe (caseCDensityNNReal a₁ a₂ a₃ μ) (expDensityNNReal 1) ∧
      StochLe
        (volume.withDensity fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ≥0∞))
        (expMeasure 1) ∧
      HazardRateOrderLe
        (volume.withDensity fun x ↦ (caseCDensityNNReal a₁ a₂ a₃ μ x : ℝ≥0∞))
        (expMeasure 1) := by
  let fP := caseCDensityNNReal a₁ a₂ a₃ μ
  let fQ := expDensityNNReal 1
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) = expMeasure 1 :=
    withDensity_expDensityNNReal_eq zero_lt_one
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) :=
    isProbabilityMeasure_caseCDensityNNReal ha₁ ha₁₂ ha₂₃ hμ
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact isProbabilityMeasure_expMeasure zero_lt_one
  have hratio_le_a₁ : ∀ x : ℝ, 0 ≤ x → x ≤ a₁ → (fP x : ℝ) / (fQ x : ℝ) = 1 := fun x hx0 hx1 ↦ by
    rw [expDensityNNReal_coe_of_nonneg zero_lt_one hx0, one_mul]
    dsimp only [fP, caseCDensityNNReal]
    rw [ite_eq_right (not_lt.mpr hx0), ite_eq_left hx1,
      Real.coe_toNNReal _ (Real.exp_pos _).le, one_mul]
    exact div_self (Real.exp_pos _).ne'
  have hratio_a₁₂ : ∀ x : ℝ, a₁ < x → x ≤ a₂ →
      (fP x : ℝ) / (fQ x : ℝ) = 1 + caseCNormConst a₁ a₂ a₃ μ * (x - a₁) * (a₂ - x) :=
    fun x hx1 hx2 ↦ by
      have hx0 : 0 ≤ x := ha₁.le.trans hx1.le
      rw [expDensityNNReal_coe_of_nonneg zero_lt_one hx0, one_mul]
      dsimp only [fP, caseCDensityNNReal]
      rw [ite_eq_right (not_lt.mpr hx0), ite_eq_right (not_le.mpr hx1), ite_eq_left hx2]
      have hc : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
      have hnonneg : 0 ≤ (1 + caseCNormConst a₁ a₂ a₃ μ * (x - a₁) * (a₂ - x)) * Real.exp (-x) := by
        have := sub_pos.mpr hx1
        have := sub_nonneg.mpr hx2
        have := Real.exp_pos (-x)
        positivity
      rw [Real.coe_toNNReal _ hnonneg, one_mul]
      exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'
  have hratio_a₂₃ : ∀ x : ℝ, a₂ < x → x ≤ a₃ → (fP x : ℝ) / (fQ x : ℝ) = 1 := fun x hx2 hx3 ↦ by
    have hx0 : 0 ≤ x := (ha₁.trans ha₁₂).le.trans hx2.le
    rw [expDensityNNReal_coe_of_nonneg zero_lt_one hx0, one_mul]
    dsimp only [fP, caseCDensityNNReal]
    rw [ite_eq_right (not_lt.mpr hx0), ite_eq_right (not_le.mpr (ha₁₂.trans hx2)),
      ite_eq_right (not_le.mpr hx2), ite_eq_left hx3,
      Real.coe_toNNReal _ (Real.exp_pos _).le, one_mul]
    exact div_self (Real.exp_pos _).ne'
  have hratio_gt_a₃ : ∀ x : ℝ, a₃ < x →
      (fP x : ℝ) / (fQ x : ℝ) = Real.exp ((1 - μ) * (x - a₃)) := fun x hx3 ↦ by
    have hx0 : 0 ≤ x := (ha₁.trans (ha₁₂.trans ha₂₃)).le.trans hx3.le
    rw [expDensityNNReal_coe_of_nonneg zero_lt_one hx0, one_mul]
    dsimp only [fP, caseCDensityNNReal]
    rw [ite_eq_right (not_lt.mpr hx0),
      ite_eq_right (not_le.mpr ((ha₁₂.trans ha₂₃).trans hx3)),
      ite_eq_right (not_le.mpr (ha₂₃.trans hx3)),
      ite_eq_right (not_le.mpr hx3),
      Real.coe_toNNReal _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le,
      one_mul, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hnot_ylp : ¬ HasTwoRootsNegTail (densityRatio fP fQ) (Set.Ici 0) := by
    rintro ⟨r₁, r₂, _, h1, h2, h3⟩
    have hm1_0 : 0 ≤ a₁ / 3 := by linarith
    have hm2_0 : 0 ≤ 2 * a₁ / 3 := by linarith
    have hrat1 : densityRatio fP fQ (a₁ / 3) = 1 := by
      rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hm1_0),
        hratio_le_a₁ (a₁ / 3) hm1_0 (by linarith), ENNReal.ofReal_one]
    have hrat2 : densityRatio fP fQ (2 * a₁ / 3) = 1 := by
      rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hm2_0),
        hratio_le_a₁ (2 * a₁ / 3) hm2_0 (by linarith), ENNReal.ofReal_one]
    have hrat3 : densityRatio fP fQ a₁ = 1 := by
      rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one ha₁.le),
        hratio_le_a₁ a₁ ha₁.le le_rfl, ENNReal.ofReal_one]
    have hroot : ∀ z : ℝ, z ∈ Set.Ici (0 : ℝ) → densityRatio fP fQ z = 1 → z = r₁ ∨ z = r₂ := by
      intro z hz hrat
      rcases lt_trichotomy z r₁ with hlt | rfl | hgt
      · exact False.elim ((h1 z hz hlt).ne hrat)
      · exact Or.inl rfl
      · rcases lt_trichotomy z r₂ with hlt2 | rfl | hgt2
        · exact False.elim ((h3 z hz hgt hlt2).ne' hrat)
        · exact Or.inr rfl
        · exact False.elim ((h2 z hz hgt2).ne hrat)
    rcases hroot (a₁ / 3) hm1_0 hrat1 with h | h <;>
      rcases hroot (2 * a₁ / 3) hm2_0 hrat2 with h' | h' <;>
      rcases hroot a₁ ha₁.le hrat3 with h'' | h'' <;>
      linarith
  have hnot_lr : ¬ LikelihoodRatioOrderLe fP fQ := by
    intro hlr
    have hsupp : supportUnion fP fQ = Set.Ici 0 := by
      ext x
      simp only [mem_supportUnion_iff]
      refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl (caseCDensityNNReal_pos ha₁₂ hμ hx)⟩
      by_contra hx
      have hneg : x < 0 := not_le.mp hx
      dsimp only [fP, fQ] at h
      rw [caseCDensityNNReal_eq_zero_of_neg hneg,
        expDensityNNReal_eq_zero_of_not_nonneg hx] at h
      simp at h
    rw [likelihoodRatioOrderLe_def, hsupp] at hlr
    set mid := (a₁ + a₂) / 2
    have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
    have hmid1 : a₁ < mid := by dsimp only [mid]; linarith
    have hmid2 : mid ≤ a₂ := by dsimp only [mid]; linarith
    have hle := hlr (show a₁ ∈ Set.Ici (0 : ℝ) from ha₁.le)
      (show mid ∈ Set.Ici (0 : ℝ) from hmid0) hmid1.le
    rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hmid0),
      densityRatio_of_pos (expDensityNNReal_pos zero_lt_one ha₁.le),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      hratio_le_a₁ a₁ ha₁.le le_rfl,
      hratio_a₁₂ mid hmid1 hmid2] at hle
    have hc : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
    have hm1 : 0 < mid - a₁ := sub_pos.mpr hmid1
    have hm2 : 0 < a₂ - mid := by dsimp only [mid]; linarith
    nlinarith [mul_pos (mul_pos hc hm1) hm2]
  have hsuper_eq : {x ∈ Set.Ici (0 : ℝ) | 1 ≤ densityRatio fP fQ x} = Set.Icc 0 a₃ := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici, mem_Icc]
    refine ⟨fun ⟨hx0, h1⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx3⟩ ↦ ⟨hx0, ?_⟩⟩
    · by_contra hx3
      push Not at hx3
      rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hx0), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (by positivity), hratio_gt_a₃ x hx3] at h1
      have hneg : (1 - μ) * (x - a₃) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hμ) (sub_pos.mpr hx3)
      linarith [Real.exp_lt_one_iff.mpr hneg]
    · rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hx0), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (by positivity)]
      by_cases hx1 : x ≤ a₁
      · rw [hratio_le_a₁ x hx0 hx1]
      · push Not at hx1
        by_cases hx2 : x ≤ a₂
        · rw [hratio_a₁₂ x hx1 hx2]
          have hc : 0 < caseCNormConst a₁ a₂ a₃ μ := caseCNormConst_pos ha₁₂ hμ
          nlinarith [mul_pos hc (sub_pos.mpr hx1), sub_nonneg.mpr hx2]
        · push Not at hx2
          rw [hratio_a₂₃ x hx2 hx3]
  have hA_ord : {x ∈ Set.Ici (0 : ℝ) | 1 ≤ densityRatio fP fQ x}.OrdConnected := by
    rw [hsuper_eq]
    exact Set.ordConnected_Icc
  have h1_0 : 1 ≤ densityRatio fP fQ 0 := by
    have : (0 : ℝ) ∈ Set.Icc 0 a₃ := ⟨le_rfl, (ha₁.trans (ha₁₂.trans ha₂₃)).le⟩
    rw [← hsuper_eq] at this
    exact this.2
  have hanti_tail : AntitoneOn (densityRatio fP fQ)
      (Set.Ici (0 : ℝ) \ {x ∈ Set.Ici (0 : ℝ) | 1 ≤ densityRatio fP fQ x}) := by
    rw [hsuper_eq]
    intro x hx y hy hxy
    have hx3 : a₃ < x := by
      by_contra hle
      push Not at hle
      exact hx.2 ⟨hx.1, hle⟩
    have hy3 : a₃ < y := hx3.trans_le hxy
    rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hy.1),
      densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hx.1),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      hratio_gt_a₃ x hx3, hratio_gt_a₃ y hy3, Real.exp_le_exp]
    nlinarith [show 1 - μ < 0 by linarith]
  obtain ⟨hsto, hhr⟩ := prop_ylp_one_sided_score_real _ _ (J := Set.Ici 0)
    (fun x hx ↦ ⟨caseCDensityNNReal_eq_zero_of_neg (not_le.mp hx),
      expDensityNNReal_eq_zero_of_not_nonneg hx⟩)
    (fun x hx ↦ ⟨caseCDensityNNReal_pos ha₁₂ hμ hx, expDensityNNReal_pos zero_lt_one hx⟩)
    (x₀ := 0) le_rfl (fun _ hx ↦ hx) h1_0 hA_ord
  rw [hQ_eq] at hsto hhr
  exact ⟨hnot_ylp, hnot_lr, hsto, hhr hanti_tail⟩

end CaseC

end Papers.arxiv_2605_11973
