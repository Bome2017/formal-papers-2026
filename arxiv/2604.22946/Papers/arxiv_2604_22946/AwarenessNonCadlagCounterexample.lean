module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.Defs
public import Papers.arxiv_2604_22946.AwarenessDefs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Non-Càdlàg Vaccination Counterexample for the Population-Awareness FBODE

Constructs an explicit single-population epidemic game (`nonCadlagAwareSIR`,
`nonCadlagAwareCoeffs`) satisfying `ModelRegularity` and `c_ν < c_I`, together with an explicit
Carathéodory solution `(nonCadlagAwareU, nonCadlagAwareP)` solving both `IsAwareFBODESolution` and
`IsClampedAwareFBODESolution` (with `unclampedOptAlpha ∈ [49/100, 1) ⊂ (0, 1)` everywhere on
`[0, 2]`), such that `nonCadlagAwareU 0 .S` crosses the vaccination threshold `c_ν / κ = 17/100`
upward between `t = 0` and `t = 1`. Consequently, `optVac nonCadlagAwareSIR 0 nonCadlagAwareU` fails
right-continuity at the last crossing time in `[0, 1)`, is not càdlàg on `[0, 2]`, and admits no
matching `EpidemicControl 2`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Counterexample instance and standing assumptions**: `nonCadlagAwareSIR`,
  `nonCadlagAwareCoeffs`, `modelRegularity_nonCadlagAwareSIR`,
  `vaccineCost_lt_infectionCost_nonCadlagAwareSIR`.
- **Explicit FBODE solution**: `nonCadlagAwareP`, `nonCadlagAwareU`,
  `unclampedOptAlpha_nonCadlagAware_mem_Ico`, `isAwareFBODESolution_nonCadlagAware`,
  `isClampedAwareFBODESolution_nonCadlagAware`.
- **Upward threshold crossing and failure of càdlàg admissibility**: `nonCadlagAwareU_S_one_gt`,
  `nonCadlagAwareU_S_zero_lt`, `not_isCadlag_optVac_nonCadlagAware`,
  `not_exists_epidemicControl_vaccine_nonCadlagAware`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 3.1 (`\label{thm:awareness_full_charac}`, eqs. (533)–(536), lines 527–556): constructs an
  explicit FBODE solution whose unclamped socialization stays strictly inside `(0, 1)` on `[0, T]`
  yet whose feedback vaccination rule `1_{κ u_t(S) > c_ν}` is not càdlàg on `[0, T]`.

## Formalization Notes

- Theorem 3.1 (`\label{thm:awareness_full_charac}`, eq. (536)) asserts that every solution of the
  population-awareness FBODE yields an admissible MFNE control with vaccination rate
  `ν̂_t^k = 1_{κ^k u_t^k(S) > c_ν^k}` in the càdlàg control space `D([0, T]; [0, 1])`. Without an
  additional assumption ruling out upward crossings of `u_t^k(S)` across `c_ν^k / κ^k` (such as
  the short-time condition of Theorem 3.2), `nonCadlagAwareU 0 .S` crosses `17/100` upward on
  `[0, 1]`, so `optVac` fails right-continuity (`not_isCadlag_optVac_nonCadlagAware`,
  `not_exists_epidemicControl_vaccine_nonCadlagAware`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

section NonCadlagCounterexample

/-! ### Local Calculus Helpers -/

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_abs_self (x - y), le_max_left y 0])
        (by linarith [abs_nonneg (x - y), le_max_right y 0])),
      sub_le_iff_le_add.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left x 0])
        (by linarith [abs_nonneg (x - y), le_max_right x 0]))⟩

private lemma nonneg_of_deriv_nonneg_of_neg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (ha : 0 ≤ f a)
    (hd : ∀ s ∈ Set.Ioo a b, f s < 0 → ∃ d, HasDerivAt f d s ∧ 0 ≤ d) :
    ∀ s ∈ Set.Icc a b, 0 ≤ f s := by
  intro s hs; by_contra hlt; push Not at hlt
  let A : Set ℝ := {r ∈ Set.Icc a s | 0 ≤ f r}
  have hcl : IsClosed A :=
    (hf.mono (Set.Icc_subset_Icc_right hs.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hbdd : BddAbove A := ⟨s, fun _ hr ↦ hr.1.2⟩
  have hs₀_mem : sSup A ∈ A := hcl.csSup_mem ⟨a, ⟨le_rfl, hs.1⟩, ha⟩ hbdd
  set s₀ := sSup A
  have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
  have hneg : ∀ r ∈ Set.Ioo s₀ s, f r < 0 := fun r hr ↦ by
    by_contra hge
    exact not_le_of_gt hr.1 (le_csSup hbdd ⟨⟨hs₀_mem.1.1.trans hr.1.le, hr.2.le⟩, not_lt.mp hge⟩)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hs₀_lt
    (hf.mono (Set.Icc_subset_Icc hs₀_mem.1.1 hs.2)) fun r hr ↦
      (hd r ⟨hs₀_mem.1.1.trans_lt hr.1, hr.2.trans_le hs.2⟩
        (hneg r hr)).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨d, hcd, hd_nn⟩ := hd c ⟨hs₀_mem.1.1.trans_lt hc.1, hc.2.trans_le hs.2⟩ (hneg c hc)
  have hdiv_neg : (f s - f s₀) / (s - s₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hs₀_mem.2]) (sub_pos.mpr hs₀_lt)
  linarith [hcd.deriv]

/-! ### Counterexample Model and Standing Assumptions -/

/-- Single-population epidemic game instance (`T = 2`, `m = 1`, `w = 1`, `β = 20`, `κ = 1/100`,
`γ = 1`, `c_λ = 20`, `c_ν = 17/10000`, `c_I = 1/100`, `λ^S = 1/2`,
`λ^I(t) = min 1 (max (1/100) (2 - 2 t))`, `λ^R = 1`, `π₀ = (0, 1, 0)`) exhibiting an upward
crossing of `u(S)` across `c_ν / κ = 17/100` in the population-awareness FBODE system. -/
@[expose] noncomputable def nonCadlagAwareSIR : MultiPopSIR 1 where
  horizon := 2
  horizon_pos := by norm_num
  groupMass := fun _ ↦ 1
  groupMass_pos := fun _ ↦ zero_lt_one
  groupMass_sum := by simp
  transmissionRate := fun _ ↦ 20
  transmissionRate_pos := fun _ ↦ by norm_num
  vaccineEfficacy := fun _ ↦ 1 / 100
  vaccineEfficacy_pos := fun _ ↦ by norm_num
  recoveryRate := fun _ ↦ 1
  recoveryRate_pos := fun _ ↦ zero_lt_one
  socialCost := fun _ ↦ 20
  socialCost_pos := fun _ ↦ by norm_num
  vaccineCost := fun _ ↦ 17 / 10000
  vaccineCost_pos := fun _ ↦ by norm_num
  infectionCost := fun _ ↦ 1 / 100
  infectionCost_pos := fun _ ↦ by norm_num
  connectivity := fun _ _ ↦ 1
  connectivity_mem_Icc := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  guideline := fun _ e t ↦ match e with
    | .S => 1 / 2
    | .I => min 1 (max (1 / 100) (2 - 2 * t))
    | .R => 1
  guideline_mem_Ioc := fun _ e _ _ ↦ by
    cases e
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨lt_min zero_lt_one (lt_of_lt_of_le (by norm_num) (le_max_left _ _)), min_le_left _ _⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  guideline_continuousOn := fun _ e ↦ by
    cases e
    · exact continuousOn_const
    · exact (continuous_const.min
        (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))))
        |>.continuousOn
    · exact continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun | .S => 0 | .I => 1 | .R => 0
  initDist_mem_simplex := fun _ ↦
    ⟨fun e ↦ by cases e <;> norm_num, by simp only [sum_epidemicState]; norm_num⟩

/-- Population-awareness cost weights `c_p^S = 1`, `c_p^I = 1/100` for `nonCadlagAwareSIR`. -/
@[expose] noncomputable def nonCadlagAwareCoeffs : AwarenessCoeffs 1 where
  susceptibleWeight := fun _ ↦ 1
  susceptibleWeight_pos := fun _ ↦ zero_lt_one
  infectedWeight := fun _ ↦ 1 / 100
  infectedWeight_pos := fun _ ↦ by norm_num

/-- The single-population game `nonCadlagAwareSIR` satisfies `ModelRegularity`. -/
theorem modelRegularity_nonCadlagAwareSIR : ModelRegularity nonCadlagAwareSIR := fun _ ↦
  ⟨0, by norm_num [nonCadlagAwareSIR], by norm_num [nonCadlagAwareSIR]⟩

/-- The single-population game `nonCadlagAwareSIR` satisfies `c_ν < c_I`. -/
theorem vaccineCost_lt_infectionCost_nonCadlagAwareSIR :
    nonCadlagAwareSIR.vaccineCost 0 < nonCadlagAwareSIR.infectionCost 0 := by
  norm_num [nonCadlagAwareSIR]

/-! ### Forward-Time ODE Construction and Invariance Bounds -/

private noncomputable def ncLamI (t : ℝ) : ℝ := min 1 (max (1 / 100) (2 - 2 * t))

private noncomputable def ncZ (t : ℝ) : ℝ := ncLamI t * Real.exp (-t)

private noncomputable def ncUI (t : ℝ) : ℝ :=
  (1 / 100) * (1 - Real.exp (-(2 - t))) + (1 / 200) * (Real.exp (-t) - Real.exp (-(4 - t)))

private noncomputable def ncVecField (s y : ℝ) : ℝ :=
  let t : ℝ := 2 - s
  let y₀ : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  let w : ℝ := ncZ t * (y₀ - ncUI t)
  Real.exp (-t) - (10 * w + 5 * w ^ 2 + max ((1 / 100) * y₀ - 17 / 10000) 0)

private lemma ncZ_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) : ncZ t ∈ Set.Icc (0 : ℝ) 1 := by
  have hl : ncLamI t ∈ Set.Icc (1 / 100 : ℝ) 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  exact ⟨mul_nonneg (by linarith [hl.1]) (Real.exp_pos _).le,
    (mul_le_of_le_one_left (Real.exp_pos _).le hl.2).trans
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))⟩

private lemma ncUI_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ncUI t ∈ Set.Icc (0 : ℝ) (2 / 100) := by
  have h1 := Real.exp_le_one_iff.mpr (by linarith [ht.2] : -(2 - t) ≤ 0)
  have h2 := Real.exp_le_exp.mpr (by linarith [ht.2] : -(4 - t) ≤ -t)
  have h3 := Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)
  dsimp only [ncUI]
  constructor <;> linarith [Real.exp_pos (-(2 - t)), Real.exp_pos (-(4 - t))]

private lemma ncZ_continuous : Continuous ncZ :=
  (continuous_const.min
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))).mul
    (Real.continuous_exp.comp continuous_neg)

private lemma ncUI_continuous : Continuous ncUI :=
  (continuous_const.mul (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg))).add
    (continuous_const.mul ((Real.continuous_exp.comp continuous_neg).sub
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)))

private lemma ncVecField_continuousOn (y : ℝ) :
    ContinuousOn (fun s ↦ ncVecField s y) (Set.Icc (0 : ℝ) 2) := by
  have hsub : Continuous (fun s : ℝ ↦ 2 - s) := continuous_const.sub continuous_id
  have hw : Continuous (fun s : ℝ ↦
      ncZ (2 - s) * ((Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - ncUI (2 - s))) :=
    (ncZ_continuous.comp hsub).mul (continuous_const.sub (ncUI_continuous.comp hsub))
  exact ((Real.continuous_exp.comp hsub.neg).sub
    (((continuous_const.mul hw).add (continuous_const.mul (hw.pow 2))).add
      continuous_const)).continuousOn

private lemma ncVecField_lipschitz {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 2) :
    LipschitzWith 21 (ncVecField s) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  have ht : 2 - s ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set a : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y₁ : ℝ)
  set b : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y₂ : ℝ)
  have ha := (Set.projIcc (0 : ℝ) 1 zero_le_one y₁).2
  have hb := (Set.projIcc (0 : ℝ) 1 zero_le_one y₂).2
  have hab : |a - b| ≤ |y₁ - y₂| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc zero_le_one).dist_le_mul y₁ y₂
  set z : ℝ := ncZ (2 - s); set ui : ℝ := ncUI (2 - s)
  have hz := ncZ_mem_Icc ht; have hui := ncUI_mem_Icc ht
  have h1 : |10 * (z * (b - ui)) - 10 * (z * (a - ui))| ≤ 10 * |a - b| := by
    rw [show 10 * (z * (b - ui)) - 10 * (z * (a - ui)) = (10 * z) * (b - a) by ring,
      abs_mul, abs_sub_comm, abs_of_nonneg (mul_nonneg (by norm_num) hz.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hz.2]) (abs_nonneg _)
  have h2 : |5 * (z * (b - ui)) ^ 2 - 5 * (z * (a - ui)) ^ 2| ≤ 10 * |a - b| := by
    rw [show 5 * (z * (b - ui)) ^ 2 - 5 * (z * (a - ui)) ^ 2 =
        (5 * z ^ 2 * (a + b - 2 * ui)) * (b - a) by ring, abs_mul, abs_sub_comm, abs_mul]
    have h5z : |5 * z ^ 2| ≤ 5 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]; nlinarith [hz.1, hz.2]
    have hmid : |a + b - 2 * ui| ≤ 2 :=
      abs_le.mpr ⟨by linarith [ha.1, hb.1, hui.2], by linarith [ha.2, hb.2, hui.1]⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h5z hmid (abs_nonneg _) (by norm_num))
      (abs_nonneg _)).trans_eq (by norm_num)
  have h3 : |max ((1 / 100) * b - 17 / 10000) 0 - max ((1 / 100) * a - 17 / 10000) 0| ≤
      |a - b| := by
    refine (abs_max_zero_sub_le _ _).trans ?_
    rw [show (1 / 100) * b - 17 / 10000 - ((1 / 100) * a - 17 / 10000) =
        (1 / 100 : ℝ) * (b - a) by ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    linarith [abs_nonneg (a - b)]
  have h_eq : ncVecField s y₁ - ncVecField s y₂ =
      (10 * (z * (b - ui)) - 10 * (z * (a - ui))) +
        (5 * (z * (b - ui)) ^ 2 - 5 * (z * (a - ui)) ^ 2) +
        (max ((1 / 100) * b - 17 / 10000) 0 - max ((1 / 100) * a - 17 / 10000) 0) := by
    dsimp only [ncVecField, a, b, z, ui]; ring
  have ht1 := abs_add_le ((10 * (z * (b - ui)) - 10 * (z * (a - ui))) +
    (5 * (z * (b - ui)) ^ 2 - 5 * (z * (a - ui)) ^ 2))
    (max ((1 / 100) * b - 17 / 10000) 0 - max ((1 / 100) * a - 17 / 10000) 0)
  have ht2 := abs_add_le (10 * (z * (b - ui)) - 10 * (z * (a - ui)))
    (5 * (z * (b - ui)) ^ 2 - 5 * (z * (a - ui)) ^ 2)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, h_eq]; linarith

private noncomputable def ncYSol : ℝ → ℝ :=
  (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) (by norm_num : (0 : ℝ) ≤ 2)
    ncVecField_continuousOn (fun _ hs ↦ ncVecField_lipschitz hs) 0).choose

private lemma ncYSol_spec :
    ContinuousOn ncYSol (Set.Icc 0 2) ∧ ncYSol 0 = 0 ∧
      (∀ s ∈ Set.Icc 0 2, HasDerivWithinAt ncYSol (ncVecField s (ncYSol s)) (Set.Icc 0 2) s) ∧
      (∀ s ∈ Set.Ioo 0 2, HasDerivAt ncYSol (ncVecField s (ncYSol s)) s) ∧
      (∀ s ∈ Set.Icc 0 2, ncYSol s = ODE.picard ncVecField 0 0 ncYSol s) :=
  let h := (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) (by norm_num : (0 : ℝ) ≤ 2)
    ncVecField_continuousOn (fun _ hs ↦ ncVecField_lipschitz hs) 0).choose_spec
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma ncVecField_comp_continuousOn :
    ContinuousOn (fun s ↦ ncVecField s (ncYSol s)) (Set.Icc (0 : ℝ) 2) := by
  have hsub : ContinuousOn (fun s : ℝ ↦ 2 - s) (Set.Icc (0 : ℝ) 2) :=
    (continuous_const.sub continuous_id).continuousOn
  have hproj : ContinuousOn (fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ))
      (Set.Icc (0 : ℝ) 2) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
      ncYSol_spec.1
  have hw := (ncZ_continuous.comp_continuousOn hsub).mul
    (hproj.sub (ncUI_continuous.comp_continuousOn hsub))
  have hmax : ContinuousOn (fun s ↦ max
      ((1 / 100) * (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) - 17 / 10000) 0)
      (Set.Icc (0 : ℝ) 2) :=
    (continuous_id.max continuous_const).comp_continuousOn
      ((continuousOn_const.mul hproj).sub continuousOn_const)
  exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn).sub
    (((continuousOn_const.mul hw).add (continuousOn_const.mul (hw.pow 2))).add hmax)

private lemma exp_neg_two_gt_one_ninth : (1 / 9 : ℝ) < Real.exp (-2) := by
  have he3 := Real.exp_one_lt_three
  have hsq : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) hsq

private lemma ncYSol_mem_Ico : ∀ s ∈ Set.Icc (0 : ℝ) 2, ncYSol s ∈ Set.Ico (0 : ℝ) 1 := by
  have hspec := ncYSol_spec
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ncYSol s :=
    nonneg_of_deriv_nonneg_of_neg hspec.1 (by rw [hspec.2.1]) fun s hs hlt ↦ by
      refine ⟨ncVecField s (ncYSol s), hspec.2.2.2.1 s hs, ?_⟩
      have ht : 2 - s ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hz := ncZ_mem_Icc ht; have hui := ncUI_mem_Icc ht
      have hexp : (1 / 9 : ℝ) < Real.exp (-(2 - s)) :=
        exp_neg_two_gt_one_ninth.trans_le (Real.exp_le_exp.mpr (by linarith [hs.1]))
      dsimp only [ncVecField]
      simp only [Set.projIcc_of_le_left zero_le_one hlt.le, zero_sub, mul_zero]
      rw [show max (-(17 / 10000 : ℝ)) 0 = 0 by norm_num, add_zero]
      have hw_le := (mul_le_of_le_one_left hui.1 hz.2).trans hui.2
      nlinarith [mul_nonneg hz.1 hui.1, hw_le]
  let g : ℝ → ℝ := fun s ↦ 2 / 100 + (Real.exp (-(2 - s)) - Real.exp (-2)) - ncYSol s
  have hg_cont : ContinuousOn g (Set.Icc 0 2) :=
    (continuousOn_const.add (((Real.continuous_exp.comp
      (continuous_const.sub continuous_id).neg).sub continuous_const).continuousOn)).sub hspec.1
  have hg_nn : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ g s :=
    nonneg_of_deriv_nonneg_of_neg hg_cont (by dsimp only [g]; rw [hspec.2.1]; norm_num)
      fun s hs hlt ↦ by
        have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(2 - r))) (Real.exp (-(2 - s))) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ -(2 - r)) 1 s := by
            convert ((hasDerivAt_id' s).const_sub (2 : ℝ)).neg using 1; norm_num
          simpa only [mul_one] using h1.exp
        refine ⟨Real.exp (-(2 - s)) - ncVecField s (ncYSol s), ?_, ?_⟩
        · convert ((hasDerivAt_const s (2 / 100 : ℝ)).add
            (hexp_d.sub_const (Real.exp (-2)))).sub (hspec.2.2.2.1 s hs) using 1; ring
        · have ht : 2 - s ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have hz := ncZ_mem_Icc ht; have hui := ncUI_mem_Icc ht
          have hexp_ge : Real.exp (-2) ≤ Real.exp (-(2 - s)) :=
            Real.exp_le_exp.mpr (by linarith [hs.1])
          have hy_gt : 2 / 100 < ncYSol s := by dsimp only [g] at hlt; linarith
          have hproj_ge : 2 / 100 ≤ (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) := by
            rcases le_or_gt (ncYSol s) 1 with h1 | h1
            · rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, h1⟩]; exact hy_gt.le
            · rw [Set.projIcc_of_right_le zero_le_one h1.le]; norm_num
          dsimp only [ncVecField]
          have hw_nn : 0 ≤ ncZ (2 - s) *
              ((Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) - ncUI (2 - s)) :=
            mul_nonneg hz.1 (by linarith [hui.2])
          nlinarith [sq_nonneg (ncZ (2 - s) *
            ((Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) - ncUI (2 - s))),
            le_max_right ((1 / 100) *
              (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) - 17 / 10000) 0]
  intro s hs
  have hexp_le1 : Real.exp (-(2 - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
  exact ⟨hnn s hs, by
    have := hg_nn s hs; dsimp only [g] at this; linarith [exp_neg_two_gt_one_ninth]⟩

/-! ### Explicit Population-Awareness FBODE Solution -/

/-- Explicit population distribution `nonCadlagAwareP 0 t = (0, exp (-t), 1 - exp (-t))` on `[0, 2]`
solving both the unclamped and clamped population-awareness FBODE systems for `nonCadlagAwareSIR`
and `nonCadlagAwareCoeffs`. -/
@[expose] noncomputable def nonCadlagAwareP : Fin 1 → ℝ → EuclideanSpace ℝ EpidemicState :=
  fun _ t ↦ WithLp.toLp 2 fun | .S => 0 | .I => Real.exp (-t) | .R => 1 - Real.exp (-t)

/-- Explicit value-function curve `nonCadlagAwareU` on `[0, 2]` solving both the unclamped and
clamped population-awareness FBODE systems for `nonCadlagAwareSIR` and `nonCadlagAwareCoeffs`. -/
noncomputable def nonCadlagAwareU : Fin 1 → EpidemicState → ℝ → ℝ := fun _ e t ↦
  match e with | .S => ncYSol (2 - t) | .I => ncUI t | .R => 0

private lemma nonCadlagAwareP_S (k : Fin 1) (t : ℝ) : nonCadlagAwareP k t .S = 0 := rfl
private lemma nonCadlagAwareP_I (k : Fin 1) (t : ℝ) : nonCadlagAwareP k t .I = Real.exp (-t) := rfl
private lemma nonCadlagAwareP_R (k : Fin 1) (t : ℝ) :
    nonCadlagAwareP k t .R = 1 - Real.exp (-t) := rfl

private lemma ncZ_eq_aggregate (t : ℝ) :
    meanFieldAggregate nonCadlagAwareSIR (fun l ↦ nonCadlagAwareSIR.guideline l .I)
      nonCadlagAwareP t 0 = ncZ t := by
  change ∑ l : Fin 1, 1 * ncLamI t * (nonCadlagAwareP l t .I) * 1 = ncLamI t * Real.exp (-t)
  simp [nonCadlagAwareP_I]

private lemma ncPI_eq (t : ℝ) :
    compositeInfected nonCadlagAwareSIR nonCadlagAwareP t = Real.exp (-t) := by
  rw [compositeInfected_def]
  change ∑ l : Fin 1, 1 * nonCadlagAwareP l t .I = Real.exp (-t)
  simp [nonCadlagAwareP_I]

/-- Along `(nonCadlagAwareU, nonCadlagAwareP)`, the unclamped optimal susceptible socialization
control remains strictly inside `[49/100, 1) ⊂ (0, 1)` everywhere on `[0, 2]`. -/
theorem unclampedOptAlpha_nonCadlagAware_mem_Ico :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon,
      unclampedOptAlpha nonCadlagAwareSIR k
        (fun j s ↦ meanFieldAggregate nonCadlagAwareSIR
          (fun l ↦ nonCadlagAwareSIR.guideline l .I) nonCadlagAwareP s j)
        nonCadlagAwareU t ∈ Set.Ico (49 / 100 : ℝ) 1 := by
  intro k t ht; obtain rfl : k = 0 := Fin.eq_zero k
  have ht2 : t ∈ Set.Icc (0 : ℝ) 2 := ht
  have hy := ncYSol_mem_Ico (2 - t) ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
  have hui := ncUI_mem_Icc ht2; have hz := ncZ_mem_Icc ht2
  have hval : unclampedOptAlpha nonCadlagAwareSIR 0
      (fun j s ↦ meanFieldAggregate nonCadlagAwareSIR
        (fun l ↦ nonCadlagAwareSIR.guideline l .I) nonCadlagAwareP s j)
      nonCadlagAwareU t = 1 / 2 + (1 / 2) * ncZ t * (ncYSol (2 - t) - ncUI t) := by
    change 1 / 2 + 20 * meanFieldAggregate nonCadlagAwareSIR
        (fun l ↦ nonCadlagAwareSIR.guideline l .I) nonCadlagAwareP t 0 *
        (ncYSol (2 - t) - ncUI t) / (2 * 20) = _
    rw [ncZ_eq_aggregate t]; ring
  rw [hval]
  have hlo : -(2 / 100 : ℝ) ≤ ncZ t * (ncYSol (2 - t) - ncUI t) := by
    nlinarith [hz.1, hz.2, hy.1, hui.2]
  have hhi : ncZ t * (ncYSol (2 - t) - ncUI t) < 1 := by
    rcases le_or_gt 0 (ncYSol (2 - t) - ncUI t) with hnn | hneg
    · exact (mul_le_of_le_one_left hnn hz.2).trans_lt (by linarith [hy.2, hui.1])
    · exact (mul_nonpos_of_nonneg_of_nonpos hz.1 hneg.le).trans_lt zero_lt_one
  exact ⟨by linarith, by linarith⟩

/-- The explicit pair `(nonCadlagAwareU, nonCadlagAwareP)` is an exact Carathéodory solution of
the unclamped population-awareness FBODE `IsAwareFBODESolution`. -/
theorem isAwareFBODESolution_nonCadlagAware :
    IsAwareFBODESolution nonCadlagAwareSIR nonCadlagAwareCoeffs
      nonCadlagAwareU nonCadlagAwareP := by
  have hspec := ncYSol_spec; have hmem := ncYSol_mem_Ico; have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hf_rev_int : IntervalIntegrable (fun r ↦ ncVecField (2 - r) (ncYSol (2 - r))) volume 0 2 :=
    (ncVecField_comp_continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ show 2 - r ∈ Set.Icc (0 : ℝ) 2 from
        ⟨by linarith [hr.2], by linarith [hr.1]⟩).intervalIntegrable_of_Icc h02
  have huS_eq : ∀ t ∈ Set.Icc (0 : ℝ) 2, ncYSol (2 - t) =
      (∫ r in (0 : ℝ)..2, ncVecField (2 - r) (ncYSol (2 - r))) -
        ∫ r in (0 : ℝ)..t, ncVecField (2 - r) (ncYSol (2 - r)) := fun t ht ↦ by
    have hpic : ncYSol (2 - t) = 0 + ∫ s in (0 : ℝ)..(2 - t), ncVecField s (ncYSol s) :=
      hspec.2.2.2.2 (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : (∫ s in (0 : ℝ)..(2 - t), ncVecField s (ncYSol s)) =
        ∫ r in t..2, ncVecField (2 - r) (ncYSol (2 - r)) := by
      simpa only [sub_self] using (intervalIntegral.integral_comp_sub_left
        (fun s ↦ ncVecField s (ncYSol s)) 2 (a := t) (b := 2)).symm
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 2 := Set.uIcc_of_le h02 ▸ ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_u))
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc ht_u right_mem_uIcc))
    linarith
  rw [isAwareFBODESolution_iff]
  refine ⟨fun k e ↦ ?_, fun k ↦ ?_, fun k e ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (nonCadlagAwareU 0 e) 0 2
    cases e
    · exact (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hf_rev_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun t ht ↦ (huS_eq t (Set.uIcc_of_le h02 ▸ ht)).symm
    · exact (((contDiff_const.mul (contDiff_const.sub (contDiff_const.sub contDiff_id).neg.exp)).add
        (contDiff_const.mul (contDiff_id.neg.exp.sub
          (contDiff_const.sub contDiff_id).neg.exp)) :
        ContDiff ℝ 1 (nonCadlagAwareU 0 .I))).contDiffOn.absolutelyContinuousOnInterval
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (nonCadlagAwareP 0) 0 2
    have hpi : ContDiff ℝ 1 (fun t : ℝ ↦ (fun e : EpidemicState ↦ match e with
        | .S => (0 : ℝ) | .I => Real.exp (-t) | .R => 1 - Real.exp (-t))) := by
      rw [contDiff_pi]; intro e
      cases e <;> [exact contDiff_const; exact contDiff_id.neg.exp;
        exact contDiff_const.sub contDiff_id.neg.exp]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : EpidemicState ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn.absolutelyContinuousOnInterval
  · obtain rfl : k = 0 := Fin.eq_zero k; cases e
    · change ncYSol (2 - 2) = 0; rw [sub_self, hspec.2.1]
    · change ncUI 2 = 0; dsimp only [ncUI]; norm_num
    · rfl
  · obtain rfl : k = 0 := Fin.eq_zero k; ext e; cases e
    · exact nonCadlagAwareP_S 0 0
    · rw [nonCadlagAwareP_I]; change Real.exp (-0) = 1; simp
    · rw [nonCadlagAwareP_R]; change 1 - Real.exp (-0) = 0; simp
  · obtain rfl : k = 0 := Fin.eq_zero k
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ ?_)
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (nonCadlagAwareP_S 0 s).symm) |>.congr_deriv
        (by rw [nonCadlagAwareP_S]; ring),
      hexp_d.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (nonCadlagAwareP_I 0 s).symm) |>.congr_deriv
        (by rw [nonCadlagAwareP_S, nonCadlagAwareP_I]
            change -Real.exp (-t) = _ * 0 - 1 * Real.exp (-t); ring),
      ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (nonCadlagAwareP_R 0 s).symm) |>.congr_deriv
        (by rw [nonCadlagAwareP_S, nonCadlagAwareP_I]
            change 0 - -Real.exp (-t) = 1 * Real.exp (-t) + _ * 0; ring)⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ t : ℝ, t ≠ 2 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne0, hne2] with t ht0 ht2 ht
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 2 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht2⟩
    have hs_Ioo : 2 - t ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [ht_Ioo.2], by linarith [ht_Ioo.1]⟩
    have hsub_d : HasDerivAt (fun r : ℝ ↦ 2 - r) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (2 : ℝ)
    set ys : ℝ := ncYSol (2 - t); set ν : ℝ := optVac nonCadlagAwareSIR 0 nonCadlagAwareU t
    have hy_mem := hmem (2 - t) (Set.Ioo_subset_Icc_self hs_Ioo)
    have hproj_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one ys : ℝ) = ys :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hy_mem.1, hy_mem.2.le⟩)
    have hmax_eq : max ((1 / 100) * ys - 17 / 10000) 0 = ((1 / 100) * ys - 17 / 10000) * ν := by
      change max ((1 / 100) * ys - 17 / 10000) 0 =
        ((1 / 100) * ys - 17 / 10000) * (if (17 / 10000 : ℝ) < (1 / 100) * ys then 1 else 0)
      split_ifs with hlt
      · rw [mul_one, max_eq_left (sub_pos.mpr hlt).le]
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    have hZ_t := ncZ_eq_aggregate t; have hPI_t := ncPI_eq t
    refine ⟨?_, ?_, hasDerivAt_const t (0 : ℝ)⟩
    · refine ((hspec.2.2.2.1 (2 - t) hs_Ioo).comp t hsub_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change ncVecField (2 - t) ys * (-1) = _
      have hα_val : unclampedOptAlpha nonCadlagAwareSIR 0
          (fun j s ↦ meanFieldAggregate nonCadlagAwareSIR
            (fun l ↦ nonCadlagAwareSIR.guideline l .I) nonCadlagAwareP s j)
          nonCadlagAwareU t = 1 / 2 + (1 / 2) * ncZ t * (ys - ncUI t) := by
        change 1 / 2 + 20 * meanFieldAggregate nonCadlagAwareSIR
            (fun l ↦ nonCadlagAwareSIR.guideline l .I) nonCadlagAwareP t 0 *
            (ys - ncUI t) / (2 * 20) = _
        rw [hZ_t]; ring
      dsimp only [ncVecField]
      rw [sub_sub_cancel, hproj_eq, hmax_eq, hZ_t, hPI_t, hα_val, mul_neg_one]
      change -(Real.exp (-t) - (10 * (ncZ t * (ys - ncUI t)) +
          5 * (ncZ t * (ys - ncUI t)) ^ 2 + ((1 / 100) * ys - 17 / 10000) * ν)) =
        20 * (1 / 2 + (1 / 2) * ncZ t * (ys - ncUI t)) * ncZ t * (ys - ncUI t) +
          (1 / 100) * ν * (ys - 0) -
          20 * (1 / 2 - (1 / 2 + (1 / 2) * ncZ t * (ys - ncUI t))) ^ 2 -
          (17 / 10000) * ν - 1 * Real.exp (-t)
      ring
    · have hexp1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(2 - r))) (Real.exp (-(2 - t))) t :=
        hsub_d.neg.exp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp)
      have hexp2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
        (hasDerivAt_id' t).neg.exp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp)
      have hexp3 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(4 - r))) (Real.exp (-(4 - t))) t := by
        have h4 : HasDerivAt (fun r : ℝ ↦ -(4 - r)) 1 t := by
          convert ((hasDerivAt_id' t).const_sub (4 : ℝ)).neg using 1; norm_num
        simpa only [mul_one] using h4.exp
      refine (((hexp1.const_sub 1).const_mul (1 / 100)).add
          ((hexp2.sub hexp3).const_mul (1 / 200))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      rw [hPI_t]
      change (1 / 100) * (-Real.exp (-(2 - t))) +
          (1 / 200) * (-Real.exp (-t) - Real.exp (-(4 - t))) =
        1 * (ncUI t - 0) - 1 / 100 - (1 / 100) * Real.exp (-t)
      dsimp only [ncUI]; ring

/-- Because `unclampedOptAlpha` stays inside `[49/100, 1) ⊆ [0, 1]` on `[0, 2]`,
`(nonCadlagAwareU, nonCadlagAwareP)` simultaneously solves `IsClampedAwareFBODESolution`. -/
theorem isClampedAwareFBODESolution_nonCadlagAware :
    IsClampedAwareFBODESolution nonCadlagAwareSIR nonCadlagAwareCoeffs
      nonCadlagAwareU nonCadlagAwareP :=
  isClampedAwareFBODESolution_of_isAwareFBODESolution isAwareFBODESolution_nonCadlagAware
    fun k t ht ↦
      have h := unclampedOptAlpha_nonCadlagAware_mem_Ico k t ht
      ⟨by linarith [h.1], h.2.le⟩

/-! ### Elementary Crossing Bounds and Non-Càdlàg Vaccination Proof -/

/-- At `t = 1`, the susceptible value `nonCadlagAwareU 0 .S 1` strictly exceeds the vaccination
threshold `c_ν / κ = 17/100`. -/
theorem nonCadlagAwareU_S_one_gt : (17 / 100 : ℝ) < nonCadlagAwareU 0 .S 1 := by
  have hspec := ncYSol_spec; have hmem := ncYSol_mem_Ico
  let lb : ℝ → ℝ := fun s ↦ (89 / 100) * Real.exp (-(2 - s)) - 1 / 100
  have hlb_int : IntervalIntegrable lb volume 0 1 :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub continuous_id).neg)).sub continuous_const)
      |>.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hy1_ge : ∫ s in (0 : ℝ)..1, lb s ≤ ncYSol 1 := by
    have hpic : ncYSol 1 = 0 + ∫ s in (0 : ℝ)..1, ncVecField s (ncYSol s) :=
      hspec.2.2.2.2 1 ⟨zero_le_one, by norm_num⟩
    rw [hpic, zero_add]
    refine intervalIntegral.integral_mono_on zero_le_one hlb_int
      ((ncVecField_comp_continuousOn.mono
        (Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2))).intervalIntegrable_of_Icc
        zero_le_one) fun s hs ↦ ?_
    have hy := hmem s ⟨hs.1, hs.2.trans (by norm_num)⟩
    have hui := ncUI_mem_Icc (t := 2 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol s) : ℝ) = ncYSol s :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hy.1, hy.2.le⟩)
    have hZ_eq : ncZ (2 - s) = (1 / 100) * Real.exp (-(2 - s)) := by
      dsimp only [ncZ, ncLamI]
      rw [max_eq_left (by linarith [hs.2] : 2 - 2 * (2 - s) ≤ 1 / 100), min_eq_right (by norm_num)]
    have hexp_le := Real.exp_le_one_iff.mpr (by linarith [hs.2] : -(2 - s) ≤ 0)
    have hdiff_sq : (ncYSol s - ncUI (2 - s)) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2, hui.1, hui.2]
    have hexp_sq : Real.exp (-(2 - s)) ^ 2 ≤ Real.exp (-(2 - s)) := by
      nlinarith [(Real.exp_pos (-(2 - s))).le]
    have h1 : 10 * (ncZ (2 - s) * (ncYSol s - ncUI (2 - s))) ≤ (1 / 10) * Real.exp (-(2 - s)) := by
      rw [hZ_eq]; nlinarith [(Real.exp_pos (-(2 - s))).le, hy.2, hui.1]
    have h2 : 5 * (ncZ (2 - s) * (ncYSol s - ncUI (2 - s))) ^ 2 ≤
        (1 / 100) * Real.exp (-(2 - s)) := by
      rw [hZ_eq]; nlinarith [mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg (Real.exp (-(2 - s))))]
    have h3 : max ((1 / 100) * ncYSol s - 17 / 10000) 0 ≤ 1 / 100 :=
      max_le (by linarith [hy.2]) (by norm_num)
    dsimp only [ncVecField, lb]; rw [hproj]; linarith
  have hint_lb : ∫ s in (0 : ℝ)..1, lb s =
      (89 / 100) * (Real.exp (-1) - Real.exp (-2)) - 1 / 100 := by
    let F : ℝ → ℝ := fun s ↦ (89 / 100) * Real.exp (-(2 - s)) - (1 / 100) * s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := lb) (fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(2 - r)) 1 s := by
        convert ((hasDerivAt_id' s).const_sub (2 : ℝ)).neg using 1; norm_num
      convert ((hlin.exp.const_mul (89 / 100)).sub ((hasDerivAt_id' s).const_mul (1 / 100))) using 1
      dsimp only [lb]; ring) hlb_int]
    dsimp only [F]; norm_num; ring
  have hexp1_gt : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hexp2_lt : Real.exp (-2) < (100 / 271 : ℝ) ^ 2 := by
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add,
      show (100 / 271 : ℝ) ^ 2 = ((271 / 100) * (271 / 100))⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [Real.exp_pos 1, Real.exp_one_gt_d9])
  change (17 / 100 : ℝ) < ncYSol (2 - 1)
  rw [show (2 : ℝ) - 1 = 1 by norm_num]; linarith

/-- At `t = 0`, the susceptible value `nonCadlagAwareU 0 .S 0` lies strictly below the vaccination
threshold `c_ν / κ = 17/100`. -/
theorem nonCadlagAwareU_S_zero_lt : nonCadlagAwareU 0 .S 0 < 17 / 100 := by
  have hspec := ncYSol_spec; have hmem := ncYSol_mem_Ico
  let φ : ℝ → ℝ := fun t ↦ (nonCadlagAwareU 0 .S t - 12 / 100) * Real.exp (10 * Real.exp (-t))
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2)) :=
    ((hspec.1.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        show 2 - t ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [ht.2], by linarith [ht.1]⟩).sub
      continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (Real.continuous_exp.comp continuous_neg))).continuousOn
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ d, HasDerivAt φ d t ∧ 0 ≤ d := fun t ht ↦ by
    have hs_Ioo : 2 - t ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsub_d : HasDerivAt (fun r : ℝ ↦ 2 - r) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (2 : ℝ)
    have hu_d : HasDerivAt (nonCadlagAwareU 0 .S) (-ncVecField (2 - t) (ncYSol (2 - t))) t :=
      ((hspec.2.2.2.1 (2 - t) hs_Ioo).comp t hsub_d).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have h1 : HasDerivAt (fun r : ℝ ↦ 10 * Real.exp (-r)) (-10 * Real.exp (-t)) t :=
      (((hasDerivAt_id' t).neg.exp).const_mul 10).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    have hprod := (hu_d.sub_const (12 / 100)).mul h1.exp
    refine ⟨_, hprod, ?_⟩
    have hy := hmem (2 - t) (Set.Ioo_subset_Icc_self hs_Ioo)
    have hui := ncUI_mem_Icc ⟨ht.1.le, by linarith [ht.2]⟩
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one (ncYSol (2 - t)) : ℝ) = ncYSol (2 - t) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hy.1, hy.2.le⟩)
    have hZ_eq : ncZ t = Real.exp (-t) := by
      dsimp only [ncZ, ncLamI]
      rw [min_eq_left ((by linarith [ht.2] : (1 : ℝ) ≤ 2 - 2 * t).trans (le_max_right _ _)),
        one_mul]
    have hdu_ge : 10 * Real.exp (-t) * (ncYSol (2 - t) - 12 / 100) ≤
        -ncVecField (2 - t) (ncYSol (2 - t)) := by
      dsimp only [ncVecField]; rw [sub_sub_cancel, hproj, hZ_eq]
      nlinarith [Real.exp_pos (-t), hui.2,
        sq_nonneg (Real.exp (-t) * (ncYSol (2 - t) - ncUI t)),
        le_max_right ((1 / 100) * ncYSol (2 - t) - 17 / 10000) 0]
    have hfac : -ncVecField (2 - t) (ncYSol (2 - t)) * Real.exp (10 * Real.exp (-t)) +
        (nonCadlagAwareU 0 .S t - 12 / 100) *
          (Real.exp (10 * Real.exp (-t)) * (-10 * Real.exp (-t))) =
        (-ncVecField (2 - t) (ncYSol (2 - t)) - 10 * Real.exp (-t) * (ncYSol (2 - t) - 12 / 100)) *
          Real.exp (10 * Real.exp (-t)) := by
      change -ncVecField (2 - t) (ncYSol (2 - t)) * _ + (ncYSol (2 - t) - 12 / 100) * _ = _; ring
    rw [hfac]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) hφ_cont
    (fun t ht ↦ by rw [interior_Icc] at ht
                   exact (hφ_deriv t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht
                   obtain ⟨_, hd, hnn⟩ := hφ_deriv t ht; rwa [hd.deriv])
  have h0_le : φ 0 ≤ φ (1 / 2) :=
    hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hu_half : nonCadlagAwareU 0 .S (1 / 2) < 1 := (hmem (2 - 1 / 2) ⟨by norm_num, by norm_num⟩).2
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  have hexp3_lt : Real.exp (-3) < (10 / 27 : ℝ) ^ 3 := by
    rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul,
      show (10 / 27 : ℝ) ^ 3 = ((27 / 10 : ℝ) ^ 3)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity)
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
  have hstep : nonCadlagAwareU 0 .S 0 - 12 / 100 ≤
      (88 / 100) * Real.exp (10 * Real.exp (-(1 / 2 : ℝ)) - 10) := by
    dsimp only [φ] at h0_le; rw [neg_zero, Real.exp_zero, mul_one] at h0_le
    have hmul : (nonCadlagAwareU 0 .S 0 - 12 / 100) * Real.exp 10 ≤
        (88 / 100) * Real.exp (10 * Real.exp (-(1 / 2 : ℝ))) :=
      h0_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    calc nonCadlagAwareU 0 .S 0 - 12 / 100
      _ = ((nonCadlagAwareU 0 .S 0 - 12 / 100) * Real.exp 10) * Real.exp (-10) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ((88 / 100) * Real.exp (10 * Real.exp (-(1 / 2 : ℝ)))) * Real.exp (-10) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (88 / 100) * Real.exp (10 * Real.exp (-(1 / 2 : ℝ)) - 10) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hfin : (88 / 100 : ℝ) * Real.exp (10 * Real.exp (-(1 / 2 : ℝ)) - 10) < 5 / 100 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans_lt
      ((mul_lt_mul_of_pos_left hexp3_lt (by norm_num)).trans (by norm_num))
  linarith

/-- Because `nonCadlagAwareU 0 .S` crosses `17/100` upward on `[0, 1]`, the strict-inequality
feedback vaccination rule `optVac nonCadlagAwareSIR 0 nonCadlagAwareU` is not càdlàg on `[0, 2]`. -/
theorem not_isCadlag_optVac_nonCadlagAware :
    ¬ IsCadlag ((Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon).domRestrict
      (optVac nonCadlagAwareSIR 0 nonCadlagAwareU)) := by
  intro hcad
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | nonCadlagAwareU 0 .S t ≤ 17 / 100}
  have hu_cont : ContinuousOn (nonCadlagAwareU 0 .S) (Set.Icc (0 : ℝ) 1) :=
    ncYSol_spec.1.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      show 2 - t ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  set τ : ℝ := sSup S
  have hτ_mem : τ ∈ S :=
    (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨0, ⟨le_rfl, zero_le_one⟩, nonCadlagAwareU_S_zero_lt.le⟩ hS_bdd
  have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦ by
    have := hτ_mem.2; rw [h1] at this; linarith [nonCadlagAwareU_S_one_gt]
  let x₀ : Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon :=
    ⟨τ, ⟨hτ_mem.1.1, by change τ ≤ 2; linarith [hτ_mem.1.2]⟩⟩
  have hf0 : ((Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon).domRestrict
      (optVac nonCadlagAwareSIR 0 nonCadlagAwareU)) x₀ = 0 := by
    rw [Set.domRestrict_apply]
    change (if (17 / 10000 : ℝ) < (1 / 100) * nonCadlagAwareU 0 .S τ then 1 else 0) = 0
    exact ite_eq_right fun hlt ↦ by linarith [hτ_mem.2]
  let seq : ℕ → Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon := fun n ↦
    ⟨τ + (1 - τ) / ((n : ℝ) + 2),
      ⟨by have : (0 : ℝ) < (1 - τ) / ((n : ℝ) + 2) := by positivity
          linarith [hτ_mem.1.1],
       by change τ + (1 - τ) / ((n : ℝ) + 2) ≤ 2
          have := div_le_self (by linarith : 0 ≤ 1 - τ)
            (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
          linarith⟩⟩
  have hseq_gt : ∀ n : ℕ, x₀ < seq n := fun n ↦ by
    change τ < τ + (1 - τ) / ((n : ℝ) + 2)
    have hpos : (0 : ℝ) < (1 - τ) / ((n : ℝ) + 2) := by positivity
    linarith
  have hseq_tend : Tendsto seq atTop (𝓝[>] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_subtype_rng.mpr ?_, Eventually.of_forall hseq_gt⟩
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - τ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := τ)).add hdiv
  have hlim0 := (hcad.isRightContinuous x₀).tendsto.comp hseq_tend
  rw [hf0] at hlim0
  have hval1 : ∀ n : ℕ, ((Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon).domRestrict
      (optVac nonCadlagAwareSIR 0 nonCadlagAwareU)) (seq n) = 1 := fun n ↦ by
    rw [Set.domRestrict_apply]
    change (if (17 / 10000 : ℝ) < (1 / 100) * nonCadlagAwareU 0 .S (seq n : ℝ) then 1 else 0) = 1
    have hle1 : (seq n : ℝ) ≤ 1 := by
      change τ + (1 - τ) / ((n : ℝ) + 2) ≤ 1
      have := div_le_self (by linarith : 0 ≤ 1 - τ)
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
      linarith
    have hgt : (17 / 100 : ℝ) < nonCadlagAwareU 0 .S (seq n : ℝ) := by
      by_contra hle
      exact not_le_of_gt (show τ < (seq n : ℝ) from hseq_gt n)
        (le_csSup hS_bdd ⟨⟨(seq n).2.1, hle1⟩, not_lt.mp hle⟩)
    exact ite_eq_left (by linarith)
  have hlim1 : Tendsto (((Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon).domRestrict
      (optVac nonCadlagAwareSIR 0 nonCadlagAwareU)) ∘ seq) atTop (𝓝 (1 : ℝ)) := by
    have heq : (((Set.Icc (0 : ℝ) nonCadlagAwareSIR.horizon).domRestrict
        (optVac nonCadlagAwareSIR 0 nonCadlagAwareU)) ∘ seq) = fun _ ↦ (1 : ℝ) :=
      funext hval1
    rw [heq]; exact tendsto_const_nhds
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

/-- Consequently, no admissible `EpidemicControl 2` can realize the feedback vaccination rule
`optVac nonCadlagAwareSIR 0 nonCadlagAwareU`. -/
theorem not_exists_epidemicControl_vaccine_nonCadlagAware :
    ¬ ∃ v : EpidemicControl nonCadlagAwareSIR.horizon,
      v.vaccine = optVac nonCadlagAwareSIR 0 nonCadlagAwareU := by
  rintro ⟨v, hv⟩
  exact not_isCadlag_optVac_nonCadlagAware (hv ▸ v.vaccine_cadlag)

end NonCadlagCounterexample

end Papers.arxiv_2604_22946
