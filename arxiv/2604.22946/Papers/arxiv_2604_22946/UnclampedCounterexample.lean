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

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Counterexample for the Unclamped Socialization Formula in Theorem 2.2

Constructs an explicit single-population SIR mean-field game (`unclampedCounterexampleSIR`)
satisfying `ModelRegularity` and `c_ν < c_I`, together with an explicit solution
`(unclampedCounterexampleU, unclampedCounterexampleP)` of the unclamped FBODE `IsFBODESolution`,
for which the unclamped socialization formula `unclampedOptAlpha` is strictly negative at `t = 0`
and therefore cannot be realized by any admissible control in `EpidemicControl 1`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Counterexample instance and standing assumptions**: `unclampedCounterexampleSIR`,
  `modelRegularity_unclampedCounterexampleSIR`,
  `vaccineCost_lt_infectionCost_unclampedCounterexampleSIR`.
- **Explicit unclamped FBODE solution**: `unclampedCounterexampleU`, `unclampedCounterexampleP`,
  `isFBODESolution_unclampedCounterexample`.
- **Failure of `[0, 1]`-admissibility without clamping**:
  `unclampedOptAlpha_unclampedCounterexample_zero_neg`,
  `not_exists_epidemicControl_eq_unclampedOptAlpha`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 2.2 (`\label{thm:full_characterization}`, eq. (311), lines 305–350): demonstrates that
  the unclamped formula `λ_t^{k,S} + β^k Z_t^k (u_t^k(S) - u_t^k(I)) / (2 c_λ^k)` can leave
  `[0, 1]` even when `ModelRegularity` and `c_ν^k < c_I^k` hold.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Local Smooth-Cutoff Derivative Helpers -/

section CutoffHelpers

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_abs_self (x - y), le_max_left y 0])
        (by linarith [abs_nonneg (x - y), le_max_right y 0])),
      sub_le_iff_le_add.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left x 0])
        (by linarith [abs_nonneg (x - y), le_max_right x 0]))⟩

private lemma min_zero_eq_neg_max_neg (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_total x 0 with hx | hx <;>
    [rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx), neg_neg];
     rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]]

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (by simpa only [abs_zero] using continuous_abs.continuousAt.tendsto (x := (0 : ℝ)) :
        Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> [rw [max_eq_right h0, abs_zero]; rw [max_eq_left h0]]
      exact abs_nonneg h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _))
      (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul])
  · rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le])

private lemma hasDerivAt_comp_sq_max_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (max (f s) 0) ^ 2) (2 * max (f t) 0 * f') t :=
  (hasDerivAt_sq_max_zero (f t)).comp t hf

private lemma hasDerivAt_comp_sq_min_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (min (f s) 0) ^ 2) (2 * min (f t) 0 * f') t := by
  have heq : (fun s : ℝ ↦ (min (f s) 0) ^ 2) = (fun s : ℝ ↦ (max (-f s) 0) ^ 2) := by
    ext s; rw [min_zero_eq_neg_max_neg, neg_sq]
  exact heq ▸ (hasDerivAt_comp_sq_max_zero hf.neg).congr_deriv
    (by dsimp only [Pi.neg_apply]; rw [min_zero_eq_neg_max_neg]; ring)

end CutoffHelpers

/-! ### Explicit Counterexample for the Unclamped Theorem 2.2 Formula -/

section UnclampedCounterexample

/-- Single-population epidemic game instance (`T = 1`, `m = 1`, `w = 1`, `β = 1`, `γ = 1`,
`κ = 1`, `c_λ = 1`, `c_ν = 1`, `c_I = 2`, `λ = (2/5, 1, 1)`, `π₀ = (0, 1, 0)`) demonstrating that
the unclamped socialization formula `unclampedOptAlpha` can become strictly negative even under
`ModelRegularity` and `c_ν < c_I`. -/
@[expose] noncomputable def unclampedCounterexampleSIR : MultiPopSIR 1 where
  horizon := 1
  horizon_pos := zero_lt_one
  groupMass := fun _ ↦ 1
  groupMass_pos := fun _ ↦ zero_lt_one
  groupMass_sum := by simp
  transmissionRate := fun _ ↦ 1
  transmissionRate_pos := fun _ ↦ zero_lt_one
  vaccineEfficacy := fun _ ↦ 1
  vaccineEfficacy_pos := fun _ ↦ zero_lt_one
  recoveryRate := fun _ ↦ 1
  recoveryRate_pos := fun _ ↦ zero_lt_one
  socialCost := fun _ ↦ 1
  socialCost_pos := fun _ ↦ zero_lt_one
  vaccineCost := fun _ ↦ 1
  vaccineCost_pos := fun _ ↦ zero_lt_one
  infectionCost := fun _ ↦ 2
  infectionCost_pos := fun _ ↦ by norm_num
  connectivity := fun _ _ ↦ 1
  connectivity_mem_Icc := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  guideline := fun _ e _ ↦ match e with | .S => 2 / 5 | .I => 1 | .R => 1
  guideline_mem_Ioc := fun _ e _ _ ↦ by cases e <;> exact ⟨by norm_num, by norm_num⟩
  guideline_continuousOn := fun _ _ ↦ continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun | .S => 0 | .I => 1 | .R => 0
  initDist_mem_simplex := fun _ ↦
    ⟨fun e ↦ by cases e <;> norm_num, by simp only [sum_epidemicState]; norm_num⟩

/-- The counterexample game `unclampedCounterexampleSIR` satisfies `ModelRegularity`. -/
theorem modelRegularity_unclampedCounterexampleSIR :
    ModelRegularity unclampedCounterexampleSIR := fun _ ↦
  ⟨0, by norm_num [unclampedCounterexampleSIR], by norm_num [unclampedCounterexampleSIR]⟩

/-- The counterexample game `unclampedCounterexampleSIR` satisfies `c_ν < c_I`. -/
theorem vaccineCost_lt_infectionCost_unclampedCounterexampleSIR :
    unclampedCounterexampleSIR.vaccineCost 0 < unclampedCounterexampleSIR.infectionCost 0 := by
  norm_num [unclampedCounterexampleSIR]

private noncomputable def ceVecField (s y : ℝ) : ℝ :=
  let y₀ : ℝ := (Set.projIcc (0 : ℝ) 2 (by norm_num) y : ℝ)
  let z : ℝ := Real.exp (-(1 - s))
  let ui : ℝ := 2 * (1 - Real.exp (-s))
  (2 / 5) * z * (ui - y₀) - z ^ 2 * (ui - y₀) ^ 2 / 4 - max (y₀ - 1) 0

private lemma ceExpZ_continuousOn :
    ContinuousOn (fun s : ℝ ↦ Real.exp (-(1 - s))) (Set.Icc (0 : ℝ) 1) :=
  (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn

private lemma ceUIFun_continuousOn :
    ContinuousOn (fun s : ℝ ↦ 2 * (1 - Real.exp (-s))) (Set.Icc (0 : ℝ) 1) :=
  (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))
    |>.continuousOn

private lemma ceVecField_continuousOn (y : ℝ) :
    ContinuousOn (fun s ↦ ceVecField s y) (Set.Icc (0 : ℝ) 1) :=
  (((continuousOn_const.mul ceExpZ_continuousOn).mul
      (ceUIFun_continuousOn.sub continuousOn_const)).sub
    (((ceExpZ_continuousOn.pow 2).mul
      ((ceUIFun_continuousOn.sub continuousOn_const).pow 2)).div_const _)).sub continuousOn_const

private lemma ceVecField_lipschitz {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 3 (ceVecField s) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  set a : ℝ := (Set.projIcc (0 : ℝ) 2 (by norm_num) y₁ : ℝ)
  set b : ℝ := (Set.projIcc (0 : ℝ) 2 (by norm_num) y₂ : ℝ)
  have ha_mem := (Set.projIcc (0 : ℝ) 2 (by norm_num) y₁).2
  have hb_mem := (Set.projIcc (0 : ℝ) 2 (by norm_num) y₂).2
  have hab : |a - b| ≤ |y₁ - y₂| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 2)).dist_le_mul y₁ y₂
  set z := Real.exp (-(1 - s)); set ui := 2 * (1 - Real.exp (-s))
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hs.2])⟩
  have hui_mem : ui ∈ Set.Icc (0 : ℝ) 2 := by
    have hle1 := Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0)
    have hnn := (Real.exp_pos (-s)).le
    exact ⟨by dsimp only [ui]; linarith, by dsimp only [ui]; linarith⟩
  have h1 : |(2 / 5) * z * (ui - a) - (2 / 5) * z * (ui - b)| ≤ |a - b| := by
    rw [show (2 / 5) * z * (ui - a) - (2 / 5) * z * (ui - b) = ((2 / 5) * z) * (b - a) by ring,
      abs_mul, abs_sub_comm, abs_of_nonneg (mul_nonneg (by norm_num) hz_mem.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz_mem.2])
  have h2 : |z ^ 2 * (ui - a) ^ 2 / 4 - z ^ 2 * (ui - b) ^ 2 / 4| ≤ |a - b| := by
    rw [show z ^ 2 * (ui - a) ^ 2 / 4 - z ^ 2 * (ui - b) ^ 2 / 4 =
        (z ^ 2 / 4 * (2 * ui - a - b)) * (b - a) by ring, abs_mul, abs_sub_comm, abs_mul]
    have hzu : |z ^ 2 / 4| ≤ 1 / 4 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]; nlinarith [hz_mem.1, hz_mem.2]
    have hmid : |2 * ui - a - b| ≤ 4 :=
      abs_le.mpr ⟨by linarith [hui_mem.1, ha_mem.2, hb_mem.2],
        by linarith [hui_mem.2, ha_mem.1, hb_mem.1]⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hzu hmid (abs_nonneg _) (by norm_num))
      (abs_nonneg _)).trans_eq (by norm_num)
  have h3 : |max (a - 1) 0 - max (b - 1) 0| ≤ |a - b| :=
    (abs_max_zero_sub_le (a - 1) (b - 1)).trans_eq (by ring_nf)
  have h_eq : ceVecField s y₁ - ceVecField s y₂ =
      ((2 / 5) * z * (ui - a) - (2 / 5) * z * (ui - b)) -
        (z ^ 2 * (ui - a) ^ 2 / 4 - z ^ 2 * (ui - b) ^ 2 / 4) -
        (max (a - 1) 0 - max (b - 1) 0) := by dsimp only [ceVecField, a, b, z, ui]; ring
  have ht1 := norm_sub_le ((2 / 5) * z * (ui - a) - (2 / 5) * z * (ui - b))
    (z ^ 2 * (ui - a) ^ 2 / 4 - z ^ 2 * (ui - b) ^ 2 / 4)
  have ht2 := norm_sub_le ((2 / 5) * z * (ui - a) - (2 / 5) * z * (ui - b) -
    (z ^ 2 * (ui - a) ^ 2 / 4 - z ^ 2 * (ui - b) ^ 2 / 4)) (max (a - 1) 0 - max (b - 1) 0)
  simp only [Real.norm_eq_abs] at ht1 ht2
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, h_eq]; linarith

private noncomputable def ceYSol : ℝ → ℝ :=
  (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) zero_le_one
    ceVecField_continuousOn (fun _ hs ↦ ceVecField_lipschitz hs) 0).choose

private lemma ceYSol_spec :
    ContinuousOn ceYSol (Set.Icc 0 1) ∧ ceYSol 0 = 0 ∧
      (∀ s ∈ Set.Icc 0 1, HasDerivWithinAt ceYSol (ceVecField s (ceYSol s)) (Set.Icc 0 1) s) ∧
      (∀ s ∈ Set.Ioo 0 1, HasDerivAt ceYSol (ceVecField s (ceYSol s)) s) ∧
      (∀ s ∈ Set.Icc 0 1, ceYSol s = ODE.picard ceVecField 0 0 ceYSol s) :=
  let h := (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) zero_le_one
    ceVecField_continuousOn (fun _ hs ↦ ceVecField_lipschitz hs) 0).choose_spec
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma ceYSol_mem_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ceYSol s ∈ Set.Icc (0 : ℝ) 2 := by
  have hspec := ceYSol_spec
  have hE1_cont : ContinuousOn (fun s ↦ (min (ceYSol s) 0) ^ 2) (Set.Icc 0 1) :=
    (((continuous_id.min continuous_const).pow 2).comp_continuousOn hspec.1).congr fun _ _ ↦ rfl
  have hE1 := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE1_cont
    (fun s hs ↦ (hasDerivAt_comp_sq_min_zero (hspec.2.2.2.1 s hs)).differentiableAt)
    (by simp [hspec.2.1]) (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ by
      rw [(hasDerivAt_comp_sq_min_zero (hspec.2.2.2.1 s hs)).deriv, zero_mul]
      rcases le_or_gt 0 (ceYSol s) with hge | hlt
      · rw [min_eq_right hge, mul_zero, zero_mul]
      · rw [min_eq_left hlt.le]
        have hvec_nn : 0 ≤ ceVecField s (ceYSol s) := by
          set z := Real.exp (-(1 - s)); set ui := 2 * (1 - Real.exp (-s))
          dsimp only [ceVecField]
          simp only [Set.projIcc_of_le_left (by norm_num : (0 : ℝ) ≤ 2) hlt.le, sub_zero]
          rw [show max ((0 : ℝ) - 1) 0 = 0 by norm_num, sub_zero]
          have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hs.2])⟩
          have hexp_ge : (1 : ℝ) / 4 ≤ Real.exp (-s) := by
            have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            have hsq := mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
            rw [← Real.exp_add] at hsq
            exact (by linarith : (1 : ℝ) / 4 ≤ Real.exp (-1)).trans
              (Real.exp_le_exp.mpr (by linarith [hs.2]))
          have hui_nn : 0 ≤ ui := by
            dsimp only [ui]; linarith [Real.exp_le_one_iff.mpr (by linarith [hs.1] : -s ≤ 0)]
          have hui_le : ui ≤ 3 / 2 := by dsimp only [ui]; linarith
          rw [show (2 / 5) * z * ui - z ^ 2 * ui ^ 2 / 4 = (z * ui) * (2 / 5 - z * ui / 4) by ring]
          refine mul_nonneg (mul_nonneg hz_mem.1 hui_nn) ?_
          nlinarith [hz_mem.1, hz_mem.2, hui_nn, hui_le]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hlt.le)
          hvec_nn)
  have hE2_cont : ContinuousOn (fun s ↦ (max (ceYSol s - 2) 0) ^ 2) (Set.Icc 0 1) :=
    ((((continuous_id.sub continuous_const).max continuous_const).pow 2).comp_continuousOn
      hspec.1).congr fun _ _ ↦ rfl
  have hE2 := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE2_cont
    (fun s hs ↦ (hasDerivAt_comp_sq_max_zero ((hspec.2.2.2.1 s hs).sub_const 2)).differentiableAt)
    (by simp [hspec.2.1]) (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ by
      rw [(hasDerivAt_comp_sq_max_zero ((hspec.2.2.2.1 s hs).sub_const 2)).deriv, zero_mul]
      rcases le_or_gt (ceYSol s) 2 with hle | hgt
      · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, zero_mul]
      · rw [max_eq_left (sub_pos.mpr hgt).le]
        have hvec_np : ceVecField s (ceYSol s) ≤ 0 := by
          dsimp only [ceVecField]
          simp only [Set.projIcc_of_right_le (by norm_num : (0 : ℝ) ≤ 2) hgt.le]
          rw [show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
          have h1 : (2 / 5) * Real.exp (-(1 - s)) * (2 * (1 - Real.exp (-s)) - 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(Real.exp_pos (-s)).le])
          have h2 : 0 ≤ (Real.exp (-(1 - s))) ^ 2 * (2 * (1 - Real.exp (-s)) - 2) ^ 2 / 4 := by
            positivity
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (sub_pos.mpr hgt).le) hvec_np)
  exact fun s hs ↦ ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp (hE1 hs)),
    by linarith [le_max_left (ceYSol s - 2) 0, sq_eq_zero_iff.mp (hE2 hs)]⟩

/-- Explicit value-function curve `u_ce` on `[0, 1]` solving `IsFBODESolution` for
`unclampedCounterexampleSIR`. -/
noncomputable def unclampedCounterexampleU : Fin 1 → EpidemicState → ℝ → ℝ := fun _ e t ↦
  match e with | .S => ceYSol (1 - t) | .I => 2 * (1 - Real.exp (-(1 - t))) | .R => 0

/-- Explicit population-distribution flow `p_ce` on `[0, 1]` solving `IsFBODESolution` for
`unclampedCounterexampleSIR`, with `p_ce 0 t = (0, exp(-t), 1 - exp(-t))`. -/
@[expose] noncomputable def unclampedCounterexampleP :
    Fin 1 → ℝ → EuclideanSpace ℝ EpidemicState :=
  fun _ t ↦ WithLp.toLp 2 fun | .S => 0 | .I => Real.exp (-t) | .R => 1 - Real.exp (-t)

private lemma ceVecField_comp_continuousOn :
    ContinuousOn (fun s ↦ ceVecField s (ceYSol s)) (Set.Icc (0 : ℝ) 1) := by
  have hproj : ContinuousOn (fun s ↦ (Set.projIcc (0 : ℝ) 2 (by norm_num) (ceYSol s) : ℝ))
      (Set.Icc (0 : ℝ) 1) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 2)))
      |>.comp_continuousOn ceYSol_spec.1
  have hmax : ContinuousOn
      (fun s ↦ max ((Set.projIcc (0 : ℝ) 2 (by norm_num) (ceYSol s) : ℝ) - 1) 0)
      (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.max continuous_const).comp_continuousOn (hproj.sub continuousOn_const)
  exact (((continuousOn_const.mul ceExpZ_continuousOn).mul (ceUIFun_continuousOn.sub hproj)).sub
    (((ceExpZ_continuousOn.pow 2).mul ((ceUIFun_continuousOn.sub hproj).pow 2)).div_const _)).sub
    hmax

private lemma ceZ_eq (t : ℝ) :
    meanFieldAggregate unclampedCounterexampleSIR
      (fun l ↦ unclampedCounterexampleSIR.guideline l .I) unclampedCounterexampleP t 0 =
      Real.exp (-t) := by
  change ∑ l : Fin 1, 1 * 1 * (unclampedCounterexampleP l t .I) * 1 = Real.exp (-t)
  simp [unclampedCounterexampleP]

/-- The explicit pair `(unclampedCounterexampleU, unclampedCounterexampleP)` solves the unclamped
FBODE `IsFBODESolution unclampedCounterexampleSIR`. -/
theorem isFBODESolution_unclampedCounterexample :
    IsFBODESolution
      unclampedCounterexampleSIR unclampedCounterexampleU unclampedCounterexampleP := by
  have hspec := ceYSol_spec; have hmem := ceYSol_mem_Icc
  have hf_rev_int : IntervalIntegrable (fun r ↦ ceVecField (1 - r) (ceYSol (1 - r))) volume 0 1 :=
    (ceVecField_comp_continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ by
        dsimp only [Pi.sub_apply, id_eq]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      |>.intervalIntegrable_of_Icc zero_le_one
  have huS_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ceYSol (1 - t) = (∫ r in (0 : ℝ)..1, ceVecField (1 - r) (ceYSol (1 - r))) -
        ∫ r in (0 : ℝ)..t, ceVecField (1 - r) (ceYSol (1 - r)) := fun t ht ↦ by
    have hpic := hspec.2.2.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change ceYSol (1 - t) = 0 + ∫ s in (0 : ℝ)..(1 - t), ceVecField s (ceYSol s) at hpic
    have hcomp : (∫ s in (0 : ℝ)..(1 - t), ceVecField s (ceYSol s)) =
        ∫ r in t..1, ceVecField (1 - r) (ceYSol (1 - r)) := by
      simpa only [sub_self] using (intervalIntegral.integral_comp_sub_left
        (fun s ↦ ceVecField s (ceYSol s)) 1 (a := t) (b := 1)).symm
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_u))
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc ht_u right_mem_uIcc))
    linarith
  have hu_ac : ∀ k e, AbsolutelyContinuousOnInterval
      (unclampedCounterexampleU k e) 0 unclampedCounterexampleSIR.horizon := fun k e ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (unclampedCounterexampleU 0 e) 0 1
    cases e
    · have hbase : AbsolutelyContinuousOnInterval
          (fun t ↦ (∫ r in (0 : ℝ)..1, ceVecField (1 - r) (ceYSol (1 - r))) -
            ∫ r in (0 : ℝ)..t, ceVecField (1 - r) (ceYSol (1 - r))) 0 1 :=
        ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).sub
          (hf_rev_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
      exact hbase.congr fun t ht ↦ by
        change (∫ r in (0 : ℝ)..1, ceVecField (1 - r) (ceYSol (1 - r))) -
            ∫ r in (0 : ℝ)..t, ceVecField (1 - r) (ceYSol (1 - r)) = ceYSol (1 - t)
        exact (huS_eq t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).symm
    · exact ((contDiff_const.mul (contDiff_const.sub
        (contDiff_const.sub contDiff_id).neg.exp)).contDiffOn).absolutelyContinuousOnInterval
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hp_ac : ∀ k, AbsolutelyContinuousOnInterval
      (unclampedCounterexampleP k) 0 unclampedCounterexampleSIR.horizon := fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (unclampedCounterexampleP 0) 0 1
    have hpi : ContDiff ℝ 1 (fun t : ℝ ↦ (fun e : EpidemicState ↦ match e with
        | .S => (0 : ℝ) | .I => Real.exp (-t) | .R => 1 - Real.exp (-t))) := by
      rw [contDiff_pi]; intro e
      cases e <;> [exact contDiff_const; exact contDiff_id.neg.exp;
        exact contDiff_const.sub contDiff_id.neg.exp]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : EpidemicState ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn.absolutelyContinuousOnInterval
  have huT : ∀ k e, unclampedCounterexampleU k e unclampedCounterexampleSIR.horizon = 0 :=
    fun k e ↦ by
      obtain rfl : k = 0 := Fin.eq_zero k; cases e
      · change ceYSol (1 - 1) = 0; rw [sub_self, hspec.2.1]
      · change 2 * (1 - Real.exp (-(1 - 1))) = 0; simp
      · rfl
  have hp0 : ∀ k, unclampedCounterexampleP k 0 = unclampedCounterexampleSIR.initDist k := fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; ext e
    cases e <;> simp [unclampedCounterexampleP, unclampedCounterexampleSIR]
  refine ⟨hu_ac, hp_ac, huT, hp0, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ ?_)
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_deriv (by simp)
    refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by simp [unclampedCounterexampleP, unclampedCounterexampleSIR]),
      hexp_d.congr_deriv (by simp [unclampedCounterexampleP, unclampedCounterexampleSIR]),
      ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).congr_deriv
        (by simp [unclampedCounterexampleP, unclampedCounterexampleSIR])⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne0, hne1] with t ht0 ht1 ht
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    have hs_Ioo : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.2], by linarith [ht_Ioo.1]⟩
    have hsub_d : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (1 : ℝ)
    set ys := ceYSol (1 - t); set z := Real.exp (-t)
    set ui := 2 * (1 - Real.exp (-(1 - t)))
    set ν := optVac unclampedCounterexampleSIR 0 unclampedCounterexampleU t
    have hproj_eq : (Set.projIcc (0 : ℝ) 2 (by norm_num) ys : ℝ) = ys :=
      congrArg Subtype.val
        (Set.projIcc_of_mem (by norm_num) (hmem (1 - t) (Set.Ioo_subset_Icc_self hs_Ioo)))
    have hmax_eq : max (ys - 1) 0 = (ys - 1) * ν := by
      change max (ys - 1) 0 = (ys - 1) * (if (1 : ℝ) < 1 * ys then 1 else 0)
      rw [one_mul]; split_ifs with hlt
      · rw [mul_one, max_eq_left (sub_pos.mpr hlt).le]
      · rw [mul_zero, max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    have hexp_uI : HasDerivAt (fun r : ℝ ↦ 2 * (1 - Real.exp (-(1 - r))))
        (-2 * Real.exp (-(1 - t))) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub hsub_d.neg.exp).const_mul 2 using 1; simp
    refine ⟨?_, ?_, (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)⟩
    · refine ((hspec.2.2.2.1 (1 - t) hs_Ioo).comp t hsub_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change ceVecField (1 - t) ys * (-1) = _
      have hα_val : unclampedOptAlpha unclampedCounterexampleSIR 0
          (fun l s ↦ meanFieldAggregate unclampedCounterexampleSIR
            (fun j ↦ unclampedCounterexampleSIR.guideline j .I) unclampedCounterexampleP s l)
          unclampedCounterexampleU t = 2 / 5 + z * (ys - ui) / 2 := by
        change unclampedCounterexampleSIR.guideline 0 .S t +
          unclampedCounterexampleSIR.transmissionRate 0 * _ * _ /
            (2 * unclampedCounterexampleSIR.socialCost 0) = _
        dsimp only; rw [ceZ_eq t]; change 2 / 5 + 1 * z * (ys - ui) / (2 * 1) = _; ring
      dsimp only [ceVecField]
      rw [sub_sub_cancel, hproj_eq, hmax_eq, mul_neg_one]
      change -((2 / 5) * z * (ui - ys) - z ^ 2 * (ui - ys) ^ 2 / 4 - (ys - 1) * ν) = _
      rw [ceZ_eq t, hα_val]
      change _ = 1 * (2 / 5 + z * (ys - ui) / 2) * z * (ys - ui) + 1 * ν * (ys - 0) -
        1 * (2 / 5 - (2 / 5 + z * (ys - ui) / 2)) ^ 2 - 1 * ν
      ring
    · refine hexp_uI.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change -2 * Real.exp (-(1 - t)) = 1 * (ui - 0) - 2; dsimp only [ui]; ring

/-- At `t = 0`, the unclamped socialization formula `unclampedOptAlpha` evaluated on
`(unclampedCounterexampleU, unclampedCounterexampleP)` is strictly negative. -/
theorem unclampedOptAlpha_unclampedCounterexample_zero_neg :
    let Z_ce : Fin 1 → ℝ → ℝ := fun k t ↦
      meanFieldAggregate unclampedCounterexampleSIR
        (fun l ↦ unclampedCounterexampleSIR.guideline l .I) unclampedCounterexampleP t k
    unclampedOptAlpha unclampedCounterexampleSIR 0 Z_ce unclampedCounterexampleU 0 < 0 := by
  have hspec := ceYSol_spec; have hmem := ceYSol_mem_Icc
  let g : ℝ → ℝ := fun s ↦ (4 / 5) * (Real.exp (s - 1) - Real.exp (-1))
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub
      continuous_const)).continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hy1_le : ceYSol 1 ≤ ∫ s in (0 : ℝ)..1, g s := by
    have hpic := hspec.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩
    change ceYSol 1 = 0 + ∫ s in (0 : ℝ)..1, ceVecField s (ceYSol s) at hpic
    rw [hpic, zero_add]
    refine intervalIntegral.integral_mono_on zero_le_one
      (ceVecField_comp_continuousOn.intervalIntegrable_of_Icc zero_le_one) hg_int fun s hs ↦ ?_
    have hproj := Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (hmem s hs)
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)
      (Real.exp_pos (-(1 - s))).le) (hmem s hs).1
    have h2 : 0 ≤ Real.exp (-(1 - s)) ^ 2 * (2 * (1 - Real.exp (-s)) - ceYSol s) ^ 2 / 4 := by
      positivity
    have h3 : 0 ≤ max (ceYSol s - 1) 0 := le_max_right _ _
    have hexp_mul : Real.exp (-(1 - s)) * Real.exp (-s) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_sub : Real.exp (-(1 - s)) = Real.exp (s - 1) := by congr 1; ring
    dsimp only [ceVecField, g]; rw [hproj]; nlinarith
  have hint_g : ∫ s in (0 : ℝ)..1, g s = (4 / 5) * (1 - 2 * Real.exp (-1)) := by
    let G_anti : ℝ → ℝ := fun s ↦ (4 / 5) * (Real.exp (s - 1) - s * Real.exp (-1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G_anti) (f' := g) (fun s _ ↦ by
      convert (((hasDerivAt_id' s).sub_const (1 : ℝ)).exp.sub
        ((hasDerivAt_id' s).mul_const (Real.exp (-1)))).const_mul (4 / 5) using 1
      dsimp only [g]; ring) hg_int]
    simp [G_anti]; ring
  have hy1_bound : ceYSol 1 ≤ (4 / 5) * (1 - 2 * Real.exp (-1)) := by linarith
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  intro Z_ce
  change unclampedCounterexampleSIR.guideline 0 .S 0 +
    unclampedCounterexampleSIR.transmissionRate 0 * Z_ce 0 0 *
      (unclampedCounterexampleU 0 .S 0 - unclampedCounterexampleU 0 .I 0) /
      (2 * unclampedCounterexampleSIR.socialCost 0) < 0
  have hZ0 : Z_ce 0 0 = 1 := by simpa using ceZ_eq 0
  rw [hZ0]
  change 2 / 5 + 1 * 1 * (ceYSol (1 - 0) - 2 * (1 - Real.exp (-(1 - 0)))) / (2 * 1) < 0
  rw [sub_zero]; linarith

/-- No admissible control `v : EpidemicControl 1` can match `unclampedOptAlpha` at `t = 0` for
`unclampedCounterexampleSIR`, showing that projection onto `[0, 1]` is necessary for admissible
optimal susceptible socialization controls. -/
theorem not_exists_epidemicControl_eq_unclampedOptAlpha :
    let Z_ce : Fin 1 → ℝ → ℝ := fun k t ↦
      meanFieldAggregate unclampedCounterexampleSIR
        (fun l ↦ unclampedCounterexampleSIR.guideline l .I) unclampedCounterexampleP t k
    ¬ ∃ v : EpidemicControl 1, v.social .S 0 =
      unclampedOptAlpha unclampedCounterexampleSIR 0 Z_ce unclampedCounterexampleU 0 := by
  intro Z_ce ⟨v, hv⟩
  have h0 : 0 ≤ v.social .S 0 := (v.social_mem_Icc .S 0 ⟨le_rfl, zero_le_one⟩).1
  have hneg := unclampedOptAlpha_unclampedCounterexample_zero_neg
  dsimp only at hneg; linarith

end UnclampedCounterexample

end Papers.arxiv_2604_22946
