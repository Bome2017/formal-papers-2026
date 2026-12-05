module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnalyticBesov.Duality
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Analysis.Complex.DiskSpace.HardyMultiplier
import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit

/-!
# Golden Ratio Identities and Shift Operators on $H^p(\mathbb{D})$

Core algebraic identities for the golden ratio $\varphi = (1 + \sqrt{5})/2$ and the forward and
backward shift operators `forwardShiftCLM` and `backwardShiftCLM` on `Complex.DiskHardySpace p`
for `arXiv:2605.10469v1` (*The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$* by
Konstantinos Bampouras and Adrián Llinares).

## Main declarations

* `Papers.«arxiv-2605.10469».one_lt_goldenRatio`,
  `Papers.«arxiv-2605.10469».goldenRatio_extremal_identities`: golden ratio inequalities and
  algebraic identities used in the sharp bound and extremal characterization.
* `Papers.«arxiv-2605.10469».forwardShiftCLM`: isometric forward shift `S f(z) = z f(z)`.
* `Papers.«arxiv-2605.10469».backwardShiftCLM`: bounded backward shift `B f(z) = (f(z) - f(0)) / z`,
  with `norm_backwardShiftCLM_eq` (`‖B f‖ = ‖f - f 0 • 1‖`).
* `Papers.«arxiv-2605.10469».backwardShiftCLM_comp_forwardShiftCLM`,
  `Papers.«arxiv-2605.10469».forwardShiftCLM_backwardShiftCLM_apply`,
  `Papers.«arxiv-2605.10469».taylorCoeffCLM_backwardShiftCLM`,
  `Papers.«arxiv-2605.10469».boundaryLp_forwardShiftCLM_ae_eq`,
  `Papers.«arxiv-2605.10469».boundaryLp_backwardShiftCLM_ae_eq`: shift operator algebra, Taylor
  coefficient shifts, and boundary `Lp` identities.

## Source correspondence

* §1 (pp. 1–3, `Arxiv_NormBH4.tex:61-98`): `backwardShiftCLM`, `forwardShiftCLM`,
  `norm_backwardShiftCLM_eq`, and golden ratio identities.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2605_10469

scoped instance instFactOneLeFour : Fact ((1 : ℝ) ≤ 4) := ⟨by norm_num⟩
scoped instance instFactPosFour : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
scoped instance instFactPosTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

/-! ### Golden Ratio Identities -/

section GoldenRatio

/-- `Real.goldenRatio` is strictly greater than `1`. -/
theorem one_lt_goldenRatio : (1 : ℝ) < Real.goldenRatio := by
  have h1 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  nlinarith

private lemma goldenRatio_div_two_lt_one : Real.goldenRatio / 2 < 1 := by
  linarith [Real.goldenRatio_lt_two]

/-- `0 < Real.sqrt (Real.goldenRatio / 2)` and `Real.sqrt (Real.goldenRatio / 2) < 1`. -/
theorem sqrt_goldenRatio_div_two_mem_Ioo :
    Real.sqrt (Real.goldenRatio / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (by positivity [Real.goldenRatio_pos]), ?_⟩
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt (by positivity [Real.goldenRatio_pos]) goldenRatio_div_two_lt_one

/-- Key polynomial identities for `φ = Real.goldenRatio`. -/
theorem goldenRatio_extremal_identities :
    (Real.goldenRatio - 1) ^ 2 = 2 - Real.goldenRatio ∧
      Real.goldenRatio * (3 - Real.goldenRatio) = 2 * Real.goldenRatio - 1 ∧
      Real.goldenRatio ^ 2 * (2 * Real.goldenRatio - 1) = 3 * Real.goldenRatio + 1 ∧
      (2 - Real.goldenRatio) * Real.goldenRatio ^ 2 = 1 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hsq]

end GoldenRatio

/-! ### Forward and Backward Shift Operators -/

section Shifts

private lemma diffOn_id_ball : DifferentiableOn ℂ (id : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  differentiableOn_id

private lemma bddAbove_id_ball : BddAbove ((fun z : ℂ ↦ ‖id z‖) '' ball (0 : ℂ) 1) :=
  ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (mem_ball_zero_iff.mp hz).le⟩

/-- The forward shift operator `S f(z) = z * f(z)` on `DiskHardySpace p`. -/
noncomputable def forwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  DiskHardySpace.mulOp p id diffOn_id_ball bddAbove_id_ball

@[simp]
theorem forwardShiftCLM_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    forwardShiftCLM p f z = z * f z :=
  DiskHardySpace.mulOp_apply_of_mem diffOn_id_ball bddAbove_id_ball f hz

@[simp]
theorem forwardShiftCLM_apply_of_notMem {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    forwardShiftCLM p f z = 0 :=
  DiskHardySpace.mulOp_apply_of_notMem diffOn_id_ball bddAbove_id_ball f hz

/-- Global evaluation identity `(forwardShiftCLM p f) z = z * f z`. -/
theorem forwardShiftCLM_apply {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) (z : ℂ) :
    forwardShiftCLM p f z = z * f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact forwardShiftCLM_apply_of_mem f hz
  · rw [forwardShiftCLM_apply_of_notMem f hz, f.eq_zero_of_notMem hz, mul_zero]

/-- `forwardShiftCLM p` maps `monomial p n` to `monomial p (n + 1)`. -/
@[simp]
theorem forwardShiftCLM_monomial (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    forwardShiftCLM p (DiskHardySpace.monomial p n) = DiskHardySpace.monomial p (n + 1) := by
  ext z hz
  rw [forwardShiftCLM_apply_of_mem _ hz, DiskHardySpace.monomial_apply_of_mem n hz,
    DiskHardySpace.monomial_apply_of_mem (n + 1) hz, pow_succ']

private lemma hp_pos {p : ℝ} [Fact (1 ≤ p)] : (0 : ℝ) < p :=
  lt_of_lt_of_le zero_lt_one Fact.out

private lemma radialMean_forwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    DiskHardySpace.radialMean p (forwardShiftCLM p f) r =
      r ^ p * DiskHardySpace.radialMean p f r := by
  rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]; exact hr.2
  rw [forwardShiftCLM_apply_of_mem f hm, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.1, norm_circleChar, mul_one,
    Real.mul_rpow hr.1 (norm_nonneg _)]

/-- `forwardShiftCLM p` is a linear isometry on `DiskHardySpace p`. -/
@[simp]
theorem norm_forwardShiftCLM_apply {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ‖forwardShiftCLM p f‖ = ‖f‖ := by
  have hp : 0 < p := hp_pos
  have h1 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean p (forwardShiftCLM p f) r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖forwardShiftCLM p f‖ ^ p)) :=
    DiskHardySpace.tendsto_radialMean (forwardShiftCLM p f)
  have h2 : Tendsto (fun r : ℝ ↦ r ^ p * DiskHardySpace.radialMean p f r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
    have hrp : Tendsto (fun r : ℝ ↦ r ^ p) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using ((Real.continuous_rpow_const hp.le).tendsto (1 : ℝ)).mono_left
        nhdsWithin_le_nhds
    simpa using hrp.mul (DiskHardySpace.tendsto_radialMean f)
  have hcongr : (fun r : ℝ ↦ DiskHardySpace.radialMean p (forwardShiftCLM p f) r) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ r ^ p * DiskHardySpace.radialMean p f r := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact radialMean_forwardShiftCLM p f hr
  have hpow : ‖forwardShiftCLM p f‖ ^ p = ‖f‖ ^ p :=
    tendsto_nhds_unique (h1.congr' hcongr) h2
  calc ‖forwardShiftCLM p f‖ = (‖forwardShiftCLM p f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (‖f‖ ^ p) ^ (1 / p) := by rw [hpow]
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The operator norm of `forwardShiftCLM p` is `1`. -/
@[simp]
theorem norm_forwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] : ‖forwardShiftCLM p‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_) ?_
  · rw [one_mul, norm_forwardShiftCLM_apply]
  · have h := (forwardShiftCLM p).le_opNorm (DiskHardySpace.monomial p 0)
    simpa using h

private lemma backwardShift_mul_id {p : ℝ} {f : DiskHardySpace p} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    z * Complex.backwardShift f z = f z - f 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [Complex.backwardShift_of_ne_zero _ hz0, mul_div_cancel₀ _ hz0]

private lemma radialMean_backwardShift_eq {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DiskHardySpace.radialMean p (Complex.backwardShift f) r =
      r ^ (-p) * DiskHardySpace.radialMean p ⇑(f - f 0 • DiskHardySpace.monomial p 0) r := by
  have hp : 0 < p := hp_pos
  rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hmc : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      norm_circleChar, mul_one]; exact hr1
  have hne : (r : ℂ) * circleChar θ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (circleChar_ne_zero θ)
  have heq : (f - f 0 • DiskHardySpace.monomial p 0) ((r : ℂ) * circleChar θ) =
      f ((r : ℂ) * circleChar θ) - f 0 := by
    rw [DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
      DiskHardySpace.monomial_apply_of_mem 0 hmc, pow_zero, mul_one]
  rw [Complex.backwardShift_of_ne_zero _ hne, ← heq]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_circleChar, mul_one,
    div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hr0.le) (norm_nonneg _), Real.inv_rpow hr0.le,
    Real.rpow_neg hr0.le]

private lemma satisfiesHardyBound_backwardShift {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    DiskHardySpace.SatisfiesHardyBound p (Complex.backwardShift f) := by
  have hp : 0 < p := hp_pos
  set g : DiskHardySpace p := f - f 0 • DiskHardySpace.monomial p 0
  have hdiff : DifferentiableOn ℂ (Complex.backwardShift f) (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn
  refine (DiskHardySpace.satisfiesHardyBound_iff p _).mpr
    ⟨(2 : ℝ) ^ p * ‖g‖ ^ p, fun r hr ↦ ?_⟩
  have hhalf : DiskHardySpace.radialMean p (Complex.backwardShift f) (1 / 2) ≤
      (2 : ℝ) ^ p * ‖g‖ ^ p := by
    rw [radialMean_backwardShift_eq f (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) ^ (-p) = (2 : ℝ) ^ p by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
    exact mul_le_mul_of_nonneg_left
      (DiskHardySpace.radialMean_le_norm_rpow g ⟨by norm_num, by norm_num⟩) (by positivity)
  rcases le_or_gt r (1 / 2) with hr_lo | hr_hi
  · exact (DiskHardySpace.radialMean_mono hp hdiff hr.1 hr_lo (by norm_num)).trans hhalf
  · have hr0 : 0 < r := by linarith
    rw [radialMean_backwardShift_eq f hr0 hr.2]
    have hrp : r ^ (-p) ≤ (2 : ℝ) ^ p := by
      rw [Real.rpow_neg hr0.le, ← Real.inv_rpow hr0.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hr0.le)
        (inv_le_of_inv_le₀ (by norm_num) (by linarith)) hp.le
    exact mul_le_mul hrp (DiskHardySpace.radialMean_le_norm_rpow g hr)
      (DiskHardySpace.radialMean_nonneg p g r) (by positivity)

private lemma norm_backwardShift_mk_eq {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ‖DiskHardySpace.mkOfDifferentiableOn (Complex.backwardShift f)
        (Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn)
        (satisfiesHardyBound_backwardShift f)‖ =
      ‖f - f 0 • DiskHardySpace.monomial p 0‖ := by
  have hp : 0 < p := hp_pos
  set Bf := DiskHardySpace.mkOfDifferentiableOn (Complex.backwardShift f)
    (Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn)
    (satisfiesHardyBound_backwardShift f)
  set g : DiskHardySpace p := f - f 0 • DiskHardySpace.monomial p 0
  have hcongr : (fun r : ℝ ↦ DiskHardySpace.radialMean p Bf r) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ r ^ (-p) * DiskHardySpace.radialMean p g r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    dsimp only [g]
    rw [← radialMean_backwardShift_eq f hr0 hr1]
    simp only [DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        norm_circleChar, mul_one]; exact hr1
    dsimp only [Bf]
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hm]
  have h2 : Tendsto (fun r : ℝ ↦ r ^ (-p) * DiskHardySpace.radialMean p g r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖g‖ ^ p)) := by
    have hrp : Tendsto (fun r : ℝ ↦ r ^ (-p)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r ^ (-p)) 1 :=
        Real.continuousAt_rpow_const (1 : ℝ) (-p) (Or.inl one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hrp.mul (DiskHardySpace.tendsto_radialMean g)
  have hpow : ‖Bf‖ ^ p = ‖g‖ ^ p :=
    tendsto_nhds_unique ((DiskHardySpace.tendsto_radialMean Bf).congr' hcongr) h2
  calc ‖Bf‖ = (‖Bf‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (‖g‖ ^ p) ^ (1 / p) := by rw [hpow]
    _ = ‖g‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The bounded linear backward shift operator `B f(z) = (f(z) - f(0)) / z` (`B f(0) = f'(0)`)
on `DiskHardySpace p`. -/
noncomputable def backwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskHardySpace.mkOfDifferentiableOn (Complex.backwardShift f)
        (Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn)
        (satisfiesHardyBound_backwardShift f)
      map_add' := fun f g ↦ DiskHardySpace.ext fun z hz ↦ by
        rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.add_apply,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
        by_cases hz0 : z = 0
        · subst hz0
          simp only [Complex.backwardShift_zero]
          have hfg : ⇑(f + g) = (⇑f : ℂ → ℂ) + (⇑g : ℂ → ℂ) :=
            funext fun w ↦ DiskHardySpace.add_apply f g w
          rw [hfg, deriv_add (f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
            (g.differentiableOn.differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))]
        · simp only [Complex.backwardShift_of_ne_zero _ hz0, DiskHardySpace.add_apply]
          ring
      map_smul' := fun c f ↦ DiskHardySpace.ext fun z hz ↦ by
        rw [RingHom.id_apply, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          DiskHardySpace.smul_apply, DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
        by_cases hz0 : z = 0
        · subst hz0
          simp only [Complex.backwardShift_zero]
          have hcf : ⇑(c • f) = fun w ↦ c * f w :=
            funext fun w ↦ DiskHardySpace.smul_apply c f w
          rw [hcf, deriv_const_mul c (f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))]
        · simp only [Complex.backwardShift_of_ne_zero _ hz0, DiskHardySpace.smul_apply]
          ring }
    2 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_backwardShift_mk_eq f]
      have h0 : ‖f 0‖ ≤ ‖f‖ := by
        simpa using DiskHardySpace.norm_apply_le f (mem_ball_self zero_lt_one)
      calc ‖f - f 0 • DiskHardySpace.monomial p 0‖
          ≤ ‖f‖ + ‖f 0 • DiskHardySpace.monomial p 0‖ := norm_sub_le _ _
        _ = ‖f‖ + ‖f 0‖ := by rw [norm_smul, DiskHardySpace.norm_monomial, mul_one]
        _ ≤ 2 * ‖f‖ := by linarith

@[simp]
theorem backwardShiftCLM_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    backwardShiftCLM p f z = Complex.backwardShift f z := by
  change DiskHardySpace.mkOfDifferentiableOn (Complex.backwardShift f)
    (Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn)
    (satisfiesHardyBound_backwardShift f) z = Complex.backwardShift f z
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem backwardShiftCLM_apply_of_notMem {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    backwardShiftCLM p f z = 0 := by
  change DiskHardySpace.mkOfDifferentiableOn (Complex.backwardShift f)
    (Complex.differentiableOn_backwardShift zero_lt_one f.differentiableOn)
    (satisfiesHardyBound_backwardShift f) z = 0
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Norm identity `‖B f‖ = ‖f - f(0) • 1‖` on `DiskHardySpace p`. -/
theorem norm_backwardShiftCLM_eq (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    ‖backwardShiftCLM p f‖ = ‖f - f 0 • DiskHardySpace.monomial p 0‖ :=
  norm_backwardShift_mk_eq f

/-- Coarse operator norm bound `‖backwardShiftCLM p‖ ≤ 2`. -/
theorem norm_backwardShiftCLM_le_two (p : ℝ) [Fact (1 ≤ p)] :
    ‖backwardShiftCLM p‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- `B ∘ S = id` on `DiskHardySpace p`. -/
@[simp]
theorem backwardShiftCLM_comp_forwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] :
    (backwardShiftCLM p).comp (forwardShiftCLM p) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext f z hz
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    backwardShiftCLM_apply_of_mem _ hz]
  by_cases hz0 : z = 0
  · subst hz0
    rw [Complex.backwardShift_zero]
    have hsf : (⇑(forwardShiftCLM p f) : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w * f w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      exact forwardShiftCLM_apply_of_mem f hw
    rw [hsf.deriv_eq]
    have hd : HasDerivAt (fun w : ℂ ↦ w * f w) (1 * f 0 + 0 * deriv f 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    simpa using hd.deriv
  · rw [Complex.backwardShift_of_ne_zero _ hz0,
      forwardShiftCLM_apply_of_mem f (mem_ball_self zero_lt_one), zero_mul, sub_zero,
      forwardShiftCLM_apply_of_mem f hz, mul_div_cancel_left₀ _ hz0]

@[simp]
theorem backwardShiftCLM_forwardShiftCLM_apply {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) :
    backwardShiftCLM p (forwardShiftCLM p f) = f :=
  DFunLike.congr_fun (backwardShiftCLM_comp_forwardShiftCLM p) f

/-- `S (B f) = f - f(0) • 1` on `DiskHardySpace p`. -/
theorem forwardShiftCLM_backwardShiftCLM_apply {p : ℝ} [Fact (1 ≤ p)]
    (f : DiskHardySpace p) :
    forwardShiftCLM p (backwardShiftCLM p f) = f - f 0 • DiskHardySpace.monomial p 0 := by
  ext z hz
  rw [forwardShiftCLM_apply_of_mem _ hz, backwardShiftCLM_apply_of_mem f hz,
    backwardShift_mul_id hz, DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
    DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one]

/-- Invariance of `B` under adding constants. -/
@[simp]
theorem backwardShiftCLM_monomial_zero (p : ℝ) [Fact (1 ≤ p)] :
    backwardShiftCLM p (DiskHardySpace.monomial p 0) = 0 := by
  have h := norm_backwardShiftCLM_eq p (DiskHardySpace.monomial p 0)
  rw [DiskHardySpace.monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero, one_smul,
    sub_self, norm_zero] at h
  exact norm_eq_zero.mp h

/-- `backwardShiftCLM p` shifts `monomial p (n + 1)` down to `monomial p n`. -/
@[simp]
theorem backwardShiftCLM_monomial_succ (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    backwardShiftCLM p (DiskHardySpace.monomial p (n + 1)) = DiskHardySpace.monomial p n := by
  rw [← forwardShiftCLM_monomial p n, backwardShiftCLM_forwardShiftCLM_apply]

/-- Taylor coefficients of `B f` are the shifted Taylor coefficients of `f`. -/
theorem taylorCoeffCLM_backwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] (n : ℕ)
    (f : DiskHardySpace p) :
    DiskHardySpace.taylorCoeffCLM p n (backwardShiftCLM p f) =
      DiskHardySpace.taylorCoeffCLM p (n + 1) f := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ DiskHardySpace.taylorCoeffCLM p (k + 1) f * z ^ k)
        (backwardShiftCLM p f z) := fun z hz ↦ by
    rw [backwardShiftCLM_apply_of_mem f hz]
    simpa [DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv] using
      Complex.hasSum_taylorCoeff_backwardShift f.differentiableOn hz
  let S : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ DiskHardySpace.taylorCoeffCLM p (k + 1) f
  let r₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hrad : (r₀ : ℝ≥0∞) ≤ S.radius := by
    refine S.le_radius_of_bound ((3 : ℝ) ^ (1 / p) * 2 * ‖f‖) (r := r₀) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hb := DiskHardySpace.norm_taylorCoeff_le_of_radius f (k + 1) (r := 1 / 2)
      (by norm_num) (by norm_num)
    rw [← DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv] at hb
    rw [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hb
    have hmul : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k = 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, mul_one]
    calc ‖DiskHardySpace.taylorCoeffCLM p (k + 1) f‖ * (r₀ : ℝ) ^ k
        ≤ ((3 : ℝ) ^ (1 / p) * 2 ^ (k + 1) * ‖f‖) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (3 : ℝ) ^ (1 / p) * (2 ^ (k + 1) * (1 / 2 : ℝ) ^ k) * ‖f‖ := by ring
      _ = (3 : ℝ) ^ (1 / p) * 2 * ‖f‖ := by rw [hmul]
  have hrpos : (0 : ℝ≥0∞) < r₀ := ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (by norm_num))
  have hp1 : HasFPowerSeriesAt (backwardShiftCLM p f) S 0 :=
    (((S.hasFPowerSeriesOnBall (hrpos.trans_le hrad)).mono hrpos hrad).hasFPowerSeriesAt).congr <|
      by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
        simpa [FormalMultilinearSeries.sum, S, FormalMultilinearSeries.ofScalars_apply_eq,
          smul_eq_mul, mul_comm] using (hsum w hw).tsum_eq
  let T : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦
      DiskHardySpace.taylorCoeffCLM p k (backwardShiftCLM p f)
  have hradT : (r₀ : ℝ≥0∞) ≤ T.radius := by
    refine T.le_radius_of_bound ((3 : ℝ) ^ (1 / p) * ‖backwardShiftCLM p f‖) (r := r₀) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hb := DiskHardySpace.norm_taylorCoeff_le_of_radius (backwardShiftCLM p f) k (r := 1 / 2)
      (by norm_num) (by norm_num)
    rw [← DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv] at hb
    rw [show (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hb
    calc ‖DiskHardySpace.taylorCoeffCLM p k (backwardShiftCLM p f)‖ * (r₀ : ℝ) ^ k
        ≤ ((3 : ℝ) ^ (1 / p) * 2 ^ k * ‖backwardShiftCLM p f‖) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (3 : ℝ) ^ (1 / p) * (2 ^ k * (1 / 2 : ℝ) ^ k) * ‖backwardShiftCLM p f‖ := by ring
      _ = (3 : ℝ) ^ (1 / p) * ‖backwardShiftCLM p f‖ := by
          rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, mul_one]
  have hp2 : HasFPowerSeriesAt (backwardShiftCLM p f) T 0 :=
    (((T.hasFPowerSeriesOnBall (hrpos.trans_le hradT)).mono hrpos hradT).hasFPowerSeriesAt).congr <|
      by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
        simpa [FormalMultilinearSeries.sum, T, FormalMultilinearSeries.ofScalars_apply_eq,
          smul_eq_mul, mul_comm] using
            (DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow (backwardShiftCLM p f) hw).tsum_eq
  simpa [T, S, FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s n (fun _ ↦ 1))
      (hp2.eq_formalMultilinearSeries hp1)

/-- Taylor coefficients of `B^n f` are `taylorCoeffCLM p (k + n) f`. -/
theorem taylorCoeffCLM_backwardShiftCLM_pow (p : ℝ) [Fact (1 ≤ p)] (n k : ℕ)
    (f : DiskHardySpace p) :
    DiskHardySpace.taylorCoeffCLM p k ((backwardShiftCLM p ^ n) f) =
      DiskHardySpace.taylorCoeffCLM p (k + n) f := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      taylorCoeffCLM_backwardShiftCLM, ih (k + 1)]
    rw [show k + 1 + n = k + (n + 1) by omega]

/-- `(B^(n + 1)) ∘ S = B^n` on `DiskHardySpace p`. -/
theorem backwardShiftCLM_pow_succ_comp_forwardShiftCLM (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) :
    (backwardShiftCLM p ^ (n + 1)).comp (forwardShiftCLM p) = backwardShiftCLM p ^ n := by
  rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    backwardShiftCLM_comp_forwardShiftCLM, ContinuousLinearMap.comp_id]

/-- Boundary `Lp` identity `boundaryLp p (S f) θ =ᵐ circleChar θ * boundaryLp p f θ`. -/
theorem boundaryLp_forwardShiftCLM_ae_eq (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    (DiskHardySpace.boundaryLp p (forwardShiftCLM p f) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦
        circleChar θ * (DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ := by
  have hp : 0 < p := hp_pos
  let _ : Fact (0 < p) := ⟨hp⟩
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp p (forwardShiftCLM p f),
    DiskHardySpace.radialLimit_ae_eq_boundaryLp p f,
    DiskHardySpace.ae_tendsto_radialLimit (forwardShiftCLM p f),
    DiskHardySpace.ae_tendsto_radialLimit f] with θ h1 h2 hlim1 hlim2
  rw [← h1, ← h2]
  have hlim_mul : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ * f ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (circleChar θ * DiskHardySpace.radialLimit f θ)) := by
    have hr1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
        (𝓝 (circleChar θ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const (circleChar θ)).mono_left
        nhdsWithin_le_nhds
    exact hr1.mul hlim2
  have hcongr : (fun r : ℝ ↦ forwardShiftCLM p f ((r : ℂ) * circleChar θ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ (r : ℂ) * circleChar θ * f ((r : ℂ) * circleChar θ) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    exact forwardShiftCLM_apply_of_mem f hm
  exact tendsto_nhds_unique (hlim1.congr' hcongr) hlim_mul

/-- Boundary `Lp` identity `circleChar θ * boundaryLp p (B f) θ =ᵐ boundaryLp p f θ - f 0`. -/
theorem boundaryLp_backwardShiftCLM_ae_eq (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    (fun θ ↦ circleChar θ *
        (DiskHardySpace.boundaryLp p (backwardShiftCLM p f) : AddCircle (1 : ℝ) → ℂ) θ)
      =ᵐ[unitCircleMeasure] fun θ ↦
        (DiskHardySpace.boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ - f 0 := by
  have hp : 0 < p := hp_pos
  let _ : Fact (0 < p) := ⟨hp⟩
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp p (backwardShiftCLM p f),
    DiskHardySpace.radialLimit_ae_eq_boundaryLp p f,
    DiskHardySpace.ae_tendsto_radialLimit (backwardShiftCLM p f),
    DiskHardySpace.ae_tendsto_radialLimit f] with θ h1 h2 hlim1 hlim2
  rw [← h1, ← h2]
  have hlim_lhs : Tendsto (fun r : ℝ ↦
      ((r : ℂ) * circleChar θ) * backwardShiftCLM p f ((r : ℂ) * circleChar θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (circleChar θ * DiskHardySpace.radialLimit (backwardShiftCLM p f) θ)) := by
    have hr1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
        (𝓝 (circleChar θ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const (circleChar θ)).mono_left
        nhdsWithin_le_nhds
    exact hr1.mul hlim1
  have hcongr : (fun r : ℝ ↦
      ((r : ℂ) * circleChar θ) * backwardShiftCLM p f ((r : ℂ) * circleChar θ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ f ((r : ℂ) * circleChar θ) - f 0 := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    rw [backwardShiftCLM_apply_of_mem f hm, backwardShift_mul_id hm]
  exact tendsto_nhds_unique (hlim_lhs.congr' hcongr) (hlim2.sub tendsto_const_nhds)

end Shifts

end Papers.arxiv_2605_10469
