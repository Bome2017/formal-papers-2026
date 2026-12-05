module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import PaperLib.Analysis.ODE.MeasureDifferential.Spectrum
public import PaperLib.Analysis.ODE.MeasureDifferential.WeakStarContinuity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

/-!
# Variational Balls, Spheres, and Ball–Sphere Suprema Identities

Formalization of the variational formulation on `L^p([0, 1])` and `RadonSignedMeasure [0, 1]`
spheres and balls, monotonicity of eigenvalue sums, and equality of sphere and ball suprema from
`arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.radonMeasureOfLp`, `Papers.arxiv_2603_06019.mdeEigSum`,
  `Papers.arxiv_2603_06019.potEigSum`
* `Papers.arxiv_2603_06019.lpSphere`, `Papers.arxiv_2603_06019.lpBall`,
  `Papers.arxiv_2603_06019.measureSphere`, `Papers.arxiv_2603_06019.measureBall`
* `Papers.arxiv_2603_06019.maxEigSumL1`, `Papers.arxiv_2603_06019.maxEigSumBallL1`,
  `Papers.arxiv_2603_06019.maxEigSumMeasureSphere`,
  `Papers.arxiv_2603_06019.maxEigSumMeasureBall`,
  `Papers.arxiv_2603_06019.maxEigSumLp`, `Papers.arxiv_2603_06019.maxEigSumBallLp`
* `Papers.arxiv_2603_06019.maxEigSumBallLp_eq_maxEigSumLp`,
  `Papers.arxiv_2603_06019.maxEigSumBallL1_eq_maxEigSumL1`,
  `Papers.arxiv_2603_06019.maxEigSumMeasureBall_eq_maxEigSumMeasureSphere`

## Source correspondence

* `sum-max-v1.tex`: `\label{Mr1}` (lines 320–329),
  `\label{i}` (line 353), `\label{mandmde}` Dirac sphere membership (line 389),
  `\label{cri-eq}` and `\label{Mrp}` (lines 453–461).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Any element `q ∈ L^p([0, 1])` (`1 ≤ p`) is integrable on `[0, 1]`. -/
theorem integrableOn_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn (q : ℝ → ℝ) (Icc (0 : ℝ) 1) volume :=
  memLp_one_iff_integrable.mp ((Lp.memLp q).mono_exponent Fact.out)

/-- Canonical embedding of an `L^p([0, 1])` potential (`1 ≤ p`) as a signed Radon measure on
`[0, 1]`. -/
def radonMeasureOfLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) : RadonSignedMeasure (Icc (0 : ℝ) 1) :=
  ODE.radonSignedMeasureOfIntegrable (integrableOn_of_lp q)

theorem radonMeasureOfLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    radonMeasureOfLp q = ODE.radonSignedMeasureOfIntegrable (integrableOn_of_lp q) := by
  unfold radonMeasureOfLp; rfl

@[simp]
theorem radonMeasureOfLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)))
    {s : Set (Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    radonMeasureOfLp q s = ∫ t in Subtype.val '' s, (q : ℝ → ℝ) t := by
  rw [radonMeasureOfLp_def]
  exact ODE.radonSignedMeasureOfIntegrable_apply (integrableOn_of_lp q) hs
/-- Total variation norm of `radonMeasureOfLp q` for `q ∈ L^1([0, 1])` equals `‖q‖`. -/
theorem norm_radonMeasureOfLp_one (q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖radonMeasureOfLp q‖ = ‖q‖ := by
  rw [radonMeasureOfLp_def, ODE.norm_radonSignedMeasureOfIntegrable, Lp.norm_def,
    toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable q)]
  simp [Real.norm_eq_abs]
/-- Total variation norm of `radonMeasureOfLp q` is bounded by `‖q‖` for `1 ≤ p ≤ ∞`. -/
theorem norm_radonMeasureOfLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖radonMeasureOfLp q‖ ≤ ‖q‖ := by
  rw [radonMeasureOfLp_def, ODE.norm_radonSignedMeasureOfIntegrable, Lp.norm_def]
  have h1 : (∫ t in Icc (0 : ℝ) 1, |(q : ℝ → ℝ) t|) =
      (eLpNorm (q : ℝ → ℝ) 1 (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable q)]
    simp [Real.norm_eq_abs]
  rw [h1]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (f := (q : ℝ → ℝ))
    (Fact.out : (1 : ℝ≥0∞) ≤ p) zero_lt_one
  simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top q) hle
/-- Weak* pairing of `radonMeasureOfLp q` with a continuous test function on `[0, 1]`. -/
theorem toWeakDualIcc_radonMeasureOfLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (g : C(Icc (0 : ℝ) 1, ℝ)) :
    ODE.toWeakDualIcc (radonMeasureOfLp q) g =
      ∫ t in Icc (0 : ℝ) 1, (q : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t) := by
  rw [ODE.toWeakDualIcc_apply, MeasureTheory.signedRieszMarkovEquiv_symm_apply,
    radonMeasureOfLp_def, ODE.toContinuousMapDual_radonSignedMeasureOfIntegrable_proj]
/-- `L^1` convergence on `[0, 1]` implies weak* convergence in `RadonSignedMeasure [0, 1]`. -/
theorem tendsto_toWeakDualIcc_radonMeasureOfLp {ι : Type*} {l : Filter ι}
    {q : ι → Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    {q₀ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))} (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun i ↦ ODE.toWeakDualIcc (radonMeasureOfLp (q i))) l
      (𝓝 (ODE.toWeakDualIcc (radonMeasureOfLp q₀))) := by
  rw [ODE.tendsto_toWeakDualIcc_iff]
  intro g
  have hg_cont : Continuous (fun t : ℝ ↦ g (Set.projIcc 0 1 zero_le_one t)) :=
    g.continuous.comp continuous_projIcc
  have hbound : ∀ i, |MeasureTheory.signedRieszMarkovEquiv.symm (radonMeasureOfLp (q i)) g -
      MeasureTheory.signedRieszMarkovEquiv.symm (radonMeasureOfLp q₀) g| ≤
      ‖g‖ * ‖q i - q₀‖ := by
    intro i
    rw [← ODE.toWeakDualIcc_apply, ← ODE.toWeakDualIcc_apply,
      toWeakDualIcc_radonMeasureOfLp_apply, toWeakDualIcc_radonMeasureOfLp_apply,
      ← integral_sub ((integrableOn_of_lp (q i)).mul_continuousOn hg_cont.continuousOn
        isCompact_Icc) ((integrableOn_of_lp q₀).mul_continuousOn hg_cont.continuousOn
        isCompact_Icc)]
    calc |∫ t in Icc (0 : ℝ) 1,
          ((q i : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t) -
            (q₀ : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t))|
        ≤ ∫ t in Icc (0 : ℝ) 1,
            |(q i : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t) -
              (q₀ : ℝ → ℝ) t * g (Set.projIcc 0 1 zero_le_one t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖g‖ * |(q i - q₀ : Lp ℝ 1 _) t| := by
          refine integral_mono_ae
            (((integrableOn_of_lp (q i)).mul_continuousOn hg_cont.continuousOn
              isCompact_Icc).sub ((integrableOn_of_lp q₀).mul_continuousOn
              hg_cont.continuousOn isCompact_Icc)).norm
            ((integrableOn_of_lp (q i - q₀)).norm.const_mul ‖g‖) ?_
          filter_upwards [Lp.coeFn_sub (q i) q₀] with t ht
          rw [← sub_mul, abs_mul, mul_comm, ht, Pi.sub_apply]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (abs_nonneg _)
      _ = ‖g‖ * ‖q i - q₀‖ := by
          rw [integral_const_mul, Lp.norm_def, toReal_eLpNorm,
            lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable (q i - q₀))]
          simp [Real.norm_eq_abs]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa [Real.norm_eq_abs] using hbound i) ?_
  simpa using (tendsto_const_nhds (x := ‖g‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hq)
/-- Sum of the first two Dirichlet MDE eigenvalues `λ₁(μ) + λ₂(μ)` on `[0, 1]`. -/
def mdeEigSum (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) : ℝ :=
  ODE.mdeEigenvalue zero_lt_one μ 0 + ODE.mdeEigenvalue zero_lt_one μ 1
theorem mdeEigSum_def (μ : RadonSignedMeasure (Icc (0 : ℝ) 1)) :
    mdeEigSum μ = ODE.mdeEigenvalue zero_lt_one μ 0 + ODE.mdeEigenvalue zero_lt_one μ 1 := by
  unfold mdeEigSum; rfl
/-- Sum of the first two Dirichlet Sturm–Liouville eigenvalues `λ₁(q) + λ₂(q)` for
`q ∈ L^p([0, 1])` (`1 ≤ p`, extended by `0` for `p < 1`). -/
def potEigSum {p : ℝ≥0∞} (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  if hp : 1 ≤ p then
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    mdeEigSum (radonMeasureOfLp q)
  else 0
theorem potEigSum_def {p : ℝ≥0∞} (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    potEigSum q = if hp : 1 ≤ p then
      let _ : Fact (1 ≤ p) := ⟨hp⟩
      mdeEigSum (radonMeasureOfLp q)
    else 0 := by
  unfold potEigSum; rfl
@[simp]
theorem potEigSum_of_one_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    potEigSum q = mdeEigSum (radonMeasureOfLp q) := by
  rw [potEigSum_def, dite_eq_left (Fact.out : 1 ≤ p)]
/-- Continuity of `potEigSum` on `L^1([0, 1])` via weak* spectral continuity. -/
theorem tendsto_potEigSum_L1 {ι : Type*} {l : Filter ι}
    {q : ι → Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    {q₀ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))} (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun i ↦ potEigSum (q i)) l (𝓝 (potEigSum q₀)) := by
  have hcont : Continuous (potEigSum (p := 1)) := by
    rw [continuous_iff_seqContinuous]
    intro u u₀ hu
    have hw := tendsto_toWeakDualIcc_radonMeasureOfLp hu
    have h0 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hw 0
    have h1 := ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hw 1
    simpa only [Function.comp_def, potEigSum_of_one_le, mdeEigSum_def,
      ODE.mdeEigenvalue_def] using h0.add h1
  exact (hcont.tendsto q₀).comp hq
/-- Sphere `S_p[r] = {q ∈ L^p([0, 1]) : ‖q‖_p = r}`. -/
def lpSphere (p : ℝ≥0∞) (r : ℝ) : Set (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :=
  {q | ‖q‖ = r}
theorem lpSphere_def (p : ℝ≥0∞) (r : ℝ) :
    lpSphere p r = {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) | ‖q‖ = r} := by
  unfold lpSphere; rfl
@[simp]
theorem mem_lpSphere_iff {p : ℝ≥0∞} {r : ℝ}
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    q ∈ lpSphere p r ↔ ‖q‖ = r := by
  rw [lpSphere_def]; rfl
/-- Closed ball `B_p[r] = {q ∈ L^p([0, 1]) : ‖q‖_p ≤ r}`. -/
def lpBall (p : ℝ≥0∞) (r : ℝ) : Set (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :=
  {q | ‖q‖ ≤ r}
theorem lpBall_def (p : ℝ≥0∞) (r : ℝ) :
    lpBall p r = {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) | ‖q‖ ≤ r} := by
  unfold lpBall; rfl
@[simp]
theorem mem_lpBall_iff {p : ℝ≥0∞} {r : ℝ}
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    q ∈ lpBall p r ↔ ‖q‖ ≤ r := by
  rw [lpBall_def]; rfl
/-- Total-variation sphere `{μ ∈ RadonSignedMeasure [0, 1] : ‖μ‖ = r}`. -/
def measureSphere (r : ℝ) : Set (RadonSignedMeasure (Icc (0 : ℝ) 1)) :=
  {μ | ‖μ‖ = r}
theorem measureSphere_def (r : ℝ) :
    measureSphere r = {μ : RadonSignedMeasure (Icc (0 : ℝ) 1) | ‖μ‖ = r} := by
  unfold measureSphere; rfl
@[simp]
theorem mem_measureSphere_iff {r : ℝ} {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} :
    μ ∈ measureSphere r ↔ ‖μ‖ = r := by
  rw [measureSphere_def]; rfl
/-- Total-variation ball `{μ ∈ RadonSignedMeasure [0, 1] : ‖μ‖ ≤ r}`. -/
def measureBall (r : ℝ) : Set (RadonSignedMeasure (Icc (0 : ℝ) 1)) :=
  {μ | ‖μ‖ ≤ r}

theorem measureBall_def (r : ℝ) :
    measureBall r = {μ : RadonSignedMeasure (Icc (0 : ℝ) 1) | ‖μ‖ ≤ r} := by
  unfold measureBall; rfl

@[simp]
theorem mem_measureBall_iff {r : ℝ} {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} :
    μ ∈ measureBall r ↔ ‖μ‖ ≤ r := by
  rw [measureBall_def]; rfl

/-- Each unit Dirac mass `δ_a` (`a ∈ [0, 1]`) has total variation `1`, and `r • δ_a` lies on
`measureSphere r` for `0 ≤ r`. -/
theorem norm_dirac_Icc (a : Icc (0 : ℝ) 1) :
    ‖RadonSignedMeasure.dirac a‖ = 1 :=
  RadonSignedMeasure.norm_dirac a

theorem smul_dirac_mem_measureSphere {r : ℝ} (hr : 0 ≤ r) (a : Icc (0 : ℝ) 1) :
    r • RadonSignedMeasure.dirac a ∈ measureSphere r := by
  rw [mem_measureSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_dirac_Icc,
    mul_one]

/-- Supremum `\check{\mathbf{M}}(r)` of `λ₁(q) + λ₂(q)` over the `L^1` sphere `S_1[r]`. -/
def maxEigSumL1 (r : ℝ) : ℝ :=
  sSup (potEigSum '' lpSphere 1 r)

theorem maxEigSumL1_def (r : ℝ) :
    maxEigSumL1 r = sSup (potEigSum '' lpSphere 1 r) := by
  unfold maxEigSumL1; rfl

/-- Supremum of `λ₁(q) + λ₂(q)` over the `L^1` ball `B_1[r]`. -/
def maxEigSumBallL1 (r : ℝ) : ℝ :=
  sSup (potEigSum '' lpBall 1 r)

theorem maxEigSumBallL1_def (r : ℝ) :
    maxEigSumBallL1 r = sSup (potEigSum '' lpBall 1 r) := by
  unfold maxEigSumBallL1; rfl

/-- Supremum of `λ₁(μ) + λ₂(μ)` over the total-variation sphere `{μ : ‖μ‖ = r}`. -/
def maxEigSumMeasureSphere (r : ℝ) : ℝ :=
  sSup (mdeEigSum '' measureSphere r)

theorem maxEigSumMeasureSphere_def (r : ℝ) :
    maxEigSumMeasureSphere r = sSup (mdeEigSum '' measureSphere r) := by
  unfold maxEigSumMeasureSphere; rfl

/-- Supremum of `λ₁(μ) + λ₂(μ)` over the total-variation ball `{μ : ‖μ‖ ≤ r}`. -/
def maxEigSumMeasureBall (r : ℝ) : ℝ :=
  sSup (mdeEigSum '' measureBall r)

theorem maxEigSumMeasureBall_def (r : ℝ) :
    maxEigSumMeasureBall r = sSup (mdeEigSum '' measureBall r) := by
  unfold maxEigSumMeasureBall; rfl

/-- Supremum `\check{\mathbf{M}}_p(r)` of `λ₁(q) + λ₂(q)` over `S_p[r]`. -/
def maxEigSumLp (p : ℝ≥0∞) (r : ℝ) : ℝ :=
  sSup (potEigSum '' lpSphere p r)

theorem maxEigSumLp_def (p : ℝ≥0∞) (r : ℝ) :
    maxEigSumLp p r = sSup (potEigSum '' lpSphere p r) := by
  unfold maxEigSumLp; rfl

/-- Supremum of `λ₁(q) + λ₂(q)` over `B_p[r]`. -/
def maxEigSumBallLp (p : ℝ≥0∞) (r : ℝ) : ℝ :=
  sSup (potEigSum '' lpBall p r)

theorem maxEigSumBallLp_def (p : ℝ≥0∞) (r : ℝ) :
    maxEigSumBallLp p r = sSup (potEigSum '' lpBall p r) := by
  unfold maxEigSumBallLp; rfl

/-! ### Monotonicity and Uniform Upper Bound -/

/-- Antitone dependence of `λ₁(μ) + λ₂(μ)` on the measure `μ`. -/
theorem mdeEigSum_le_of_le {μ₁ μ₂ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hle : μ₁ ≤ μ₂) :
    mdeEigSum μ₂ ≤ mdeEigSum μ₁ := by
  rw [mdeEigSum_def, mdeEigSum_def, ODE.mdeEigenvalue_def, ODE.mdeEigenvalue_def,
    ODE.mdeEigenvalue_def, ODE.mdeEigenvalue_def]
  exact add_le_add (ODE.courantFischer_sturmForm_le_of_le zero_lt_one hle 0)
    (ODE.courantFischer_sturmForm_le_of_le zero_lt_one hle 1)

/-- Antitone dependence of `λ₁(q) + λ₂(q)` on the potential `q ∈ L^p([0, 1])`. -/
theorem potEigSum_le_of_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q₁ q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} (hle : q₁ ≤ q₂) :
    potEigSum q₂ ≤ potEigSum q₁ := by
  have hae : (q₁ : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (q₂ : ℝ → ℝ) :=
    (Lp.coeFn_le q₁ q₂).mpr hle
  rw [potEigSum_of_one_le, potEigSum_of_one_le, mdeEigSum_def, mdeEigSum_def,
    ODE.mdeEigenvalue_def, ODE.mdeEigenvalue_def, ODE.mdeEigenvalue_def, ODE.mdeEigenvalue_def,
    radonMeasureOfLp_def, radonMeasureOfLp_def]
  exact add_le_add
    (ODE.courantFischer_sturmForm_le_of_density_ae_le zero_lt_one
      (integrableOn_of_lp q₁) (integrableOn_of_lp q₂) hae 0)
    (ODE.courantFischer_sturmForm_le_of_density_ae_le zero_lt_one
      (integrableOn_of_lp q₁) (integrableOn_of_lp q₂) hae 1)

/-- Replacing `q` by `-|q|` increases (or keeps equal) `λ₁(q) + λ₂(q)`. -/
theorem potEigSum_le_neg_abs {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    potEigSum q ≤ potEigSum (-|q|) :=
  potEigSum_le_of_le (neg_le.mp (neg_le_abs q))

private lemma exists_sineMode_H10 (k : ℕ) (hk : 0 < k) :
    ∃ u : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ t : Icc (0 : ℝ) 1,
        ODE.h10RepL zero_lt_one u t = Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * t.1)) ∧
      ‖TauCeti.W1p0.valueL u‖ = 1 := by
  let c : ℝ := (k : ℝ) * Real.pi
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  let y : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.sin (c * t)
  let dy : ℝ → ℝ := fun t ↦ Real.sqrt 2 * c * Real.cos (c * t)
  have hy_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (dy t) (Icc (0 : ℝ) 1) t := fun t _ ↦
    ((((Real.hasDerivAt_sin (c * t)).scomp t ((hasDerivAt_id t).const_mul c)).const_mul
      (Real.sqrt 2)).congr_deriv (by dsimp [dy]; ring)).hasDerivWithinAt
  have hdy_c : ContinuousOn dy (Icc (0 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
  have hdy_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt dy (0 - c ^ 2 * y t) t := fun t _ ↦
    (((Real.hasDerivAt_cos (c * t)).scomp t ((hasDerivAt_id t).const_mul c)).const_mul
      (Real.sqrt 2 * c)).congr_deriv (by dsimp [y]; ring)
  have hq : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc (0 : ℝ) 1) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hsol_q := ODE.isMeasureDiffEqSol_of_classical zero_le_one hq IntervalIntegrable.zero
    hy_d hdy_c hdy_d
  have hsol : ODE.IsMeasureDiffEqSol 0 1
      ((0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) + c ^ 2 • ODE.lebesgueIcc 0 1)
      0 y dy 0 (Real.sqrt 2 * c) := by
    have hmu : ODE.radonSignedMeasureOfIntegrable hq =
        (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) + c ^ 2 • ODE.lebesgueIcc 0 1 := by
      ext s hs
      change (ODE.radonSignedMeasureOfIntegrable hq) s =
        (((0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) + c ^ 2 • ODE.lebesgueIcc 0 1) s)
      rw [zero_add, RadonSignedMeasure.smul_apply, ODE.lebesgueIcc_def,
        ODE.radonSignedMeasureOfIntegrable_apply hq hs,
        ODE.radonSignedMeasureOfIntegrable_apply _ hs,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
    rw [← hmu]; simpa [y, dy] using hsol_q
  obtain ⟨u, huy, _⟩ := ODE.sturmForm_eq_zero_of_isMeasureDiffEqSol zero_lt_one hsol (by
    dsimp [y, c]
    rw [mul_one, show (k : ℝ) * Real.pi = ↑k * Real.pi from rfl, Real.sin_nat_mul_pi, mul_zero])
  refine ⟨u, huy, ?_⟩
  have hnorm_sq : ‖TauCeti.W1p0.valueL u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one]
    have hcongr : EqOn
        (fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
          ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t))
        (fun t ↦ 2 * Real.sin (c * t) ^ 2) (uIcc 0 1) := by
      intro t ht
      dsimp only
      have htIcc : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
      rw [Set.projIcc_of_mem zero_le_one htIcc, huy ⟨t, htIcc⟩]
      dsimp [y]; rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two, sq]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t ↦ t - Real.sin (2 * c * t) / (2 * c)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (2 * Real.sin (c * t) ^ 2) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s ↦ s) 1 t := hasDerivAt_id t
      have hd2 : HasDerivAt (fun s ↦ Real.sin (2 * c * s) / (2 * c))
          (Real.cos (2 * c * t)) t := by
        have hs2 := (Real.hasDerivAt_sin (2 * c * t)).scomp t
          ((hasDerivAt_id t).const_mul (2 * c))
        simpa [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hc_pos.ne')] using
          hs2.div_const (2 * c)
      refine (hd1.sub hd2).congr_deriv ?_
      have hcos : Real.cos (2 * c * t) = 1 - 2 * Real.sin (c * t) ^ 2 := by
        rw [show 2 * c * t = 2 * (c * t) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (c * t)]
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F, c]
    have hs1 : Real.sin (2 * ((k : ℝ) * Real.pi)) = 0 := by
      rw [show 2 * ((k : ℝ) * Real.pi) = ↑(2 * k) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [hs1]
  nlinarith [norm_nonneg (TauCeti.W1p0.valueL u)]

private lemma inner_sineModes_eq_zero {j k : ℕ} (hjk : j ≠ k)
    {u v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu : ∀ t : Icc (0 : ℝ) 1,
      ODE.h10RepL zero_lt_one u t = Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * t.1))
    (hv : ∀ t : Icc (0 : ℝ) 1,
      ODE.h10RepL zero_lt_one v t = Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * t.1)) :
    ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ = 0 := by
  rw [ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one]
  let a : ℝ := (j : ℝ) * Real.pi
  let b : ℝ := (k : ℝ) * Real.pi
  have hab_sub : a - b ≠ 0 := by
    dsimp [a, b]; rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hjk)) Real.pi_ne_zero
  have hab_add : a + b ≠ 0 := by
    dsimp [a, b]; rw [← add_mul]
    have : 0 < (j : ℝ) + (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hk : 0 < k := Nat.pos_of_ne_zero hjk.symm
        positivity
      · positivity
    exact mul_ne_zero this.ne' Real.pi_ne_zero
  have hcongr : EqOn
      (fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one v (Set.projIcc 0 1 zero_le_one t))
      (fun t ↦ 2 * (Real.sin (a * t) * Real.sin (b * t))) (uIcc 0 1) := by
    intro t ht
    dsimp only
    have htIcc : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    rw [Set.projIcc_of_mem zero_le_one htIcc, hu ⟨t, htIcc⟩, hv ⟨t, htIcc⟩]
    dsimp [a, b]; rw [mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ Real.sin ((a - b) * t) / (a - b) - Real.sin ((a + b) * t) / (a + b)
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (2 * (Real.sin (a * t) * Real.sin (b * t))) t := by
    intro t _
    have hd1 : HasDerivAt (fun s ↦ Real.sin ((a - b) * s) / (a - b))
        (Real.cos ((a - b) * t)) t := by
      have hs1 := (Real.hasDerivAt_sin ((a - b) * t)).scomp t
        ((hasDerivAt_id t).const_mul (a - b))
      simpa [mul_div_cancel_left₀ _ hab_sub] using hs1.div_const (a - b)
    have hd2 : HasDerivAt (fun s ↦ Real.sin ((a + b) * s) / (a + b))
        (Real.cos ((a + b) * t)) t := by
      have hs2 := (Real.hasDerivAt_sin ((a + b) * t)).scomp t
        ((hasDerivAt_id t).const_mul (a + b))
      simpa [mul_div_cancel_left₀ _ hab_add] using hs2.div_const (a + b)
    refine (hd1.sub hd2).congr_deriv ?_
    have h1 : Real.cos ((a - b) * t) = Real.cos (a * t) * Real.cos (b * t) +
        Real.sin (a * t) * Real.sin (b * t) := by
      rw [sub_mul, Real.cos_sub]
    have h2 : Real.cos ((a + b) * t) = Real.cos (a * t) * Real.cos (b * t) -
        Real.sin (a * t) * Real.sin (b * t) := by
      rw [add_mul, Real.cos_add]
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin_sub : Real.sin (a - b) = 0 := by
    dsimp [a, b]
    rw [← sub_mul, show ((j : ℝ) - (k : ℝ)) * Real.pi = ((j - k : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi]
  have hsin_add : Real.sin (a + b) = 0 := by
    dsimp [a, b]
    rw [← add_mul, show ((j : ℝ) + (k : ℝ)) * Real.pi = ↑(j + k) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]
  dsimp [F]; simp [hsin_sub, hsin_add]

/-- Uniform upper bound on `λ₁(μ) + λ₂(μ)` over the total-variation ball `{μ : ‖μ‖ ≤ r}`. -/
theorem mdeEigSum_le_const_of_norm_le (r : ℝ) :
    ∃ C : ℝ, ∀ μ ∈ measureBall r, mdeEigSum μ ≤ C := by
  obtain ⟨u₁, hu₁_rep, hu₁_norm⟩ := exists_sineMode_H10 1 zero_lt_one
  obtain ⟨u₂, hu₂_rep, hu₂_norm⟩ := exists_sineMode_H10 2 zero_lt_two
  have horth : ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL u₂⟫_ℝ = 0 :=
    inner_sineModes_eq_zero (by omega) hu₁_rep hu₂_rep
  let C : ℝ := ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ^ 2 +
    ‖ODE.h10RepL zero_lt_one u₁‖ ^ 2 * r +
    ‖TauCeti.W1p.gradient (u₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ^ 2 +
    ‖ODE.h10RepL zero_lt_one u₂‖ ^ 2 * r
  refine ⟨C, fun μ hμ ↦ ?_⟩
  rw [mem_measureBall_iff] at hμ
  have hky := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one μ hu₁_norm hu₂_norm horth
  have hform (u : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
      ODE.sturmForm zero_lt_one μ u u ≤
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ^ 2 +
          ‖ODE.h10RepL zero_lt_one u‖ ^ 2 * r := by
    rw [ODE.sturmForm_def, real_inner_self_eq_norm_sq]
    have habs := ODE.abs_mdeIntegral_le_of_bound μ
      (f := fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t))
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (sq_nonneg ‖ODE.h10RepL zero_lt_one u‖) (fun t _ ↦ by
        rw [abs_mul, ← sq, ← Real.norm_eq_abs]
        exact sq_le_sq.mpr (by simpa using (ODE.h10RepL zero_lt_one u).norm_coe_le_norm _))
    have hmul : ‖ODE.h10RepL zero_lt_one u‖ ^ 2 * ‖μ‖ ≤ ‖ODE.h10RepL zero_lt_one u‖ ^ 2 * r :=
      mul_le_mul_of_nonneg_left hμ (sq_nonneg _)
    linarith [neg_abs_le (ODE.mdeIntegral μ
      (fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t))
      (Icc 0 1))]
  rw [mdeEigSum_def]
  linarith [hform u₁, hform u₂]

theorem bddAbove_mdeEigSum_measureBall (r : ℝ) :
    BddAbove (mdeEigSum '' measureBall r) := by
  obtain ⟨C, hC⟩ := mdeEigSum_le_const_of_norm_le r
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact hC μ hμ⟩

theorem bddAbove_mdeEigSum_measureSphere (r : ℝ) :
    BddAbove (mdeEigSum '' measureSphere r) :=
  (bddAbove_mdeEigSum_measureBall r).mono (image_mono fun _ h ↦ le_of_eq h)

theorem bddAbove_potEigSum_lpBall {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℝ) :
    BddAbove (potEigSum '' lpBall p r) := by
  obtain ⟨C, hC⟩ := bddAbove_mdeEigSum_measureBall r
  refine ⟨C, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [potEigSum_of_one_le]
  exact hC ⟨radonMeasureOfLp q, (norm_radonMeasureOfLp_le q).trans hq, rfl⟩

theorem bddAbove_potEigSum_lpSphere {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℝ) :
    BddAbove (potEigSum '' lpSphere p r) :=
  (bddAbove_potEigSum_lpBall (p := p) r).mono (image_mono fun _ h ↦ le_of_eq h)

/-! ### Equality of Sphere and Ball Suprema -/

/-- Constant non-positive potential `-r` on `[0, 1]` lies in `S_p[r]` for `r > 0`. -/
theorem exists_neg_const_mem_lpSphere (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r) :
    ∃ q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)), q₀ ∈ lpSphere p r ∧ q₀ ≤ 0 := by
  let q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_const (-r)).toLp (fun _ ↦ (-r : ℝ))
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hnorm : ‖q₀‖ = r := by
    rw [Lp.norm_toLp, eLpNorm_const _ hp_ne_zero (by simp), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_pos hr,
      ENNReal.toReal_ofReal hr.le]
  have hle : q₀ ≤ 0 := by
    rw [← Lp.coeFn_le]
    filter_upwards [(memLp_const (-r)).coeFn_toLp, Lp.coeFn_zero ℝ p
      (volume.restrict (Icc (0 : ℝ) 1))] with t ht1 ht0
    rw [ht1, ht0, Pi.zero_apply]
    linarith
  exact ⟨q₀, hnorm, hle⟩

/-- For any `1 ≤ p ≤ ∞` and `r > 0`, the supremum of `λ₁(q) + λ₂(q)` over the ball `B_p[r]`
equals its supremum over the sphere `S_p[r]`. -/
theorem maxEigSumBallLp_eq_maxEigSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r) :
    maxEigSumBallLp p r = maxEigSumLp p r := by
  obtain ⟨q₀, hq₀_sph, hq₀_le⟩ := exists_neg_const_mem_lpSphere p hr
  have hne_sph : (potEigSum '' lpSphere p r).Nonempty := ⟨potEigSum q₀, q₀, hq₀_sph, rfl⟩
  have hq₀_ball : q₀ ∈ lpBall p r := by
    rw [mem_lpBall_iff (p := p)]; exact le_of_eq ((mem_lpSphere_iff (p := p)).mp hq₀_sph)
  have hne_ball : (potEigSum '' lpBall p r).Nonempty := ⟨potEigSum q₀, q₀, hq₀_ball, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [maxEigSumBallLp_def, maxEigSumLp_def]
    refine csSup_le hne_ball ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_lpBall_iff] at hq
    let q₁ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) := -|q|
    have hq₁_le_q : q₁ ≤ q := neg_le.mp (neg_le_abs q)
    have hq₁_nonpos : q₁ ≤ 0 := neg_nonpos.mpr (abs_nonneg q)
    have hq₁_norm : ‖q₁‖ = ‖q‖ := by
      rw [norm_neg, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_abs q)]
      simp_rw [← Real.norm_eq_abs]
      rw [eLpNorm_norm (q : ℝ → ℝ) (Lp.aestronglyMeasurable q)]
    rcases eq_or_lt_of_le (norm_nonneg q₁) with h0 | hpos
    · have hq₁_zero : q₁ = 0 := norm_eq_zero.mp h0.symm
      have hq₀_le_q : q₀ ≤ q := by
        calc q₀ ≤ 0 := hq₀_le
          _ = q₁ := hq₁_zero.symm
          _ ≤ q := hq₁_le_q
      exact (potEigSum_le_of_le hq₀_le_q).trans
        (le_csSup (bddAbove_potEigSum_lpSphere (p := p) r) ⟨q₀, hq₀_sph, rfl⟩)
    · let c : ℝ := r / ‖q₁‖
      have hc_ge_one : 1 ≤ c := (one_le_div hpos).mpr (hq₁_norm ▸ hq)
      have hc_nonneg : 0 ≤ c := zero_le_one.trans hc_ge_one
      let q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) := c • q₁
      have hq₂_sph : q₂ ∈ lpSphere p r := by
        rw [mem_lpSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
        exact div_mul_cancel₀ r hpos.ne'
      have hq₂_le_q₁ : q₂ ≤ q₁ := by
        have hsub : (c - 1) • q₁ ≤ 0 := by
          rw [← Lp.coeFn_le]
          have hq₁_ae := (Lp.coeFn_le q₁ 0).mpr hq₁_nonpos
          filter_upwards [Lp.coeFn_smul (c - 1) q₁, hq₁_ae,
            Lp.coeFn_zero ℝ p (volume.restrict (Icc (0 : ℝ) 1))] with t hsmul hle0 hz0
          rw [hsmul, Pi.smul_apply, smul_eq_mul, hz0, Pi.zero_apply]
          rw [hz0, Pi.zero_apply] at hle0
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_ge_one) hle0
        rw [sub_smul, one_smul, sub_nonpos] at hsub
        exact hsub
      exact (potEigSum_le_of_le (hq₂_le_q₁.trans hq₁_le_q)).trans
        (le_csSup (bddAbove_potEigSum_lpSphere (p := p) r) ⟨q₂, hq₂_sph, rfl⟩)
  · rw [maxEigSumLp_def, maxEigSumBallLp_def]
    exact csSup_le_csSup (bddAbove_potEigSum_lpBall (p := p) r) hne_sph
      (image_mono fun _ h ↦ le_of_eq h)

/-- Equality of `L^1` ball and sphere suprema `\check{\mathbf{M}}(r)` for `r > 0`
(`\label{Mr1}`, lines 321–323). -/
theorem maxEigSumBallL1_eq_maxEigSumL1 {r : ℝ} (hr : 0 < r) :
    maxEigSumBallL1 r = maxEigSumL1 r := by
  simpa only [maxEigSumBallL1_def, maxEigSumL1_def, maxEigSumBallLp_def, maxEigSumLp_def] using
    maxEigSumBallLp_eq_maxEigSumLp 1 hr

private lemma norm_lebesgueIcc_zero_one :
    ‖ODE.lebesgueIcc (0 : ℝ) 1‖ = 1 := by
  rw [ODE.lebesgueIcc_def, ODE.norm_radonSignedMeasureOfIntegrable]
  simp

private lemma lebesgueIcc_zero_one_nonneg :
    (0 : RadonSignedMeasure (Icc (0 : ℝ) 1)) ≤ ODE.lebesgueIcc 0 1 := by
  rw [RadonSignedMeasure.le_iff]
  intro s hs
  rw [RadonSignedMeasure.zero_apply, ODE.lebesgueIcc_def,
    ODE.radonSignedMeasureOfIntegrable_apply _ hs]
  exact setIntegral_nonneg (MeasurableSet.subtype_image measurableSet_Icc hs)
    fun _ _ ↦ zero_le_one

/-- For any `r > 0`, the supremum of `λ₁(μ) + λ₂(μ)` over the total-variation ball `{‖μ‖ ≤ r}`
equals its supremum over the total-variation sphere `{‖μ‖ = r}`. -/
theorem maxEigSumMeasureBall_eq_maxEigSumMeasureSphere {r : ℝ} (hr : 0 < r) :
    maxEigSumMeasureBall r = maxEigSumMeasureSphere r := by
  let μ₀ : RadonSignedMeasure (Icc (0 : ℝ) 1) := (-r) • ODE.lebesgueIcc 0 1
  have hμ₀_sph : μ₀ ∈ measureSphere r := by
    rw [mem_measureSphere_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr,
      norm_lebesgueIcc_zero_one, mul_one]
  have hμ₀_le : μ₀ ≤ 0 := by
    rw [RadonSignedMeasure.le_iff]
    intro s hs
    dsimp [μ₀]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
      ((RadonSignedMeasure.le_iff.mp lebesgueIcc_zero_one_nonneg) s hs)
  have hne_sph : (mdeEigSum '' measureSphere r).Nonempty := ⟨mdeEigSum μ₀, μ₀, hμ₀_sph, rfl⟩
  have hne_ball : (mdeEigSum '' measureBall r).Nonempty := ⟨mdeEigSum μ₀, μ₀, le_of_eq hμ₀_sph, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [maxEigSumMeasureBall_def, maxEigSumMeasureSphere_def]
    refine csSup_le hne_ball ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rw [mem_measureBall_iff] at hμ
    let μ₁ : RadonSignedMeasure (Icc (0 : ℝ) 1) := -|μ|
    have hμ₁_le_μ : μ₁ ≤ μ := neg_le.mp (neg_le_abs μ)
    have hμ₁_nonpos : μ₁ ≤ 0 := neg_nonpos.mpr (abs_nonneg μ)
    have hμ₁_norm : ‖μ₁‖ = ‖μ‖ := by
      rw [norm_neg, RadonSignedMeasure.abs_eq_totalVariation, RadonSignedMeasure.norm_ofMeasure,
        RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def]
    rcases eq_or_lt_of_le (norm_nonneg μ₁) with h0 | hpos
    · have hμ₁_zero : μ₁ = 0 := norm_eq_zero.mp h0.symm
      have hμ₀_le_μ : μ₀ ≤ μ := by
        calc μ₀ ≤ 0 := hμ₀_le
          _ = μ₁ := hμ₁_zero.symm
          _ ≤ μ := hμ₁_le_μ
      exact (mdeEigSum_le_of_le hμ₀_le_μ).trans
        (le_csSup (bddAbove_mdeEigSum_measureSphere r) ⟨μ₀, hμ₀_sph, rfl⟩)
    · let c : ℝ := r / ‖μ₁‖
      have hc_ge_one : 1 ≤ c := (one_le_div hpos).mpr (hμ₁_norm ▸ hμ)
      have hc_nonneg : 0 ≤ c := zero_le_one.trans hc_ge_one
      let μ₂ : RadonSignedMeasure (Icc (0 : ℝ) 1) := c • μ₁
      have hμ₂_sph : μ₂ ∈ measureSphere r := by
        rw [mem_measureSphere_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
        exact div_mul_cancel₀ r hpos.ne'
      have hμ₂_le_μ₁ : μ₂ ≤ μ₁ := by
        have hsub : (c - 1) • μ₁ ≤ 0 := by
          rw [RadonSignedMeasure.le_iff]
          intro s hs
          rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.zero_apply]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_ge_one)
            ((RadonSignedMeasure.le_iff.mp hμ₁_nonpos) s hs)
        rw [sub_smul, one_smul, sub_nonpos] at hsub
        exact hsub
      exact (mdeEigSum_le_of_le (hμ₂_le_μ₁.trans hμ₁_le_μ)).trans
        (le_csSup (bddAbove_mdeEigSum_measureSphere r) ⟨μ₂, hμ₂_sph, rfl⟩)
  · rw [maxEigSumMeasureSphere_def, maxEigSumMeasureBall_def]
    exact csSup_le_csSup (bddAbove_mdeEigSum_measureBall r) hne_sph
      (image_mono fun _ h ↦ le_of_eq h)


end Papers.arxiv_2603_06019
