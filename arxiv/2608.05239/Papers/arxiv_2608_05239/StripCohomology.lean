module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2608_05239.Defs
public import Papers.arxiv_2608_05239.StripAlg
import PaperLib.Dynamics.Hamiltonian.StripFourierSolver
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cauchy Estimates, Conjugacy Reduction, and Cohomological Bounds on Strips

Cauchy derivative and Fourier decay estimates, difference operators, scalar rotational conjugacy
reduction, and stretched-exponential small-divisor cohomological bounds for Qi Li, Yi Liu, and
Lin Wang, *Persistence of invariant graphs for twist maps under analytic perturbations*
(`arXiv:2608.05239`), proved under standard Lean axioms.

## Main declarations

- `MemStripAlg.iteratedDeriv`, `stripNorm_iteratedDeriv_le`, `stripNorm_deriv_le`,
  `stripNorm_iteratedDeriv_two_le`, `norm_stripAvg_le_stripNorm`, `norm_stripFourier_le`,
  `summable_stripFourier_mul_exp`, `tsum_stripFourier_mul_exp_eq`: Cauchy derivative estimates,
  mean-value bound, contour-shift exponential Fourier decay, and Fourier series reconstruction.
- `shiftPlus`, `shiftMinus`, `diffPlus`, `diffMinus`, `secondDiff`, `planarForcingMap`,
  `planarForcingMap_conjugacy_iff`, `gaugeShift`, `gaugeShift_sol`, `integral_gaugeShift`:
  first- and second-order $\omega$-difference operators, rotational conjugacy equivalence, and
  parameter-translation gauge symmetry.
- `cohomologyExp`, `cohomologyConst`, `cohomPlusSol`, `cohomMinusSol`, `exists_diffPlus_sol`,
  `exists_diffMinus_sol`, `analytic_cohomology`: quantitative existence, uniqueness, reality
  preservation, and $\exp(B t^{-\beta})$ strip bounds for the first-order difference equations
  $D_\pm w = g$ under a stretched-exponential small-divisor bound.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- `\label{eq:elementary-analytic-estimates}`, lines 750–765: `MemStripAlg.iteratedDeriv`,
  `stripNorm_iteratedDeriv_le`, `stripNorm_deriv_le`, `stripNorm_iteratedDeriv_two_le`,
  `norm_stripAvg_le_stripNorm`, `norm_stripFourier_le`, `summable_stripFourier_mul_exp`,
  `tsum_stripFourier_mul_exp_eq`.
- Lines 766–771 & `\label{eq:scalar-conjugacy}`, lines 772–795: `shiftPlus`, `shiftMinus`,
  `diffPlus`, `diffMinus`, `secondDiff`, `planarForcingMap`,
  `perturbedTwistLift_eq_planarForcingMap`, `planarForcingMap_conjugacy_iff`, `gaugeShift`,
  `gaugeShift_sol`, `integral_gaugeShift`.
- `\label{lem:analytic-cohomology}` & `\label{eq:analytic-cohomology-bound}`, lines 798–865:
  `cohomologyExp`, `cohomologyConst`, `cohomPlusSol`, `cohomMinusSol`, `exists_diffPlus_sol`,
  `exists_diffMinus_sol`, `analytic_cohomology`.

## Formalization Notes

None.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Cauchy derivative estimates, Fourier decay, and Fourier series reconstruction -/

private lemma differentiableOn_iteratedDeriv {s : Set ℂ} (hs : IsOpen s) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g s) : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j g) s
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | j + 1 => by
      simpa [iteratedDeriv_succ] using (differentiableOn_iteratedDeriv hs hg j).deriv hs

private lemma norm_iteratedDeriv_le_of_memStripAlg {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ}
    (hg : MemStripAlg R g) (j : ℕ) {z : ℂ} (hz : z ∈ stripC (R - t)) :
    ‖iteratedDeriv j g z‖ ≤ (j.factorial : ℝ) * t ^ (-(j : ℤ)) * stripNorm R g := by
  have hbound : ∀ r' ∈ Set.Ioo (0 : ℝ) t,
      ‖iteratedDeriv j g z‖ ≤ (j.factorial : ℝ) * stripNorm R g / r' ^ j := fun r' hr' ↦ by
    have hcl : Metric.closedBall z r' ⊆ stripC R := closedBall_subset_stripC hz hr'.2
    have hdiff : DiffContOnCl ℂ g (Metric.ball z r') :=
      (hg.differentiableOn.mono (Metric.closure_ball_subset_closedBall.trans hcl)).diffContOnCl
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr'.1 hdiff
      fun w hw ↦ norm_le_stripNorm hg (hcl (Metric.sphere_subset_closedBall hw))
  have hlim : Tendsto (fun r' : ℝ ↦ (j.factorial : ℝ) * stripNorm R g / r' ^ j)
      (𝓝[<] t) (𝓝 ((j.factorial : ℝ) * stripNorm R g / t ^ j)) :=
    (tendsto_const_nhds.div (tendsto_id.pow j) (pow_ne_zero j ht.ne')).mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto hlim
    (by filter_upwards [Ioo_mem_nhdsLT ht] with r' hr' using hbound r' hr')
  rwa [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_right_comm] at hle

/-- Derivative of any order $j$ of a function in `MemStripAlg R g` lies in `MemStripAlg (R - t)`
and obeys Cauchy's estimate $|g^{(j)}|_{R-t} \le j!\, t^{-j} |g|_R$. -/
theorem stripNorm_iteratedDeriv_le {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    (j : ℕ) :
    stripNorm (R - t) (iteratedDeriv j g) ≤ (j.factorial : ℝ) * t ^ (-(j : ℤ)) * stripNorm R g :=
  have hM : 0 ≤ stripNorm R g := stripNorm_nonneg R g
  stripNorm_le_of_forall_le (by positivity) fun _ hz ↦
    norm_iteratedDeriv_le_of_memStripAlg ht hg j hz

/-- Closure of `MemStripAlg` under `iteratedDeriv j` on any narrower strip `R - t` ($t > 0$). -/
theorem MemStripAlg.iteratedDeriv {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    (j : ℕ) : MemStripAlg (R - t) (_root_.iteratedDeriv j g) :=
  MemStripAlg.of_bound (hg.periodic.iteratedDeriv j)
    ((differentiableOn_iteratedDeriv (isOpen_stripC R) hg.differentiableOn j).mono
      (stripC_mono (by linarith)))
    fun _ hz ↦ norm_iteratedDeriv_le_of_memStripAlg ht hg j hz

/-- First derivative of a function in `MemStripAlg R g` lies in `MemStripAlg (R - t)` for
$t > 0$. -/
theorem MemStripAlg.deriv {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hg : MemStripAlg R g) :
    MemStripAlg (R - t) (_root_.deriv g) := by
  simpa [iteratedDeriv_one] using hg.iteratedDeriv ht 1

/-- Cauchy estimate for the first derivative: $|g'|_{R-t} \le t^{-1} |g|_R$. -/
theorem stripNorm_deriv_le {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hg : MemStripAlg R g) :
    stripNorm (R - t) (deriv g) ≤ t⁻¹ * stripNorm R g := by
  simpa [iteratedDeriv_one, Nat.factorial_one, zpow_neg_one] using
    stripNorm_iteratedDeriv_le ht hg 1

/-- Second derivative of a function in `MemStripAlg R g` lies in `MemStripAlg (R - t)` for
$t > 0$. -/
theorem MemStripAlg.iteratedDeriv_two {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ} (hg : MemStripAlg R g) :
    MemStripAlg (R - t) (_root_.iteratedDeriv 2 g) :=
  MemStripAlg.iteratedDeriv ht hg 2

/-- Cauchy estimate for the second derivative: $|g''|_{R-t} \le 2 t^{-2} |g|_R$. -/
theorem stripNorm_iteratedDeriv_two_le {R t : ℝ} (ht : 0 < t) {g : ℂ → ℂ}
    (hg : MemStripAlg R g) :
    stripNorm (R - t) (iteratedDeriv 2 g) ≤ 2 * t ^ (-2 : ℤ) * stripNorm R g := by
  simpa [Nat.factorial_two] using stripNorm_iteratedDeriv_le ht hg 2

/-- Mean-value bound $|\langle g \rangle| \le |g|_R$ for $R > 0$ and `MemStripAlg R g`. -/
theorem norm_stripAvg_le_stripNorm {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g) :
    ‖stripAvg g‖ ≤ stripNorm R g := by
  have hle : ‖∫ x in (0 : ℝ)..1, g x‖ ≤ stripNorm R g * |1 - (0 : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
      norm_ofReal_le_stripNorm hR hg x
  simpa [stripAvg_def] using hle

private noncomputable def rescaleTwoPi (g : ℂ → ℂ) : (Unit → ℂ) → ℂ :=
  fun z ↦ g (z () / (2 * Real.pi))

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma rescaleTwoPi_mem_stripC_iff {R : ℝ} {z : Unit → ℂ} :
    z ∈ Dynamics.complexStrip Unit (2 * Real.pi * R) ↔ z () / (2 * Real.pi) ∈ stripC R := by
  rw [Dynamics.mem_complexStrip_iff, mem_stripC_iff]
  have him : (z () / (2 * Real.pi : ℂ)).im = (z ()).im / (2 * Real.pi) := by
    have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_im]
  rw [him, abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
  exact ⟨fun h ↦ by simpa [mul_comm] using h (), fun h _ ↦ by simpa [mul_comm] using h⟩

private lemma differentiableOn_rescaleTwoPi {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (stripC R)) :
    DifferentiableOn ℂ (rescaleTwoPi g) (Dynamics.complexStrip Unit (2 * Real.pi * R)) := by
  intro z hz
  have hz' : z () / (2 * Real.pi : ℂ) ∈ stripC R := rescaleTwoPi_mem_stripC_iff.mp hz
  have hg_at : DifferentiableAt ℂ g (z () / (2 * Real.pi : ℂ)) :=
    hg.differentiableAt ((isOpen_stripC R).mem_nhds hz')
  have hpi : DifferentiableAt ℂ (fun w : Unit → ℂ ↦ w ()) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).differentiableAt
  have hlin : DifferentiableAt ℂ (fun w : Unit → ℂ ↦ w () / (2 * Real.pi : ℂ)) z := by
    simp_rw [div_eq_mul_inv]
    exact hpi.mul_const (2 * Real.pi : ℂ)⁻¹
  exact (hg_at.comp z hlin).differentiableWithinAt

private lemma isTwoPiPeriodicOnC_rescaleTwoPi {R : ℝ} {g : ℂ → ℂ} (hg : Function.Periodic g 1) :
    Dynamics.IsTwoPiPeriodicOnC (rescaleTwoPi g)
      (Dynamics.complexStrip Unit (2 * Real.pi * R)) := by
  intro z _ k
  dsimp only [rescaleTwoPi]
  have harg : (z + Dynamics.twoPiLatticeComplex k) () / (2 * Real.pi : ℂ) =
      z () / (2 * Real.pi : ℂ) + (k () : ℂ) := by
    simp only [Pi.add_apply, Dynamics.twoPiLatticeComplex_apply]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    push_cast
    field_simp [hpi]
  rw [harg]
  simpa using hg.int_mul (k ()) (z () / (2 * Real.pi : ℂ))

private lemma norm_rescaleTwoPi_le {R : ℝ} {g : ℂ → ℂ} (hg : MemStripAlg R g)
    {z : Unit → ℂ} (hz : z ∈ Dynamics.complexStrip Unit (2 * Real.pi * R)) :
    ‖rescaleTwoPi g z‖ ≤ stripNorm R g :=
  norm_le_stripNorm hg (rescaleTwoPi_mem_stripC_iff.mp hz)

private lemma stripFourierCoeff_rescaleTwoPi (g : ℂ → ℂ) (k : ℤ) :
    Dynamics.stripFourierCoeff (rescaleTwoPi g) (fun _ : Unit ↦ k) = stripFourier g k := by
  rw [Dynamics.stripFourierCoeff_def, stripFourier_def, intervalIntegral.integral_of_le zero_le_one]
  have hunit : Dynamics.unitCube Unit = {x : Unit → ℝ | x () ∈ Set.Ioc (0 : ℝ) 1} :=
    Set.ext fun x ↦ by
      rw [Dynamics.mem_unitCube_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  let e : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique Unit ℝ
  have hmp : MeasurePreserving e (volume : Measure (Unit → ℝ)) (volume : Measure ℝ) :=
    MeasureTheory.measurePreserving_funUnique volume Unit
  have hpre : e ⁻¹' Set.Ioc (0 : ℝ) 1 = Dynamics.unitCube Unit := by
    ext x; simp [e, hunit]
  let F : ℝ → ℂ := fun t ↦
    g (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  have hint : ∫ x in Dynamics.unitCube Unit, F (e x) = ∫ t in Set.Ioc (0 : ℝ) 1, F t := by
    rw [← hpre]
    have hm := MeasureTheory.setIntegral_map_equiv (μ := (volume : Measure (Unit → ℝ))) e F
      (Set.Ioc (0 : ℝ) 1)
    rw [hmp.map_eq] at hm
    exact hm.symm
  rw [← hint]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
  have hex : e x = x () := rfl
  rw [hex]
  dsimp only [rescaleTwoPi, F]
  have harg1 : (((2 * Real.pi * x () : ℝ) : ℂ) / (2 * Real.pi : ℂ)) = (x () : ℂ) := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    push_cast; field_simp [hpi]
  have harg2 : Dynamics.fourierMode (-(fun _ : Unit ↦ k)) (fun _ ↦ ((2 * Real.pi * x () : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x () : ℂ)) := by
    rw [Dynamics.fourierMode_def]
    congr 1
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Pi.neg_apply,
      Int.cast_neg]
    push_cast; ring
  rw [harg1, harg2]

/-- Contour-shift exponential Fourier coefficient bound
$\|\widehat{g}(k)\| \le |g|_R \exp(-2\pi R |k|)$. -/
theorem norm_stripFourier_le {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g) (k : ℤ) :
    ‖stripFourier g k‖ ≤ stripNorm R g * Real.exp (-2 * Real.pi * R * |(k : ℝ)|) := by
  have hs : 0 < 2 * Real.pi * R := mul_pos two_pi_pos hR
  have h := Dynamics.norm_stripFourierCoeff_le hs
    (differentiableOn_rescaleTwoPi hg.differentiableOn)
    (isTwoPiPeriodicOnC_rescaleTwoPi hg.periodic) (fun z hz ↦ norm_rescaleTwoPi_le hg hz)
    (fun _ : Unit ↦ k)
  rw [stripFourierCoeff_rescaleTwoPi] at h
  have hnorm : (Dynamics.intL1Norm (fun _ : Unit ↦ k) : ℝ) = |(k : ℝ)| := by
    rw [Dynamics.cast_intL1Norm, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  simpa [hnorm, mul_assoc] using h

/-- Summability of weighted Fourier modes
$\sum_{k \in \mathbb{Z}} \|\widehat{g}(k)\| e^{2\pi r |k|}$ on every strictly narrower strip
$r < R$. -/
theorem summable_stripFourier_mul_exp {r R : ℝ} (hR : 0 < R) (hrR : r < R) {g : ℂ → ℂ}
    (hg : MemStripAlg R g) :
    Summable (fun k : ℤ ↦ ‖stripFourier g k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|)) := by
  have hdecay := norm_stripFourier_le hR hg
  have hq0 : 0 ≤ Real.exp (-2 * Real.pi * (R - r)) := Real.exp_nonneg _
  have hq1 : Real.exp (-2 * Real.pi * (R - r)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom_nat := (summable_geometric_of_lt_one hq0 hq1).mul_left (stripNorm R g)
  have hgeom : Summable
      (fun k : ℤ ↦ stripNorm R g * (Real.exp (-2 * Real.pi * (R - r))) ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom_nat.congr fun n ↦ by simp, hgeom_nat.congr fun n ↦ by simp⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (fun k ↦ ?_) hgeom
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  calc
    ‖stripFourier g k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|)
      ≤ stripNorm R g * Real.exp (-2 * Real.pi * R * |(k : ℝ)|) *
          Real.exp (2 * Real.pi * r * |(k : ℝ)|) :=
        mul_le_mul_of_nonneg_right (hdecay k) (Real.exp_nonneg _)
    _ = stripNorm R g * (Real.exp (-2 * Real.pi * (R - r))) ^ k.natAbs := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul, habs]
        congr 2; ring

private lemma norm_mul_exp_twoPi_I_le {r : ℝ} (a : ℂ) (k : ℤ) {z : ℂ} (hz : |z.im| ≤ r) :
    ‖a * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)‖ ≤
      ‖a‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|) := by
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hre : (2 * Real.pi * Complex.I * (k : ℂ) * z).re = -2 * Real.pi * (k : ℝ) * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc
    -2 * Real.pi * (k : ℝ) * z.im ≤ |2 * Real.pi * (k : ℝ) * z.im| := by
      rw [show -2 * Real.pi * (k : ℝ) * z.im = -(2 * Real.pi * (k : ℝ) * z.im) by ring]
      exact neg_le_abs _
    _ = 2 * Real.pi * |z.im| * |(k : ℝ)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
    _ ≤ 2 * Real.pi * r * |(k : ℝ)| := by gcongr

/-- Summability of the Fourier series $\sum_{k \in \mathbb{Z}} \widehat{g}(k) e^{2\pi i k z}$ at
every point $z \in \mathrm{stripC}(R)$ when $R > 0$. -/
theorem summable_stripFourier_mul_mode {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    {z : ℂ} (hz : z ∈ stripC R) :
    Summable (fun k : ℤ ↦
      stripFourier g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) := by
  let r : ℝ := (|z.im| + R) / 2
  have hzr : |z.im| ≤ r := by dsimp [r]; linarith [mem_stripC_iff.mp hz]
  have hrR : r < R := by dsimp [r]; linarith [mem_stripC_iff.mp hz]
  exact Summable.of_norm_bounded (summable_stripFourier_mul_exp hR hrR hg)
    fun k ↦ norm_mul_exp_twoPi_I_le (stripFourier g k) k hzr

/-- Fourier series reconstruction on the strip: for every `MemStripAlg R g` ($R > 0$) and
$z \in \mathrm{stripC}(R)$, $g(z) = \sum_{k \in \mathbb{Z}} \widehat{g}(k) e^{2\pi i k z}$. -/
theorem tsum_stripFourier_mul_exp_eq {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : MemStripAlg R g)
    {z : ℂ} (hz : z ∈ stripC R) :
    (∑' k : ℤ, stripFourier g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) = g z := by
  have hs : 0 < 2 * Real.pi * R := mul_pos two_pi_pos hR
  let Z : Unit → ℂ := fun _ ↦ 2 * Real.pi * z
  have hZ : Z ∈ Dynamics.complexStrip Unit (2 * Real.pi * R) := by
    rw [rescaleTwoPi_mem_stripC_iff]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    simpa [Z, hpi] using hz
  have hrec := Dynamics.eq_fourierSum_of_differentiableOn_complexStrip hs
    (differentiableOn_rescaleTwoPi hg.differentiableOn)
    (isTwoPiPeriodicOnC_rescaleTwoPi hg.periodic)
    (fun w hw ↦ norm_rescaleTwoPi_le hg hw) Z hZ
  have hlhs : rescaleTwoPi g Z = g z := by
    dsimp [rescaleTwoPi, Z]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    congr 1; field_simp [hpi]
  rw [hlhs, Dynamics.fourierSum_def] at hrec
  let e : ℤ ≃ (Unit → ℤ) := (Equiv.funUnique Unit ℤ).symm
  have hsum : (∑' k : Unit → ℤ,
      Dynamics.stripFourierCoeff (rescaleTwoPi g) k * Dynamics.fourierMode k Z) =
      ∑' k : ℤ, stripFourier g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hk : e k = fun _ : Unit ↦ k := rfl
    rw [hk, stripFourierCoeff_rescaleTwoPi, Dynamics.fourierMode_def]
    congr 1
    simp only [Z, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    congr 1
    ring
  rw [hsum] at hrec
  exact hrec.symm

/-- Orthogonality of $1$-periodic complex exponential modes over $[0, 1]$. -/
private theorem intervalIntegral_exp_twoPi_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hm
    have h := integral_exp_mul_complex hc (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rwa [hexp1, sub_self, zero_div] at h

/-- Extracting the $k$-th Fourier coefficient of an absolutely convergent $1$-periodic Fourier
series recovers $c(k)$. -/
private theorem stripFourier_tsum_eq {c : ℤ → ℂ} (hc : Summable c) (k : ℤ) :
    stripFourier (fun z ↦ ∑' j : ℤ, c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)) k =
      c k := by
  rw [stripFourier_def]
  let F : ℤ → ℝ → ℂ := fun j x ↦
    c j * Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (x : ℂ))
  have hfn : (fun x : ℝ ↦
      (∑' j : ℤ, c j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ ∑' j : ℤ, F j x := by
    ext x
    rw [← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hfn, intervalIntegral.integral_of_le zero_le_one]
  have hF_meas : ∀ j : ℤ, AEStronglyMeasurable (F j) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun j ↦ (by unfold F; fun_prop : Continuous (F j)).aestronglyMeasurable
  have hF_norm : ∀ j : ℤ, ∀ x : ℝ, ‖F j x‖ = ‖c j‖ := fun j x ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]
  have hsum_norm : Summable (fun j : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖F j x‖) := by
    simp_rw [hF_norm, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
      zero_le_one, sub_zero, one_mul]
    exact hc.norm
  have hsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun j ↦ ((by unfold F; fun_prop : Continuous (F j)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    hsum_norm
  rw [← hsum_int]
  have hterm : ∀ j : ℤ, (∫ x in Set.Ioc (0 : ℝ) 1, F j x) = if j = k then c j else 0 := fun j ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [F, intervalIntegral.integral_const_mul, intervalIntegral_exp_twoPi_int,
      sub_eq_zero]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-! ### 3. Difference operators and the conjugacy equation -/

/-- Forward $\omega$-shift $g_+(\theta) = g(\theta + \omega)$. -/
def shiftPlus (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := g (z + (ω : ℂ))

/-- Definitional formula for `shiftPlus`. -/
theorem shiftPlus_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : shiftPlus ω g z = g (z + (ω : ℂ)) := rfl

/-- Pointwise evaluation of `shiftPlus`. -/
@[simp, grind =]
theorem shiftPlus_apply (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    shiftPlus ω g z = g (z + (ω : ℂ)) := rfl

/-- Backward $\omega$-shift $g_-(\theta) = g(\theta - \omega)$. -/
def shiftMinus (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := g (z - (ω : ℂ))

/-- Definitional formula for `shiftMinus`. -/
theorem shiftMinus_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    shiftMinus ω g z = g (z - (ω : ℂ)) := rfl

/-- Pointwise evaluation of `shiftMinus`. -/
@[simp, grind =]
theorem shiftMinus_apply (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    shiftMinus ω g z = g (z - (ω : ℂ)) := rfl

/-- Forward difference operator $(D_+ g)(z) = g(z + \omega) - g(z)$. -/
def diffPlus (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := shiftPlus ω g z - g z

/-- Definitional formula for `diffPlus`. -/
theorem diffPlus_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    diffPlus ω g z = shiftPlus ω g z - g z := rfl

/-- Pointwise evaluation of `diffPlus`. -/
@[simp, grind =]
theorem diffPlus_apply (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    diffPlus ω g z = g (z + (ω : ℂ)) - g z := rfl

/-- Backward difference operator $(D_- g)(z) = g(z) - g(z - \omega)$. -/
def diffMinus (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := g z - shiftMinus ω g z

/-- Definitional formula for `diffMinus`. -/
theorem diffMinus_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    diffMinus ω g z = g z - shiftMinus ω g z := rfl

/-- Pointwise evaluation of `diffMinus`. -/
@[simp, grind =]
theorem diffMinus_apply (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    diffMinus ω g z = g z - g (z - (ω : ℂ)) := rfl

/-- Second-order centered difference operator $\Delta_\omega g = D_- D_+ g$. -/
def secondDiff (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := diffMinus ω (diffPlus ω g) z

/-- Definitional formula for `secondDiff`. -/
theorem secondDiff_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    secondDiff ω g z = diffMinus ω (diffPlus ω g) z := rfl

/-- Pointwise expansion $(\Delta_\omega g)(z) = g(z + \omega) - 2 g(z) + g(z - \omega)$. -/
@[simp, grind =]
theorem secondDiff_apply (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    secondDiff ω g z = g (z + (ω : ℂ)) - 2 * g z + g (z - (ω : ℂ)) := by
  simp only [secondDiff, diffMinus_apply, diffPlus_apply, sub_add_cancel]
  ring

/-- Commutativity $\Delta_\omega g = D_+ D_- g$. -/
theorem secondDiff_eq_diffPlus_diffMinus (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    secondDiff ω g z = diffPlus ω (diffMinus ω g) z := by
  simp only [secondDiff_apply, diffPlus_apply, diffMinus_apply, add_sub_cancel_right]
  ring

/-- Closure of `MemStripAlg r` under `shiftPlus ω`. -/
theorem MemStripAlg.shiftPlus {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (shiftPlus ω g) := hg.comp_shift ω

/-- Norm preservation $|g_+|_{r} = |g|_{r}$. -/
@[simp]
theorem stripNorm_shiftPlus (r ω : ℝ) (g : ℂ → ℂ) :
    stripNorm r (shiftPlus ω g) = stripNorm r g := stripNorm_comp_shift ω

/-- Closure of `MemStripAlg r` under `shiftMinus ω`. -/
theorem MemStripAlg.shiftMinus {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (shiftMinus ω g) := by
  have heq : (fun z ↦ g (z - (ω : ℂ))) = fun z ↦ g (z + ((-ω : ℝ) : ℂ)) := by
    ext z; simp [sub_eq_add_neg]
  change MemStripAlg r (fun z ↦ g (z - (ω : ℂ)))
  rw [heq]
  exact hg.comp_shift (-ω)

/-- Norm preservation $|g_-|_{r} = |g|_{r}$. -/
@[simp]
theorem stripNorm_shiftMinus (r ω : ℝ) (g : ℂ → ℂ) :
    stripNorm r (shiftMinus ω g) = stripNorm r g := stripNorm_comp_sub_shift ω

/-- Closure of `MemStripAlg r` under `diffPlus ω`. -/
theorem MemStripAlg.diffPlus {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (diffPlus ω g) := (hg.shiftPlus ω).sub hg

/-- Norm bound $|D_+ g|_r \le 2 |g|_r$. -/
theorem stripNorm_diffPlus_le {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    stripNorm r (diffPlus ω g) ≤ 2 * stripNorm r g := by
  have h : stripNorm r (diffPlus ω g) ≤ stripNorm r (shiftPlus ω g) + stripNorm r g :=
    stripNorm_sub_le (hg.shiftPlus ω) hg
  rw [stripNorm_shiftPlus] at h
  linarith

/-- Closure of `MemStripAlg r` under `diffMinus ω`. -/
theorem MemStripAlg.diffMinus {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (diffMinus ω g) := hg.sub (hg.shiftMinus ω)

/-- Norm bound $|D_- g|_r \le 2 |g|_r$. -/
theorem stripNorm_diffMinus_le {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    stripNorm r (diffMinus ω g) ≤ 2 * stripNorm r g := by
  have h : stripNorm r (diffMinus ω g) ≤ stripNorm r g + stripNorm r (shiftMinus ω g) :=
    stripNorm_sub_le hg (hg.shiftMinus ω)
  rw [stripNorm_shiftMinus] at h
  linarith

/-- Closure of `MemStripAlg r` under `secondDiff ω`. -/
theorem MemStripAlg.secondDiff {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    MemStripAlg r (secondDiff ω g) := (hg.diffPlus ω).diffMinus ω

/-- Norm bound $|\Delta_\omega g|_r \le 4 |g|_r$. -/
theorem stripNorm_secondDiff_le {r : ℝ} (ω : ℝ) {g : ℂ → ℂ} (hg : MemStripAlg r g) :
    stripNorm r (secondDiff ω g) ≤ 4 * stripNorm r g :=
  (stripNorm_diffMinus_le ω (hg.diffPlus ω)).trans (by linarith [stripNorm_diffPlus_le ω hg])

/-- Reality preservation under `diffPlus ω`. -/
theorem IsRealOnCircleC.diffPlus (ω : ℝ) {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (diffPlus ω g) := (hg.comp_shift ω).sub hg

/-- Reality preservation under `diffMinus ω`. -/
theorem IsRealOnCircleC.diffMinus (ω : ℝ) {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (diffMinus ω g) := by
  have hs : IsRealOnCircleC (shiftMinus ω g) := by
    have heq : shiftMinus ω g = fun z ↦ g (z + ((-ω : ℝ) : ℂ)) := by
      ext z; simp [shiftMinus, sub_eq_add_neg]
    rw [heq]
    exact hg.comp_shift (-ω)
  exact hg.sub hs

/-- Reality preservation under `secondDiff ω`. -/
theorem IsRealOnCircleC.secondDiff (ω : ℝ) {g : ℂ → ℂ} (hg : IsRealOnCircleC g) :
    IsRealOnCircleC (secondDiff ω g) := (hg.diffPlus ω).diffMinus ω

/-- Mean value of $D_+ g$ vanishes whenever $g \in \mathcal{A}_r$ ($r > 0$). -/
theorem stripAvg_diffPlus_eq_zero {r : ℝ} (hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : MemStripAlg r g) : stripAvg (diffPlus ω g) = 0 := by
  have heq : diffPlus ω g = fun z ↦ shiftPlus ω g z - g z := rfl
  have hs : shiftPlus ω g = fun z ↦ g (z + (ω : ℂ)) := rfl
  rw [heq, stripAvg_sub hr (hg.shiftPlus ω) hg, hs, stripAvg_comp_shift hr hg ω, sub_self]

/-- Mean value of $D_- g$ vanishes whenever $g \in \mathcal{A}_r$ ($r > 0$). -/
theorem stripAvg_diffMinus_eq_zero {r : ℝ} (hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : MemStripAlg r g) : stripAvg (diffMinus ω g) = 0 := by
  have heq : diffMinus ω g = fun z ↦ g z - shiftMinus ω g z := rfl
  rw [heq, stripAvg_sub hr hg (hg.shiftMinus ω)]
  have hs : stripAvg (shiftMinus ω g) = stripAvg g := by
    have heq2 : shiftMinus ω g = fun z ↦ g (z + ((-ω : ℝ) : ℂ)) := by
      ext z; simp [shiftMinus, sub_eq_add_neg]
    rw [heq2]
    exact stripAvg_comp_shift hr hg (-ω)
  rw [hs, sub_self]

/-- Mean value of $\Delta_\omega g$ vanishes whenever $g \in \mathcal{A}_r$ ($r > 0$). -/
theorem stripAvg_secondDiff_eq_zero {r : ℝ} (hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : MemStripAlg r g) : stripAvg (secondDiff ω g) = 0 :=
  stripAvg_diffMinus_eq_zero hr ω (hg.diffPlus ω)

/-- Differentiation commutes with `diffPlus ω` on `stripC r` ($r > 0$). -/
theorem deriv_diffPlus {r : ℝ} (_hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (stripC r)) {z : ℂ} (hz : z ∈ stripC r) :
    deriv (diffPlus ω g) z = diffPlus ω (deriv g) z := by
  have h1 : DifferentiableAt ℂ g (z + (ω : ℂ)) :=
    hg.differentiableAt ((isOpen_stripC r).mem_nhds (add_ofReal_mem_stripC hz ω))
  have h2 : DifferentiableAt ℂ g z := hg.differentiableAt ((isOpen_stripC r).mem_nhds hz)
  have hs : DifferentiableAt ℂ (fun w ↦ g (w + (ω : ℂ))) z :=
    h1.comp z (differentiableAt_id.add_const (ω : ℂ))
  have heq : diffPlus ω g = (fun w ↦ g (w + (ω : ℂ))) - g := rfl
  rw [heq, deriv_sub hs h2, deriv_comp_add_const, diffPlus_apply]

/-- Differentiation commutes with `diffMinus ω` on `stripC r` ($r > 0$). -/
theorem deriv_diffMinus {r : ℝ} (_hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (stripC r)) {z : ℂ} (hz : z ∈ stripC r) :
    deriv (diffMinus ω g) z = diffMinus ω (deriv g) z := by
  have h1 : DifferentiableAt ℂ g z := hg.differentiableAt ((isOpen_stripC r).mem_nhds hz)
  have h2 : DifferentiableAt ℂ g (z - (ω : ℂ)) :=
    hg.differentiableAt ((isOpen_stripC r).mem_nhds (sub_ofReal_mem_stripC hz ω))
  have hs : DifferentiableAt ℂ (fun w ↦ g (w - (ω : ℂ))) z :=
    h2.comp z (differentiableAt_id.sub_const (ω : ℂ))
  have heq : diffMinus ω g = g - fun w ↦ g (w - (ω : ℂ)) := rfl
  rw [heq, deriv_sub h1 hs, deriv_comp_sub_const, diffMinus_apply]

/-- Differentiation commutes with `secondDiff ω` on `stripC r` ($r > 0$). -/
theorem deriv_secondDiff {r : ℝ} (hr : 0 < r) (ω : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (stripC r)) {z : ℂ} (hz : z ∈ stripC r) :
    deriv (secondDiff ω g) z = secondDiff ω (deriv g) z := by
  have hd : DifferentiableOn ℂ (diffPlus ω g) (stripC r) := fun w hw ↦
    (((hg.differentiableAt ((isOpen_stripC r).mem_nhds (add_ofReal_mem_stripC hw ω))).comp w
      (differentiableAt_id.add_const (ω : ℂ))).sub
      (hg.differentiableAt ((isOpen_stripC r).mem_nhds hw))).differentiableWithinAt
  have h1 : deriv (diffMinus ω (diffPlus ω g)) z = diffMinus ω (deriv (diffPlus ω g)) z :=
    deriv_diffMinus hr ω hd hz
  have hz' : z - (ω : ℂ) ∈ stripC r := sub_ofReal_mem_stripC hz ω
  have hdef : secondDiff ω g = diffMinus ω (diffPlus ω g) := rfl
  rw [hdef, h1, diffMinus_apply, deriv_diffPlus hr ω hg hz, deriv_diffPlus hr ω hg hz',
    secondDiff_apply, diffPlus_apply, diffPlus_apply, sub_add_cancel]
  ring

/-- Exact symplectic planar forcing twist map $F_f(x, y) = (x + \omega + y + f(x),\, y + f(x))$. -/
def planarForcingMap (ω : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + ω + p.2 + f p.1, p.2 + f p.1)

/-- Definitional formula for `planarForcingMap`. -/
theorem planarForcingMap_def (ω : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    planarForcingMap ω f p = (p.1 + ω + p.2 + f p.1, p.2 + f p.1) := rfl

/-- Pointwise evaluation of `planarForcingMap`. -/
@[simp, grind =]
theorem planarForcingMap_apply (ω : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    planarForcingMap ω f p = (p.1 + ω + p.2 + f p.1, p.2 + f p.1) := rfl

/-- Compatibility between `perturbedTwistLift` and `planarForcingMap`. -/
theorem perturbedTwistLift_eq_planarForcingMap (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) :
    perturbedTwistLift ω δ φ N =
      planarForcingMap ω (fun x ↦ δ * circleLift (rescaledProfile φ N) x) := by
  ext ⟨x, y⟩ <;> rfl

/-- Scalar reduction of the rotational conjugacy $F_f \circ K = K \circ R_\omega$ for
$K(\theta) = (\theta + u(\theta), v(\theta))$. -/
theorem planarForcingMap_conjugacy_iff (ω : ℝ) (f u v : ℝ → ℝ) :
    (∀ θ : ℝ, planarForcingMap ω f (θ + u θ, v θ) = (θ + ω + u (θ + ω), v (θ + ω))) ↔
      (∀ θ : ℝ, v θ = u θ - u (θ - ω) ∧
        u (θ + ω) - 2 * u θ + u (θ - ω) = f (θ + u θ)) := by
  constructor
  · intro hconj
    have hv : ∀ θ : ℝ, v θ = u θ - u (θ - ω) := fun θ ↦ by
      have h1 := congrArg Prod.fst (hconj (θ - ω))
      have h2 := congrArg Prod.snd (hconj (θ - ω))
      simp only [planarForcingMap_apply, sub_add_cancel] at h1 h2
      linarith
    intro θ
    refine ⟨hv θ, ?_⟩
    have h2 := congrArg Prod.snd (hconj θ)
    simp only [planarForcingMap_apply] at h2
    have hv1 := hv θ
    have hv2 := hv (θ + ω)
    rw [add_sub_cancel_right] at hv2
    linarith
  · intro h θ
    have hθ := h θ
    have hθp := h (θ + ω)
    rw [show θ + ω - ω = θ by ring] at hθp
    simp only [planarForcingMap_apply, Prod.mk.injEq]
    constructor <;> linarith

/-- Translation gauge symmetry $u_c(\theta) = c + u(\theta + c)$ preserving the scalar conjugacy
equation. -/
def gaugeShift (c : ℝ) (u : ℝ → ℝ) (θ : ℝ) : ℝ := c + u (θ + c)

/-- Definitional formula for `gaugeShift`. -/
theorem gaugeShift_def (c : ℝ) (u : ℝ → ℝ) (θ : ℝ) :
    gaugeShift c u θ = c + u (θ + c) := rfl

/-- If $u$ solves $u(\theta + \omega) - 2 u(\theta) + u(\theta - \omega) = f(\theta + u(\theta))$,
then $u_c$ solves the same equation for every $c \in \mathbb{R}$. -/
theorem gaugeShift_sol {ω c : ℝ} {f u : ℝ → ℝ}
    (hu : ∀ θ : ℝ, u (θ + ω) - 2 * u θ + u (θ - ω) = f (θ + u θ)) (θ : ℝ) :
    gaugeShift c u (θ + ω) - 2 * gaugeShift c u θ + gaugeShift c u (θ - ω) =
      f (θ + gaugeShift c u θ) := by
  have h1 := hu (θ + c)
  have harg1 : θ + ω + c = θ + c + ω := by ring
  have harg2 : θ - ω + c = θ + c - ω := by ring
  have harg3 : θ + (c + u (θ + c)) = θ + c + u (θ + c) := by ring
  simp only [gaugeShift_def, harg1, harg2, harg3]
  linarith

/-- Mean-value shift identity $\int_0^1 u_c(\theta)\,d\theta = c + \int_0^1 u(\theta)\,d\theta$
for $1$-periodic integrable $u$. -/
theorem integral_gaugeShift {c : ℝ} {u : ℝ → ℝ} (hper : Function.Periodic u 1)
    (hint : ∀ a b : ℝ, IntervalIntegrable u volume a b) :
    (∫ θ in (0 : ℝ)..1, gaugeShift c u θ) = c + ∫ θ in (0 : ℝ)..1, u θ := by
  have hu_int : IntervalIntegrable (fun θ : ℝ ↦ u (θ + c)) volume 0 1 := by
    simpa using (hint (0 + c) (1 + c)).comp_add_right c
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 := intervalIntegrable_const
  have hper_c := hper.intervalIntegral_add_eq c 0
  rw [zero_add, add_comm c 1] at hper_c
  simp_rw [gaugeShift_def]
  rw [intervalIntegral.integral_add hc_int hu_int, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul, intervalIntegral.integral_comp_add_right u c, zero_add, hper_c]

/-! ### 4. First-order analytic cohomological lemma under stretched-exponential divisors -/

/-- Stretched-exponential derivative-loss exponent $\beta = p / (1 - p)$. -/
noncomputable def cohomologyExp (p : ℝ) : ℝ := p / (1 - p)

/-- Definitional formula for `cohomologyExp`. -/
theorem cohomologyExp_def (p : ℝ) : cohomologyExp p = p / (1 - p) := rfl

/-- Positivity $0 < \beta$ when $0 < p < 1$. -/
theorem cohomologyExp_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < cohomologyExp p :=
  div_pos hp0 (sub_pos.mpr hp1)

/-- Explicit cohomological constant $B > 0$ depending solely on $p, D, A$. -/
noncomputable def cohomologyConst (p D A : ℝ) : ℝ :=
  (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) +
    max 0 (Real.log (D / (2 * Real.pi))) + 1 / (cohomologyExp p * Real.exp 1) + 1

/-- Definitional formula for `cohomologyConst`. -/
theorem cohomologyConst_def (p D A : ℝ) :
    cohomologyConst p D A =
      (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) +
        max 0 (Real.log (D / (2 * Real.pi))) + 1 / (cohomologyExp p * Real.exp 1) + 1 := rfl

/-- Strict positivity $1 \le B$ (hence $0 < B$) for `0 < p < 1`, `0 < D`, `0 < A`. -/
theorem cohomologyConst_pos {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A) :
    0 < cohomologyConst p D A := by
  have h1 : 0 ≤ (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) := by
    refine mul_nonneg (mul_nonneg (sub_pos.mpr hp1).le (Real.rpow_nonneg hA.le _))
      (Real.rpow_nonneg (div_pos hp0 Real.pi_pos).le _)
  have h2 : 0 ≤ max 0 (Real.log (D / (2 * Real.pi))) := le_max_left _ _
  have h3 : 0 ≤ 1 / (cohomologyExp p * Real.exp 1) :=
    div_nonneg zero_le_one (mul_pos (cohomologyExp_pos hp0 hp1) (Real.exp_pos 1)).le
  rw [cohomologyConst_def]
  linarith

/-- Forward cohomological Fourier multiplier solution
$w_+(\theta) = \sum_{k \ne 0} \frac{\widehat{g}(k)}{e^{2\pi i k \omega} - 1} e^{2\pi i k \theta}$.
-/
noncomputable def cohomPlusSol (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (if k = 0 then (0 : ℂ) else
    stripFourier g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1)) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)

/-- Definitional formula for `cohomPlusSol`. -/
theorem cohomPlusSol_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    cohomPlusSol ω g z = ∑' k : ℤ, (if k = 0 then (0 : ℂ) else
      stripFourier g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := rfl

/-- Backward cohomological Fourier multiplier solution
$w_-(\theta) = \sum_{k \ne 0} \frac{\widehat{g}(k)}{1 - e^{-2\pi i k \omega}} e^{2\pi i k \theta}$.
-/
noncomputable def cohomMinusSol (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, (if k = 0 then (0 : ℂ) else
    stripFourier g k / (1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)))) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)

/-- Definitional formula for `cohomMinusSol`. -/
theorem cohomMinusSol_def (ω : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    cohomMinusSol ω g z = ∑' k : ℤ, (if k = 0 then (0 : ℂ) else
      stripFourier g k / (1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := rfl

private lemma norm_exp_twoPi_mul_sub_one_ge (α : ℝ) :
    4 * Real.distInt α ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) - 1‖ := by
  simpa [CircleMethod.stdExp_def] using CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one α

private lemma norm_one_sub_exp_neg_twoPi_mul_ge (α : ℝ) :
    4 * Real.distInt α ≤ ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ))‖ := by
  have heq : 1 - Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ)) =
      -(Complex.exp (2 * Real.pi * Complex.I * ((-α : ℝ) : ℂ)) - 1) := by
    push_cast; ring_nf
  rw [heq, norm_neg, ← Real.distInt_neg α]
  exact norm_exp_twoPi_mul_sub_one_ge (-α)

private lemma young_stretched_exp_bound {p A t x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A)
    (ht : 0 < t) (hx : 0 ≤ x) :
    A * x ^ p - Real.pi * t * x ≤
      (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) * t ^ (-(p / (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set P : ℝ := 1 / p
  set Q : ℝ := 1 / (1 - p)
  have hP1 : 1 < P := one_lt_one_div hp0 hp1
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP1, ?_⟩
    dsimp [P, Q]
    field_simp [hp0.ne', h1p.ne']
    ring
  let b : ℝ := (Real.pi * t / p) ^ p * x ^ p
  let a : ℝ := A * (p / (Real.pi * t)) ^ p
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hy : b * a ≤ b ^ P / P + a ^ (1 / (1 - p)) / (1 / (1 - p)) := by
    simpa [P, Q] using Real.young_inequality_of_nonneg hb0 ha0 hPQ
  have hab : b * a = A * x ^ p := by
    dsimp [a, b]
    rw [mul_comm, mul_assoc, ← mul_assoc ((p / (Real.pi * t)) ^ p),
      ← Real.mul_rpow (by positivity) (by positivity)]
    have hcancel : p / (Real.pi * t) * (Real.pi * t / p) = 1 := by
      field_simp [hp0.ne', Real.pi_ne_zero, ht.ne']
    rw [hcancel, Real.one_rpow, one_mul]
  have hbp : b ^ P / P = Real.pi * t * x := by
    dsimp [b, P]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hx _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hx, mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one]
    field_simp [hp0.ne']
  have haq : a ^ (1 / (1 - p)) / (1 / (1 - p)) =
      (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) * t ^ (-(p / (1 - p))) := by
    dsimp only [a]
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity),
      show p * (1 / (1 - p)) = p / (1 - p) by ring,
      show p / (Real.pi * t) = (p / Real.pi) * t⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le),
      ← Real.rpow_neg_eq_inv_rpow]
    field_simp [h1p.ne']
  linarith [hy, hab, hbp, haq]

private lemma tsum_exp_neg_pi_mul_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, Real.exp (-Real.pi * t * (n + 1 : ℕ))) ≤ (Real.pi * t)⁻¹ := by
  let q : ℝ := Real.exp (-Real.pi * t)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht)
  have heq : (fun n : ℕ ↦ Real.exp (-Real.pi * t * (n + 1 : ℕ))) = fun n : ℕ ↦ q * q ^ n := by
    ext n
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hsub : 1 - q = q * (Real.exp (Real.pi * t) - 1) := by
    dsimp [q]; rw [mul_sub, mul_one, ← Real.exp_add]; simp
  have hle : Real.pi * t ≤ Real.exp (Real.pi * t) - 1 := by
    linarith [Real.add_one_le_exp (Real.pi * t)]
  have hpos_q : 0 < q := Real.exp_pos _
  have hinv_pos : 0 < Real.exp (Real.pi * t) - 1 := by linarith [mul_pos Real.pi_pos ht]
  calc
    q * (1 - q)⁻¹ = q * (q * (Real.exp (Real.pi * t) - 1))⁻¹ := by rw [hsub]
    _ = (Real.exp (Real.pi * t) - 1)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos_q.ne', one_mul]
    _ ≤ (Real.pi * t)⁻¹ := inv_anti₀ (mul_pos Real.pi_pos ht) hle

private lemma log_inv_le_rpow_neg_div {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Real.log (1 / t) ≤ t ^ (-β) / (β * Real.exp 1) := by
  have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos ht (-β)) (Real.exp_pos 1))
  rw [Real.log_div (Real.rpow_pos_of_pos ht (-β)).ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow ht] at h2
  have h3 : (-β) * Real.log t ≤ t ^ (-β) / Real.exp 1 := by linarith
  have h4 : Real.log (1 / t) = (-Real.log t) := by rw [one_div, Real.log_inv]
  rw [h4, show -Real.log t = ((-β) * Real.log t) / β by field_simp [hβ.ne']]
  calc
    ((-β) * Real.log t) / β ≤ (t ^ (-β) / Real.exp 1) / β :=
      div_le_div_of_nonneg_right h3 hβ.le
    _ = t ^ (-β) / (β * Real.exp 1) := by ring

private lemma cohom_multiplier_summable_and_bound {ω p D A t R : ℝ} {g : ℂ → ℂ}
    (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hA : 0 < A)
    (hω : StretchedDivisorBound ω p D A) (ht0 : 0 < t) (ht1 : t ≤ 1) (htR : t < R)
    (hg : MemStripAlg R g) (c : ℤ → ℂ)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ ‖stripFourier g k‖ / (4 * Real.distInt ((k : ℝ) * ω)))
    (hc0 : c 0 = 0) :
    Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|)) ∧
      (∑' k : ℤ, ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|)) ≤
        Real.exp (cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R g := by
  have hR : 0 < R := ht0.trans htR
  have hβ : 0 < cohomologyExp p := cohomologyExp_pos hp0 hp1
  set C_y : ℝ := (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p))
  have hterm : ∀ k : ℤ, k ≠ 0 →
      ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) ≤
        (D / 4) * stripNorm R g * Real.exp (A * |(k : ℝ)| ^ p - 2 * Real.pi * t * |(k : ℝ)|) := by
    intro k hk
    obtain ⟨hdist_pos, hdist_inv⟩ := hω k hk
    have h4 : 0 < 4 * Real.distInt ((k : ℝ) * ω) := by positivity
    have hfourier := norm_stripFourier_le hR hg k
    have hnorm_nonneg : 0 ≤ stripNorm R g * Real.exp (-2 * Real.pi * R * |(k : ℝ)|) :=
      mul_nonneg (stripNorm_nonneg R g) (Real.exp_nonneg _)
    calc
      ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|)
        ≤ (‖stripFourier g k‖ / (4 * Real.distInt ((k : ℝ) * ω))) *
            Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_right (hc k hk) (Real.exp_nonneg _)
      _ = (4⁻¹ * (Real.distInt ((k : ℝ) * ω))⁻¹) * ‖stripFourier g k‖ *
            Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) := by ring
      _ ≤ (4⁻¹ * (D * Real.exp (A * |(k : ℝ)| ^ p))) *
            (stripNorm R g * Real.exp (-2 * Real.pi * R * |(k : ℝ)|)) *
            Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdist_inv (by positivity))
            hfourier (norm_nonneg _) (by positivity)) le_rfl (Real.exp_nonneg _)
            (mul_nonneg (by positivity) hnorm_nonneg)
      _ = (D / 4) * stripNorm R g *
            (Real.exp (A * |(k : ℝ)| ^ p) * Real.exp (-2 * Real.pi * R * |(k : ℝ)|) *
              Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|)) := by ring
      _ = (D / 4) * stripNorm R g *
            Real.exp (A * |(k : ℝ)| ^ p - 2 * Real.pi * t * |(k : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hyoung : ∀ n : ℕ,
      Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ)) ≤
        Real.exp (C_y * t ^ (-cohomologyExp p)) * Real.exp (-Real.pi * t * (n + 1 : ℕ)) := by
    intro n
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hy := young_stretched_exp_bound hp0 hp1 hA ht0 (Nat.cast_nonneg (n + 1))
    have hcy : C_y * t ^ (-cohomologyExp p) =
        (1 - p) * A ^ (1 / (1 - p)) * (p / Real.pi) ^ (p / (1 - p)) * t ^ (-(p / (1 - p))) := by
      dsimp only [C_y, cohomologyExp]
    linarith
  have hgeom_nat : Summable (fun n : ℕ ↦
      Real.exp (C_y * t ^ (-cohomologyExp p)) * Real.exp (-Real.pi * t * (n + 1 : ℕ))) := by
    have hq0 : 0 ≤ Real.exp (-Real.pi * t) := Real.exp_nonneg _
    have hq1 : Real.exp (-Real.pi * t) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht0)
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left
      (Real.exp (C_y * t ^ (-cohomologyExp p)) * Real.exp (-Real.pi * t))).congr fun n ↦ ?_
    have hq_pow : Real.exp (-Real.pi * t * (n + 1 : ℕ)) =
        Real.exp (-Real.pi * t) * (Real.exp (-Real.pi * t)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [mul_assoc, ← hq_pow]
  have hsum_nat : Summable (fun n : ℕ ↦
      Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hyoung hgeom_nat
  let maj : ℤ → ℝ := fun k ↦ if k = 0 then 0 else
    (D / 4) * stripNorm R g * Real.exp (A * |(k : ℝ)| ^ p - 2 * Real.pi * t * |(k : ℝ)|)
  have hmaj_nat : Summable (fun n : ℕ ↦ maj (n + 1 : ℕ)) := by
    have heq : (fun n : ℕ ↦ maj (n + 1 : ℕ)) = fun n : ℕ ↦
        (D / 4) * stripNorm R g *
          Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ)) := by
      ext n
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [maj, hne, ↓reduceIte, Int.cast_natCast, Nat.abs_cast]
    rw [heq]
    exact hsum_nat.mul_left _
  have hmaj_neg : Summable (fun n : ℕ ↦ maj (-(n + 1 : ℕ))) := by
    have heq : (fun n : ℕ ↦ maj (-(n + 1 : ℕ))) = fun n : ℕ ↦ maj (n + 1 : ℕ) := by
      ext n
      dsimp only [maj]
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg]
      split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
    rw [heq]
    exact hmaj_nat
  have hmaj_nat0 : Summable (fun n : ℕ ↦ maj (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (hmaj_nat.congr fun n ↦ by push_cast; rfl)
  have hmaj_neg0 : Summable (fun n : ℕ ↦ maj (-(n : ℤ))) :=
    (summable_nat_add_iff 1).mp (hmaj_neg.congr fun n ↦ by push_cast; ring_nf)
  have hmaj_sum : Summable maj :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hmaj_nat0, hmaj_neg0⟩
  have hsum : Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (fun k ↦ ?_) hmaj_sum
    by_cases hk : k = 0
    · subst hk; simp [hc0, maj]
    · dsimp only [maj]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact hterm k hk
  refine ⟨hsum, ?_⟩
  have htsum_maj : (∑' k : ℤ, maj k) = 2 * ∑' n : ℕ, maj (n + 1 : ℕ) := by
    rw [tsum_of_nat_of_neg_add_one hmaj_nat0
      (hmaj_neg.congr fun n ↦ by push_cast; ring_nf), hmaj_nat0.tsum_eq_zero_add]
    have h0 : maj 0 = 0 := by simp [maj]
    have hneg_eq : (∑' n : ℕ, maj (-((n : ℤ) + 1))) = ∑' n : ℕ, maj (n + 1 : ℕ) := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [maj]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg]
      split_ifs with h1 h2 <;> [rfl; omega; omega; (push_cast; rfl)]
    change maj 0 + (∑' b : ℕ, maj (b + 1 : ℕ)) + ∑' n : ℕ, maj (-((n : ℤ) + 1)) =
      2 * ∑' n : ℕ, maj (n + 1 : ℕ)
    rw [h0, zero_add, hneg_eq]
    ring
  have htsum_nat : (∑' n : ℕ, maj (n + 1 : ℕ)) ≤
      (D / 4) * stripNorm R g * Real.exp (C_y * t ^ (-cohomologyExp p)) * (Real.pi * t)⁻¹ := by
    have heq : (fun n : ℕ ↦ maj (n + 1 : ℕ)) = fun n : ℕ ↦
        (D / 4) * stripNorm R g *
          Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ)) := by
      ext n
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [maj, hne, ↓reduceIte, Int.cast_natCast, Nat.abs_cast]
    rw [heq, tsum_mul_left]
    have hle1 : (∑' n : ℕ, Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ))) ≤
        ∑' n : ℕ, Real.exp (C_y * t ^ (-cohomologyExp p)) * Real.exp (-Real.pi * t * (n + 1 : ℕ)) :=
      hsum_nat.tsum_le_tsum hyoung hgeom_nat
    rw [tsum_mul_left] at hle1
    have hcoeff : 0 ≤ (D / 4) * stripNorm R g :=
      mul_nonneg (by positivity) (stripNorm_nonneg R g)
    calc
      (D / 4) * stripNorm R g *
          ∑' n : ℕ, Real.exp (A * ((n + 1 : ℕ) : ℝ) ^ p - 2 * Real.pi * t * (n + 1 : ℕ))
        ≤ (D / 4) * stripNorm R g *
            (Real.exp (C_y * t ^ (-cohomologyExp p)) *
              ∑' n : ℕ, Real.exp (-Real.pi * t * (n + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_left hle1 hcoeff
      _ ≤ (D / 4) * stripNorm R g *
            (Real.exp (C_y * t ^ (-cohomologyExp p)) * (Real.pi * t)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (tsum_exp_neg_pi_mul_le ht0) (Real.exp_nonneg _)) hcoeff
      _ = (D / 4) * stripNorm R g * Real.exp (C_y * t ^ (-cohomologyExp p)) * (Real.pi * t)⁻¹ := by
          ring
  have hlog_bd : Real.log ((D / (2 * Real.pi)) * (1 / t)) + C_y * t ^ (-cohomologyExp p) ≤
      cohomologyConst p D A * t ^ (-cohomologyExp p) := by
    have h1t : 1 ≤ t ^ (-cohomologyExp p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (neg_nonpos.mpr hβ.le)
    have hlog_split : Real.log ((D / (2 * Real.pi)) * (1 / t)) =
        Real.log (D / (2 * Real.pi)) + Real.log (1 / t) :=
      Real.log_mul (by positivity) (by positivity)
    have hlog1 : Real.log (D / (2 * Real.pi)) ≤ max 0 (Real.log (D / (2 * Real.pi))) :=
      le_max_right 0 _
    have hlog2 : Real.log (1 / t) ≤
        (1 / (cohomologyExp p * Real.exp 1)) * t ^ (-cohomologyExp p) := by
      simpa [div_eq_inv_mul] using log_inv_le_rpow_neg_div hβ ht0
    have hnonneg_max : 0 ≤ max 0 (Real.log (D / (2 * Real.pi))) := le_max_left 0 _
    dsimp only [cohomologyConst, C_y]
    nlinarith
  have hpref_eq : 2 * ((D / 4) * stripNorm R g * Real.exp (C_y * t ^ (-cohomologyExp p)) *
      (Real.pi * t)⁻¹) =
      ((D / (2 * Real.pi)) * (1 / t) * Real.exp (C_y * t ^ (-cohomologyExp p))) *
        stripNorm R g := by
    field_simp [Real.pi_ne_zero, ht0.ne']
    ring
  have hexp_pref : (D / (2 * Real.pi)) * (1 / t) * Real.exp (C_y * t ^ (-cohomologyExp p)) ≤
      Real.exp (cohomologyConst p D A * t ^ (-cohomologyExp p)) := by
    rw [← Real.exp_log (show 0 < (D / (2 * Real.pi)) * (1 / t) by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog_bd
  calc
    (∑' k : ℤ, ‖c k‖ * Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|))
      ≤ ∑' k : ℤ, maj k := by
        refine hsum.tsum_le_tsum (fun k ↦ ?_) hmaj_sum
        by_cases hk : k = 0
        · subst hk; simp [hc0, maj]
        · dsimp only [maj]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          exact hterm k hk
    _ = 2 * ∑' n : ℕ, maj (n + 1 : ℕ) := htsum_maj
    _ ≤ 2 * ((D / 4) * stripNorm R g * Real.exp (C_y * t ^ (-cohomologyExp p)) *
          (Real.pi * t)⁻¹) := mul_le_mul_of_nonneg_left htsum_nat zero_le_two
    _ = ((D / (2 * Real.pi)) * (1 / t) * Real.exp (C_y * t ^ (-cohomologyExp p))) *
          stripNorm R g := hpref_eq
    _ ≤ Real.exp (cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R g :=
        mul_le_mul_of_nonneg_right hexp_pref (stripNorm_nonneg R g)

private lemma summable_fourier_mode_on_stripC {r : ℝ} {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|)))
    {z : ℂ} (hz : z ∈ stripC r) :
    Summable (fun k : ℤ ↦ c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_mul_exp_twoPi_I_le (c k) k (mem_stripC_iff.mp hz).le) hc)

private lemma memStripAlg_fourierSeries {r : ℝ} (hr : 0 < r) {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|)))
    (hc0 : c 0 = 0) :
    let f : ℂ → ℂ := fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)
    MemStripAlg r f ∧ stripAvg f = 0 ∧
      stripNorm r f ≤ ∑' k : ℤ, ‖c k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|) := by
  intro f
  set S : ℝ := ∑' k : ℤ, ‖c k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|)
  have hpt_bd : ∀ z ∈ stripC r, ∀ k : ℤ,
      ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)‖ ≤
        ‖c k‖ * Real.exp (2 * Real.pi * r * |(k : ℝ)|) :=
    fun _ hz k ↦ norm_mul_exp_twoPi_I_le (c k) k (mem_stripC_iff.mp hz).le
  have hnorm_le : ∀ z ∈ stripC r, ‖f z‖ ≤ S := by
    intro z hz
    have hsum_z := summable_fourier_mode_on_stripC hc hz
    calc
      ‖f z‖ ≤ ∑' k : ℤ, ‖c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)‖ :=
        norm_tsum_le_tsum_norm hsum_z.norm
      _ ≤ S := hsum_z.norm.tsum_le_tsum (hpt_bd z hz) hc
  have hmem : MemStripAlg r f := by
    refine MemStripAlg.of_bound (fun z ↦ ?_) (fun z₀ hz₀ ↦ ?_) (M := S) hnorm_le
    · dsimp only [f]
      refine tsum_congr fun k ↦ ?_
      have heq : 2 * Real.pi * Complex.I * (k : ℂ) * (z + 1) =
          2 * Real.pi * Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · let t : ℝ := (r - |z₀.im|) / 2
      have ht : 0 < t := by dsimp [t]; linarith [mem_stripC_iff.mp hz₀]
      have hz₀_sub : z₀ ∈ stripC (r - t) := by
        rw [mem_stripC_iff] at hz₀ ⊢; dsimp [t]; linarith
      have hball : Metric.ball z₀ t ⊆ stripC r := ball_subset_stripC hz₀_sub
      have hunif : TendstoUniformlyOn (fun s : Finset ℤ ↦ fun z : ℂ ↦
          ∑ k ∈ s, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) f
          Filter.atTop (Metric.ball z₀ t) :=
        tendstoUniformlyOn_tsum hc fun k z hz ↦ hpt_bd z (hball hz) k
      have hdiff_ball : DifferentiableOn ℂ f (Metric.ball z₀ t) :=
        hunif.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall fun s ↦ by
          refine DifferentiableOn.fun_sum fun k _ ↦ ?_
          exact (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn)
          Metric.isOpen_ball
      exact (hdiff_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ht))).differentiableWithinAt
  have hc_sum : Summable c := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc)
    have hexp : 1 ≤ Real.exp (2 * Real.pi * r * |(k : ℝ)|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hr.le)
        (abs_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hexp (norm_nonneg (c k))
  have havg : stripAvg f = 0 := by
    rw [← stripFourier_zero f, stripFourier_tsum_eq hc_sum 0, hc0]
  exact ⟨hmem, havg, stripNorm_le_of_forall_le
    (tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hnorm_le⟩

private lemma isRealOnCircleC_fourierSeries {c : ℤ → ℂ} (hc : Summable c)
    (hconj : ∀ k : ℤ, c (-k) = star (c k)) :
    IsRealOnCircleC
      (fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) := by
  intro x
  let F : ℤ → ℂ := fun k ↦ c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  have hF_sum : Summable F := by
    refine Summable.of_norm (hc.norm.congr fun k ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]
  have hstar_term : ∀ k : ℤ, starRingEnd ℂ (F k) = F (-k) := by
    intro k
    dsimp only [F]
    rw [map_mul, ← Complex.exp_conj, ← Complex.star_def, ← hconj k]
    congr 2
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hstar_sum : starRingEnd ℂ (∑' k : ℤ, F k) = ∑' k : ℤ, F k := by
    rw [Complex.conj_tsum]
    simp_rw [hstar_term]
    exact (Equiv.neg ℤ).tsum_eq F
  exact Complex.conj_eq_iff_im.mp hstar_sum

private lemma eq_zero_of_diffPlus_eq_zero {ω p D A r : ℝ} (hω : StretchedDivisorBound ω p D A)
    (hr : 0 < r) {h : ℂ → ℂ} (hh : MemStripAlg r h) (hh_avg : stripAvg h = 0)
    (hdiff : ∀ z ∈ stripC r, diffPlus ω h z = 0) :
    ∀ z ∈ stripC r, h z = 0 := by
  have hfourier : ∀ k : ℤ, stripFourier h k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using hh_avg
    · have hshift : stripFourier (fun z ↦ h (z + (ω : ℂ))) k =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) * stripFourier h k := by
        rw [stripFourier_def, stripFourier_def]
        have hcomp : (fun x : ℝ ↦ h ((x : ℂ) + (ω : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
            fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) *
              (h ((x + ω : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + ω : ℝ) : ℂ))) := by
          ext x
          have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + ω : ℝ) : ℂ)) =
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hcast : ((x : ℂ) + (ω : ℂ)) = ((x + ω : ℝ) : ℂ) := (Complex.ofReal_add x ω).symm
          rw [hcast, ← hexp, mul_left_comm]
        rw [hcomp, intervalIntegral.integral_const_mul]
        have hper : Function.Periodic (fun t : ℝ ↦ h (t : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) 1 := by
          intro t
          have h1 : h ((t + 1 : ℝ) : ℂ) = h (t : ℂ) := by
            simpa [Complex.ofReal_add] using hh.periodic (t : ℂ)
          have h2 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((t + 1 : ℝ) : ℂ)) =
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
            have harg : -2 * Real.pi * Complex.I * (k : ℂ) * ((t + 1 : ℝ) : ℂ) =
                -2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) +
                  ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
            rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          change h ((t + 1 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((t + 1 : ℝ) : ℂ)) =
            h (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
          rw [h1, h2]
        have hper_int := hper.intervalIntegral_add_eq ω 0
        rw [zero_add] at hper_int
        rw [intervalIntegral.integral_comp_add_right
          (fun t : ℝ ↦ h (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) ω,
          zero_add, add_comm 1 ω, hper_int]
      have hzero_f : stripFourier (diffPlus ω h) k = 0 := by
        rw [stripFourier_def]
        have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            diffPlus ω h x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x) = 0 :=
          fun x _ ↦ by rw [hdiff x (ofReal_mem_stripC hr x), zero_mul]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      have hsub : stripFourier (diffPlus ω h) k =
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1) * stripFourier h k := by
        have he : Continuous fun x : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x) := by fun_prop
        have hi₁ : IntervalIntegrable (fun x : ℝ ↦
            h (x + (ω : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)) volume 0 1 :=
          (((hh.shiftPlus ω).continuous_ofReal hr).mul he).intervalIntegrable 0 1
        have hi₂ : IntervalIntegrable (fun x : ℝ ↦
            h x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * x)) volume 0 1 :=
          ((hh.continuous_ofReal hr).mul he).intervalIntegrable 0 1
        have hsub' : stripFourier (diffPlus ω h) k =
            stripFourier (fun z ↦ h (z + (ω : ℂ))) k - stripFourier h k := by
          simpa [stripFourier_def, diffPlus_apply, sub_mul] using
            intervalIntegral.integral_sub hi₁ hi₂
        rw [hsub', hshift]
        ring
      rw [hzero_f] at hsub
      have hne : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1 ≠ 0 := by
        intro h0
        have h1 : 4 * Real.distInt ((k : ℝ) * ω) ≤
            ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1‖ := by
          have harg : (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
              2 * Real.pi * Complex.I * (((k : ℝ) * ω : ℝ) : ℂ) := by push_cast; ring
          rw [harg]
          exact norm_exp_twoPi_mul_sub_one_ge ((k : ℝ) * ω)
        rw [h0, norm_zero] at h1
        linarith [(hω k hk).1]
      exact (mul_eq_zero.mp hsub.symm).resolve_left hne
  intro z hz
  rw [← tsum_stripFourier_mul_exp_eq hr hh hz]
  simp [hfourier]

private lemma eq_zero_of_diffMinus_eq_zero {ω p D A r : ℝ} (hω : StretchedDivisorBound ω p D A)
    (hr : 0 < r) {h : ℂ → ℂ} (hh : MemStripAlg r h) (hh_avg : stripAvg h = 0)
    (hdiff : ∀ z ∈ stripC r, diffMinus ω h z = 0) :
    ∀ z ∈ stripC r, h z = 0 := by
  refine eq_zero_of_diffPlus_eq_zero hω hr hh hh_avg fun z hz ↦ ?_
  have h1 := hdiff (z + (ω : ℂ)) (add_ofReal_mem_stripC hz ω)
  simpa [diffMinus_apply, diffPlus_apply, add_sub_cancel_right] using h1

/-- Existence, uniqueness, reality preservation, and exponential strip bound for the forward
difference equation $D_+ w = g$. -/
theorem exists_diffPlus_sol {ω p D A t R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D)
    (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (ht0 : 0 < t) (ht1 : t ≤ 1) (htR : t < R)
    {g : ℂ → ℂ} (hg : MemStripAlg R g) (hg_avg : stripAvg g = 0) :
    let w := cohomPlusSol ω g
    MemStripAlg (R - t) w ∧ stripAvg w = 0 ∧
      (∀ z ∈ stripC (R - t), diffPlus ω w z = g z) ∧
      stripNorm (R - t) w ≤
        Real.exp (cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R g ∧
      (IsRealOnCircleC g → IsRealOnCircleC w) ∧
      (∀ w' : ℂ → ℂ, MemStripAlg (R - t) w' → stripAvg w' = 0 →
        (∀ z ∈ stripC (R - t), diffPlus ω w' z = g z) → ∀ z ∈ stripC (R - t), w' z = w z) := by
  have hR : 0 < R := ht0.trans htR
  have hRt : 0 < R - t := sub_pos.mpr htR
  let c : ℤ → ℂ := fun k ↦ if k = 0 then 0 else
    stripFourier g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1)
  have hw_def : cohomPlusSol ω g =
      fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := rfl
  dsimp only
  rw [hw_def]
  have hc0 : c 0 = 0 := by simp [c]
  have hc_bd : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ ‖stripFourier g k‖ / (4 * Real.distInt ((k : ℝ) * ω)) := by
    intro k hk
    dsimp only [c]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_div]
    have hdist : 0 < 4 * Real.distInt ((k : ℝ) * ω) := by linarith [(hω k hk).1]
    have hlow : 4 * Real.distInt ((k : ℝ) * ω) ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1‖ := by
      have harg : (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
          2 * Real.pi * Complex.I * (((k : ℝ) * ω : ℝ) : ℂ) := by push_cast; ring
      rw [harg]
      exact norm_exp_twoPi_mul_sub_one_ge ((k : ℝ) * ω)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hdist hlow
  obtain ⟨hsum_exp, hsum_le⟩ := cohom_multiplier_summable_and_bound hp0 hp1 hD hA hω ht0 ht1 htR
    hg c hc_bd hc0
  obtain ⟨hw_alg, hw_avg, hw_norm⟩ := memStripAlg_fourierSeries hRt hsum_exp hc0
  have hc_sum : Summable c := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_exp)
    have hexp : 1 ≤ Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hRt.le)
        (abs_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hexp (norm_nonneg (c k))
  have hmul_eq : ∀ k : ℤ,
      c k * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1) = stripFourier g k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa [c] using hg_avg.symm
    · have hne : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1 ≠ 0 := by
        intro h0
        have h1 : 4 * Real.distInt ((k : ℝ) * ω) ≤
            ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1‖ := by
          have harg : (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
              2 * Real.pi * Complex.I * (((k : ℝ) * ω : ℝ) : ℂ) := by push_cast; ring
          rw [harg]
          exact norm_exp_twoPi_mul_sub_one_ge ((k : ℝ) * ω)
        rw [h0, norm_zero] at h1
        linarith [(hω k hk).1]
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact div_mul_cancel₀ _ hne
  have hsol : ∀ z ∈ stripC (R - t),
      diffPlus ω (fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) z =
        g z := by
    intro z hz
    rw [diffPlus_apply]
    have hs1 := summable_fourier_mode_on_stripC hsum_exp (add_ofReal_mem_stripC hz ω)
    have hs2 := summable_fourier_mode_on_stripC hsum_exp hz
    rw [← hs1.tsum_sub hs2]
    have hterm_eq : (fun k : ℤ ↦
        c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z + (ω : ℂ))) -
        c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) = fun k : ℤ ↦
        stripFourier g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
      ext k
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z + (ω : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc, ← sub_mul]
      have hfac : c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - c k =
          c k * (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) - 1) := by ring
      rw [hfac, hmul_eq k]
    rw [hterm_eq]
    exact tsum_stripFourier_mul_exp_eq hR hg (stripC_mono (by linarith) hz)
  refine ⟨hw_alg, hw_avg, hsol, hw_norm.trans hsum_le, ?_, ?_⟩
  · intro hreal
    refine isRealOnCircleC_fourierSeries hc_sum fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, hreal.stripFourier_neg k,
        Complex.star_def, map_div₀, map_sub, map_one, ← Complex.exp_conj]
      congr 3
      simp only [Int.cast_neg, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_intCast]
      ring
  · intro w' hw'_alg hw'_avg hw'_eq z hz
    have havg_diff : stripAvg (fun ζ ↦ w' ζ -
        ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ζ)) = 0 := by
      rw [stripAvg_sub hRt hw'_alg hw_alg, hw'_avg, hw_avg, sub_self]
    have hdiff_eq : ∀ ζ ∈ stripC (R - t),
        diffPlus ω (fun u ↦ w' u -
          ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * u)) ζ = 0 :=
      fun ζ hζ ↦ by
        have h1 : diffPlus ω w' ζ = g ζ := hw'_eq ζ hζ
        have h2 := hsol ζ hζ
        simp only [diffPlus_apply] at h1 h2 ⊢
        linear_combination h1 - h2
    exact sub_eq_zero.mp (eq_zero_of_diffPlus_eq_zero hω hRt (hw'_alg.sub hw_alg) havg_diff
      hdiff_eq z hz)

/-- Existence, uniqueness, reality preservation, and exponential strip bound for the backward
difference equation $D_- w = g$. -/
theorem exists_diffMinus_sol {ω p D A t R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D)
    (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (ht0 : 0 < t) (ht1 : t ≤ 1) (htR : t < R)
    {g : ℂ → ℂ} (hg : MemStripAlg R g) (hg_avg : stripAvg g = 0) :
    let w := cohomMinusSol ω g
    MemStripAlg (R - t) w ∧ stripAvg w = 0 ∧
      (∀ z ∈ stripC (R - t), diffMinus ω w z = g z) ∧
      stripNorm (R - t) w ≤
        Real.exp (cohomologyConst p D A * t ^ (-cohomologyExp p)) * stripNorm R g ∧
      (IsRealOnCircleC g → IsRealOnCircleC w) ∧
      (∀ w' : ℂ → ℂ, MemStripAlg (R - t) w' → stripAvg w' = 0 →
        (∀ z ∈ stripC (R - t), diffMinus ω w' z = g z) → ∀ z ∈ stripC (R - t), w' z = w z) := by
  have hR : 0 < R := ht0.trans htR
  have hRt : 0 < R - t := sub_pos.mpr htR
  let c : ℤ → ℂ := fun k ↦ if k = 0 then 0 else
    stripFourier g k / (1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)))
  have hw_def : cohomMinusSol ω g =
      fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := rfl
  dsimp only
  rw [hw_def]
  have hc0 : c 0 = 0 := by simp [c]
  have hc_bd : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ ‖stripFourier g k‖ / (4 * Real.distInt ((k : ℝ) * ω)) := by
    intro k hk
    dsimp only [c]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_div]
    have hdist : 0 < 4 * Real.distInt ((k : ℝ) * ω) := by linarith [(hω k hk).1]
    have hlow : 4 * Real.distInt ((k : ℝ) * ω) ≤
        ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ))‖ := by
      have harg : (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
          -2 * Real.pi * Complex.I * (((k : ℝ) * ω : ℝ) : ℂ) := by push_cast; ring
      rw [harg]
      exact norm_one_sub_exp_neg_twoPi_mul_ge ((k : ℝ) * ω)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hdist hlow
  obtain ⟨hsum_exp, hsum_le⟩ := cohom_multiplier_summable_and_bound hp0 hp1 hD hA hω ht0 ht1 htR
    hg c hc_bd hc0
  obtain ⟨hw_alg, hw_avg, hw_norm⟩ := memStripAlg_fourierSeries hRt hsum_exp hc0
  have hc_sum : Summable c := by
    refine Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_exp)
    have hexp : 1 ≤ Real.exp (2 * Real.pi * (R - t) * |(k : ℝ)|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hRt.le)
        (abs_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hexp (norm_nonneg (c k))
  have hmul_eq : ∀ k : ℤ,
      c k * (1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ))) =
        stripFourier g k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa [c] using hg_avg.symm
    · have hne : 1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) ≠ 0 := by
        intro h0
        have h1 : 4 * Real.distInt ((k : ℝ) * ω) ≤
            ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ))‖ := by
          have harg : (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
              -2 * Real.pi * Complex.I * (((k : ℝ) * ω : ℝ) : ℂ) := by push_cast; ring
          rw [harg]
          exact norm_one_sub_exp_neg_twoPi_mul_ge ((k : ℝ) * ω)
        rw [h0, norm_zero] at h1
        linarith [(hω k hk).1]
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact div_mul_cancel₀ _ hne
  have hsol : ∀ z ∈ stripC (R - t),
      diffMinus ω (fun z ↦ ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)) z =
        g z := by
    intro z hz
    rw [diffMinus_apply]
    have hs1 := summable_fourier_mode_on_stripC hsum_exp hz
    have hs2 := summable_fourier_mode_on_stripC hsum_exp (sub_ofReal_mem_stripC hz ω)
    rw [← hs1.tsum_sub hs2]
    have hterm_eq : (fun k : ℤ ↦
        c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) -
        c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z - (ω : ℂ)))) = fun k : ℤ ↦
        stripFourier g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
      ext k
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z - (ω : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc, ← sub_mul]
      have hfac : c k - c k * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ)) =
          c k * (1 - Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ω : ℂ))) := by ring
      rw [hfac, hmul_eq k]
    rw [hterm_eq]
    exact tsum_stripFourier_mul_exp_eq hR hg (stripC_mono (by linarith) hz)
  refine ⟨hw_alg, hw_avg, hsol, hw_norm.trans hsum_le, ?_, ?_⟩
  · intro hreal
    refine isRealOnCircleC_fourierSeries hc_sum fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      dsimp only [c]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, hreal.stripFourier_neg k,
        Complex.star_def, map_div₀, map_sub, map_one, ← Complex.exp_conj]
      congr 3
      simp only [Int.cast_neg, map_neg, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_intCast]
      ring
  · intro w' hw'_alg hw'_avg hw'_eq z hz
    have havg_diff : stripAvg (fun ζ ↦ w' ζ -
        ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ζ)) = 0 := by
      rw [stripAvg_sub hRt hw'_alg hw_alg, hw'_avg, hw_avg, sub_self]
    have hdiff_eq : ∀ ζ ∈ stripC (R - t),
        diffMinus ω (fun u ↦ w' u -
          ∑' k : ℤ, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * u)) ζ = 0 :=
      fun ζ hζ ↦ by
        have h1 : diffMinus ω w' ζ = g ζ := hw'_eq ζ hζ
        have h2 := hsol ζ hζ
        simp only [diffMinus_apply] at h1 h2 ⊢
        linear_combination h1 - h2
    exact sub_eq_zero.mp (eq_zero_of_diffMinus_eq_zero hω hRt (hw'_alg.sub hw_alg) havg_diff
      hdiff_eq z hz)

/-- Quantitative analytic cohomological lemma: under a stretched-exponential small-divisor bound
with $0 < p < 1$ and $D, A > 0$, there exists $B > 0$ depending only on $p, D, A$ such that for
every $0 < t \le 1$, $t < R$, and $g \in \mathcal{A}_R$ with $\langle g \rangle = 0$, both
equations $D_\pm w = g$ admit unique zero-average solutions in $\mathcal{A}_{R-t}$ obeying
$|w|_{R-t} \le \exp(B t^{-\beta}) |g|_R$ and preserving reality on $\mathbb{T}$. -/
theorem analytic_cohomology {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hA : 0 < A) :
    ∃ B > 0, ∀ (ω : ℝ), StretchedDivisorBound ω p D A →
      ∀ {t R : ℝ}, 0 < t → t ≤ 1 → t < R →
        ∀ {g : ℂ → ℂ}, MemStripAlg R g → stripAvg g = 0 →
          (∃ w : ℂ → ℂ, MemStripAlg (R - t) w ∧ stripAvg w = 0 ∧
            (∀ z ∈ stripC (R - t), diffPlus ω w z = g z) ∧
            stripNorm (R - t) w ≤ Real.exp (B * t ^ (-cohomologyExp p)) * stripNorm R g ∧
            (IsRealOnCircleC g → IsRealOnCircleC w) ∧
            (∀ w' : ℂ → ℂ, MemStripAlg (R - t) w' → stripAvg w' = 0 →
              (∀ z ∈ stripC (R - t), diffPlus ω w' z = g z) →
              ∀ z ∈ stripC (R - t), w' z = w z)) ∧
          (∃ w : ℂ → ℂ, MemStripAlg (R - t) w ∧ stripAvg w = 0 ∧
            (∀ z ∈ stripC (R - t), diffMinus ω w z = g z) ∧
            stripNorm (R - t) w ≤ Real.exp (B * t ^ (-cohomologyExp p)) * stripNorm R g ∧
            (IsRealOnCircleC g → IsRealOnCircleC w) ∧
            (∀ w' : ℂ → ℂ, MemStripAlg (R - t) w' → stripAvg w' = 0 →
              (∀ z ∈ stripC (R - t), diffMinus ω w' z = g z) →
              ∀ z ∈ stripC (R - t), w' z = w z)) := by
  refine ⟨cohomologyConst p D A, cohomologyConst_pos hp0 hp1 hA,
    fun ω hω t R ht0 ht1 htR g hg hg_avg ↦ ?_⟩
  exact ⟨⟨cohomPlusSol ω g, exists_diffPlus_sol hp0 hp1 hD hA hω ht0 ht1 htR hg hg_avg⟩,
    ⟨cohomMinusSol ω g, exists_diffMinus_sol hp0 hp1 hD hA hω ht0 ht1 htR hg hg_avg⟩⟩

end Papers.arxiv_2608_05239
