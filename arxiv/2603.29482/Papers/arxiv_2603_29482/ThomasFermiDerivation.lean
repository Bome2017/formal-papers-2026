module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# Derivation of the Thomas--Fermi Differential Equation

Formalization of the physical and analytical derivation of the Thomas--Fermi differential equation
from the effective electrostatic potential, the semi-classical phase-space momentum integral, and
Poisson's equation in $\mathbb{R}^3$, together with the positive-ion cutoff boundary relation.

## Main declarations

- `Papers.arxiv_2603_29482.posPart`: positive part $(y)_+ = (y + |y|)/2$ and algebraic properties.
- `Papers.arxiv_2603_29482.tfEffectivePotential`,
  `Papers.arxiv_2603_29482.tfEffectivePotential_eq_newtonianKernel`,
  `Papers.arxiv_2603_29482.tfEffectivePotential_laplacian_eq`: effective potential
  `\label{eq:TF0.a}`, its representation via the three-dimensional Newtonian kernel, and
  Poisson's equation $-\Delta V(\vec{r}) = 4\pi e^2 n(\vec{r})$.
- `Papers.arxiv_2603_29482.tfMomentumDensity`,
  `Papers.arxiv_2603_29482.tfDensityFromPotential`,
  `Papers.arxiv_2603_29482.tfMomentumDensity_eq`: semi-classical momentum integral
  `\label{eq:TF0.b}` evaluated via the volume of the Euclidean three-ball.
- `Papers.arxiv_2603_29482.tfKappa`, `Papers.arxiv_2603_29482.tfKappa_bohr_identity`,
  `Papers.arxiv_2603_29482.tfKappa_factor_approx`: inverse length scale `\label{eq:TF0.d}`
  and numerical approximation $8(6\pi)^{-2/3} \approx 61/54$.
- `Papers.arxiv_2603_29482.tfIsotropicPotential`,
  `Papers.arxiv_2603_29482.laplacian_tfIsotropicPotential`,
  `Papers.arxiv_2603_29482.tf_poisson_iff_tf_ode`,
  `Papers.arxiv_2603_29482.tf_poisson_iff_isTFOn`,
  `Papers.arxiv_2603_29482.tfSingular_solves_tf_poisson`: isotropic reduction of the
  three-dimensional Thomas--Fermi Poisson equation to the radial ODE `\label{eq:TF1}`.
- `Papers.arxiv_2603_29482.tfPositiveIon_cutoff_relation`,
  `Papers.arxiv_2603_29482.isPositiveIonTFSolution_exterior_cutoff`: connection
  $x_{\mathrm{ch}} = q\kappa r_{\mathrm{ch}}$ yielding $f(x_{\mathrm{ch}}) = 0$ and
  $-x_{\mathrm{ch}} f'(x_{\mathrm{ch}}) = q$ (`\label{eq:so2}`, footnote 9).

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 2 (`\label{sec:T+F}`, `\label{eq:TF0.a}`--`\label{eq:TF0.d}`) and Section 10
  (`\label{eq:so2}`, footnote 9).

## Axioms

- Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_29482

open Filter MeasureTheory Topology
open scoped Convolution Laplacian

/-! ### Positive Part Function -/

/-- Positive part $(y)_+ = (y + |y|)/2$ suppressing negative values of a real variable $y$. -/
noncomputable def posPart (y : ℝ) : ℝ :=
  (y + |y|) / 2

lemma posPart_def : posPart = fun y => (y + |y|) / 2 := by rfl

lemma posPart_apply (y : ℝ) : posPart y = (y + |y|) / 2 := by rfl

lemma posPart_eq_max (y : ℝ) : posPart y = max y 0 := by
  rw [posPart_apply]
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy, max_eq_right hy]; ring
  · rw [abs_of_nonneg hy, max_eq_left hy]; ring

@[simp]
lemma posPart_of_nonneg {y : ℝ} (hy : 0 ≤ y) : posPart y = y := by
  rw [posPart_eq_max, max_eq_left hy]

@[simp]
lemma posPart_of_nonpos {y : ℝ} (hy : y ≤ 0) : posPart y = 0 := by
  rw [posPart_eq_max, max_eq_right hy]

lemma posPart_nonneg (y : ℝ) : 0 ≤ posPart y := by
  rw [posPart_eq_max]
  exact le_max_right y 0

lemma posPart_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    posPart (c * y) = c * posPart y := by
  rw [posPart_apply, posPart_apply, abs_mul, abs_of_nonneg hc]
  ring

lemma tfRhs_eq_posPart (x y : ℝ) :
    tfRhs x y = x ^ (-(1 / 2 : ℝ)) * posPart y ^ ((3 / 2 : ℝ)) := by
  rcases le_total y 0 with hy | hy
  · rw [tfRhs_of_nonpos hy, posPart_of_nonpos hy,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
  · rw [tfRhs_of_nonneg hy, posPart_of_nonneg hy]

/-! ### Effective Potential and Three-Dimensional Poisson Equation -/

/-- Effective electrostatic potential energy $V(\vec{r})$ of an electron in the Thomas--Fermi
atomic model: nuclear Coulomb attraction, chemical potential parameterized
by $r_{\mathrm{ch}}$, and electron--electron repulsion. -/
noncomputable def tfEffectivePotential (Z e rCh : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(Z * e ^ 2) / ‖rVec‖ + (Z * e ^ 2) / rCh +
    e ^ 2 * ∫ r', n r' / ‖rVec - r'‖

lemma tfEffectivePotential_def (Z e rCh : ℝ) (n : EuclideanSpace ℝ (Fin 3) → ℝ) :
    tfEffectivePotential Z e rCh n = fun rVec =>
      -(Z * e ^ 2) / ‖rVec‖ + (Z * e ^ 2) / rCh +
        e ^ 2 * ∫ r', n r' / ‖rVec - r'‖ := by rfl

lemma tfEffectivePotential_apply (Z e rCh : ℝ) (n : EuclideanSpace ℝ (Fin 3) → ℝ)
    (rVec : EuclideanSpace ℝ (Fin 3)) :
    tfEffectivePotential Z e rCh n rVec =
      -(Z * e ^ 2) / ‖rVec‖ + (Z * e ^ 2) / rCh +
        e ^ 2 * ∫ r', n r' / ‖rVec - r'‖ := by rfl

/-- Pointwise expression of `tfEffectivePotential` in terms of the three-dimensional Newtonian
fundamental solution `TauCeti.newtonianKernel 3` and its convolution with the density $n$. -/
theorem tfEffectivePotential_eq_newtonianKernel (Z e rCh : ℝ)
    (n : EuclideanSpace ℝ (Fin 3) → ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) :
    tfEffectivePotential Z e rCh n rVec =
      -(4 * Real.pi * Z * e ^ 2) * TauCeti.newtonianKernel 3 rVec +
        (Z * e ^ 2) / rCh +
        4 * Real.pi * e ^ 2 * (TauCeti.newtonianKernel 3 ⋆ n) rVec := by
  rw [tfEffectivePotential_apply]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have h_coul :
      -(Z * e ^ 2) / ‖rVec‖ = -(4 * Real.pi * Z * e ^ 2) * TauCeti.newtonianKernel 3 rVec := by
    rw [TauCeti.newtonianKernel_three]
    by_cases hr : ‖rVec‖ = 0
    · simp [hr]
    · field_simp [hpi, hr]
  have h_conv :
      ∫ r', n r' / ‖rVec - r'‖ = 4 * Real.pi * (TauCeti.newtonianKernel 3 ⋆ n) rVec := by
    have hshift :
        ∫ r', n r' / ‖rVec - r'‖ = ∫ t, n (rVec - t) / ‖t‖ := by
      have h := MeasureTheory.integral_sub_left_eq_self
        (fun t : EuclideanSpace ℝ (Fin 3) => n (rVec - t) / ‖t‖) volume rVec
      simpa [sub_sub_cancel] using h
    rw [hshift, MeasureTheory.convolution_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, TauCeti.newtonianKernel_three]
    by_cases ht : ‖t‖ = 0
    · simp [ht]
    · field_simp [hpi, ht]
  rw [h_coul, h_conv]
  ring

/-- Poisson's equation derived by applying the three-dimensional Laplacian
to the effective potential: for any $C^2$ compactly supported electron
density $n$ and any $\vec{r} \neq 0$, $-\Delta V(\vec{r}) = 4\pi e^2 n(\vec{r})$. -/
theorem tfEffectivePotential_laplacian_eq {Z e rCh : ℝ}
    {n : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hn : ContDiff ℝ 2 n) (hsupp : HasCompactSupport n)
    {rVec : EuclideanSpace ℝ (Fin 3)} (hr : rVec ≠ 0) :
    -(Δ (tfEffectivePotential Z e rCh n) rVec) = 4 * Real.pi * e ^ 2 * n rVec := by
  have hfun : tfEffectivePotential Z e rCh n =
      ((-(4 * Real.pi * Z * e ^ 2)) • TauCeti.newtonianKernel 3 +
        fun _ => (Z * e ^ 2) / rCh) +
      (4 * Real.pi * e ^ 2) • (TauCeti.newtonianKernel 3 ⋆ n) := by
    ext x
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      tfEffectivePotential_eq_newtonianKernel Z e rCh n x
  rw [hfun]
  have hG : ContDiffAt ℝ 2 (TauCeti.newtonianKernel 3) rVec :=
    TauCeti.contDiffAt_newtonianKernel 3 hr
  have hG_smul :
      ContDiffAt ℝ 2 ((-(4 * Real.pi * Z * e ^ 2)) • TauCeti.newtonianKernel 3) rVec := by
    change ContDiffAt ℝ 2 (fun y => (-(4 * Real.pi * Z * e ^ 2)) • TauCeti.newtonianKernel 3 y) rVec
    exact hG.const_smul _
  have hconst : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) => (Z * e ^ 2) / rCh) rVec :=
    contDiffAt_const
  have hconv : ContDiffAt ℝ 2 (TauCeti.newtonianKernel 3 ⋆ n) rVec :=
    (TauCeti.contDiff_newtonianKernel_convolution hn hsupp).contDiffAt
  have hconv_smul :
      ContDiffAt ℝ 2 ((4 * Real.pi * e ^ 2) • (TauCeti.newtonianKernel 3 ⋆ n)) rVec := by
    change ContDiffAt ℝ 2 (fun y => (4 * Real.pi * e ^ 2) • (TauCeti.newtonianKernel 3 ⋆ n) y) rVec
    exact hconv.const_smul _
  have hsum :
      ContDiffAt ℝ 2 ((-(4 * Real.pi * Z * e ^ 2)) • TauCeti.newtonianKernel 3 +
        fun _ => (Z * e ^ 2) / rCh) rVec := by
    change ContDiffAt ℝ 2 (fun y =>
      ((-(4 * Real.pi * Z * e ^ 2)) • TauCeti.newtonianKernel 3) y + (Z * e ^ 2) / rCh) rVec
    exact hG_smul.add hconst
  rw [hsum.laplacian_add hconv_smul,
    hG_smul.laplacian_add hconst,
    InnerProductSpace.laplacian_smul _ hG,
    InnerProductSpace.laplacian_smul _ hconv,
    TauCeti.laplacian_newtonianKernel 3 hr,
    InnerProductSpace.laplacian_const,
    TauCeti.laplacian_newtonianKernel_convolution (by norm_num) (by norm_num) hn hsupp]
  simp [smul_eq_mul]

/-- Non-vacuity witness for `tfEffectivePotential_laplacian_eq` using a smooth compactly supported
bump density centered at a nonzero point $e_0 \in \mathbb{R}^3$. -/
theorem tfEffectivePotential_laplacian_bump_witness :
    ∃ (n : EuclideanSpace ℝ (Fin 3) → ℝ) (rVec : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 n ∧ HasCompactSupport n ∧ rVec ≠ 0 ∧ n rVec = 1 ∧
      -(Δ (tfEffectivePotential 1 1 1 n) rVec) = 4 * Real.pi := by
  let rVec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hr : rVec ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp [rVec] at h0
  let b : ContDiffBump rVec := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ 2 (⇑b) := b.contDiff
  refine ⟨⇑b, rVec, hb_cd, b.hasCompactSupport, hr, b.one_of_mem_closedBall
    (Metric.mem_closedBall_self (by norm_num)), ?_⟩
  have hlap := tfEffectivePotential_laplacian_eq (Z := 1) (e := 1) (rCh := 1)
    hb_cd b.hasCompactSupport hr
  rw [hlap, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  ring

/-! ### Semi-Classical Momentum Integral -/

/-- Semi-classical phase-space momentum integral for the local electron density, counting two
spin states per phase-space volume $(2\pi\hbar)^3$. -/
noncomputable def tfMomentumDensity (hbar m V : ℝ) : ℝ :=
  (2 / (2 * Real.pi * hbar) ^ 3) *
    ∫ p : EuclideanSpace ℝ (Fin 3), if ‖p‖ ^ 2 + 2 * m * V < 0 then (1 : ℝ) else 0

lemma tfMomentumDensity_def (hbar m V : ℝ) :
    tfMomentumDensity hbar m V =
      (2 / (2 * Real.pi * hbar) ^ 3) *
        ∫ p : EuclideanSpace ℝ (Fin 3),
          if ‖p‖ ^ 2 + 2 * m * V < 0 then (1 : ℝ) else 0 := by rfl

/-- Closed-form semi-classical electron density $n(\vec{r})$ as a function of the effective
potential $V(\vec{r})$. -/
noncomputable def tfDensityFromPotential (hbar m : ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (rVec : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (3 * Real.pi ^ 2 * hbar ^ 3)) * posPart (-2 * m * V rVec) ^ ((3 / 2 : ℝ))

lemma tfDensityFromPotential_def (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    tfDensityFromPotential hbar m V = fun rVec =>
      (1 / (3 * Real.pi ^ 2 * hbar ^ 3)) * posPart (-2 * m * V rVec) ^ ((3 / 2 : ℝ)) := by rfl

lemma tfDensityFromPotential_apply (hbar m : ℝ) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (rVec : EuclideanSpace ℝ (Fin 3)) :
    tfDensityFromPotential hbar m V rVec =
      (1 / (3 * Real.pi ^ 2 * hbar ^ 3)) * posPart (-2 * m * V rVec) ^ ((3 / 2 : ℝ)) := by rfl

/-- Equivalence of the negative single-electron energy condition $\vec{p}^2/(2m) + V < 0$ with
$\vec{p}^2 + 2mV < 0$ for positive electron mass $m > 0$. -/
lemma singleElectronEnergy_neg_iff {m V : ℝ} (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 / (2 * m) + V < 0 ↔ ‖p‖ ^ 2 + 2 * m * V < 0 := by
  have hm2 : 0 < 2 * m := by positivity
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hm2
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hm2.ne'] at hmul
    linarith
  · intro h
    have hdiv := div_lt_div_of_pos_right h hm2
    rw [zero_div, add_div, mul_comm (2 * m) V, mul_div_cancel_right₀ _ hm2.ne'] at hdiv
    exact hdiv

/-- Exact evaluation of the semi-classical momentum integral:
integrating over the Fermi ball $\vec{p}^2 + 2mV < 0$ in $\mathbb{R}^3$ yields
$\frac{1}{3\pi^2 \hbar^3}(-2mV)_+^{3/2}$. -/
theorem tfMomentumDensity_eq {hbar m V : ℝ} (hhbar : hbar ≠ 0) :
    tfMomentumDensity hbar m V =
      (1 / (3 * Real.pi ^ 2 * hbar ^ 3)) * posPart (-2 * m * V) ^ ((3 / 2 : ℝ)) := by
  rw [tfMomentumDensity_def]
  set a : ℝ := -2 * m * V
  rcases le_or_gt a 0 with ha | ha
  · have hzero : (fun p : EuclideanSpace ℝ (Fin 3) =>
        if ‖p‖ ^ 2 + 2 * m * V < 0 then (1 : ℝ) else 0) = fun _ => 0 := by
      ext p
      have hnot : ¬ (‖p‖ ^ 2 + 2 * m * V < 0) := by
        have hsq : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
        linarith
      exact ite_eq_right_iff.mpr fun h => absurd h hnot
    rw [hzero, MeasureTheory.integral_zero, mul_zero, posPart_of_nonpos ha,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
  · set R : ℝ := Real.sqrt a
    have hR : 0 < R := Real.sqrt_pos.mpr ha
    have hind : (fun p : EuclideanSpace ℝ (Fin 3) =>
        if ‖p‖ ^ 2 + 2 * m * V < 0 then (1 : ℝ) else 0) =
        fun p => (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R).indicator
          (1 : EuclideanSpace ℝ (Fin 3) → ℝ) p := by
      ext p
      simp only [Set.indicator, Pi.one_apply, Metric.mem_ball, dist_zero_right]
      have hiff : ‖p‖ ^ 2 + 2 * m * V < 0 ↔ ‖p‖ < R := by
        constructor
        · intro h
          have hlt : ‖p‖ ^ 2 < a := by linarith
          calc
            ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
            _ < Real.sqrt a := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
        · intro h
          have hsq : ‖p‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg p, hR]
          rw [Real.sq_sqrt ha.le] at hsq
          linarith
      by_cases hp : ‖p‖ < R
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hp) h),
          ite_eq_left_iff.mpr (fun h => absurd hp h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hp),
          ite_eq_right_iff.mpr (fun h => absurd h hp)]
    rw [hind, MeasureTheory.integral_indicator_one Metric.isOpen_ball.measurableSet,
      MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity),
      posPart_of_nonneg ha.le]
    have hpow : R ^ 3 = a ^ ((3 / 2 : ℝ)) := by
      rw [show R = a ^ ((1 / 2 : ℝ)) from Real.sqrt_eq_rpow a,
        ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      norm_num
    rw [hpow]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hhbar, hpi]
    ring

/-- Concrete non-vacuity evaluation of `tfMomentumDensity` at $\hbar = 1$, $m = 1$, $V = -1$. -/
theorem tfMomentumDensity_witness :
    tfMomentumDensity 1 1 (-1) = (1 / (3 * Real.pi ^ 2)) * (2 : ℝ) ^ ((3 / 2 : ℝ)) := by
  rw [tfMomentumDensity_eq one_ne_zero]
  norm_num

/-! ### Length Scale, Isotropic Ansatz, and Radial Thomas--Fermi Equation -/

/-- Inverse Thomas--Fermi screening length $\kappa$. -/
noncomputable def tfKappa (hbar m e Z : ℝ) : ℝ :=
  (m * e ^ 2 / hbar ^ 2) * (8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) * Z ^ ((1 / 3 : ℝ)))

lemma tfKappa_def (hbar m e Z : ℝ) :
    tfKappa hbar m e Z =
      (m * e ^ 2 / hbar ^ 2) *
        (8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) * Z ^ ((1 / 3 : ℝ))) := by rfl

lemma tfKappa_pos {hbar m e Z : ℝ} (hhbar : 0 < hbar) (hm : 0 < m) (he : e ≠ 0) (hZ : 0 < Z) :
    0 < tfKappa hbar m e Z := by
  rw [tfKappa_def]
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have h6pi : 0 < 6 * Real.pi := by positivity
  exact mul_pos (div_pos (mul_pos hm he2) (sq_pos_of_pos hhbar))
    (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h6pi _)) (Real.rpow_pos_of_pos hZ _))

/-- Dimensionless Bohr-radius scaling relation
$\kappa \frac{\hbar^2}{me^2} = 8(6\pi)^{-2/3} Z^{1/3}$. -/
theorem tfKappa_bohr_identity {hbar m e : ℝ} (hhbar : hbar ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (Z : ℝ) :
    tfKappa hbar m e Z * (hbar ^ 2 / (m * e ^ 2)) =
      8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) * Z ^ ((1 / 3 : ℝ)) := by
  rw [tfKappa_def]
  field_simp [hhbar, hm, he]

/-- Tight numerical bounds and the rational approximation $8(6\pi)^{-2/3} \approx 61/54$ stated
after `\label{eq:TF0.d}`. -/
theorem tfKappa_factor_approx :
    ((1.129 : ℝ) < 8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) ∧
      8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) < (1.130 : ℝ)) ∧
    |8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ)) - 61 / 54| < 1 / 1000 := by
  set c : ℝ := 8 * (6 * Real.pi) ^ (-(2 / 3 : ℝ))
  have h6pi : 0 < 6 * Real.pi := by positivity
  have hc_pos : 0 < c := mul_pos (by norm_num) (Real.rpow_pos_of_pos h6pi _)
  have hc3 : c ^ 3 = 128 / (9 * Real.pi ^ 2) := by
    have hpow : ((6 * Real.pi) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = (6 * Real.pi) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h6pi.le]
      norm_num
    have hpow2 : (6 * Real.pi) ^ (-(2 : ℝ)) = ((6 * Real.pi) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h6pi.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      c ^ 3 = 8 ^ 3 * ((6 * Real.pi) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) := by rw [mul_pow]
      _ = 512 * ((6 * Real.pi) ^ 2)⁻¹ := by rw [hpow, hpow2]; norm_num
      _ = 128 / (9 * Real.pi ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlo3 : (1.129 : ℝ) ^ 3 < c ^ 3 := by
    rw [hc3, lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hhi3 : c ^ 3 < (1.130 : ℝ) ^ 3 := by
    rw [hc3, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hlo : (1.129 : ℝ) < c := by
    by_contra h
    push Not at h
    have hle : c ^ 3 ≤ (1.129 : ℝ) ^ 3 := pow_le_pow_left₀ hc_pos.le h 3
    linarith
  have hhi : c < (1.130 : ℝ) := by
    by_contra h
    push Not at h
    have hle : (1.130 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    linarith
  refine ⟨⟨hlo, hhi⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Isotropic Thomas--Fermi potential ansatz $V(\vec{r}) = -\frac{Ze^2}{r} f(\kappa r)$. -/
noncomputable def tfIsotropicPotential (Z e kappa : ℝ) (f : ℝ → ℝ)
    (rVec : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(Z * e ^ 2 / ‖rVec‖) * f (kappa * ‖rVec‖)

lemma tfIsotropicPotential_def (Z e kappa : ℝ) (f : ℝ → ℝ) :
    tfIsotropicPotential Z e kappa f = fun rVec =>
      -(Z * e ^ 2 / ‖rVec‖) * f (kappa * ‖rVec‖) := by rfl

lemma tfIsotropicPotential_apply (Z e kappa : ℝ) (f : ℝ → ℝ)
    (rVec : EuclideanSpace ℝ (Fin 3)) :
    tfIsotropicPotential Z e kappa f rVec =
      -(Z * e ^ 2 / ‖rVec‖) * f (kappa * ‖rVec‖) := by rfl

/-- Three-dimensional Laplacian of the isotropic potential ansatz:
for any $\vec{r} \neq 0$ at which $f$ is $C^2$ at $\kappa \|\vec{r}\|$,
$-\Delta V(\vec{r}) = \frac{Ze^2 \kappa^2}{\|\vec{r}\|} f''(\kappa \|\vec{r}\|)$. -/
theorem laplacian_tfIsotropicPotential {Z e kappa : ℝ} {f : ℝ → ℝ}
    {rVec : EuclideanSpace ℝ (Fin 3)} (hr : rVec ≠ 0)
    (hf : ContDiffAt ℝ 2 f (kappa * ‖rVec‖)) :
    -(Δ (tfIsotropicPotential Z e kappa f) rVec) =
      (Z * e ^ 2 * kappa ^ 2 / ‖rVec‖) * deriv (deriv f) (kappa * ‖rVec‖) := by
  set r : ℝ := ‖rVec‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let F : ℝ → ℝ := fun t => -(Z * e ^ 2 / t) * f (kappa * t)
  have hF_eq : tfIsotropicPotential Z e kappa f = fun y => F ‖y‖ := rfl
  have hlin_cd : ContDiffAt ℝ 2 (fun t : ℝ => kappa * t) r :=
    contDiffAt_const.mul contDiffAt_id
  have hf_comp_cd : ContDiffAt ℝ 2 (fun t : ℝ => f (kappa * t)) r :=
    hf.comp r hlin_cd
  have hinv_cd : ContDiffAt ℝ 2 (fun t : ℝ => -(Z * e ^ 2 / t)) r :=
    (contDiffAt_const.div contDiffAt_id hr_ne).neg
  have hF_cd : ContDiffAt ℝ 2 F r := hinv_cd.mul hf_comp_cd
  have hlap := hF_cd.laplacian_comp_norm hr
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hF_eq, hlap, hdim]
  -- Extract first and second derivatives of `f` near `kappa * r`.
  have hf_ev_cd : ∀ᶠ u in nhds (kappa * r), ContDiffAt ℝ 2 f u :=
    hf.eventually (by simp)
  have hf_ev_diff : ∀ᶠ u in nhds (kappa * r), DifferentiableAt ℝ f u :=
    hf_ev_cd.mono fun u hu => hu.differentiableAt (by simp)
  have hdf_cd : ContDiffAt ℝ 1 (deriv f) (kappa * r) :=
    hf.derivWithin (m := 1) (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (deriv f) (kappa * r) :=
    hdf_cd.differentiableAt (by simp)
  -- First derivative of `F` on a neighborhood of `r`.
  have hlin_cont : ContinuousAt (fun t : ℝ => kappa * t) r :=
    (continuous_const.mul continuous_id).continuousAt
  have hF_ev_deriv : ∀ᶠ t in nhds r,
      HasDerivAt F
        ((Z * e ^ 2 / t ^ 2) * f (kappa * t) -
          (Z * e ^ 2 * kappa / t) * deriv f (kappa * t)) t := by
    filter_upwards [eventually_ne_nhds hr_ne, hlin_cont.eventually hf_ev_diff] with t ht hft
    have hd_inv : HasDerivAt (fun s : ℝ => -(Z * e ^ 2 / s)) (Z * e ^ 2 / t ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
      have h2 : HasDerivAt (fun s : ℝ => -(Z * e ^ 2 / s))
          (-(Z * e ^ 2) * -(t ^ 2)⁻¹) t :=
        (h1.const_mul (-(Z * e ^ 2))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by ring)
      exact h2.congr_deriv (by field_simp [ht])
    have hd_lin : HasDerivAt (fun s : ℝ => kappa * s) kappa t := by
      simpa using (hasDerivAt_id t).const_mul kappa
    have hd_comp : HasDerivAt (fun s : ℝ => f (kappa * s)) (deriv f (kappa * t) * kappa) t :=
      hft.hasDerivAt.comp t hd_lin
    have hmul := hd_inv.mul hd_comp
    refine hmul.congr_deriv ?_
    field_simp [ht]
    ring
  have hF_deriv_r : deriv F r =
      (Z * e ^ 2 / r ^ 2) * f (kappa * r) -
        (Z * e ^ 2 * kappa / r) * deriv f (kappa * r) :=
    hF_ev_deriv.self_of_nhds.deriv
  have hderivF_ev : deriv F =ᶠ[nhds r] fun t =>
      (Z * e ^ 2 / t ^ 2) * f (kappa * t) -
        (Z * e ^ 2 * kappa / t) * deriv f (kappa * t) :=
    hF_ev_deriv.mono fun t ht => ht.deriv
  -- Second derivative of `F` at `r`.
  have hd_lin_r : HasDerivAt (fun s : ℝ => kappa * s) kappa r := by
    simpa using (hasDerivAt_id r).const_mul kappa
  have hd_f_r : HasDerivAt (fun s : ℝ => f (kappa * s)) (deriv f (kappa * r) * kappa) r :=
    (hf_ev_diff.self_of_nhds).hasDerivAt.comp r hd_lin_r
  have hd_df_r :
      HasDerivAt (fun s : ℝ => deriv f (kappa * s)) (deriv (deriv f) (kappa * r) * kappa) r :=
    hdf_diff.hasDerivAt.comp r hd_lin_r
  have hd_term1 : HasDerivAt (fun t : ℝ => (Z * e ^ 2 / t ^ 2) * f (kappa * t))
      ((-2 * Z * e ^ 2 / r ^ 3) * f (kappa * r) +
        (Z * e ^ 2 * kappa / r ^ 2) * deriv f (kappa * r)) r := by
    have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hinv2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      ht2.inv (pow_ne_zero 2 hr_ne)
    have hc2 : HasDerivAt (fun t : ℝ => Z * e ^ 2 / t ^ 2) (-2 * Z * e ^ 2 / r ^ 3) r := by
      have h : HasDerivAt (fun t : ℝ => Z * e ^ 2 / t ^ 2)
          (Z * e ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r :=
        (hinv2.const_mul (Z * e ^ 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by ring)
      exact h.congr_deriv (by field_simp [hr_ne])
    exact (hc2.mul hd_f_r).congr_deriv (by field_simp [hr_ne])
  have hd_term2 : HasDerivAt (fun t : ℝ => (Z * e ^ 2 * kappa / t) * deriv f (kappa * t))
      ((-Z * e ^ 2 * kappa / r ^ 2) * deriv f (kappa * r) +
        (Z * e ^ 2 * kappa ^ 2 / r) * deriv (deriv f) (kappa * r)) r := by
    have hinv1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr_ne
    have hc1 : HasDerivAt (fun t : ℝ => Z * e ^ 2 * kappa / t)
        (-Z * e ^ 2 * kappa / r ^ 2) r := by
      have h : HasDerivAt (fun t : ℝ => Z * e ^ 2 * kappa / t)
          (Z * e ^ 2 * kappa * -(r ^ 2)⁻¹) r :=
        (hinv1.const_mul (Z * e ^ 2 * kappa)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by ring)
      exact h.congr_deriv (by field_simp [hr_ne])
    exact (hc1.mul hd_df_r).congr_deriv (by field_simp [hr_ne])
  have hF_deriv2_r : deriv (deriv F) r =
      ((-2 * Z * e ^ 2 / r ^ 3) * f (kappa * r) +
        (Z * e ^ 2 * kappa / r ^ 2) * deriv f (kappa * r)) -
      ((-Z * e ^ 2 * kappa / r ^ 2) * deriv f (kappa * r) +
        (Z * e ^ 2 * kappa ^ 2 / r) * deriv (deriv f) (kappa * r)) :=
    ((hd_term1.sub hd_term2).congr_of_eventuallyEq hderivF_ev).deriv
  rw [hF_deriv2_r, hF_deriv_r]
  push_cast
  field_simp [hr_ne]
  ring

private lemma tfKappa_coeff_identity {Z m hbar e : ℝ}
    (hZ : 0 < Z) (hm : 0 < m) (hhbar : 0 < hbar) (he : e ≠ 0) :
    (4 / (3 * Real.pi * hbar ^ 3)) * (2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ)) =
      Z * (tfKappa hbar m e Z) ^ ((3 / 2 : ℝ)) := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hpi : 0 < Real.pi := Real.pi_pos
  have h6pi : 0 < 6 * Real.pi := by positivity
  have hkap_pos : 0 < tfKappa hbar m e Z := tfKappa_pos hhbar hm he hZ
  have hlhs_pos : 0 < (4 / (3 * Real.pi * hbar ^ 3)) * (2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hrhs_pos : 0 < Z * (tfKappa hbar m e Z) ^ ((3 / 2 : ℝ)) :=
    mul_pos hZ (Real.rpow_pos_of_pos hkap_pos _)
  -- Compare squares since both sides are positive.
  have hsq :
      ((4 / (3 * Real.pi * hbar ^ 3)) * (2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ))) ^ 2 =
      (Z * (tfKappa hbar m e Z) ^ ((3 / 2 : ℝ))) ^ 2 := by
    have hpow_l : ((2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ))) ^ (2 : ℕ) = (2 * m * Z * e ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hpow_r : ((tfKappa hbar m e Z) ^ ((3 / 2 : ℝ))) ^ (2 : ℕ) =
        (tfKappa hbar m e Z) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkap_pos.le,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hkap3 : (tfKappa hbar m e Z) ^ 3 =
        (m * e ^ 2 / hbar ^ 2) ^ 3 * (128 / (9 * Real.pi ^ 2) * Z) := by
      rw [tfKappa_def, mul_pow, mul_pow, mul_pow]
      have h6 : ((6 * Real.pi) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = ((6 * Real.pi) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h6pi.le,
          show -(2 / 3 : ℝ) * (3 : ℕ) = -(2 : ℝ) by norm_num, Real.rpow_neg h6pi.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hZ3 : (Z ^ ((1 / 3 : ℝ))) ^ (3 : ℕ) = Z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
        norm_num
      rw [h6, hZ3]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
      ring
    conv_lhs => rw [mul_pow, hpow_l]
    conv_rhs => rw [mul_pow, hpow_r, hkap3]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hhbar_ne : hbar ≠ 0 := hhbar.ne'
    field_simp [hpi_ne, hhbar_ne]
    ring
  nlinarith

/-- Pointwise equivalence between the three-dimensional Thomas--Fermi Poisson equation for the
isotropic potential and the
radial Thomas--Fermi differential equation. -/
theorem tf_poisson_iff_tf_ode {Z m hbar e kappa : ℝ} {f : ℝ → ℝ}
    (hZ : 0 < Z) (hm : 0 < m) (hhbar : 0 < hbar) (he : e ≠ 0)
    (hkappa : kappa = tfKappa hbar m e Z)
    {rVec : EuclideanSpace ℝ (Fin 3)} (hr : rVec ≠ 0)
    (hf : ContDiffAt ℝ 2 f (kappa * ‖rVec‖)) :
    -(Δ (tfIsotropicPotential Z e kappa f) rVec) =
        4 * Real.pi * e ^ 2 *
          tfDensityFromPotential hbar m (tfIsotropicPotential Z e kappa f) rVec ↔
      deriv (deriv f) (kappa * ‖rVec‖) = tfRhs (kappa * ‖rVec‖) (f (kappa * ‖rVec‖)) := by
  subst hkappa
  set kappa : ℝ := tfKappa hbar m e Z
  set r : ℝ := ‖rVec‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hr
  have hkap_pos : 0 < kappa := tfKappa_pos hhbar hm he hZ
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hhbar_ne : hbar ≠ 0 := hhbar.ne'
  rw [laplacian_tfIsotropicPotential hr hf, tfDensityFromPotential_apply,
    tfIsotropicPotential_apply, tfRhs_eq_posPart]
  have hpos_arg : -2 * m * (-(Z * e ^ 2 / r) * f (kappa * r)) =
      (2 * m * Z * e ^ 2 / r) * f (kappa * r) := by ring
  rw [hpos_arg, posPart_mul_nonneg (by positivity),
    Real.mul_rpow (by positivity) (posPart_nonneg _),
    Real.div_rpow (by positivity) hr_pos.le]
  have hrhs_eq :
      4 * Real.pi * e ^ 2 *
        ((1 / (3 * Real.pi ^ 2 * hbar ^ 3)) *
          ((2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ)) / r ^ ((3 / 2 : ℝ)) *
            posPart (f (kappa * r)) ^ ((3 / 2 : ℝ)))) =
      (Z * e ^ 2 * kappa ^ 2 / r) *
        ((kappa * r) ^ (-(1 / 2 : ℝ)) * posPart (f (kappa * r)) ^ ((3 / 2 : ℝ))) := by
    have hcoeff := tfKappa_coeff_identity hZ hm hhbar he
    have hr_split : r ^ ((3 / 2 : ℝ)) = r * r ^ ((1 / 2 : ℝ)) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num]
      rw [Real.rpow_add hr_pos, Real.rpow_one]
    have hkr_neg : (kappa * r) ^ (-(1 / 2 : ℝ)) =
        (kappa ^ ((1 / 2 : ℝ)) * r ^ ((1 / 2 : ℝ)))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.mul_rpow hkap_pos.le hr_pos.le]
    have hkap_split : kappa ^ 2 * (kappa ^ ((1 / 2 : ℝ)))⁻¹ = kappa ^ ((3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast kappa 2, ← Real.rpow_neg hkap_pos.le, ← Real.rpow_add hkap_pos]
      norm_num
    have h1 :
        4 * Real.pi * e ^ 2 *
          ((1 / (3 * Real.pi ^ 2 * hbar ^ 3)) *
            ((2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ)) / r ^ ((3 / 2 : ℝ)) *
              posPart (f (kappa * r)) ^ ((3 / 2 : ℝ)))) =
        e ^ 2 * ((4 / (3 * Real.pi * hbar ^ 3)) * (2 * m * Z * e ^ 2) ^ ((3 / 2 : ℝ))) /
          r ^ ((3 / 2 : ℝ)) * posPart (f (kappa * r)) ^ ((3 / 2 : ℝ)) := by
      field_simp [hpi, hhbar_ne]
    rw [h1, hcoeff, hr_split, hkr_neg]
    have hr_half_ne : r ^ ((1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hkap_half_ne : kappa ^ ((1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hkap_pos _).ne'
    calc
      e ^ 2 * (Z * kappa ^ ((3 / 2 : ℝ))) / (r * r ^ ((1 / 2 : ℝ))) *
          posPart (f (kappa * r)) ^ ((3 / 2 : ℝ))
        = e ^ 2 * (Z * (kappa ^ 2 * (kappa ^ ((1 / 2 : ℝ)))⁻¹)) / (r * r ^ ((1 / 2 : ℝ))) *
            posPart (f (kappa * r)) ^ ((3 / 2 : ℝ)) := by rw [hkap_split]
      _ = (Z * e ^ 2 * kappa ^ 2 / r) *
            ((kappa ^ ((1 / 2 : ℝ)) * r ^ ((1 / 2 : ℝ)))⁻¹ *
              posPart (f (kappa * r)) ^ ((3 / 2 : ℝ))) := by
        field_simp [hr_pos.ne', hr_half_ne, hkap_half_ne]
  rw [hrhs_eq]
  have hpre_ne : Z * e ^ 2 * kappa ^ 2 / r ≠ 0 := by positivity
  exact mul_right_inj' hpre_ne

/-- Global equivalence on $\mathbb{R}^3 \setminus \{0\}$ between the three-dimensional
Thomas--Fermi Poisson equation for the isotropic potential and the predicate
`IsTFOn f (Set.Ioi 0)`. -/
theorem tf_poisson_iff_isTFOn {Z m hbar e kappa : ℝ} {f : ℝ → ℝ}
    (hZ : 0 < Z) (hm : 0 < m) (hhbar : 0 < hbar) (he : e ≠ 0)
    (hkappa : kappa = tfKappa hbar m e Z) (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) :
    (∀ rVec : EuclideanSpace ℝ (Fin 3), rVec ≠ 0 →
        -(Δ (tfIsotropicPotential Z e kappa f) rVec) =
          4 * Real.pi * e ^ 2 *
            tfDensityFromPotential hbar m (tfIsotropicPotential Z e kappa f) rVec) ↔
      IsTFOn f (Set.Ioi 0) := by
  have hkap_pos : 0 < kappa := hkappa ▸ tfKappa_pos hhbar hm he hZ
  have hcdAt : ∀ x ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 f x :=
    fun x hx => hf.contDiffAt (isOpen_Ioi.mem_nhds hx)
  constructor
  · intro hP x hx
    have hcd := hcdAt x hx
    have hd1 : HasDerivAt f (deriv f x) x := (hcd.differentiableAt (by simp)).hasDerivAt
    have hd2_diff : DifferentiableAt ℝ (deriv f) x :=
      (hcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
    refine ⟨hd1, ?_⟩
    let rVec : EuclideanSpace ℝ (Fin 3) := (x / kappa) • EuclideanSpace.single 0 (1 : ℝ)
    have hx_pos : 0 < x := hx
    have hnorm : ‖rVec‖ = x / kappa := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hkap_pos.le),
        PiLp.norm_single, norm_one, mul_one]
    have hr_ne : rVec ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]
      exact (div_pos hx_pos hkap_pos).ne'
    have hkr : kappa * ‖rVec‖ = x := by
      rw [hnorm]
      field_simp [hkap_pos.ne']
    have hode := (tf_poisson_iff_tf_ode hZ hm hhbar he hkappa hr_ne (hkr.symm ▸ hcd)).mp
      (hP rVec hr_ne)
    rw [hkr] at hode
    exact hd2_diff.hasDerivAt.congr_deriv hode
  · intro hTF rVec hr
    have hkr_pos : 0 < kappa * ‖rVec‖ := mul_pos hkap_pos (norm_pos_iff.mpr hr)
    have hcd := hcdAt (kappa * ‖rVec‖) hkr_pos
    exact (tf_poisson_iff_tf_ode hZ hm hhbar he hkappa hr hcd).mpr
      (hTF.hasDerivAt_second hkr_pos).deriv

/-- Non-vacuity witness: the singular Thomas--Fermi solution $f(x) = 144 x^{-3}$ yields an
isotropic potential solving the three-dimensional Thomas--Fermi Poisson equation everywhere away
from the origin. -/
theorem tfSingular_solves_tf_poisson (rVec : EuclideanSpace ℝ (Fin 3)) (hr : rVec ≠ 0) :
    -(Δ (tfIsotropicPotential 1 1 (tfKappa 1 1 1 1) tfSingular) rVec) =
      4 * Real.pi * 1 ^ 2 *
        tfDensityFromPotential 1 1
          (tfIsotropicPotential 1 1 (tfKappa 1 1 1 1) tfSingular) rVec := by
  have hcd : ContDiffOn ℝ 2 tfSingular (Set.Ioi 0) := by
    intro x hx
    have hx_ne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hpow : ContDiffAt ℝ 2 (fun t : ℝ => t ^ (-(3 : ℝ))) x :=
      Real.contDiffAt_rpow_const (Or.inl hx_ne)
    exact (contDiffAt_const.mul hpow).contDiffWithinAt
  exact (tf_poisson_iff_isTFOn one_pos one_pos one_pos one_ne_zero rfl hcd).mpr
    tfSingular_isTFOn rVec hr

/-! ### Positive-Ion Cutoff Boundary Relation -/

/-- Positive-ion boundary conditions at the ionic radius (`\label{eq:so2}`, footnote 9):
if an isotropic potential $V(r) = -(Z e^2 / r) f(\kappa r)$ with $f$ differentiable at
$x_{\mathrm{ch}} = q \kappa r_{\mathrm{ch}}$ agrees on the exterior side
$r \ge q r_{\mathrm{ch}}$ near $r = q r_{\mathrm{ch}}$ with the exterior electrostatic potential
$-Z e^2 / r + Z e^2 / r_{\mathrm{ch}} + N e^2 / r$ of a positive ion having $N = (1 - q) Z$
electrons, then $f(x_{\mathrm{ch}}) = 0$ and $-x_{\mathrm{ch}} f'(x_{\mathrm{ch}}) = q$. -/
theorem tfPositiveIon_cutoff_relation {Z e rCh kappa q N xCh : ℝ} {f : ℝ → ℝ}
    (hZ : 0 < Z) (he : e ≠ 0) (hrCh : 0 < rCh) (hkappa : 0 < kappa)
    (hq0 : 0 < q) (hN : N = (1 - q) * Z) (hxCh : xCh = q * kappa * rCh)
    (hf_diff : DifferentiableAt ℝ f xCh)
    (hV : (fun r => -(Z * e ^ 2) / r + (Z * e ^ 2) / rCh + (N * e ^ 2) / r)
      =ᶠ[nhdsWithin (q * rCh) (Set.Ici (q * rCh))]
        (fun r => -(Z * e ^ 2 / r) * f (kappa * r))) :
    f xCh = 0 ∧ -xCh * deriv f xCh = q := by
  have hr0_pos : 0 < q * rCh := mul_pos hq0 hrCh
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hkap_ne : kappa ≠ 0 := hkappa.ne'
  have hrCh_ne : rCh ≠ 0 := hrCh.ne'
  -- Express `f` on the exterior side `[xCh, ∞)` near `xCh`.
  have hf_ev_r :
      (fun r => f (kappa * r)) =ᶠ[nhdsWithin (q * rCh) (Set.Ici (q * rCh))]
        fun r => q - r / rCh := by
    have hpos_ev : ∀ᶠ r in nhdsWithin (q * rCh) (Set.Ici (q * rCh)), 0 < r :=
      nhdsWithin_le_nhds (eventually_gt_nhds hr0_pos)
    filter_upwards [hV, hpos_ev] with r hrV hr_pos
    have hcoef_ne : -(Z * e ^ 2 / r) ≠ 0 := neg_ne_zero.mpr (div_pos (mul_pos hZ he2) hr_pos).ne'
    have hlhs : -(Z * e ^ 2) / r + (Z * e ^ 2) / rCh + (N * e ^ 2) / r =
        -(Z * e ^ 2 / r) * (q - r / rCh) := by
      rw [hN]
      field_simp [hr_pos.ne', hrCh_ne]
      ring
    exact mul_left_cancel₀ hcoef_ne (hrV.symm.trans hlhs)
  have hf_ev_x : f =ᶠ[nhdsWithin xCh (Set.Ici xCh)] fun x => q - x / (kappa * rCh) := by
    have hcont : ContinuousWithinAt (fun x : ℝ => x / kappa) (Set.Ici xCh) xCh :=
      (continuous_id.div_const kappa).continuousWithinAt
    have hmap : xCh / kappa = q * rCh := by
      rw [hxCh]
      field_simp [hkap_ne]
    have hpull :
        Tendsto (fun x : ℝ => x / kappa) (nhdsWithin xCh (Set.Ici xCh))
          (nhdsWithin (q * rCh) (Set.Ici (q * rCh))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hmap ▸ hcont.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      change q * rCh ≤ x / kappa
      rw [le_div_iff₀ hkappa]
      have hprod : q * rCh * kappa = xCh := by rw [hxCh]; ring
      linarith [Set.mem_Ici.mp hx, hprod]
    filter_upwards [hpull.eventually hf_ev_r] with x hx
    have hkx : kappa * (x / kappa) = x := mul_div_cancel₀ x hkap_ne
    rw [hkx] at hx
    rw [hx]
    field_simp [hkap_ne, hrCh_ne]
  have hxCh_mem : xCh ∈ Set.Ici xCh := Set.mem_Ici.mpr le_rfl
  have hf_xCh : f xCh = 0 := by
    have hval : f xCh = q - xCh / (kappa * rCh) :=
      hf_ev_x.self_of_nhdsWithin hxCh_mem
    rw [hval, hxCh]
    field_simp [hkap_ne, hrCh_ne]
    ring
  refine ⟨hf_xCh, ?_⟩
  have hlin : HasDerivAt (fun x : ℝ => q - x / (kappa * rCh)) (-(1 / (kappa * rCh))) xCh := by
    have h1 : HasDerivAt (fun x : ℝ => x / (kappa * rCh)) (1 / (kappa * rCh)) xCh :=
      (hasDerivAt_id xCh).div_const (kappa * rCh)
    simpa using h1.const_sub q
  have hderiv_right : HasDerivWithinAt f (-(1 / (kappa * rCh))) (Set.Ici xCh) xCh :=
    hlin.hasDerivWithinAt.congr_of_eventuallyEq hf_ev_x
      (hf_ev_x.self_of_nhdsWithin hxCh_mem)
  have hderiv_eq : deriv f xCh = -(1 / (kappa * rCh)) :=
    ((hf_diff.hasDerivAt.hasDerivWithinAt (s := Set.Ici xCh)).derivWithin
      (uniqueDiffWithinAt_Ici xCh)).symm.trans
        (hderiv_right.derivWithin (uniqueDiffWithinAt_Ici xCh))
  rw [hderiv_eq, hxCh]
  field_simp [hkap_ne, hrCh_ne]

/-- Compatibility of `IsPositiveIonTFSolution` with `tfPositiveIon_cutoff_relation`: any
positive-ion Thomas--Fermi solution $f$ on $[0, x_{\mathrm{ch}}]$ with
$x_{\mathrm{ch}} = q \kappa r_{\mathrm{ch}}$ extends differentiably across $x_{\mathrm{ch}}$
by the exterior profile $q - x / (\kappa r_{\mathrm{ch}})$, matching the exterior electrostatic
potential on $[q r_{\mathrm{ch}}, \infty)$ and satisfying `tfPositiveIon_cutoff_relation`. -/
theorem isPositiveIonTFSolution_exterior_cutoff {Z e rCh kappa q N xCh : ℝ} {f : ℝ → ℝ}
    (hZ : 0 < Z) (he : e ≠ 0) (hrCh : 0 < rCh) (hkappa : 0 < kappa)
    (hN : N = (1 - q) * Z) (hxCh : xCh = q * kappa * rCh)
    (hf : IsPositiveIonTFSolution f xCh q) :
    let fExt : ℝ → ℝ := fun x => if x ≤ xCh then f x else q - x / (kappa * rCh)
    DifferentiableAt ℝ fExt xCh ∧
      (∀ r ≥ q * rCh, -(Z * e ^ 2) / r + (Z * e ^ 2) / rCh + (N * e ^ 2) / r =
        -(Z * e ^ 2 / r) * fExt (kappa * r)) ∧
      (fExt xCh = 0 ∧ -xCh * deriv fExt xCh = q) := by
  intro fExt
  obtain ⟨hxCh_pos, hq0, _, hf_tf, hf_cont, _, _, _, hf_xCh, hf_tend⟩ := hf
  have hkap_ne : kappa ≠ 0 := hkappa.ne'
  have hrCh_ne : rCh ≠ 0 := hrCh.ne'
  have hxCh_ne : xCh ≠ 0 := hxCh_pos.ne'
  have hleft : HasDerivWithinAt f (-q / xCh) (Set.Iic xCh) xCh := by
    have hf_diff_Ioo : DifferentiableOn ℝ f (Set.Ioo 0 xCh) :=
      fun x hx => (hf_tf x hx).1.differentiableAt.differentiableWithinAt
    have hf_cont_Ioo : ContinuousWithinAt f (Set.Ioo 0 xCh) xCh :=
      (hf_cont xCh (Set.right_mem_Icc.mpr hxCh_pos.le)).mono Set.Ioo_subset_Icc_self
    have hf_lim : Tendsto (fun x => deriv f x) (nhdsWithin xCh (Set.Iio xCh))
        (nhds (-q / xCh)) := by
      have hmul : Tendsto (fun x => (-1 / xCh) * (-xCh * deriv f x))
          (nhdsWithin xCh (Set.Iio xCh)) (nhds ((-1 / xCh) * q)) :=
        tendsto_const_nhds.mul hf_tend
      have hsimp : (fun x => (-1 / xCh) * (-xCh * deriv f x)) = fun x => deriv f x := by
        ext x
        field_simp [hxCh_ne]
      have hval : (-1 / xCh) * q = -q / xCh := by ring
      rw [hsimp, hval] at hmul
      exact hmul
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hf_diff_Ioo hf_cont_Ioo
      (Ioo_mem_nhdsLT hxCh_pos) hf_lim
  have hfExt_left : HasDerivWithinAt fExt (-q / xCh) (Set.Iic xCh) xCh := by
    refine hleft.congr (fun x hx => ?_) ?_
    · exact ite_eq_left_iff.mpr (fun h => absurd (Set.mem_Iic.mp hx) h)
    · exact ite_eq_left_iff.mpr (fun h => absurd le_rfl h)
  have hslope_eq : -(1 / (kappa * rCh)) = -q / xCh := by
    rw [hxCh]
    field_simp [hq0.ne', hkap_ne, hrCh_ne]
  have hfExt_right : HasDerivWithinAt fExt (-q / xCh) (Set.Ici xCh) xCh := by
    have hlin : HasDerivAt (fun x : ℝ => q - x / (kappa * rCh)) (-q / xCh) xCh := by
      have h1 : HasDerivAt (fun x : ℝ => x / (kappa * rCh)) (1 / (kappa * rCh)) xCh :=
        (hasDerivAt_id xCh).div_const (kappa * rCh)
      rw [← hslope_eq]
      simpa using h1.const_sub q
    refine hlin.hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · by_cases hle : x ≤ xCh
      · have hxeq : x = xCh := le_antisymm hle (Set.mem_Ici.mp hx)
        rw [hxeq]
        simp only [fExt, le_rfl, ↓reduceIte, hf_xCh]
        rw [hxCh]
        field_simp [hkap_ne, hrCh_ne]
        ring
      · exact ite_eq_right_iff.mpr (fun h => absurd h hle)
    · simp only [fExt, le_rfl, ↓reduceIte, hf_xCh]
      rw [hxCh]
      field_simp [hkap_ne, hrCh_ne]
      ring
  have hfExt_deriv : HasDerivAt fExt (-q / xCh) xCh := by
    have hunion := hfExt_left.union hfExt_right
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  have hfExt_diff : DifferentiableAt ℝ fExt xCh := hfExt_deriv.differentiableAt
  have hV_all : ∀ r ≥ q * rCh, -(Z * e ^ 2) / r + (Z * e ^ 2) / rCh + (N * e ^ 2) / r =
      -(Z * e ^ 2 / r) * fExt (kappa * r) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hq0 hrCh) hr
    have hfExt_val : fExt (kappa * r) = q - r / rCh := by
      by_cases hle : kappa * r ≤ xCh
      · have hreq : r = q * rCh := by
          apply le_antisymm _ hr
          have h1 : kappa * r ≤ kappa * (q * rCh) := by linarith [hxCh]
          exact le_of_mul_le_mul_left h1 hkappa
        rw [hreq]
        have hk : kappa * (q * rCh) = xCh := by rw [hxCh]; ring
        simp only [fExt, hk, le_rfl, ↓reduceIte, hf_xCh]
        field_simp [hrCh_ne]
        ring
      · dsimp only [fExt]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
        field_simp [hkap_ne, hrCh_ne]
    rw [hfExt_val, hN]
    field_simp [hr_pos.ne', hrCh_ne]
    ring
  have hV_ev :
      (fun r => -(Z * e ^ 2) / r + (Z * e ^ 2) / rCh + (N * e ^ 2) / r)
        =ᶠ[nhdsWithin (q * rCh) (Set.Ici (q * rCh))]
          (fun r => -(Z * e ^ 2 / r) * fExt (kappa * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hV_all r (Set.mem_Ici.mp hr)
  exact ⟨hfExt_diff, hV_all,
    tfPositiveIon_cutoff_relation hZ he hrCh hkappa hq0 hN hxCh hfExt_diff hV_ev⟩

/-- Non-vacuity witness for `tfPositiveIon_cutoff_relation` with $Z = 2$, $N = 1$, $q = 1/2$,
$\kappa = r_{\mathrm{ch}} = e = 1$, $x_{\mathrm{ch}} = 1/2$, and the strictly convex $C^1$ profile
$f(x) = 2x^2 - 3x + 1$ for $x \le 1/2$ and $f(x) = 1/2 - x$ for $x > 1/2$. -/
theorem tfPositiveIon_cutoff_relation_witness :
    let f : ℝ → ℝ := fun x => if x ≤ (1 / 2 : ℝ) then 2 * x ^ 2 - 3 * x + 1 else 1 / 2 - x
    DifferentiableAt ℝ f (1 / 2) ∧
      ((fun r => -(2 * 1 ^ 2) / r + (2 * 1 ^ 2) / 1 + (1 * 1 ^ 2) / r)
        =ᶠ[nhdsWithin ((1 / 2 : ℝ) * 1) (Set.Ici ((1 / 2 : ℝ) * 1))]
          (fun r => -(2 * 1 ^ 2 / r) * f (1 * r))) ∧
      f 0 = 1 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < f x ∧ deriv f x < 0 ∧ 0 < deriv (deriv f) x) ∧
      (f (1 / 2) = 0 ∧ -((1 / 2 : ℝ)) * deriv f (1 / 2) = 1 / 2) := by
  intro f
  have hleft : HasDerivWithinAt f (-1) (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
    have hpoly : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 3 * x + 1) (-1) (1 / 2) := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 3 * x + 1)
          (2 * (2 * (1 / 2 : ℝ) ^ 1) - 3 * 1 + 0) (1 / 2) :=
        (((hasDerivAt_pow 2 (1 / 2)).const_mul 2).sub
          ((hasDerivAt_id (1 / 2)).const_mul 3)).add (hasDerivAt_const _ _)
      convert h1 using 1
      norm_num
    refine hpoly.hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · exact ite_eq_left_iff.mpr (fun h => absurd (Set.mem_Iic.mp hx) h)
    · simp only [f, le_rfl, ↓reduceIte]
  have hright : HasDerivWithinAt f (-1) (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
    have hlin : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) - x) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)
    refine hlin.hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · by_cases hle : x ≤ (1 / 2 : ℝ)
      · have hxeq : x = 1 / 2 := le_antisymm hle (Set.mem_Ici.mp hx)
        rw [hxeq]
        norm_num [f]
      · exact ite_eq_right_iff.mpr (fun h => absurd h hle)
    · norm_num [f]
  have hf_diff : DifferentiableAt ℝ f (1 / 2) := by
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.differentiableAt
  have hV : (fun r => -(2 * 1 ^ 2) / r + (2 * 1 ^ 2) / 1 + (1 * 1 ^ 2) / r)
      =ᶠ[nhdsWithin ((1 / 2 : ℝ) * 1) (Set.Ici ((1 / 2 : ℝ) * 1))]
        (fun r => -(2 * 1 ^ 2 / r) * f (1 * r)) := by
    have hpos_ev : ∀ᶠ r in nhdsWithin ((1 / 2 : ℝ) * 1) (Set.Ici ((1 / 2 : ℝ) * 1)), 0 < r :=
      nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2 * 1))
    filter_upwards [self_mem_nhdsWithin, hpos_ev] with r hr_mem hr_pos
    have hr_ge : (1 / 2 : ℝ) ≤ r := by simpa using Set.mem_Ici.mp hr_mem
    have hf_val : f (1 * r) = 1 / 2 - r := by
      rw [one_mul]
      by_cases hle : r ≤ (1 / 2 : ℝ)
      · have hreq : r = 1 / 2 := le_antisymm hle hr_ge
        rw [hreq]
        norm_num [f]
      · exact ite_eq_right_iff.mpr (fun h => absurd h hle)
    rw [hf_val]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]
    ring
  refine ⟨hf_diff, hV, by norm_num [f], ?_,
    tfPositiveIon_cutoff_relation (Z := 2) (e := 1) (rCh := 1) (kappa := 1) (q := 1 / 2)
      (N := 1) (xCh := 1 / 2) (f := f) (by norm_num) one_ne_zero one_pos one_pos (by norm_num)
      (by norm_num) (by norm_num) hf_diff hV⟩
  intro x hx
  have hx12 : x < 1 / 2 := hx.2
  have hf_ev : f =ᶠ[nhds x] fun y : ℝ => 2 * y ^ 2 - 3 * y + 1 := by
    filter_upwards [eventually_lt_nhds hx12] with y hy
    exact ite_eq_left_iff.mpr (fun h => absurd hy.le h)
  have hd_ev : deriv f =ᶠ[nhds x] fun y : ℝ => 4 * y - 3 := by
    filter_upwards [eventually_lt_nhds hx12] with y hy
    have hf_ev_y : f =ᶠ[nhds y] fun z : ℝ => 2 * z ^ 2 - 3 * z + 1 := by
      filter_upwards [eventually_lt_nhds hy] with z hz
      exact ite_eq_left_iff.mpr (fun h => absurd hz.le h)
    have hpoly : HasDerivAt (fun z : ℝ => 2 * z ^ 2 - 3 * z + 1) (4 * y - 3) y := by
      have h1 : HasDerivAt (fun z : ℝ => 2 * z ^ 2 - 3 * z + 1)
          (2 * (2 * y ^ 1) - 3 * 1 + 0) y :=
        (((hasDerivAt_pow 2 y).const_mul 2).sub
          ((hasDerivAt_id y).const_mul 3)).add (hasDerivAt_const _ _)
      convert h1 using 1
      ring
    exact (hpoly.congr_of_eventuallyEq hf_ev_y).deriv
  have hd_val : deriv f x = 4 * x - 3 := hd_ev.self_of_nhds
  have hdd_val : deriv (deriv f) x = 4 := by
    have hlin : HasDerivAt (fun y : ℝ => 4 * y - 3) 4 x := by
      have h1 : HasDerivAt (fun y : ℝ => 4 * y - 3) (4 * 1 - 0) x :=
        ((hasDerivAt_id x).const_mul 4).sub (hasDerivAt_const _ _)
      simpa using h1
    exact (hlin.congr_of_eventuallyEq hd_ev).deriv
  refine ⟨?_, ?_, ?_⟩
  · have hfx : f x = (1 - x) * (1 - 2 * x) := by
      dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun h => absurd hx12.le h)]
      ring
    rw [hfx]
    exact mul_pos (by linarith) (by linarith)
  · rw [hd_val]
    linarith
  · rw [hdd_val]
    norm_num

end Papers.arxiv_2603_29482
