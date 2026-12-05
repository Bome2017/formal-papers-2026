module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.RobinExpModes
public import TauCeti.Analysis.Semigroups.Complexification

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complexified Robin Eigenfamily on a Spectral Ball Meeting $i\mathbb{R}$

This module constructs the analytic family of eigenfunctions `robinEigenMode` for the complexified
Robin reaction--diffusion--transport operator at $(\alpha, \beta, \gamma, \kappa) = (1, 6, 8, 0)$
on the open ball $B(4\sqrt{3}\,i, 1/2) \subset \mathbb{C}$ meeting the imaginary axis, and proves
that every mode in the family is a nonzero eigenvector in the complexified generator graph.

## Main declarations

- `Papers.arxiv_2602_11009.robinSpectralCenter`,
  `Papers.arxiv_2602_11009.robinSpectralBall`,
  `Papers.arxiv_2602_11009.robinDispersionRoot`: spectral ball $B(4\sqrt{3}\,i, 1/2)$ and
  principal dispersion square root $w(z) = \exp(\tfrac{1}{2}\log(z + 1))$.
- `Papers.arxiv_2602_11009.add_one_mem_slitPlane_of_mem_ball`,
  `Papers.arxiv_2602_11009.add_one_ne_zero_of_mem_ball`,
  `Papers.arxiv_2602_11009.robinDispersionRoot_sq`,
  `Papers.arxiv_2602_11009.robinDispersionRoot_re_pos_of_slitPlane`,
  `Papers.arxiv_2602_11009.three_add_sub_re_pos_of_mem_ball`: branch-cut, square-root, and
  decay-strip estimates on the spectral ball.
- `Papers.arxiv_2602_11009.cExpMode`, `Papers.arxiv_2602_11009.robinEigenMode`,
  `Papers.arxiv_2602_11009.robinEigenMode_eq_of_mem_ball`,
  `Papers.arxiv_2602_11009.robinEigenMode_ne_zero`,
  `Papers.arxiv_2602_11009.robinEigenMode_mem_complexGenerator_graph`: complexified exponential
  modes, nonvanishing, and generator eigenvector graph membership.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 8.2 (`ABDPDES`, lines 1365--1401): DSW eigenfunction family and dispersion relation
  for the Robin reaction--diffusion--transport operator.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_11009

open TauCeti TauCeti.Semigroups

/-! ### Complexified Robin eigenfamily at $(\alpha, \beta, \gamma, \kappa) = (1, 6, 8, 0)$ -/

/-- Spectral center $z_0 = 4\sqrt{3}\,i \in i\mathbb{R}$ on the imaginary axis. -/
def robinSpectralCenter : ℂ :=
  ⟨0, 4 * Real.sqrt 3⟩

/-- Definitional equation for `robinSpectralCenter`. -/
theorem robinSpectralCenter_def : robinSpectralCenter = ⟨0, 4 * Real.sqrt 3⟩ := by rfl

/-- Real part of `robinSpectralCenter` vanishes. -/
@[simp]
theorem robinSpectralCenter_re : robinSpectralCenter.re = 0 := by rfl

/-- Imaginary part of `robinSpectralCenter` is $4\sqrt{3}$. -/
@[simp]
theorem robinSpectralCenter_im : robinSpectralCenter.im = 4 * Real.sqrt 3 := by rfl

/-- Open spectral ball $U = B(4\sqrt{3}\,i, 1/2) \subset \mathbb{C}$ meeting $i\mathbb{R}$. -/
def robinSpectralBall : Set ℂ :=
  Metric.ball robinSpectralCenter (1 / 2)

/-- Definitional equation for `robinSpectralBall`. -/
theorem robinSpectralBall_def :
    robinSpectralBall = Metric.ball robinSpectralCenter (1 / 2) := by rfl

/-- Principal square-root branch $w(z) = \exp(\tfrac{1}{2}\log(z + 1))$ solving $w(z)^2 = z + 1$.
-/
def robinDispersionRoot (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (z + 1))

/-- Definitional equation for `robinDispersionRoot`. -/
theorem robinDispersionRoot_def (z : ℂ) :
    robinDispersionRoot z = Complex.exp ((1 / 2 : ℂ) * Complex.log (z + 1)) := by rfl

private lemma norm_robinSpectralCenter_add_one : ‖robinSpectralCenter + 1‖ = 7 := by
  have hsq : Complex.normSq (robinSpectralCenter + 1) = 49 := by
    rw [Complex.normSq_apply]
    simp only [robinSpectralCenter, Complex.add_re, Complex.one_re, zero_add,
      Complex.add_im, Complex.one_im, add_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [Complex.norm_def, hsq, show (49 : ℝ) = 7 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]

private lemma add_one_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ robinSpectralBall) :
    0 < (z + 1).re := by
  rw [robinSpectralBall_def, Metric.mem_ball, dist_eq_norm] at hz
  have hre : |(z - robinSpectralCenter).re| ≤ ‖z - robinSpectralCenter‖ :=
    Complex.abs_re_le_norm _
  have hsub : (z + 1).re = 1 + (z - robinSpectralCenter).re := by
    simp [robinSpectralCenter]; ring
  linarith [(abs_le.mp (hre.trans hz.le)).1]

/-- For every $z \in B(4\sqrt{3}\,i, 1/2)$, $z + 1$ lies in the principal slit plane. -/
theorem add_one_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ robinSpectralBall) :
    z + 1 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (add_one_re_pos_of_mem_ball hz))

/-- For every $z \in B(4\sqrt{3}\,i, 1/2)$, $z + 1 \ne 0$. -/
theorem add_one_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ robinSpectralBall) :
    z + 1 ≠ 0 :=
  Complex.slitPlane_ne_zero (add_one_mem_slitPlane_of_mem_ball hz)

/-- Whenever $z + 1 \ne 0$, `robinDispersionRoot z ^ 2 = z + 1`. -/
theorem robinDispersionRoot_sq {z : ℂ} (hz : z + 1 ≠ 0) :
    robinDispersionRoot z ^ 2 = z + 1 := by
  rw [robinDispersionRoot_def, sq, ← Complex.exp_add]
  have hhalf : (1 / 2 : ℂ) * Complex.log (z + 1) + (1 / 2 : ℂ) * Complex.log (z + 1) =
      Complex.log (z + 1) := by ring
  rw [hhalf, Complex.exp_log hz]

private lemma norm_robinDispersionRoot_lt_three {z : ℂ} (hz : z ∈ robinSpectralBall) :
    ‖robinDispersionRoot z‖ < 3 := by
  have hz_ball : ‖z - robinSpectralCenter‖ < 1 / 2 := by
    simpa [robinSpectralBall_def, dist_eq_norm] using hz
  have hnorm_add : ‖z + 1‖ < 8 := by
    calc ‖z + 1‖ = ‖(robinSpectralCenter + 1) + (z - robinSpectralCenter)‖ := by ring_nf
      _ ≤ ‖robinSpectralCenter + 1‖ + ‖z - robinSpectralCenter‖ := norm_add_le _ _
      _ < 7 + 1 / 2 := by linarith [norm_robinSpectralCenter_add_one]
      _ < 8 := by norm_num
  have hpos : 0 < ‖z + 1‖ := norm_pos_iff.mpr (add_one_ne_zero_of_mem_ball hz)
  have hre : ((1 / 2 : ℂ) * Complex.log (z + 1)).re = (1 / 2 : ℝ) * Real.log ‖z + 1‖ := by
    simp [Complex.log_re]
  rw [robinDispersionRoot_def, Complex.norm_exp, hre,
    show (1 / 2 : ℝ) * Real.log ‖z + 1‖ = Real.log (Real.sqrt ‖z + 1‖) by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hpos],
    Real.exp_log (Real.sqrt_pos.mpr hpos)]
  calc Real.sqrt ‖z + 1‖ < Real.sqrt 9 := Real.sqrt_lt_sqrt hpos.le (by linarith)
    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]

/-- The principal square root $\exp(\tfrac{1}{2}\log \zeta)$ has strictly positive real part on
`Complex.slitPlane`. -/
theorem robinDispersionRoot_re_pos_of_slitPlane {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log ζ)).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : ((1 / 2 : ℂ) * Complex.log ζ).im = ζ.arg / 2 := by simp [Complex.log_im]; ring
  rw [him]
  have harg := Complex.mem_slitPlane_iff_arg.mp hζ
  have hle : ζ.arg ≤ Real.pi := Complex.arg_le_pi ζ
  have hgt : -Real.pi < ζ.arg := Complex.neg_pi_lt_arg ζ
  have hlt : ζ.arg < Real.pi := lt_of_le_of_ne hle harg.1
  constructor <;> linarith

/-- Both exponents $3 + w(z)$ and $3 - w(z)$ have strictly positive real part for
$z \in B(4\sqrt{3}\,i, 1/2)$. -/
theorem three_add_sub_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ robinSpectralBall) :
    0 < (3 + robinDispersionRoot z).re ∧ 0 < (3 - robinDispersionRoot z).re := by
  have hlt : ‖robinDispersionRoot z‖ < 3 := norm_robinDispersionRoot_lt_three hz
  have habs : |(robinDispersionRoot z).re| ≤ ‖robinDispersionRoot z‖ := Complex.abs_re_le_norm _
  have hbd := abs_lt.mp (habs.trans_lt hlt)
  exact ⟨by simp; linarith, by simp; linarith⟩

/-- Auxiliary $H^2(\mathbb{R}_+)$ combination
$(3 - w) d\,e^{-(3+w)x} - (3 + w) d\,e^{-(3-w)x}$ satisfying $u'(0) = 0$. -/
private def robinModeH2 (d w : ℂ) (hc1 : 0 < (3 + w).re) (hc2 : 0 < (3 - w).re) :
    H2PosHalfLine :=
  reExpH2 ((3 - w) * d) (3 + w) hc1 - reExpH2 ((3 + w) * d) (3 - w) hc2

private lemma h2TraceVal_robinModeH2 (d w : ℂ) (hc1 : 0 < (3 + w).re) (hc2 : 0 < (3 - w).re) :
    h2TraceVal (robinModeH2 d w hc1 hc2) = (-2 * w * d).re := by
  dsimp [robinModeH2]
  rw [map_sub, h2TraceVal_reExpH2, h2TraceVal_reExpH2, ← Complex.sub_re]
  congr 1; ring

private lemma h2TraceDeriv_robinModeH2 (d w : ℂ) (hc1 : 0 < (3 + w).re) (hc2 : 0 < (3 - w).re) :
    h2TraceDeriv (robinModeH2 d w hc1 hc2) = 0 := by
  dsimp [robinModeH2]
  rw [map_sub, h2TraceDeriv_reExpH2, h2TraceDeriv_reExpH2, ← Complex.sub_re]
  have hzero : -((3 - w) * d) * (3 + w) - -((3 + w) * d) * (3 - w) = 0 := by ring
  rw [hzero, Complex.zero_re]

private lemma robinOperator_robinModeH2_eq (d w z : ℂ) (hc1 : 0 < (3 + w).re)
    (hc2 : 0 < (3 - w).re) (hwsq : w ^ 2 = z + 1) :
    ∃ hmem : Wkp.value 2 (robinModeH2 d w hc1 hc2) ∈ (robinOperator 1 6 8 0).domain,
      robinOperator 1 6 8 0 ⟨Wkp.value 2 (robinModeH2 d w hc1 hc2), hmem⟩ =
        Wkp.value 2 (robinModeH2 (z * d) w hc1 hc2) := by
  let U := robinModeH2 d w hc1 hc2
  have hdom : Wkp.value 2 U ∈ (robinOperator 1 6 8 0).domain := by
    rw [robinOperator_domain, mem_robinDomain_iff]
    exact ⟨U, by rw [h2TraceDeriv_robinModeH2]; ring, rfl⟩
  refine ⟨hdom, ?_⟩
  rw [robinOperator_apply_of_value_eq 1 6 8 0 ⟨Wkp.value 2 U, hdom⟩ rfl]
  have hsec : h2SecondDerivL2 U =
      h2SecondDerivL2 (reExpH2 ((3 - w) * d) (3 + w) hc1) -
        h2SecondDerivL2 (reExpH2 ((3 + w) * d) (3 - w) hc2) := map_sub _ _ _
  have hgrad : W1p.gradient (Wkp.firstOrder 1 U) =
      W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 - w) * d) (3 + w) hc1)) -
        W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 + w) * d) (3 - w) hc2)) := by
    dsimp [U, robinModeH2]
    rw [← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
      W1p.gradient_sub]
  have hval : Wkp.value 2 U =
      Wkp.value 2 (reExpH2 ((3 - w) * d) (3 + w) hc1) -
        Wkp.value 2 (reExpH2 ((3 + w) * d) (3 - w) hc2) := by
    dsimp [U, robinModeH2]
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  have hrhs : Wkp.value 2 (robinModeH2 (z * d) w hc1 hc2) =
      Wkp.value 2 (reExpH2 ((3 - w) * (z * d)) (3 + w) hc1) -
        Wkp.value 2 (reExpH2 ((3 + w) * (z * d)) (3 - w) hc2) := by
    dsimp [robinModeH2]
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  rw [hsec, hgrad, hval, hrhs, smul_sub, smul_sub, smul_sub]
  have hrearr : (1 : ℝ) • h2SecondDerivL2 (reExpH2 ((3 - w) * d) (3 + w) hc1) -
      (1 : ℝ) • h2SecondDerivL2 (reExpH2 ((3 + w) * d) (3 - w) hc2) +
      ((6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 - w) * d) (3 + w) hc1)) -
        (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 + w) * d) (3 - w) hc2))) +
      ((8 : ℝ) • Wkp.value 2 (reExpH2 ((3 - w) * d) (3 + w) hc1) -
        (8 : ℝ) • Wkp.value 2 (reExpH2 ((3 + w) * d) (3 - w) hc2)) =
      ((1 : ℝ) • h2SecondDerivL2 (reExpH2 ((3 - w) * d) (3 + w) hc1) +
        (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 - w) * d) (3 + w) hc1)) +
        (8 : ℝ) • Wkp.value 2 (reExpH2 ((3 - w) * d) (3 + w) hc1)) -
      ((1 : ℝ) • h2SecondDerivL2 (reExpH2 ((3 + w) * d) (3 - w) hc2) +
        (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 (reExpH2 ((3 + w) * d) (3 - w) hc2)) +
        (8 : ℝ) • Wkp.value 2 (reExpH2 ((3 + w) * d) (3 - w) hc2)) := by abel
  rw [hrearr, robinDiff_reExpH2, robinDiff_reExpH2]
  have hc1_alg : ((1 : ℂ) * (3 + w) ^ 2 - (6 : ℂ) * (3 + w) + (8 : ℂ)) * ((3 - w) * d) =
      (3 - w) * (z * d) := by
    calc ((1 : ℂ) * (3 + w) ^ 2 - (6 : ℂ) * (3 + w) + (8 : ℂ)) * ((3 - w) * d)
        = (3 - w) * (w ^ 2 - 1) * d := by ring
      _ = (3 - w) * (z * d) := by rw [hwsq]; ring
  have hc2_alg : ((1 : ℂ) * (3 - w) ^ 2 - (6 : ℂ) * (3 - w) + (8 : ℂ)) * ((3 + w) * d) =
      (3 + w) * (z * d) := by
    calc ((1 : ℂ) * (3 - w) ^ 2 - (6 : ℂ) * (3 - w) + (8 : ℂ)) * ((3 + w) * d)
        = (3 + w) * (w ^ 2 - 1) * d := by ring
      _ = (3 + w) * (z * d) := by rw [hwsq]; ring
  congr 2
  · congr 1
  · congr 1

/-- Complexified exponential mode
$E_{\mathbb{C}}(c) = \langle \mathrm{Re}(e^{-c x}), \mathrm{Im}(e^{-c x}) \rangle$
in `TauCeti.Complexification L2PosHalfLine` for $\mathrm{Re}(c) > 0$. -/
def cExpMode (c : ℂ) (hc : 0 < c.re) : TauCeti.Complexification L2PosHalfLine :=
  ⟨Wkp.value 2 (reExpH2 1 c hc), Wkp.value 2 (reExpH2 (-Complex.I) c hc)⟩

/-- Real part of `cExpMode c hc`. -/
@[simp]
theorem cExpMode_re (c : ℂ) (hc : 0 < c.re) :
    (cExpMode c hc).re = Wkp.value 2 (reExpH2 1 c hc) := by rfl

/-- Imaginary part of `cExpMode c hc`. -/
@[simp]
theorem cExpMode_im (c : ℂ) (hc : 0 < c.re) :
    (cExpMode c hc).im = Wkp.value 2 (reExpH2 (-Complex.I) c hc) := by rfl

private lemma smul_cExpMode_re (a c : ℂ) (hc : 0 < c.re) :
    (a • cExpMode c hc).re = Wkp.value 2 (reExpH2 a c hc) := by
  rw [TauCeti.Complexification.smul_re, cExpMode_re, cExpMode_im,
    value_reExpH2, value_reExpH2, value_reExpH2]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun 1 c hc).coeFn_toLp,
    (memLp_reExpFun (-Complex.I) c hc).coeFn_toLp,
    (memLp_reExpFun a c hc).coeFn_toLp,
    Lp.coeFn_sub (a.re • (memLp_reExpFun 1 c hc).toLp _)
      (a.im • (memLp_reExpFun (-Complex.I) c hc).toLp _),
    Lp.coeFn_smul a.re ((memLp_reExpFun 1 c hc).toLp _),
    Lp.coeFn_smul a.im ((memLp_reExpFun (-Complex.I) c hc).toLp _)] with x h1 hi ha hsub hsm1 hsmi
  rw [hsub, Pi.sub_apply, hsm1, hsmi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h1, hi, ha, reExpFun_apply, reExpFun_apply, reExpFun_apply]
  have hre : (a * Complex.exp (-c * (x : ℂ))).re =
      a.re * (1 * Complex.exp (-c * (x : ℂ))).re -
        a.im * (-Complex.I * Complex.exp (-c * (x : ℂ))).re := by
    simp [Complex.mul_re]
  exact hre.symm

private lemma smul_cExpMode_im (a c : ℂ) (hc : 0 < c.re) :
    (a • cExpMode c hc).im = Wkp.value 2 (reExpH2 (-Complex.I * a) c hc) := by
  rw [TauCeti.Complexification.smul_im, cExpMode_re, cExpMode_im,
    value_reExpH2, value_reExpH2, value_reExpH2]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun 1 c hc).coeFn_toLp,
    (memLp_reExpFun (-Complex.I) c hc).coeFn_toLp,
    (memLp_reExpFun (-Complex.I * a) c hc).coeFn_toLp,
    Lp.coeFn_add (a.im • (memLp_reExpFun 1 c hc).toLp _)
      (a.re • (memLp_reExpFun (-Complex.I) c hc).toLp _),
    Lp.coeFn_smul a.im ((memLp_reExpFun 1 c hc).toLp _),
    Lp.coeFn_smul a.re ((memLp_reExpFun (-Complex.I) c hc).toLp _)] with x h1 hi ha hadd hsm1 hsmi
  rw [hadd, Pi.add_apply, hsm1, hsmi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h1, hi, ha, reExpFun_apply, reExpFun_apply, reExpFun_apply]
  have him : (-Complex.I * a * Complex.exp (-c * (x : ℂ))).re =
      a.im * (1 * Complex.exp (-c * (x : ℂ))).re +
        a.re * (-Complex.I * Complex.exp (-c * (x : ℂ))).re := by
    simp [Complex.mul_re]; ring
  exact him.symm

/-- Analytic family of Robin eigenfunctions
$f(z) = (3 - w(z)) E_{\mathbb{C}}(3 + w(z)) - (3 + w(z)) E_{\mathbb{C}}(3 - w(z))$
in `TauCeti.Complexification L2PosHalfLine`, extended by `0` outside the decay strip. -/
def robinEigenMode (z : ℂ) : TauCeti.Complexification L2PosHalfLine :=
  if hz : 0 < (3 + robinDispersionRoot z).re ∧ 0 < (3 - robinDispersionRoot z).re then
    (3 - robinDispersionRoot z) • cExpMode (3 + robinDispersionRoot z) hz.1 -
      (3 + robinDispersionRoot z) • cExpMode (3 - robinDispersionRoot z) hz.2
  else 0

/-- Definitional equation for `robinEigenMode`. -/
theorem robinEigenMode_def (z : ℂ) :
    robinEigenMode z =
      if hz : 0 < (3 + robinDispersionRoot z).re ∧ 0 < (3 - robinDispersionRoot z).re then
        (3 - robinDispersionRoot z) • cExpMode (3 + robinDispersionRoot z) hz.1 -
          (3 + robinDispersionRoot z) • cExpMode (3 - robinDispersionRoot z) hz.2
      else 0 := by rfl

/-- Evaluation of `robinEigenMode z` on `robinSpectralBall`. -/
theorem robinEigenMode_eq_of_mem_ball {z : ℂ} (hz : z ∈ robinSpectralBall) :
    let h := three_add_sub_re_pos_of_mem_ball hz
    robinEigenMode z =
      (3 - robinDispersionRoot z) • cExpMode (3 + robinDispersionRoot z) h.1 -
        (3 + robinDispersionRoot z) • cExpMode (3 - robinDispersionRoot z) h.2 := by
  intro h
  rw [robinEigenMode_def]
  exact dite_eq_left h

private lemma robinEigenMode_re_eq {z : ℂ} (hz : z ∈ robinSpectralBall) :
    let h := three_add_sub_re_pos_of_mem_ball hz
    (robinEigenMode z).re = Wkp.value 2 (robinModeH2 1 (robinDispersionRoot z) h.1 h.2) := by
  intro h
  rw [robinEigenMode_eq_of_mem_ball hz, TauCeti.Complexification.sub_re,
    smul_cExpMode_re, smul_cExpMode_re]
  dsimp [robinModeH2]
  simp only [← Wkp.valueL_apply, ← map_sub, mul_one]

private lemma robinEigenMode_im_eq {z : ℂ} (hz : z ∈ robinSpectralBall) :
    let h := three_add_sub_re_pos_of_mem_ball hz
    (robinEigenMode z).im =
      Wkp.value 2 (robinModeH2 (-Complex.I) (robinDispersionRoot z) h.1 h.2) := by
  intro h
  rw [robinEigenMode_eq_of_mem_ball hz, TauCeti.Complexification.sub_im,
    smul_cExpMode_im, smul_cExpMode_im]
  dsimp [robinModeH2]
  simp only [← Wkp.valueL_apply, ← map_sub]
  rw [mul_comm (-Complex.I), mul_comm (-Complex.I)]

private lemma smul_robinEigenMode_re {z : ℂ} (hz : z ∈ robinSpectralBall) :
    let h := three_add_sub_re_pos_of_mem_ball hz
    (z • robinEigenMode z).re =
      Wkp.value 2 (robinModeH2 (z * 1) (robinDispersionRoot z) h.1 h.2) := by
  intro h
  rw [robinEigenMode_eq_of_mem_ball hz, smul_sub, smul_smul, smul_smul,
    TauCeti.Complexification.sub_re, smul_cExpMode_re, smul_cExpMode_re]
  dsimp [robinModeH2]
  simp only [← Wkp.valueL_apply, ← map_sub, mul_one]
  rw [mul_comm z, mul_comm z]

private lemma smul_robinEigenMode_im {z : ℂ} (hz : z ∈ robinSpectralBall) :
    let h := three_add_sub_re_pos_of_mem_ball hz
    (z • robinEigenMode z).im =
      Wkp.value 2 (robinModeH2 (z * (-Complex.I)) (robinDispersionRoot z) h.1 h.2) := by
  intro h
  rw [robinEigenMode_eq_of_mem_ball hz, smul_sub, smul_smul, smul_smul,
    TauCeti.Complexification.sub_im, smul_cExpMode_im, smul_cExpMode_im]
  dsimp [robinModeH2]
  simp only [← Wkp.valueL_apply, ← map_sub]
  have h1 : -Complex.I * (z * (3 - robinDispersionRoot z)) =
      (3 - robinDispersionRoot z) * (z * -Complex.I) := by ring
  have h2 : -Complex.I * (z * (3 + robinDispersionRoot z)) =
      (3 + robinDispersionRoot z) * (z * -Complex.I) := by ring
  rw [h1, h2]

/-- For every $z \in B(4\sqrt{3}\,i, 1/2)$, the eigenmode `robinEigenMode z` is nonzero. -/
theorem robinEigenMode_ne_zero {z : ℂ} (hz : z ∈ robinSpectralBall) :
    robinEigenMode z ≠ 0 := by
  intro hzero
  have h := three_add_sub_re_pos_of_mem_ball hz
  have hval0 : Wkp.value 2 (0 : H2PosHalfLine) = 0 := by rw [← Wkp.valueL_apply, map_zero]
  have hre0 : Wkp.value 2 (robinModeH2 1 (robinDispersionRoot z) h.1 h.2) = 0 := by
    rw [← robinEigenMode_re_eq hz, hzero, TauCeti.Complexification.zero_re]
  have him0 : Wkp.value 2 (robinModeH2 (-Complex.I) (robinDispersionRoot z) h.1 h.2) = 0 := by
    rw [← robinEigenMode_im_eq hz, hzero, TauCeti.Complexification.zero_im]
  have hUre : robinModeH2 1 (robinDispersionRoot z) h.1 h.2 = 0 :=
    Wkp.ext 2 (hre0.trans hval0.symm)
  have hUim : robinModeH2 (-Complex.I) (robinDispersionRoot z) h.1 h.2 = 0 :=
    Wkp.ext 2 (him0.trans hval0.symm)
  have htr_re := congrArg h2TraceVal hUre
  have htr_im := congrArg h2TraceVal hUim
  rw [h2TraceVal_robinModeH2, map_zero] at htr_re htr_im
  have hw_re : (robinDispersionRoot z).re = 0 := by
    have : (-2 : ℝ) * (robinDispersionRoot z).re = 0 := by simpa using htr_re
    linarith
  have hw_im : (robinDispersionRoot z).im = 0 := by
    have : (2 : ℝ) * (robinDispersionRoot z).im = 0 := by
      simpa [Complex.mul_re] using htr_im
    linarith
  have hw0 : robinDispersionRoot z = 0 := Complex.ext hw_re hw_im
  have hwsq := robinDispersionRoot_sq (add_one_ne_zero_of_mem_ball hz)
  rw [hw0] at hwsq
  exact add_one_ne_zero_of_mem_ball hz (by simpa using hwsq.symm)

/-- For every $z \in B(4\sqrt{3}\,i, 1/2)$, `(robinEigenMode z, z • robinEigenMode z)` belongs to
the graph of the complexified generator of the $(1, 6, 8, 0)$ Robin semigroup. -/
theorem robinEigenMode_mem_complexGenerator_graph
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator 1 6 8 0) {z : ℂ} (hz : z ∈ robinSpectralBall) :
    (robinEigenMode z, z • robinEigenMode z) ∈
      (S.complexify.complexGenerator S.isComplexLinear_complexify).graph := by
  rw [S.mem_complexify_complexGenerator_graph_iff, hgen]
  have h := three_add_sub_re_pos_of_mem_ball hz
  have hwsq := robinDispersionRoot_sq (add_one_ne_zero_of_mem_ball hz)
  obtain ⟨hmem_re, heq_re⟩ :=
    robinOperator_robinModeH2_eq 1 (robinDispersionRoot z) z h.1 h.2 hwsq
  obtain ⟨hmem_im, heq_im⟩ :=
    robinOperator_robinModeH2_eq (-Complex.I) (robinDispersionRoot z) z h.1 h.2 hwsq
  constructor
  · rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨Wkp.value 2 (robinModeH2 1 (robinDispersionRoot z) h.1 h.2), hmem_re⟩,
      (robinEigenMode_re_eq hz).symm, ?_⟩
    exact heq_re.trans (smul_robinEigenMode_re hz).symm
  · rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨Wkp.value 2 (robinModeH2 (-Complex.I) (robinDispersionRoot z) h.1 h.2), hmem_im⟩,
      (robinEigenMode_im_eq hz).symm, ?_⟩
    exact heq_im.trans (smul_robinEigenMode_im hz).symm

end Papers.arxiv_2602_11009

end
