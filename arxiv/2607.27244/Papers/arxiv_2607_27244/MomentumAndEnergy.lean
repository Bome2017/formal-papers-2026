module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Naplekov, Yury Bezruk, Vladimir
   Yanovsky, "Coordinate and Momentum Distributions of a Small Composite System",
   arXiv:2607.27244 (v1), https://arxiv.org/abs/2607.27244v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27244.System
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Shell Momentum and Kinetic Energy Distributions

This module formalizes the sequential momentum integration step, the shell momentum
distribution $\rho(P)$, the shell kinetic energy distribution $\rho(E)$, the average shell
kinetic energy $\langle E \rangle$, and the equipartition violation criterion of Section 5 of
Naplekov, Bezruk, and Yanovsky (`arXiv:2607.27244v1`).

## Main declarations

- `Papers.arxiv_2607_27244.seqMomentumLowerLimit`,
  `Papers.arxiv_2607_27244.seqMomentumUpperLimit`: kinematic integration limits for sequential
  elimination of internal $x$-momentum components (`Eq. ODO-eq11`).
- `Papers.arxiv_2607_27244.seqMomentum_quad_eq`,
  `Papers.arxiv_2607_27244.seqMomentum_step_integral`: square completion and Beta-integral
  recurrence for each sequential $x$-momentum integration (`Eq. ODO-eq12`).
- `Papers.arxiv_2607_27244.transverseMomentumLimit`,
  `Papers.arxiv_2607_27244.transverseMomentum_step_integral`: kinematic limit and Beta-integral
  recurrence for transverse $y$-momentum integration (`Eq. ODO-eq135`).
- `Papers.arxiv_2607_27244.shellMomentumDensity`,
  `Papers.arxiv_2607_27244.integral_shellMomentumDensity`: normalized shell momentum
  distribution $\rho(P)$ (`Eqs. ODO-eq14, eq10`).
- `Papers.arxiv_2607_27244.shellEnergyDensity`,
  `Papers.arxiv_2607_27244.integral_shellEnergyDensity`,
  `Papers.arxiv_2607_27244.meanShellEnergy_eq`,
  `Papers.arxiv_2607_27244.meanShellEnergy_lt_equipartition_iff`,
  `Papers.arxiv_2607_27244.meanShellEnergy_equal_mass_oneDim`: normalized shell kinetic energy
  distribution $\rho(E)$, mean shell energy $\langle E \rangle$, and equipartition comparison
  (`Eqs. eq11, eq12`).

## Source correspondence

- `NBYar.tex:255-272` (Section 5, Eqs. `ODO-eq11`, `ODO-eq12`): `seqMomentumLowerLimit`,
  `seqMomentumUpperLimit`, `seqMomentum_quad_eq`, `seqMomentum_step_integral`.
- `NBYar.tex:275-293` (Section 5, Eqs. `ODO-eq13`, `ODO-eq135`): `transverseMomentumLimit`,
  `transverseMomentum_step_integral`.
- `NBYar.tex:299-320` (Section 5, Eqs. `ODO-eq14`, `eq10`): `shellMomentumMax`,
  `shellMomentumNormConst`, `shellMomentumDensity`, `shellMomentumDensity_twoDim_eq`,
  `shellMomentumDensity_oneDim_threeBody_eq`, `integral_shellMomentumDensity`.
- `NBYar.tex:322-339` (Section 5, Eqs. `eq11`, `eq12`): `shellEnergyMax`,
  `shellEnergyNormConst`, `shellEnergyDensity`, `integral_shellEnergyDensity`,
  `meanShellEnergy_eq`, `meanShellEnergy_lt_equipartition_iff`,
  `meanShellEnergy_equal_mass_oneDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27244

open MeasureTheory Real

/-! ### Real Beta-integral helpers -/

private lemma intervalIntegrable_complex_scaled_beta {p q a : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) - 1) * ((a : ℂ) - x) ^ ((q : ℂ) - 1)) volume 0 a := by
  have hconv :
      IntervalIntegrable
        (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hp) (by simpa using hq)
  have hdiv :
      IntervalIntegrable
        (fun x : ℝ ↦
          ((x * a⁻¹ : ℝ) : ℂ) ^ ((p : ℂ) - 1) * (1 - ((x * a⁻¹ : ℝ) : ℂ)) ^ ((q : ℂ) - 1))
        volume (0 / a⁻¹) (1 / a⁻¹) :=
    hconv.comp_mul_right (c := a⁻¹)
  rw [zero_div, div_inv_eq_mul, one_mul] at hdiv
  have hmul := hdiv.const_mul ((a : ℂ) ^ ((p : ℂ) - 1) * (a : ℂ) ^ ((q : ℂ) - 1))
  refine hmul.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ha.le]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hx0 : 0 ≤ x / a := div_nonneg hx.1.le ha.le
  have hx1 : 0 ≤ 1 - x / a := sub_nonneg.mpr ((div_le_one ha).mpr hx.2)
  calc
    (a : ℂ) ^ ((p : ℂ) - 1) * (a : ℂ) ^ ((q : ℂ) - 1) *
        (((x * a⁻¹ : ℝ) : ℂ) ^ ((p : ℂ) - 1) * (1 - ((x * a⁻¹ : ℝ) : ℂ)) ^ ((q : ℂ) - 1))
      = ((a : ℂ) ^ ((p : ℂ) - 1) * ((x / a : ℝ) : ℂ) ^ ((p : ℂ) - 1)) *
          ((a : ℂ) ^ ((q : ℂ) - 1) * ((1 - x / a : ℝ) : ℂ) ^ ((q : ℂ) - 1)) := by
        rw [div_eq_mul_inv]
        push_cast
        ring
    _ = (x : ℂ) ^ ((p : ℂ) - 1) * ((a : ℂ) - x) ^ ((q : ℂ) - 1) := by
        congr 1
        · rw [← Complex.mul_cpow_ofReal_nonneg ha.le hx0, Complex.ofReal_div,
            mul_div_cancel₀ _ ha']
        · rw [← Complex.mul_cpow_ofReal_nonneg ha.le hx1]
          push_cast
          rw [mul_sub, mul_one, mul_div_cancel₀ _ ha']

private lemma integral_rpow_mul_sub_rpow {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x ^ (p - 1) * (a - x) ^ (q - 1) =
      a ^ (p + q - 1) * (Complex.betaIntegral p q).re := by
  have hbeta := congr_arg Complex.re (Complex.betaIntegral_scaled (p : ℂ) (q : ℂ) ha)
  have hint := intervalIntegrable_complex_scaled_beta hp hq ha
  have hcomm :
      (∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((p : ℂ) - 1) * ((a : ℂ) - x) ^ ((q : ℂ) - 1)).re =
        ∫ x in (0 : ℝ)..a,
          ((x : ℂ) ^ ((p : ℂ) - 1) * ((a : ℂ) - x) ^ ((q : ℂ) - 1)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hcomm] at hbeta
  have hcongr :
      ∫ x in (0 : ℝ)..a,
          ((x : ℂ) ^ ((p : ℂ) - 1) * ((a : ℂ) - x) ^ ((q : ℂ) - 1)).re =
        ∫ x in (0 : ℝ)..a, x ^ (p - 1) * (a - x) ^ (q - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ha.le]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have h1 : (x : ℂ) ^ ((p : ℂ) - 1) = ↑(x ^ (p - 1)) := by
      rw [Complex.ofReal_cpow hx.1.le]
      push_cast
      rfl
    have h2 : ((a : ℂ) - x) ^ ((q : ℂ) - 1) = ↑((a - x) ^ (q - 1)) := by
      have hsub : ((a : ℂ) - x) = ((a - x : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub, Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
      push_cast
      rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hcongr] at hbeta
  have hrhs :
      ((a : ℂ) ^ ((p : ℂ) + (q : ℂ) - 1) * Complex.betaIntegral p q).re =
        a ^ (p + q - 1) * (Complex.betaIntegral p q).re := by
    have hapow : (a : ℂ) ^ ((p : ℂ) + (q : ℂ) - 1) = ↑(a ^ (p + q - 1)) := by
      rw [Complex.ofReal_cpow ha.le]
      push_cast
      rfl
    rw [hapow, Complex.re_ofReal_mul]
  exact hbeta.trans hrhs

private lemma integral_sub_rpow_mul_sub_rpow {p q c r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∫ x in (c - r)..(c + r), (x - (c - r)) ^ (p - 1) * ((c + r) - x) ^ (q - 1) =
      (2 * r) ^ (p + q - 1) * (Complex.betaIntegral p q).re := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ ↦ x ^ (p - 1) * (2 * r - x) ^ (q - 1)) (c - r) (a := c - r) (b := c + r)
  have heq1 : (c - r) - (c - r) = 0 := by ring
  have heq2 : (c + r) - (c - r) = 2 * r := by ring
  rw [heq1, heq2] at hshift
  have hcongr :
      ∫ x in (c - r)..(c + r), (x - (c - r)) ^ (p - 1) * ((c + r) - x) ^ (q - 1) =
        ∫ x in (c - r)..(c + r), (x - (c - r)) ^ (p - 1) * (2 * r - (x - (c - r))) ^ (q - 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2
    ring
  rw [hcongr, hshift]
  exact integral_rpow_mul_sub_rpow hp hq (by positivity)

private lemma betaIntegral_half_left_eq {s : ℝ} (hs : 0 < s) :
    (Complex.betaIntegral (1 / 2 : ℝ) s).re =
      Real.sqrt Real.pi * Real.Gamma s / Real.Gamma (s + 1 / 2) := by
  have hb := Complex.betaIntegral_eq_Gamma_mul_div ((1 / 2 : ℝ) : ℂ) (s : ℂ)
    (by simp) (by simpa using hs)
  have hhalf_cast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have hadd_cast : (1 / 2 : ℂ) + (s : ℂ) = ((s + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpi_half : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_nonneg]
    push_cast
    rfl
  rw [hb, hhalf_cast, Complex.Gamma_one_half_eq, hpi_half, ← Real.sqrt_eq_rpow,
    Complex.Gamma_ofReal, hadd_cast, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma betaIntegral_diag_eq {s : ℝ} (hs : 0 < s) :
    (2 : ℝ) ^ (2 * s - 1) * (Complex.betaIntegral s s).re =
      (Complex.betaIntegral (1 / 2 : ℝ) s).re := by
  have hs_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have h2s_ne : Real.Gamma (2 * s) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsh_ne : Real.Gamma (s + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hb_diag : (Complex.betaIntegral s s).re = Real.Gamma s ^ 2 / Real.Gamma (2 * s) := by
    have hb := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (s : ℂ)
      (by simpa using hs) (by simpa using hs)
    have h2s_cast : (s : ℂ) + (s : ℂ) = ((2 * s : ℝ) : ℂ) := by push_cast; ring
    rw [hb, Complex.Gamma_ofReal, h2s_cast, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re, sq]
  rw [hb_diag, betaIntegral_half_left_eq hs]
  have hdup := Real.Gamma_mul_Gamma_add_half s
  have h2pow : (2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ (1 - 2 * s) = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    have hexp : (2 * s - 1) + (1 - 2 * s) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hs12 : (2 * s + 1) / 2 = s + 1 / 2 := by ring
  field_simp [hs_ne, h2s_ne, hsh_ne]
  rw [hs12, mul_assoc, hdup]
  calc
    (2 : ℝ) ^ (2 * s - 1) * (Real.Gamma (2 * s) * (2 : ℝ) ^ (1 - 2 * s) * Real.sqrt Real.pi)
      = ((2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ (1 - 2 * s)) *
          (Real.Gamma (2 * s) * Real.sqrt Real.pi) := by ring
    _ = Real.Gamma (2 * s) * Real.sqrt Real.pi := by rw [h2pow, one_mul]

/-! ### 1. Sequential Momentum Integration Step -/

/-- Lower kinematic limit `p_{x i}^{lim 1}` for sequential integration over an internal
$x$-momentum component (`NBYar.tex:257`, Eq. `ODO-eq11`). -/
noncomputable def seqMomentumLowerLimit (mᵢ Mnext Kprev Qprev : ℝ) : ℝ :=
  Real.sqrt mᵢ *
    (-Real.sqrt mᵢ * Qprev - Real.sqrt Mnext * Real.sqrt (Kprev * (mᵢ + Mnext) - Qprev ^ 2)) /
    (mᵢ + Mnext)

lemma seqMomentumLowerLimit_def (mᵢ Mnext Kprev Qprev : ℝ) :
    seqMomentumLowerLimit mᵢ Mnext Kprev Qprev =
      Real.sqrt mᵢ *
        (-Real.sqrt mᵢ * Qprev - Real.sqrt Mnext * Real.sqrt (Kprev * (mᵢ + Mnext) - Qprev ^ 2)) /
        (mᵢ + Mnext) := rfl

/-- Upper kinematic limit `p_{x i}^{lim 2}` for sequential integration over an internal
$x$-momentum component (`NBYar.tex:257`, Eq. `ODO-eq11`). -/
noncomputable def seqMomentumUpperLimit (mᵢ Mnext Kprev Qprev : ℝ) : ℝ :=
  Real.sqrt mᵢ *
    (-Real.sqrt mᵢ * Qprev + Real.sqrt Mnext * Real.sqrt (Kprev * (mᵢ + Mnext) - Qprev ^ 2)) /
    (mᵢ + Mnext)

lemma seqMomentumUpperLimit_def (mᵢ Mnext Kprev Qprev : ℝ) :
    seqMomentumUpperLimit mᵢ Mnext Kprev Qprev =
      Real.sqrt mᵢ *
        (-Real.sqrt mᵢ * Qprev + Real.sqrt Mnext * Real.sqrt (Kprev * (mᵢ + Mnext) - Qprev ^ 2)) /
        (mᵢ + Mnext) := rfl

/-- Exact square-completion identity for sequential integration over an internal $x$-momentum
component (`NBYar.tex:267-269`, Eq. `ODO-eq12`). -/
theorem seqMomentum_quad_eq {mᵢ Mnext : ℝ} (hmᵢ : mᵢ ≠ 0) (hsum : mᵢ + Mnext ≠ 0)
    (Kprev Qprev p : ℝ) :
    (Kprev - p ^ 2 / mᵢ) * Mnext - (Qprev + p) ^ 2 =
      Mnext / (mᵢ + Mnext) * (Kprev * (mᵢ + Mnext) - Qprev ^ 2) -
        (mᵢ + Mnext) / mᵢ * (p + mᵢ * Qprev / (mᵢ + Mnext)) ^ 2 := by
  field_simp [hmᵢ, hsum]
  ring

/-- Sequential integration over one internal $x$-momentum component `p_{x i}` between its
kinematic limits preserves the power-law structure and raises the exponent by `1 / 2`
(`NBYar.tex:267-269`, Eq. `ODO-eq12`). -/
theorem seqMomentum_step_integral {mᵢ Mnext Kprev Qprev A : ℝ}
    (hmᵢ : 0 < mᵢ) (hMnext : 0 < Mnext)
    (hΔ : 0 < Kprev * (mᵢ + Mnext) - Qprev ^ 2) (hA : -1 / 2 < A) :
    ∫ p in seqMomentumLowerLimit mᵢ Mnext Kprev Qprev..seqMomentumUpperLimit mᵢ Mnext Kprev Qprev,
      ((Kprev - p ^ 2 / mᵢ) * Mnext - (Qprev + p) ^ 2) ^ (A - 1 / 2) =
      ((2 : ℝ) ^ (2 * A) * Real.sqrt (mᵢ / (mᵢ + Mnext)) * (Mnext / (mᵢ + Mnext)) ^ A *
        (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re) *
      (Kprev * (mᵢ + Mnext) - Qprev ^ 2) ^ A := by
  set Δ := Kprev * (mᵢ + Mnext) - Qprev ^ 2
  set S := mᵢ + Mnext
  have hS : 0 < S := add_pos hmᵢ hMnext
  set c := -(mᵢ * Qprev / S)
  set r := Real.sqrt mᵢ * Real.sqrt Mnext * Real.sqrt Δ / S
  have hr : 0 < r := by positivity
  have hsq : Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev) = -(mᵢ * Qprev) := by
    calc
      Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev) = -(Real.sqrt mᵢ * Real.sqrt mᵢ * Qprev) := by ring
      _ = -(mᵢ * Qprev) := by rw [Real.mul_self_sqrt hmᵢ.le]
  have hlo : seqMomentumLowerLimit mᵢ Mnext Kprev Qprev = c - r := by
    rw [seqMomentumLowerLimit_def]
    have hnum :
        Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev - Real.sqrt Mnext * Real.sqrt Δ) =
          -(mᵢ * Qprev) - Real.sqrt mᵢ * Real.sqrt Mnext * Real.sqrt Δ := by
      linarith [hsq, show Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev - Real.sqrt Mnext * Real.sqrt Δ) =
        Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev) - Real.sqrt mᵢ * Real.sqrt Mnext * Real.sqrt Δ by
        ring]
    dsimp only [c, r, S, Δ]
    rw [hnum, sub_div, neg_div]
  have hhi : seqMomentumUpperLimit mᵢ Mnext Kprev Qprev = c + r := by
    rw [seqMomentumUpperLimit_def]
    have hnum :
        Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev + Real.sqrt Mnext * Real.sqrt Δ) =
          -(mᵢ * Qprev) + Real.sqrt mᵢ * Real.sqrt Mnext * Real.sqrt Δ := by
      linarith [hsq, show Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev + Real.sqrt Mnext * Real.sqrt Δ) =
        Real.sqrt mᵢ * (-Real.sqrt mᵢ * Qprev) + Real.sqrt mᵢ * Real.sqrt Mnext * Real.sqrt Δ by
        ring]
    dsimp only [c, r, S, Δ]
    rw [hnum, add_div, neg_div]
  have hr2 : r ^ 2 = mᵢ * Mnext * Δ / S ^ 2 := by
    dsimp only [r]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hmᵢ.le, Real.sq_sqrt hMnext.le,
      Real.sq_sqrt hΔ.le]
  have hquad : ∀ p : ℝ,
      (Kprev - p ^ 2 / mᵢ) * Mnext - (Qprev + p) ^ 2 =
        (S / mᵢ) * ((p - (c - r)) * ((c + r) - p)) := by
    intro p
    rw [seqMomentum_quad_eq hmᵢ.ne' hS.ne' Kprev Qprev p]
    have hpc : p + mᵢ * Qprev / S = p - c := by dsimp only [c]; ring
    have hfac : (p - (c - r)) * ((c + r) - p) = r ^ 2 - (p - c) ^ 2 := by ring
    rw [hpc, hfac, hr2]
    dsimp only [Δ, S]
    field_simp [hmᵢ.ne', hS.ne']
  rw [hlo, hhi]
  have hcongr :
      ∫ p in (c - r)..(c + r),
          ((Kprev - p ^ 2 / mᵢ) * Mnext - (Qprev + p) ^ 2) ^ (A - 1 / 2) =
        ∫ p in (c - r)..(c + r),
          (S / mᵢ) ^ (A - 1 / 2) *
            ((p - (c - r)) ^ ((A + 1 / 2) - 1) * ((c + r) - p) ^ ((A + 1 / 2) - 1)) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hp
    have hsub1 : 0 ≤ p - (c - r) := by linarith [hp.1]
    have hsub2 : 0 ≤ (c + r) - p := by linarith [hp.2]
    have hexp : (A + 1 / 2) - 1 = A - 1 / 2 := by ring
    rw [hquad p, Real.mul_rpow (by positivity) (mul_nonneg hsub1 hsub2), hexp,
      Real.mul_rpow hsub1 hsub2]
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_sub_rpow_mul_sub_rpow (by linarith) (by linarith) hr]
  have hexp_sum : (A + 1 / 2) + (A + 1 / 2) - 1 = 2 * A := by ring
  rw [hexp_sum, Real.mul_rpow zero_le_two hr.le]
  have hr2A : r ^ (2 * A) = (r ^ 2) ^ A := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    ring_nf
  rw [hr2A, hr2, Real.div_rpow (by positivity) (sq_nonneg S),
    Real.mul_rpow (by positivity) hΔ.le, Real.mul_rpow hmᵢ.le hMnext.le]
  have hS2A : (S ^ 2) ^ A = S ^ (2 * A) := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_mul hS.le]
    ring_nf
  rw [hS2A, Real.div_rpow hS.le hmᵢ.le, Real.div_rpow hMnext.le hS.le,
    Real.sqrt_div hmᵢ.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hm_pow : mᵢ ^ (-(A - 1 / 2)) * mᵢ ^ A = mᵢ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hmᵢ]
    congr 1
    ring
  have hS_pow : S ^ (A - 1 / 2) * (S ^ (2 * A))⁻¹ = (S ^ (1 / 2 : ℝ))⁻¹ * (S ^ A)⁻¹ := by
    rw [← Real.rpow_neg hS.le, ← Real.rpow_neg hS.le, ← Real.rpow_neg hS.le,
      ← Real.rpow_add hS, ← Real.rpow_add hS]
    congr 1
    ring
  calc
    S ^ (A - 1 / 2) / mᵢ ^ (A - 1 / 2) *
        ((2 : ℝ) ^ (2 * A) * (mᵢ ^ A * Mnext ^ A * Δ ^ A / S ^ (2 * A)) *
          (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re)
      = (2 : ℝ) ^ (2 * A) * (mᵢ ^ (-(A - 1 / 2)) * mᵢ ^ A) *
          (S ^ (A - 1 / 2) * (S ^ (2 * A))⁻¹) * Mnext ^ A *
          (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re * Δ ^ A := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hmᵢ.le]
        ring
    _ = ((2 : ℝ) ^ (2 * A) * (mᵢ ^ (1 / 2 : ℝ) / S ^ (1 / 2 : ℝ)) * (Mnext ^ A / S ^ A) *
          (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re) * Δ ^ A := by
        rw [hm_pow, hS_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- Kinematic upper momentum limit `p_{y j}^{lim}` for transverse $y$-momentum integration
(`NBYar.tex:292`, Eq. `ODO-eq135`). -/
noncomputable def transverseMomentumLimit (mⱼ Erem : ℝ) : ℝ :=
  Real.sqrt mⱼ * Real.sqrt Erem

lemma transverseMomentumLimit_def (mⱼ Erem : ℝ) :
    transverseMomentumLimit mⱼ Erem = Real.sqrt mⱼ * Real.sqrt Erem := rfl

/-- Integration over one transverse momentum component `p_{y j}` between
`-transverseMomentumLimit mⱼ Erem` and `transverseMomentumLimit mⱼ Erem` raises the exponent
by `1 / 2` (`NBYar.tex:276,292,297`, Eqs. `ODO-eq13`, `ODO-eq135`, `ODO-eq14`). -/
theorem transverseMomentum_step_integral {mⱼ Erem A : ℝ}
    (hmⱼ : 0 < mⱼ) (hErem : 0 < Erem) (hA : -1 / 2 < A) :
    ∫ p in -transverseMomentumLimit mⱼ Erem..transverseMomentumLimit mⱼ Erem,
      (Erem - p ^ 2 / mⱼ) ^ (A - 1 / 2) =
      Real.sqrt mⱼ * (Complex.betaIntegral (1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re * Erem ^ A := by
  set L := transverseMomentumLimit mⱼ Erem
  have hL : 0 < L := mul_pos (Real.sqrt_pos.mpr hmⱼ) (Real.sqrt_pos.mpr hErem)
  have hL2 : L ^ 2 = mⱼ * Erem := by
    dsimp only [L]
    rw [transverseMomentumLimit_def, mul_pow, Real.sq_sqrt hmⱼ.le, Real.sq_sqrt hErem.le]
  have hquad : ∀ p : ℝ, Erem - p ^ 2 / mⱼ = (1 / mⱼ) * ((p - (0 - L)) * ((0 + L) - p)) := by
    intro p
    have hfac : (p - (0 - L)) * ((0 + L) - p) = L ^ 2 - p ^ 2 := by ring
    rw [hfac, hL2]
    field_simp [hmⱼ.ne']
  have hbounds :
      (∫ p in -L..L, (Erem - p ^ 2 / mⱼ) ^ (A - 1 / 2)) =
        ∫ p in (0 - L)..(0 + L), (Erem - p ^ 2 / mⱼ) ^ (A - 1 / 2) := by
    congr 1 <;> ring
  rw [hbounds]
  have hcongr :
      ∫ p in (0 - L)..(0 + L), (Erem - p ^ 2 / mⱼ) ^ (A - 1 / 2) =
        ∫ p in (0 - L)..(0 + L),
          (1 / mⱼ) ^ (A - 1 / 2) *
            ((p - (0 - L)) ^ ((A + 1 / 2) - 1) * ((0 + L) - p) ^ ((A + 1 / 2) - 1)) := by
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hp
    have hsub1 : 0 ≤ p - (0 - L) := by linarith [hp.1]
    have hsub2 : 0 ≤ (0 + L) - p := by linarith [hp.2]
    have hexp : (A + 1 / 2) - 1 = A - 1 / 2 := by ring
    rw [hquad p, Real.mul_rpow (by positivity) (mul_nonneg hsub1 hsub2), hexp,
      Real.mul_rpow hsub1 hsub2]
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_sub_rpow_mul_sub_rpow (by linarith) (by linarith) hL]
  have hexp_sum : (A + 1 / 2) + (A + 1 / 2) - 1 = 2 * A := by ring
  have hexp_dup : 2 * (A + 1 / 2) - 1 = 2 * A := by ring
  rw [hexp_sum, Real.mul_rpow zero_le_two hL.le]
  have hL2A : L ^ (2 * A) = (L ^ 2) ^ A := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]
    ring_nf
  rw [hL2A, hL2, Real.mul_rpow hmⱼ.le hErem.le, one_div, Real.inv_rpow hmⱼ.le,
    ← Real.rpow_neg hmⱼ.le, Real.sqrt_eq_rpow]
  have hm_pow : mⱼ ^ (-(A - 1 / 2)) * mⱼ ^ A = mⱼ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hmⱼ]
    congr 1
    ring
  calc
    mⱼ ^ (-(A - 1 / 2)) *
        ((2 : ℝ) ^ (2 * A) * (mⱼ ^ A * Erem ^ A) *
          (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re)
      = (mⱼ ^ (-(A - 1 / 2)) * mⱼ ^ A) *
          ((2 : ℝ) ^ (2 * (A + 1 / 2) - 1) *
            (Complex.betaIntegral (A + 1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re) * Erem ^ A := by
        rw [hexp_dup]
        ring
    _ = mⱼ ^ (1 / 2 : ℝ) * (Complex.betaIntegral (1 / 2 : ℝ) (A + 1 / 2 : ℝ)).re * Erem ^ A := by
        rw [hm_pow, betaIntegral_diag_eq (by linarith)]

/-! ### 2. Shell Momentum Distribution $\rho(P)$ -/

/-- Maximum admissible shell momentum `P_max = √(2 * E_tot * M * m_tot / (M + m_tot))`
(`NBYar.tex:307`). -/
noncomputable def shellMomentumMax (sys : CompositeSystem) (Etot : ℝ) : ℝ :=
  Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass)

lemma shellMomentumMax_def (sys : CompositeSystem) (Etot : ℝ) :
    shellMomentumMax sys Etot =
      Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass) := rfl

lemma shellMomentumMax_pos (sys : CompositeSystem) (hN : 0 < sys.N)
    {Etot : ℝ} (hEtot : 0 < Etot) :
    0 < shellMomentumMax sys Etot := by
  rw [shellMomentumMax_def]
  have hm := sys.totalInternalMass_pos hN
  have hM := sys.hM
  have htot := sys.totalMass_pos
  positivity

/-- Normalization constant `C` of the shell momentum distribution (`NBYar.tex:303,315`,
Eqs. `ODO-eq14`, `eq10`). -/
noncomputable def shellMomentumNormConst (sys : CompositeSystem) (D : ℕ) (Etot : ℝ) : ℝ :=
  Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
    (Real.Gamma ((D * sys.N : ℝ) / 2) /
      (Etot ^ ((D * sys.N : ℝ) / 2 - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2)))

lemma shellMomentumNormConst_def (sys : CompositeSystem) (D : ℕ) (Etot : ℝ) :
    shellMomentumNormConst sys D Etot =
      Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        (Real.Gamma ((D * sys.N : ℝ) / 2) /
          (Etot ^ ((D * sys.N : ℝ) / 2 - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2))) := rfl

/-- Normalized probability density `ρ(P)` of the shell momentum for `D`-dimensional internal
motion (`NBYar.tex:313`, Eq. `eq10`). -/
noncomputable def shellMomentumDensity (sys : CompositeSystem) (D : ℕ) (Etot P : ℝ) : ℝ :=
  if |P| ≤ shellMomentumMax sys Etot then
    shellMomentumNormConst sys D Etot *
      (Etot - sys.totalMass * P ^ 2 / (2 * sys.M * sys.totalInternalMass)) ^
        (((D * sys.N : ℝ) - 3) / 2)
  else
    0

lemma shellMomentumDensity_def (sys : CompositeSystem) (D : ℕ) (Etot P : ℝ) :
    shellMomentumDensity sys D Etot P =
      if |P| ≤ shellMomentumMax sys Etot then
        shellMomentumNormConst sys D Etot *
          (Etot - sys.totalMass * P ^ 2 / (2 * sys.M * sys.totalInternalMass)) ^
            (((D * sys.N : ℝ) - 3) / 2)
      else
        0 := rfl

/-- Specialization of `shellMomentumDensity` to two-dimensional internal particle motion
(`D = 2`, `NBYar.tex:301-303`, Eq. `ODO-eq14`). -/
theorem shellMomentumDensity_twoDim_eq (sys : CompositeSystem) (Etot P : ℝ)
    (hP : |P| ≤ shellMomentumMax sys Etot) :
    shellMomentumDensity sys 2 Etot P =
      (Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        (Real.Gamma (sys.N : ℝ) /
          (Etot ^ ((sys.N : ℝ) - 1) * Real.Gamma ((sys.N : ℝ) - 1 / 2)))) *
      (Etot - sys.totalMass * P ^ 2 / (2 * sys.M * sys.totalInternalMass)) ^
        ((sys.N : ℝ) - 3 / 2) := by
  rw [shellMomentumDensity_def, ite_eq_left_iff.mpr (fun h ↦ (h hP).elim),
    shellMomentumNormConst_def]
  have h1 : (((2 : ℕ) * sys.N : ℝ) / 2) = (sys.N : ℝ) := by push_cast; ring
  have h2 : ((((2 : ℕ) * sys.N : ℝ) - 1) / 2) = (sys.N : ℝ) - 1 / 2 := by push_cast; ring
  have h3 : ((((2 : ℕ) * sys.N : ℝ) - 3) / 2) = (sys.N : ℝ) - 3 / 2 := by push_cast; ring
  rw [h1, h2, h3]

/-- For one-dimensional internal motion (`D = 1`) with `N = 3` internal particles, the shell
momentum distribution reduces to the uniform density `(2 P_max)⁻¹` on `[-P_max, P_max]`
(`NBYar.tex:320`, Eq. `eq10`). -/
theorem shellMomentumDensity_oneDim_threeBody_eq (sys : CompositeSystem) (hN : sys.N = 3)
    {Etot P : ℝ} (hEtot : 0 < Etot) (hP : |P| ≤ shellMomentumMax sys Etot) :
    shellMomentumDensity sys 1 Etot P = 1 / (2 * shellMomentumMax sys Etot) := by
  have hm := sys.totalInternalMass_pos (by omega)
  have hM := sys.hM
  have htot := sys.totalMass_pos
  rw [shellMomentumDensity_def, ite_eq_left_iff.mpr (fun h ↦ (h hP).elim),
    shellMomentumNormConst_def, shellMomentumMax_def, hN]
  have hexp0 : ((((1 : ℕ) * (3 : ℕ) : ℝ) - 3) / 2) = 0 := by norm_num
  have h32 : (((1 : ℕ) * (3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) + 1 := by norm_num
  have h1 : ((((1 : ℕ) * (3 : ℕ) : ℝ) - 1) / 2) = 1 := by norm_num
  have h12 : (1 / 2 : ℝ) + 1 - 1 = 1 / 2 := by norm_num
  rw [hexp0, Real.rpow_zero, mul_one, h32, h1, h12,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one, mul_one,
    ← Real.sqrt_eq_rpow]
  have hsq_prod :
      Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        Real.sqrt Real.pi * Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass) =
          Real.sqrt Etot := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [htot.ne', hM.ne', hm.ne', Real.pi_ne_zero]
  have hEtot_ne : Real.sqrt Etot ≠ 0 := (Real.sqrt_pos.mpr hEtot).ne'
  have hPmax_ne :
      Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [eq_div_iff (mul_ne_zero two_ne_zero hPmax_ne)]
  calc
    Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        ((1 / 2 * Real.sqrt Real.pi) / Real.sqrt Etot) *
        (2 * Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass))
      = (Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
          Real.sqrt Real.pi *
          Real.sqrt (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass)) /
          Real.sqrt Etot := by ring
    _ = Real.sqrt Etot / Real.sqrt Etot := by rw [hsq_prod]
    _ = 1 := div_self hEtot_ne

/-- Total probability normalization `∫ P, ρ(P) dP = 1` of the shell momentum distribution
(`NBYar.tex:301-315`, Eqs. `ODO-eq14`, `eq10`). -/
theorem integral_shellMomentumDensity (sys : CompositeSystem) (hN : 0 < sys.N)
    {D : ℕ} (hD : 0 < D) (hDN : 2 ≤ D * sys.N) {Etot : ℝ} (hEtot : 0 < Etot) :
    ∫ P : ℝ, shellMomentumDensity sys D Etot P = 1 := by
  set Pmax := shellMomentumMax sys Etot
  have hPmax : 0 < Pmax := shellMomentumMax_pos sys hN hEtot
  have hm := sys.totalInternalMass_pos hN
  have hM := sys.hM
  have htot := sys.totalMass_pos
  set α : ℝ := ((D * sys.N : ℝ) - 1) / 2
  have hDN_real : (2 : ℝ) ≤ (D * sys.N : ℝ) := by exact_mod_cast hDN
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hα : 0 < α := by dsimp only [α]; linarith
  have hPmax_sq : Pmax ^ 2 = 2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass := by
    dsimp only [Pmax]
    rw [shellMomentumMax_def, Real.sq_sqrt (by positivity)]
  have hquad : ∀ P : ℝ,
      Etot - sys.totalMass * P ^ 2 / (2 * sys.M * sys.totalInternalMass) =
        (Etot / Pmax ^ 2) * ((P - (0 - Pmax)) * ((0 + Pmax) - P)) := by
    intro P
    have hfac : (P - (0 - Pmax)) * ((0 + Pmax) - P) = Pmax ^ 2 - P ^ 2 := by ring
    rw [hfac, hPmax_sq]
    field_simp [htot.ne', hM.ne', hm.ne', hEtot.ne']
  have hα_sub : α - 1 = ((D * sys.N : ℝ) - 3) / 2 := by dsimp only [α]; ring
  have hα_add : (D * sys.N : ℝ) / 2 = α + 1 / 2 := by dsimp only [α]; ring
  have hsupp :
      (fun P : ℝ ↦ shellMomentumDensity sys D Etot P) =
        (Set.Icc (-Pmax) Pmax).indicator fun P : ℝ ↦
          shellMomentumNormConst sys D Etot *
            (Etot / Pmax ^ 2) ^ (α - 1) *
            ((P - (0 - Pmax)) ^ (α - 1) * ((0 + Pmax) - P) ^ (α - 1)) := by
    ext P
    rw [shellMomentumDensity_def, Set.indicator_apply]
    by_cases hP : P ∈ Set.Icc (-Pmax) Pmax
    · have habs : |P| ≤ Pmax := abs_le.mpr hP
      have hsub1 : 0 ≤ P - (0 - Pmax) := by linarith [hP.1]
      have hsub2 : 0 ≤ (0 + Pmax) - P := by linarith [hP.2]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h habs).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hP).elim), hquad P, ← hα_sub,
        Real.mul_rpow (by positivity) (mul_nonneg hsub1 hsub2), Real.mul_rpow hsub1 hsub2,
        mul_assoc]
    · have habs : ¬ |P| ≤ Pmax := fun h ↦ hP (abs_le.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (habs h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hP h).elim)]
  rw [hsupp, MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hbounds :
      (∫ P in -Pmax..Pmax,
          shellMomentumNormConst sys D Etot * (Etot / Pmax ^ 2) ^ (α - 1) *
            ((P - (0 - Pmax)) ^ (α - 1) * ((0 + Pmax) - P) ^ (α - 1))) =
        ∫ P in (0 - Pmax)..(0 + Pmax),
          shellMomentumNormConst sys D Etot * (Etot / Pmax ^ 2) ^ (α - 1) *
            ((P - (0 - Pmax)) ^ (α - 1) * ((0 + Pmax) - P) ^ (α - 1)) := by
    congr 1 <;> ring
  rw [hbounds, intervalIntegral.integral_const_mul,
    integral_sub_rpow_mul_sub_rpow hα hα hPmax]
  have h2α : α + α - 1 = 2 * α - 1 := by ring
  rw [h2α, Real.mul_rpow zero_le_two hPmax.le]
  have hPmax_pow :
      (Etot / Pmax ^ 2) ^ (α - 1) * Pmax ^ (2 * α - 1) =
        Etot ^ (α - 1) * Pmax := by
    rw [Real.div_rpow hEtot.le (sq_nonneg Pmax)]
    have hsq2 : (Pmax ^ 2) ^ (α - 1) = Pmax ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast Pmax 2, ← Real.rpow_mul hPmax.le]
      ring_nf
    rw [hsq2]
    have hP_cancel : (Pmax ^ (2 * α - 2))⁻¹ * Pmax ^ (2 * α - 1) = Pmax := by
      rw [← Real.rpow_neg hPmax.le, ← Real.rpow_add hPmax]
      have hexp : -(2 * α - 2) + (2 * α - 1) = 1 := by ring
      rw [hexp, Real.rpow_one]
    calc
      Etot ^ (α - 1) / Pmax ^ (2 * α - 2) * Pmax ^ (2 * α - 1)
        = Etot ^ (α - 1) * ((Pmax ^ (2 * α - 2))⁻¹ * Pmax ^ (2 * α - 1)) := by
          rw [div_eq_mul_inv]
          ring
      _ = Etot ^ (α - 1) * Pmax := by rw [hP_cancel]
  have h_assoc :
      shellMomentumNormConst sys D Etot * (Etot / Pmax ^ 2) ^ (α - 1) *
          ((2 : ℝ) ^ (2 * α - 1) * Pmax ^ (2 * α - 1) *
            (Complex.betaIntegral α α).re) =
        shellMomentumNormConst sys D Etot *
          ((Etot / Pmax ^ 2) ^ (α - 1) * Pmax ^ (2 * α - 1)) *
          ((2 : ℝ) ^ (2 * α - 1) * (Complex.betaIntegral α α).re) := by ring
  rw [h_assoc, hPmax_pow, betaIntegral_diag_eq hα, betaIntegral_half_left_eq hα,
    shellMomentumNormConst_def, hα_add]
  have hΓ1 : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (((D * sys.N : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hEtot_pow : (Etot ^ ((α + 1 / 2) - 1))⁻¹ * Etot ^ (α - 1) =
      (Etot ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hEtot.le, ← Real.rpow_add hEtot, ← Real.rpow_neg hEtot.le]
    congr 1
    ring
  have hsqrt_cancel :
      Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        Real.sqrt Real.pi * Pmax * (Etot ^ (1 / 2 : ℝ))⁻¹ = 1 := by
    dsimp only [Pmax]
    rw [shellMomentumMax_def, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hid :
        sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass) * Real.pi *
          (2 * Etot * sys.M * sys.totalInternalMass / sys.totalMass) * Etot⁻¹ = 1 := by
      field_simp [htot.ne', hM.ne', hm.ne', hEtot.ne', Real.pi_ne_zero]
    rw [hid, Real.sqrt_one]
  calc
    Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
        (Real.Gamma (α + 1 / 2) /
          (Etot ^ ((α + 1 / 2) - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2))) *
        (Etot ^ (α - 1) * Pmax) *
        (Real.sqrt Real.pi * Real.Gamma α / Real.Gamma (α + 1 / 2))
      = (Real.Gamma (α + 1 / 2) / Real.Gamma (α + 1 / 2)) *
          (Real.Gamma α / Real.Gamma (((D * sys.N : ℝ) - 1) / 2)) *
          ((Etot ^ ((α + 1 / 2) - 1))⁻¹ * Etot ^ (α - 1)) *
          (Real.sqrt (sys.totalMass / (2 * Real.pi * sys.M * sys.totalInternalMass)) *
            Real.sqrt Real.pi * Pmax) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
    _ = 1 := by
        have hΓ_eq : Real.Gamma α = Real.Gamma (((D * sys.N : ℝ) - 1) / 2) := rfl
        rw [div_self hΓ1, hΓ_eq, div_self hΓ2, hEtot_pow, one_mul, one_mul, mul_comm,
          hsqrt_cancel]

/-! ### 3. Shell Kinetic Energy Distribution $\rho(E)$, Average Energy, and Equipartition -/

/-- Maximum admissible shell kinetic energy `E_max = m_tot / (M + m_tot) * E_tot`
(`NBYar.tex:332`). -/
noncomputable def shellEnergyMax (sys : CompositeSystem) (Etot : ℝ) : ℝ :=
  sys.totalInternalMass / sys.totalMass * Etot

lemma shellEnergyMax_def (sys : CompositeSystem) (Etot : ℝ) :
    shellEnergyMax sys Etot = sys.totalInternalMass / sys.totalMass * Etot := rfl

lemma shellEnergyMax_pos (sys : CompositeSystem) (hN : 0 < sys.N)
    {Etot : ℝ} (hEtot : 0 < Etot) :
    0 < shellEnergyMax sys Etot := by
  rw [shellEnergyMax_def]
  have hm := sys.totalInternalMass_pos hN
  have htot := sys.totalMass_pos
  positivity

/-- Normalization constant `C` of the shell kinetic energy distribution (`NBYar.tex:328`,
Eq. `eq11`). -/
noncomputable def shellEnergyNormConst (sys : CompositeSystem) (D : ℕ) (Etot : ℝ) : ℝ :=
  Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
    (Real.Gamma ((D * sys.N : ℝ) / 2) /
      (Etot ^ ((D * sys.N : ℝ) / 2 - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2)))

lemma shellEnergyNormConst_def (sys : CompositeSystem) (D : ℕ) (Etot : ℝ) :
    shellEnergyNormConst sys D Etot =
      Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
        (Real.Gamma ((D * sys.N : ℝ) / 2) /
          (Etot ^ ((D * sys.N : ℝ) / 2 - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2))) := rfl

/-- Normalized probability density `ρ(E)` of the shell kinetic energy for `D`-dimensional
internal motion (`NBYar.tex:326`, Eq. `eq11`). -/
noncomputable def shellEnergyDensity (sys : CompositeSystem) (D : ℕ) (Etot E : ℝ) : ℝ :=
  if 0 < E ∧ E ≤ shellEnergyMax sys Etot then
    shellEnergyNormConst sys D Etot / Real.sqrt E *
      (Etot - sys.totalMass / sys.totalInternalMass * E) ^ (((D * sys.N : ℝ) - 3) / 2)
  else
    0

lemma shellEnergyDensity_def (sys : CompositeSystem) (D : ℕ) (Etot E : ℝ) :
    shellEnergyDensity sys D Etot E =
      if 0 < E ∧ E ≤ shellEnergyMax sys Etot then
        shellEnergyNormConst sys D Etot / Real.sqrt E *
          (Etot - sys.totalMass / sys.totalInternalMass * E) ^ (((D * sys.N : ℝ) - 3) / 2)
      else
        0 := rfl

private lemma integral_rpow_mul_shellEnergyDensity (sys : CompositeSystem) (hN : 0 < sys.N)
    {D : ℕ} (hD : 0 < D) (hDN : 2 ≤ D * sys.N) {Etot : ℝ} (hEtot : 0 < Etot)
    {s : ℝ} (hs : 0 < s) :
    ∫ E : ℝ, E ^ (s - 1 / 2) * shellEnergyDensity sys D Etot E =
      shellEnergyNormConst sys D Etot *
        (Etot / shellEnergyMax sys Etot) ^ (((D * sys.N : ℝ) - 3) / 2) *
        (shellEnergyMax sys Etot ^ (s + ((D * sys.N : ℝ) - 1) / 2 - 1) *
          (Complex.betaIntegral (s : ℝ) (((D * sys.N : ℝ) - 1) / 2 : ℝ)).re) := by
  set Emax := shellEnergyMax sys Etot
  have hEmax : 0 < Emax := shellEnergyMax_pos sys hN hEtot
  have hm := sys.totalInternalMass_pos hN
  have htot := sys.totalMass_pos
  set α : ℝ := ((D * sys.N : ℝ) - 1) / 2
  have hDN_real : (2 : ℝ) ≤ (D * sys.N : ℝ) := by exact_mod_cast hDN
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_sub : α - 1 = ((D * sys.N : ℝ) - 3) / 2 := by dsimp only [α]; ring
  have hquad : ∀ E : ℝ,
      Etot - sys.totalMass / sys.totalInternalMass * E =
        (Etot / Emax) * (Emax - E) := by
    intro E
    dsimp only [Emax]
    rw [shellEnergyMax_def]
    field_simp [htot.ne', hm.ne', hEtot.ne']
  have hsupp :
      (fun E : ℝ ↦ E ^ (s - 1 / 2) * shellEnergyDensity sys D Etot E) =
        (Set.Ioc 0 Emax).indicator fun E : ℝ ↦
          (shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (α - 1)) *
            (E ^ (s - 1) * (Emax - E) ^ (α - 1)) := by
    ext E
    rw [shellEnergyDensity_def, Set.indicator_apply]
    dsimp only [Emax]
    by_cases hE : E ∈ Set.Ioc 0 (shellEnergyMax sys Etot)
    · have hE_and : 0 < E ∧ E ≤ shellEnergyMax sys Etot := hE
      have hE0 : 0 < E := hE.1
      have hEsub : 0 ≤ Emax - E := sub_nonneg.mpr hE.2
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hE_and).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hE).elim), hquad E, ← hα_sub,
        Real.mul_rpow (by positivity) hEsub, Real.sqrt_eq_rpow]
      have hEp : E ^ (s - 1 / 2) * (E ^ (1 / 2 : ℝ))⁻¹ = E ^ (s - 1) := by
        rw [← Real.rpow_neg hE0.le, ← Real.rpow_add hE0]
        congr 1
        ring
      calc
        E ^ (s - 1 / 2) *
            (shellEnergyNormConst sys D Etot / E ^ (1 / 2 : ℝ) *
              ((Etot / Emax) ^ (α - 1) * (Emax - E) ^ (α - 1)))
          = shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (α - 1) *
              ((E ^ (s - 1 / 2) * (E ^ (1 / 2 : ℝ))⁻¹) * (Emax - E) ^ (α - 1)) := by
            rw [div_eq_mul_inv]
            ring
        _ = shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (α - 1) *
              (E ^ (s - 1) * (Emax - E) ^ (α - 1)) := by rw [hEp]
    · have hE_and : ¬ (0 < E ∧ E ≤ shellEnergyMax sys Etot) := hE
      rw [ite_eq_right_iff.mpr (fun h ↦ (hE_and h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hE h).elim), mul_zero]
  rw [hsupp, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hEmax.le, intervalIntegral.integral_const_mul,
    integral_rpow_mul_sub_rpow hs hα hEmax, hα_sub]

/-- Total probability normalization `∫ E, ρ(E) dE = 1` of the shell kinetic energy distribution
(`NBYar.tex:326-328`, Eq. `eq11`). -/
theorem integral_shellEnergyDensity (sys : CompositeSystem) (hN : 0 < sys.N)
    {D : ℕ} (hD : 0 < D) (hDN : 2 ≤ D * sys.N) {Etot : ℝ} (hEtot : 0 < Etot) :
    ∫ E : ℝ, shellEnergyDensity sys D Etot E = 1 := by
  have h0 : (fun E : ℝ ↦ shellEnergyDensity sys D Etot E) =
      fun E : ℝ ↦ E ^ ((1 / 2 : ℝ) - 1 / 2) * shellEnergyDensity sys D Etot E := by
    ext E
    simp
  rw [h0, integral_rpow_mul_shellEnergyDensity sys hN hD hDN hEtot (by norm_num : (0 : ℝ) < 1 / 2)]
  set Emax := shellEnergyMax sys Etot
  have hEmax : 0 < Emax := shellEnergyMax_pos sys hN hEtot
  have hm := sys.totalInternalMass_pos hN
  have htot := sys.totalMass_pos
  set α : ℝ := ((D * sys.N : ℝ) - 1) / 2
  have hDN_real : (2 : ℝ) ≤ (D * sys.N : ℝ) := by exact_mod_cast hDN
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_sub : ((D * sys.N : ℝ) - 3) / 2 = α - 1 := by dsimp only [α]; ring
  have hα_add : (D * sys.N : ℝ) / 2 = α + 1 / 2 := by dsimp only [α]; ring
  have hexp1 : 1 / 2 + α - 1 = α - 1 / 2 := by ring
  rw [hα_sub, hexp1, betaIntegral_half_left_eq hα, shellEnergyNormConst_def, hα_add]
  have hΓ1 : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (((D * sys.N : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hEmax_pow : (Etot / Emax) ^ (α - 1) * Emax ^ (α - 1 / 2) =
      Etot ^ (α - 1) * Emax ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hEtot.le hEmax.le, div_eq_mul_inv, ← Real.rpow_neg hEmax.le]
    have hEmax_cancel : Emax ^ (-(α - 1)) * Emax ^ (α - 1 / 2) = Emax ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hEmax]
      congr 1
      ring
    calc
      Etot ^ (α - 1) * Emax ^ (-(α - 1)) * Emax ^ (α - 1 / 2)
        = Etot ^ (α - 1) * (Emax ^ (-(α - 1)) * Emax ^ (α - 1 / 2)) := by ring
      _ = Etot ^ (α - 1) * Emax ^ (1 / 2 : ℝ) := by rw [hEmax_cancel]
  have hEtot_pow : (Etot ^ ((α + 1 / 2) - 1))⁻¹ * Etot ^ (α - 1) =
      (Etot ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hEtot.le, ← Real.rpow_add hEtot, ← Real.rpow_neg hEtot.le]
    congr 1
    ring
  have hsqrt_cancel :
      Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
        Real.sqrt Real.pi * Emax ^ (1 / 2 : ℝ) * (Etot ^ (1 / 2 : ℝ))⁻¹ = 1 := by
    dsimp only [Emax]
    rw [shellEnergyMax_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hid :
        sys.totalMass / (Real.pi * sys.totalInternalMass) * Real.pi *
          (sys.totalInternalMass / sys.totalMass * Etot) * Etot⁻¹ = 1 := by
      field_simp [htot.ne', hm.ne', hEtot.ne', Real.pi_ne_zero]
    rw [hid, Real.sqrt_one]
  calc
    Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
        (Real.Gamma (α + 1 / 2) /
          (Etot ^ ((α + 1 / 2) - 1) * Real.Gamma (((D * sys.N : ℝ) - 1) / 2))) *
        (Etot / Emax) ^ (α - 1) *
        (Emax ^ (α - 1 / 2) * (Real.sqrt Real.pi * Real.Gamma α / Real.Gamma (α + 1 / 2)))
      = (Real.Gamma (α + 1 / 2) / Real.Gamma (α + 1 / 2)) *
          (Real.Gamma α / Real.Gamma (((D * sys.N : ℝ) - 1) / 2)) *
          ((Etot ^ ((α + 1 / 2) - 1))⁻¹ *
            ((Etot / Emax) ^ (α - 1) * Emax ^ (α - 1 / 2))) *
          (Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
            Real.sqrt Real.pi) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
    _ = 1 := by
        have hΓ_eq : Real.Gamma α = Real.Gamma (((D * sys.N : ℝ) - 1) / 2) := rfl
        rw [div_self hΓ1, hΓ_eq, div_self hΓ2, hEmax_pow,
          ← mul_assoc (Etot ^ ((α + 1 / 2) - 1))⁻¹, hEtot_pow, one_mul, one_mul]
        calc
          (Etot ^ (1 / 2 : ℝ))⁻¹ * Emax ^ (1 / 2 : ℝ) *
              (Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) * Real.sqrt Real.pi)
            = Real.sqrt (sys.totalMass / (Real.pi * sys.totalInternalMass)) *
                Real.sqrt Real.pi * Emax ^ (1 / 2 : ℝ) * (Etot ^ (1 / 2 : ℝ))⁻¹ := by ring
          _ = 1 := hsqrt_cancel

/-- Average kinetic energy of the shell `⟨E⟩ = ∫ E ρ(E) dE = m_tot / (D N (M + m_tot)) * E_tot`
(`NBYar.tex:335`, Eq. `eq12`). -/
theorem meanShellEnergy_eq (sys : CompositeSystem) (hN : 0 < sys.N)
    {D : ℕ} (hD : 0 < D) (hDN : 2 ≤ D * sys.N) {Etot : ℝ} (hEtot : 0 < Etot) :
    ∫ E : ℝ, E * shellEnergyDensity sys D Etot E =
      sys.totalInternalMass / ((D * sys.N : ℝ) * sys.totalMass) * Etot := by
  have h1 : (fun E : ℝ ↦ E * shellEnergyDensity sys D Etot E) =
      fun E : ℝ ↦ E ^ ((3 / 2 : ℝ) - 1 / 2) * shellEnergyDensity sys D Etot E := by
    ext E
    have hexp : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  rw [h1, integral_rpow_mul_shellEnergyDensity sys hN hD hDN hEtot (by norm_num : (0 : ℝ) < 3 / 2)]
  set Emax := shellEnergyMax sys Etot
  have hEmax : 0 < Emax := shellEnergyMax_pos sys hN hEtot
  set α : ℝ := ((D * sys.N : ℝ) - 1) / 2
  have hDN_real : (2 : ℝ) ≤ (D * sys.N : ℝ) := by exact_mod_cast hDN
  have hα : 0 < α := by dsimp only [α]; linarith
  have hDN_pos : (0 : ℝ) < (D * sys.N : ℝ) := by linarith
  have hrec : (Complex.betaIntegral (3 / 2 : ℝ) α).re =
      (1 / (D * sys.N : ℝ)) * (Complex.betaIntegral (1 / 2 : ℝ) α).re := by
    have hsymm : (Complex.betaIntegral (3 / 2 : ℝ) α).re =
        (Complex.betaIntegral α (3 / 2 : ℝ)).re := by
      rw [Complex.betaIntegral_symm ((3 / 2 : ℝ) : ℂ) (α : ℂ)]
    have hb32 : (Complex.betaIntegral (3 / 2 : ℝ) α).re =
        Real.Gamma (3 / 2 : ℝ) * Real.Gamma α / Real.Gamma (α + 3 / 2) := by
      have hb := Complex.betaIntegral_eq_Gamma_mul_div ((3 / 2 : ℝ) : ℂ) (α : ℂ)
        (by norm_num) (by simpa using hα)
      have hcast : ((3 / 2 : ℝ) : ℂ) + (α : ℂ) = ((α + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hb, Complex.Gamma_ofReal, Complex.Gamma_ofReal, hcast, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    have hΓ32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hΓα32 : Real.Gamma (α + 3 / 2) = (α + 1 / 2) * Real.Gamma (α + 1 / 2) := by
      have ha32 : α + 3 / 2 = (α + 1 / 2) + 1 := by ring
      rw [ha32, Real.Gamma_add_one (by positivity)]
    have hα12 : 2 * (α + 1 / 2) = (D * sys.N : ℝ) := by dsimp only [α]; ring
    have hΓ_ne : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hb32, betaIntegral_half_left_eq hα, hΓ32, hΓα32, ← hα12]
    field_simp [hDN_pos.ne', hΓ_ne]
  have hEmax_split :
      Emax ^ (3 / 2 + α - 1) = Emax * Emax ^ (1 / 2 + α - 1) := by
    have hexp : 3 / 2 + α - 1 = 1 + (1 / 2 + α - 1) := by ring
    rw [hexp, Real.rpow_add hEmax, Real.rpow_one]
  have h0_eq :
      shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (((D * sys.N : ℝ) - 3) / 2) *
          (Emax ^ (1 / 2 + α - 1) * (Complex.betaIntegral (1 / 2 : ℝ) α).re) = 1 := by
    have h0 : (fun E : ℝ ↦ shellEnergyDensity sys D Etot E) =
        fun E : ℝ ↦ E ^ ((1 / 2 : ℝ) - 1 / 2) * shellEnergyDensity sys D Etot E := by
      ext E
      simp
    have hnorm := integral_shellEnergyDensity sys hN hD hDN hEtot
    rw [h0, integral_rpow_mul_shellEnergyDensity sys hN hD hDN hEtot
      (by norm_num : (0 : ℝ) < 1 / 2)] at hnorm
    exact hnorm
  calc
    shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (((D * sys.N : ℝ) - 3) / 2) *
        (Emax ^ (3 / 2 + α - 1) * (Complex.betaIntegral (3 / 2 : ℝ) α).re)
      = (Emax / (D * sys.N : ℝ)) *
          (shellEnergyNormConst sys D Etot * (Etot / Emax) ^ (((D * sys.N : ℝ) - 3) / 2) *
            (Emax ^ (1 / 2 + α - 1) * (Complex.betaIntegral (1 / 2 : ℝ) α).re)) := by
        rw [hEmax_split, hrec]
        ring
    _ = Emax / (D * sys.N : ℝ) := by rw [h0_eq, mul_one]
    _ = sys.totalInternalMass / ((D * sys.N : ℝ) * sys.totalMass) * Etot := by
        dsimp only [Emax]
        rw [shellEnergyMax_def]
        ring

/-- Violation of equipartition (`NBYar.tex:338`): the average shell kinetic energy `⟨E⟩` is
strictly below the equipartition value `E_tot / (D N + 1)` if and only if
`m_tot / M < D N`. -/
theorem meanShellEnergy_lt_equipartition_iff (sys : CompositeSystem) (hN : 0 < sys.N)
    {D : ℕ} (hD : 0 < D) {Etot : ℝ} (hEtot : 0 < Etot) :
    sys.totalInternalMass / ((D * sys.N : ℝ) * sys.totalMass) * Etot <
        Etot / ((D * sys.N : ℝ) + 1) ↔
      sys.totalInternalMass / sys.M < (D * sys.N : ℝ) := by
  have hm := sys.totalInternalMass_pos hN
  have hM := sys.hM
  have htot := sys.totalMass_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < (sys.N : ℝ) := Nat.cast_pos.mpr hN
  have hDN_pos : (0 : ℝ) < (D * sys.N : ℝ) := mul_pos hD_pos hN_pos
  have hDN1_pos : (0 : ℝ) < (D * sys.N : ℝ) + 1 := by linarith
  have hden1 : 0 < (D * sys.N : ℝ) * sys.totalMass := mul_pos hDN_pos htot
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden1 hDN1_pos, div_lt_iff₀ hM]
  constructor
  · intro hlt
    have hlt' : sys.totalInternalMass * ((D * sys.N : ℝ) + 1) * Etot <
        ((D * sys.N : ℝ) * sys.totalMass) * Etot := by
      linarith [hlt, show sys.totalInternalMass * ((D * sys.N : ℝ) + 1) * Etot =
        sys.totalInternalMass * Etot * ((D * sys.N : ℝ) + 1) by ring,
        show ((D * sys.N : ℝ) * sys.totalMass) * Etot =
        Etot * ((D * sys.N : ℝ) * sys.totalMass) by ring]
    have h1 : sys.totalInternalMass * ((D * sys.N : ℝ) + 1) <
        (D * sys.N : ℝ) * sys.totalMass :=
      lt_of_mul_lt_mul_right hlt' hEtot.le
    rw [CompositeSystem.totalMass_def] at h1
    nlinarith
  · intro hlt
    have h1 : sys.totalInternalMass * ((D * sys.N : ℝ) + 1) <
        (D * sys.N : ℝ) * sys.totalMass := by
      rw [CompositeSystem.totalMass_def]
      nlinarith
    have hlt' := mul_lt_mul_of_pos_right h1 hEtot
    linarith [hlt', show sys.totalInternalMass * ((D * sys.N : ℝ) + 1) * Etot =
      sys.totalInternalMass * Etot * ((D * sys.N : ℝ) + 1) by ring,
      show ((D * sys.N : ℝ) * sys.totalMass) * Etot =
      Etot * ((D * sys.N : ℝ) * sys.totalMass) by ring]

/-- In the degenerate equal-mass one-dimensional case (`D = 1` and `m_i = M` for all `i`),
the formula `m_tot / (N (M + m_tot)) * E_tot` coincides formally with the equipartition
value `E_tot / (N + 1)` (`NBYar.tex:338`). -/
theorem meanShellEnergy_equal_mass_oneDim (sys : CompositeSystem) (hN : 0 < sys.N)
    (hm : ∀ i, sys.m i = sys.M) (Etot : ℝ) :
    sys.totalInternalMass / (((1 : ℕ) * sys.N : ℝ) * sys.totalMass) * Etot =
      Etot / ((sys.N : ℝ) + 1) := by
  have hm_eq : sys.totalInternalMass = (sys.N : ℝ) * sys.M := by
    rw [CompositeSystem.totalInternalMass_def]
    simp [hm]
  have htot_eq : sys.totalMass = ((sys.N : ℝ) + 1) * sys.M := by
    rw [CompositeSystem.totalMass_def, hm_eq]
    ring
  have hN_ne : (sys.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM_ne : sys.M ≠ 0 := sys.hM.ne'
  have hN1_ne : (sys.N : ℝ) + 1 ≠ 0 := by positivity
  rw [hm_eq, htot_eq]
  push_cast
  field_simp [hN_ne, hM_ne, hN1_ne]

end Papers.arxiv_2607_27244
