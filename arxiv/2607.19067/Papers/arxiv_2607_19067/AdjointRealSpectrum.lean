module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19067.Deficiency
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Infinite-Multiplicity Real Point Spectrum of the Adjoint

This module proves that for every real spectral parameter `λ ∈ ℝ`, the adjoint eigenspace
`ker(T† - λ)` of the transported minimal operator `T = D̄|_{Δ 𝓓₀}` on `L²(ℝ₊)` (and of the formal
Bender--Brody--Müller core operator on `H̃_{η₀}`) is infinite-dimensional, so that the entire real
line lies in the point spectrum of `T†` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».realForcingHarmonic`,
  `Papers.«arxiv-2607.19067».realAdjointEigenfun`,
  `Papers.«arxiv-2607.19067».integral_realForcingHarmonic_cpow`,
  `Papers.«arxiv-2607.19067».tendsto_integral_realForcingHarmonic_cpow_zero`: period-one zero-mean
  forcing harmonics `R_λ^{(m)}` with vanishing Mellin moment and resulting `L²(ℝ₊)` solutions
  `g_λ^{(m)}` of `(D - λ) g_λ^{(m)} = R_λ^{(m)}`.
* `Papers.«arxiv-2607.19067».realAdjointEigenmode`,
  `Papers.«arxiv-2607.19067».realAdjointEigenmode_mem_deficiencySubspace`,
  `Papers.«arxiv-2607.19067».linearIndependent_realAdjointEigenmode`: linearly independent
  `ℕ+`-indexed family in `ker(T† - λ)`.
* `Papers.«arxiv-2607.19067».aleph0_le_rank_adjoint_eigenspace_real`,
  `Papers.«arxiv-2607.19067».not_finiteDimensional_adjoint_eigenspace_real`,
  `Papers.«arxiv-2607.19067».realPointSpectrum_adjoint_transportedMinimalOp`,
  `Papers.«arxiv-2607.19067».realPointSpectrum_adjoint_formalBbmCoreOp`: every `λ ∈ ℝ` is an
  eigenvalue of infinite multiplicity of `T†` and of `formalBbmCoreOp†`.

## Source correspondence

* Theorem S13 (`supp.tex` `thm:S-realspec`, L372--409; `main.tex` L68, L235--237):
  `realForcingHarmonic`, `realAdjointEigenfun`, `integral_realForcingHarmonic_cpow`,
  `tendsto_integral_realForcingHarmonic_cpow_zero`, `memLp_realAdjointEigenfun`,
  `dilationDiffFun_sub_realAdjointEigenfun`, `realAdjointEigenmode`,
  `realAdjointEigenmode_mem_deficiencySubspace`, `linearIndependent_realAdjointEigenmode`,
  `not_finiteDimensional_adjoint_eigenspace_real`, `aleph0_le_rank_adjoint_eigenspace_real`,
  `real_mem_pointSpectrum_adjoint_transportedMinimalOp`,
  `realPointSpectrum_adjoint_transportedMinimalOp`,
  `not_finiteDimensional_formalBbmCoreOp_adjoint_eigenspace_real`,
  `aleph0_le_rank_formalBbmCoreOp_adjoint_eigenspace_real`,
  `real_mem_pointSpectrum_adjoint_formalBbmCoreOp`,
  `realPointSpectrum_adjoint_formalBbmCoreOp`.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace ENNReal Topology ContDiff LinearPMap

/-! ### 1. Zero-moment period-one forcing harmonics and finite-interval cancellation -/

/-- Smooth zero-mean period-one forcing harmonic
`R_λ^{(m)}(t) = e^{2π i m t} - 2^{1 - (1 + i λ)/2} e^{4π i m t}` (`λ ∈ ℝ`, `m ∈ ℕ+`). -/
def realForcingHarmonic (lam : ℝ) (m : ℕ+) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) -
    (2 : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2) *
      Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
/-- Explicit formula for `realForcingHarmonic`. -/
theorem realForcingHarmonic_def (lam : ℝ) (m : ℕ+) (t : ℝ) :
    realForcingHarmonic lam m t =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) -
        (2 : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2) *
          Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := (rfl)
/-- Pointwise evaluation of `realForcingHarmonic`. -/
@[simp] theorem realForcingHarmonic_apply (lam : ℝ) (m : ℕ+) (t : ℝ) :
    realForcingHarmonic lam m t =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) -
        (2 : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2) *
          Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := (rfl)

/-- Period-one property `R_λ^{(m)}(t + 1) = R_λ^{(m)}(t)`. -/
theorem realForcingHarmonic_add_one (lam : ℝ) (m : ℕ+) (t : ℝ) :
    realForcingHarmonic lam m (t + 1) = realForcingHarmonic lam m t := by
  have he1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) +
        ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (m : ℤ), mul_one]
  have he2 : Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
    rw [show 4 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ) =
      4 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) +
        ((2 * (m : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (2 * (m : ℤ)), mul_one]
  simp only [realForcingHarmonic_apply, he1, he2]

/-- Candidate adjoint eigenfunction profile
`g_λ^{(m)}(x) = x^{(i λ - 1)/2} (i / 2) ∫_0^x R_λ^{(m)}(t) t^{-(1 + i λ)/2} dt` on `(0, ∞)`. -/
def realAdjointEigenfun (lam : ℝ) (m : ℕ+) (x : ℝ) : ℂ :=
  if 0 < x then
    (x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2) * ∫ t in Set.Ioo 0 x,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))
  else 0
/-- Explicit formula for `realAdjointEigenfun`. -/
theorem realAdjointEigenfun_def (lam : ℝ) (m : ℕ+) (x : ℝ) : realAdjointEigenfun lam m x =
    if 0 < x then
      (x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2) * ∫ t in Set.Ioo 0 x,
        realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))
    else 0 := (rfl)
/-- Evaluation of `realAdjointEigenfun` on `(0, ∞)`. -/
theorem realAdjointEigenfun_of_pos (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    realAdjointEigenfun lam m x =
      (x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2) * ∫ t in Set.Ioo 0 x,
        realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)) := by
  simp [realAdjointEigenfun_def, hx]
/-- Evaluation of `realAdjointEigenfun` on `(-∞, 0]`. -/
theorem realAdjointEigenfun_of_nonpos (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : x ≤ 0) :
    realAdjointEigenfun lam m x = 0 := by
  simp [realAdjointEigenfun_def, not_lt.2 hx]

private theorem ofReal_cpow_pos {a : ℝ} (ha : 0 < a) (z : ℂ) :
    (a : ℂ) ^ z = Complex.exp ((Real.log a : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha.ne'), ← Complex.ofReal_log ha.le]
private theorem ofReal_cpow_add_pos {a : ℝ} (ha : 0 < a) (z₁ z₂ : ℂ) :
    (a : ℂ) ^ (z₁ + z₂) = (a : ℂ) ^ z₁ * (a : ℂ) ^ z₂ := by
  rw [ofReal_cpow_pos ha, ofReal_cpow_pos ha, ofReal_cpow_pos ha, mul_add, Complex.exp_add]
private theorem two_cpow_one_sub (z : ℂ) : (2 : ℂ) ^ (1 - z) = 2 * (2 : ℂ) ^ (-z) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ofReal_cpow_pos two_pos (1 - z),
    ofReal_cpow_pos two_pos (-z),
    show (Real.log 2 : ℂ) * (1 - z) = (Real.log 2 : ℂ) + (Real.log 2 : ℂ) * (-z) by ring,
    Complex.exp_add, Complex.ofReal_log two_pos.le,
    Complex.exp_log (by norm_num : ((2 : ℝ) : ℂ) ≠ 0)]
private theorem two_mul_ofReal_cpow {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ((2 * t : ℝ) : ℂ) ^ z = (2 : ℂ) ^ z * (t : ℂ) ^ z := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ofReal_cpow_pos (mul_pos two_pos ht) z,
    ofReal_cpow_pos two_pos z, ofReal_cpow_pos ht z, Real.log_mul two_ne_zero ht.ne',
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem continuousOn_ofReal_cpow_Ioi (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ z) (Set.Ioi (0 : ℝ)) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ Set.mem_compl_singleton_iff.2 ht.ne'
  have hlog : ContinuousOn (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * z)) (Set.Ioi (0 : ℝ)) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono hsub)).mul
        continuousOn_const)
  exact hlog.congr fun t ht ↦ ofReal_cpow_pos ht z

private theorem norm_cexp_two_pi_I_nat_mul (k : ℕ) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
    ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private theorem re_neg_half_one_add_I_mul (lam : ℝ) :
    (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)).re = -1 / 2 := by simp [add_div]; norm_num
private theorem re_half_I_mul_sub_one (lam : ℝ) :
    (((Complex.I * (lam : ℂ) - 1) / 2)).re = -1 / 2 := by simp [sub_div]; norm_num

private theorem intervalIntegrable_cexp_nat_mul_cpow (lam : ℝ) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have hcont : ContinuousOn
      (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) (Set.Ioi (0 : ℝ)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (continuousOn_ofReal_cpow_Ioi _)
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Set.Ioc 0 b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 / 2 : ℝ) > -1))
  refine hdom.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Set.Ioc 0 b)
  rw [norm_mul, norm_cexp_two_pi_I_nat_mul, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
    re_neg_half_one_add_I_mul]

/-- Exact finite-interval cancellation identity substituting `u = 2 t` on `(0, x)`:
`∫_0^x R_λ^{(m)}(t) t^{-s} dt = -∫_x^{2x} e^{2π i m u} u^{-s} du` for `s = (1 + i λ) / 2`. -/
theorem integral_realForcingHarmonic_cpow (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioo 0 x,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) =
    -∫ u in Set.Ioo x (2 * x),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)) := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let h : ℝ → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
    (u : ℂ) ^ (-s)
  have h2x : x ≤ 2 * x := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h2x]
  have hcongr : EqOn (fun t : ℝ ↦ realForcingHarmonic lam m t * (t : ℂ) ^ (-s))
      (fun t : ℝ ↦ h t - (2 : ℝ) • h (2 * t)) (Set.uIoc 0 x) := fun t ht ↦ by
    rw [Set.uIoc_of_le hx.le] at ht; dsimp only [h]
    rw [realForcingHarmonic_apply, sub_mul, two_cpow_one_sub s, two_mul_ofReal_cpow ht.1 (-s),
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (2 * (t : ℂ)) =
        4 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) by ring]
    dsimp only [s]; ring
  have hint1 : IntervalIntegrable h volume 0 x :=
    intervalIntegrable_cexp_nat_mul_cpow lam (m : ℕ) hx.le
  have hint_2t : IntervalIntegrable (fun t : ℝ ↦ (2 : ℝ) • h (2 * t)) volume 0 x := by
    have hint_double := (intervalIntegrable_cexp_nat_mul_cpow lam (2 * (m : ℕ)) hx.le).const_mul
      ((2 : ℂ) * (2 : ℂ) ^ (-s))
    refine hint_double.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hx.le] at ht; dsimp only [h]
    rw [two_mul_ofReal_cpow ht.1 (-s), Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [s]; ring
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ hcongr ht),
    intervalIntegral.integral_sub hint1 hint_2t, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (f := h) (two_ne_zero : (2 : ℝ) ≠ 0), smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, mul_zero]
  have hint_0_2x : IntervalIntegrable h volume 0 (2 * x) :=
    intervalIntegrable_cexp_nat_mul_cpow lam (m : ℕ) (by positivity)
  have hint_x_2x : IntervalIntegrable h volume x (2 * x) := hint_0_2x.mono_set (by
    rw [Set.uIcc_of_le h2x, Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc hx.le le_rfl)
  linear_combination intervalIntegral.integral_add_adjacent_intervals hint1 hint_x_2x

private theorem norm_integral_harmonic_cpow_Ioo_le (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in Set.Ioo 0 x,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))‖ ≤
      ((2 + ‖((1 : ℂ) + Complex.I * (lam : ℂ)) / 2‖) / (2 * Real.pi * (m : ℝ))) *
        x ^ (-1 / 2 : ℝ) := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let w : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
  have hw_pos : 0 < 2 * Real.pi * (m : ℝ) := by positivity
  have hw_norm : ‖w‖ = 2 * Real.pi * (m : ℝ) := by
    dsimp [w]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  have hw_exp (u : ℝ) : ‖Complex.exp (w * (u : ℂ))‖ = 1 := norm_cexp_two_pi_I_nat_mul (m : ℕ) u
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_pos.ne' (hw_norm.symm.trans (by simp [h0]))
  have hs_ne : -s ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [re_neg_half_one_add_I_mul] at this; norm_num at this
  have h2x : x ≤ 2 * x := by linarith
  rw [integral_realForcingHarmonic_cpow lam m hx, norm_neg,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h2x]
  let F : ℝ → ℂ := fun u ↦ (Complex.exp (w * (u : ℂ)) / w) * (u : ℂ) ^ (-s)
  let g₁ : ℝ → ℂ := fun u ↦ Complex.exp (w * (u : ℂ)) * (u : ℂ) ^ (-s)
  let g₂ : ℝ → ℂ := fun u ↦ (Complex.exp (w * (u : ℂ)) / w) * ((-s) * (u : ℂ) ^ (-s - 1))
  have hsub : Set.uIcc x (2 * x) ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le h2x]; exact fun _ hu ↦ lt_of_lt_of_le hx hu.1
  have hderiv : ∀ u ∈ Set.uIcc x (2 * x), HasDerivAt F (g₁ u + g₂ u) u := fun u hu ↦ by
    have hu_pos : 0 < u := hsub hu
    have hd1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (w * (y : ℂ)) / w)
        (Complex.exp (w * (u : ℂ))) u :=
      (((hasDerivAt_id u).ofReal_comp.const_mul w).cexp.div_const w).congr_deriv (by simp [hw_ne])
    exact (hd1.mul (hasDerivAt_ofReal_cpow_const hu_pos.ne' hs_ne)).congr_deriv rfl
  have hg₁ : IntervalIntegrable g₁ volume x (2 * x) :=
    (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (continuousOn_ofReal_cpow_Ioi (-s))).mono hsub).intervalIntegrable
  have hg₂ : IntervalIntegrable g₂ volume x (2 * x) :=
    ((((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).div_const w).continuousOn.mul
      (continuousOn_const.mul (continuousOn_ofReal_cpow_Ioi (-s - 1)))).mono
      hsub).intervalIntegrable
  have hibp : ∫ u in x..(2 * x), g₁ u = F (2 * x) - F x - ∫ u in x..(2 * x), g₂ u := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁.add hg₂)
    rw [intervalIntegral.integral_add hg₁ hg₂] at hftc; linear_combination hftc
  rw [hibp]
  have hF_norm : ∀ u : ℝ, x ≤ u → ‖F u‖ ≤ x ^ (-1 / 2 : ℝ) / (2 * Real.pi * (m : ℝ)) :=
      fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu; dsimp only [F]
    rw [norm_mul, norm_div, hw_exp u, hw_norm, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
      re_neg_half_one_add_I_mul, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx hu (by norm_num)) hw_pos.le
  have hg₂_int : ‖∫ u in x..(2 * x), g₂ u‖ ≤
      (‖s‖ / (2 * Real.pi * (m : ℝ))) * x ^ (-1 / 2 : ℝ) := by
    have hconst_le : ∀ u ∈ Set.uIoc x (2 * x),
        ‖g₂ u‖ ≤ (‖s‖ / (2 * Real.pi * (m : ℝ))) * x ^ (-3 / 2 : ℝ) := fun u hu ↦ by
      rw [Set.uIoc_of_le h2x] at hu; have hu_pos : 0 < u := lt_trans hx hu.1; dsimp only [g₂]
      rw [norm_mul, norm_div, hw_exp u, hw_norm, norm_mul, norm_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-s - 1).re = -3 / 2 by simp [s, add_div]; norm_num]
      calc (1 / (2 * Real.pi * (m : ℝ))) * (‖s‖ * u ^ (-3 / 2 : ℝ))
          = (‖s‖ / (2 * Real.pi * (m : ℝ))) * u ^ (-3 / 2 : ℝ) := by ring
        _ ≤ (‖s‖ / (2 * Real.pi * (m : ℝ))) * x ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hx hu.1.le (by norm_num)) (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hconst_le).trans_eq ?_
    rw [show |2 * x - x| = x by rw [show 2 * x - x = x by ring, abs_of_pos hx], mul_assoc,
      ← Real.rpow_add_one hx.ne', show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hF_norm (2 * x) h2x) (hF_norm x le_rfl)) hg₂_int).trans_eq ?_
  ring

/-- Vanishing improper Mellin moment `lim_{R → ∞} ∫_0^R R_λ^{(m)}(t) t^{-(1 + i λ)/2} dt = 0`. -/
theorem tendsto_integral_realForcingHarmonic_cpow_zero (lam : ℝ) (m : ℕ+) :
    Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioo 0 R,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)))
      atTop (𝓝 0) := by
  let C : ℝ := (2 + ‖((1 : ℂ) + Complex.I * (lam : ℂ)) / 2‖) / (2 * Real.pi * (m : ℝ))
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ C * R ^ (-(1 / 2 : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simpa only [neg_div] using norm_integral_harmonic_cpow_Ioo_le lam m hR
  · simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C

/-! ### 2. Smoothness, differential equation, and `L²(ℝ₊)` integrability -/

private theorem integral_Ioo_eq_add_intervalIntegral (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioo 0 x,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) =
    (∫ t in (0 : ℝ)..1,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) +
    ∫ t in (1 : ℝ)..x,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)) := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let f : ℝ → ℂ := fun t ↦ realForcingHarmonic lam m t * (t : ℂ) ^ (-s)
  have hf_int : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b := fun b hb ↦ by
    have h1 := intervalIntegrable_cexp_nat_mul_cpow lam (m : ℕ) hb
    have h2 := (intervalIntegrable_cexp_nat_mul_cpow lam (2 * (m : ℕ)) hb).const_mul
      ((2 : ℂ) ^ (1 - s))
    refine (h1.sub h2).congr fun t _ ↦ ?_
    dsimp only [f]; rw [realForcingHarmonic_apply, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [s]; ring
  have hint_0_max := hf_int (max x 1) (by positivity)
  have hint_0_1 := hf_int 1 zero_le_one
  have hint_1_x : IntervalIntegrable f volume 1 x := hint_0_max.mono_set (by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ max x 1)]
    exact Set.Icc_subset_Icc (le_min zero_le_one hx.le)
      (max_le (le_max_right x 1) (le_max_left x 1)))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le]
  exact (intervalIntegral.integral_add_adjacent_intervals hint_0_1 hint_1_x).symm

private theorem hasDerivAt_integral_forcing_cpow (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in Set.Ioo 0 y,
      realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)))
      (realForcingHarmonic lam m x *
        (x : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) x := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let f : ℝ → ℂ := fun t ↦ realForcingHarmonic lam m t * (t : ℂ) ^ (-s)
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) :=
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).continuousOn).mul
      (continuousOn_ofReal_cpow_Ioi (-s))
  have hint_1x : IntervalIntegrable f volume 1 x :=
    (hf_cont.mono fun t (ht : t ∈ Set.uIcc 1 x) ↦
      lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    _root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hf_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioi) (isOpen_Ioi.mem_nhds hx)
  exact ((intervalIntegral.integral_hasDerivAt_right hint_1x hmeas
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hx))).const_add
      (∫ t in (0 : ℝ)..1, f t)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦
      integral_Ioo_eq_add_intervalIntegral lam m hy)

/-- Pointwise derivative of `realAdjointEigenfun lam m` on `(0, ∞)`. -/
theorem hasDerivAt_realAdjointEigenfun (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realAdjointEigenfun lam m)
      ((((Complex.I * (lam : ℂ) - 1) / 2) *
          (x : ℂ) ^ (((Complex.I * (lam : ℂ) - 1) / 2) - 1) * (Complex.I / 2)) *
        (∫ t in Set.Ioo 0 x,
          realForcingHarmonic lam m t * (t : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2))) +
      ((x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2)) *
        (realForcingHarmonic lam m x *
          (x : ℂ) ^ (-(((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)))) x := by
  let p : ℂ := (Complex.I * (lam : ℂ) - 1) / 2
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [re_half_I_mul_sub_one] at this; norm_num at this
  have hd_pre : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ p * (Complex.I / 2))
      (p * (x : ℂ) ^ (p - 1) * (Complex.I / 2)) x :=
    (hasDerivAt_ofReal_cpow_const hx.ne' hp_ne).mul_const (Complex.I / 2)
  refine (hd_pre.mul (hasDerivAt_integral_forcing_cpow lam m hx)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact realAdjointEigenfun_of_pos lam m hy

/-- `realAdjointEigenfun lam m` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_realAdjointEigenfun (lam : ℝ) (m : ℕ+) :
    ContDiffOn ℝ 1 (realAdjointEigenfun lam m) (Set.Ioi (0 : ℝ)) := by
  change ContDiffOn ℝ ((0 : ℕ) + 1) (realAdjointEigenfun lam m) (Set.Ioi (0 : ℝ))
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))]
  refine ⟨fun x hx ↦ (hasDerivAt_realAdjointEigenfun lam m hx).differentiableAt
    |>.differentiableWithinAt, by simp, ?_⟩
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let p : ℂ := (Complex.I * (lam : ℂ) - 1) / 2
  let f : ℝ → ℂ := fun t ↦ realForcingHarmonic lam m t * (t : ℂ) ^ (-s)
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) :=
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).continuousOn).mul
      (continuousOn_ofReal_cpow_Ioi (-s))
  have hint_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in Set.Ioo 0 x, f t) (Set.Ioi (0 : ℝ)) :=
    fun x hx ↦ (hasDerivAt_integral_forcing_cpow lam m hx).continuousAt.continuousWithinAt
  have hd_cont : ContinuousOn (fun x : ℝ ↦
      (p * (x : ℂ) ^ (p - 1) * (Complex.I / 2)) * (∫ t in Set.Ioo 0 x, f t) +
      ((x : ℂ) ^ p * (Complex.I / 2)) * f x) (Set.Ioi (0 : ℝ)) :=
    (((continuousOn_const.mul (continuousOn_ofReal_cpow_Ioi (p - 1))).mul continuousOn_const).mul
      hint_cont).add (((continuousOn_ofReal_cpow_Ioi p).mul continuousOn_const).mul hf_cont)
  refine (contDiffOn_zero.2 hd_cont).congr fun x hx ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hx, (hasDerivAt_realAdjointEigenfun lam m hx).deriv]

/-- Differential equation `(D - λ) g_λ^{(m)}(x) = R_λ^{(m)}(x)` on `(0, ∞)`. -/
theorem dilationDiffFun_sub_realAdjointEigenfun (lam : ℝ) (m : ℕ+) {x : ℝ} (hx : 0 < x) :
    dilationDiffFun (realAdjointEigenfun lam m) x - (lam : ℂ) * realAdjointEigenfun lam m x =
      realForcingHarmonic lam m x := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  let p : ℂ := (Complex.I * (lam : ℂ) - 1) / 2
  have hxp1 : (x : ℂ) * (x : ℂ) ^ (p - 1) = (x : ℂ) ^ p := by
    rw [show (x : ℂ) ^ p = (x : ℂ) ^ ((1 : ℂ) + (p - 1)) by congr 1; ring,
      ofReal_cpow_add_pos hx, Complex.cpow_one]
  have hxps : (x : ℂ) * ((x : ℂ) ^ p * (x : ℂ) ^ (-s)) = 1 := by
    rw [← ofReal_cpow_add_pos hx p (-s), ← Complex.cpow_zero (x : ℂ),
      show (0 : ℂ) = (1 : ℂ) + (p + -s) by dsimp [p, s]; ring,
      ofReal_cpow_add_pos hx 1 (p + -s), Complex.cpow_one]
  rw [dilationDiffFun_apply, (hasDerivAt_realAdjointEigenfun lam m hx).deriv,
    realAdjointEigenfun_of_pos lam m hx]
  generalize ∫ t in Set.Ioo 0 x, realForcingHarmonic lam m t * (t : ℂ) ^ (-s) = J
  calc -Complex.I * (2 * (x : ℂ) * (((p * (x : ℂ) ^ (p - 1) * (Complex.I / 2)) * J +
          ((x : ℂ) ^ p * (Complex.I / 2)) * (realForcingHarmonic lam m x * (x : ℂ) ^ (-s)))) +
          (x : ℂ) ^ p * (Complex.I / 2) * J) -
        (lam : ℂ) * ((x : ℂ) ^ p * (Complex.I / 2) * J)
      = -Complex.I * ((2 * p * ((x : ℂ) * (x : ℂ) ^ (p - 1)) + (x : ℂ) ^ p) *
          (Complex.I / 2) * J + Complex.I * ((x : ℂ) * ((x : ℂ) ^ p * (x : ℂ) ^ (-s))) *
          realForcingHarmonic lam m x) -
        (lam : ℂ) * ((x : ℂ) ^ p * (Complex.I / 2) * J) := by ring
    _ = realForcingHarmonic lam m x := by
        rw [hxp1, hxps]; dsimp [p]; ring_nf; simp [pow_three, Complex.I_sq]; ring

/-- `realAdjointEigenfun lam m` belongs to `L²(ℝ₊)`. -/
theorem memLp_realAdjointEigenfun (lam : ℝ) (m : ℕ+) :
    MemLp (realAdjointEigenfun lam m) 2 halfLineMeasure := by
  let s : ℂ := ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2
  have hcont := (contDiffOn_realAdjointEigenfun lam m).continuousOn
  have hmeas : AEStronglyMeasurable (realAdjointEigenfun lam m) halfLineMeasure :=
    halfLineMeasure_def ▸ hcont.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas, halfLineMeasure_def,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 + Real.sqrt 2) ^ 2) (hs := by simp)).mono'
      (((continuous_norm.comp_continuousOn
        (hcont.mono Set.Ioc_subset_Ioi_self)).pow 2).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (sq_nonneg _), realAdjointEigenfun_of_pos lam m hx.1]
    have h2s : ‖(2 : ℂ) ^ (1 - s)‖ = Real.sqrt 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos two_pos,
        show (1 - s).re = 1 / 2 by simp [s, add_div]; norm_num, Real.sqrt_eq_rpow]
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ (1 + Real.sqrt 2) * t ^ (-1 / 2 : ℝ))
        volume 0 x :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 / 2 : ℝ) > -1)).const_mul _
    have hJ : ‖∫ t in Set.Ioo 0 x, realForcingHarmonic lam m t * (t : ℂ) ^ (-s)‖ ≤
        2 * (1 + Real.sqrt 2) * x ^ (1 / 2 : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1.le]
      refine (intervalIntegral.norm_integral_le_of_norm_le hx.1.le ?_ hint_rpow).trans_eq ?_
      · filter_upwards with t (ht : t ∈ Set.Ioc 0 x)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, re_neg_half_one_add_I_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1.le _)
        rw [realForcingHarmonic_apply]
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_mul, h2s, norm_cexp_two_pi_I_nat_mul (m : ℕ) t,
            show 4 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℕ) : ℕ) : ℂ) * (t : ℂ) by
              push_cast; ring,
            norm_cexp_two_pi_I_nat_mul, mul_one])
      · rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
          Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) + 1 ≠ 0)]
        norm_num; ring
    have hgx : ‖(x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2) *
        ∫ t in Set.Ioo 0 x, realForcingHarmonic lam m t * (t : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt 2 := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, re_half_I_mul_sub_one,
        norm_div, Complex.norm_I, Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left hJ
        (mul_nonneg (Real.rpow_nonneg hx.1.le _) (by norm_num))).trans_eq ?_
      calc x ^ (-1 / 2 : ℝ) * (1 / 2) * (2 * (1 + Real.sqrt 2) * x ^ (1 / 2 : ℝ))
          = (1 + Real.sqrt 2) * (x ^ (-1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
        _ = 1 + Real.sqrt 2 := by
          rw [← Real.rpow_add hx.1, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero,
            mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hgx 2
  · let K : ℝ := (1 / 2) * ((2 + ‖s‖) / (2 * Real.pi * (m : ℝ)))
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (K ^ 2)).mono' (((continuous_norm.comp_continuousOn
        (hcont.mono (Set.Ioi_subset_Ioi zero_le_one))).pow 2).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_of_nonneg (sq_nonneg _), realAdjointEigenfun_of_pos lam m hx0]
    have hgx : ‖(x : ℂ) ^ ((Complex.I * (lam : ℂ) - 1) / 2) * (Complex.I / 2) *
        ∫ t in Set.Ioo 0 x, realForcingHarmonic lam m t * (t : ℂ) ^ (-s)‖ ≤ K * x⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, re_half_I_mul_sub_one,
        norm_div, Complex.norm_I, Complex.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left (norm_integral_harmonic_cpow_Ioo_le lam m hx0)
        (mul_nonneg (Real.rpow_nonneg hx0.le _) (by norm_num))).trans_eq ?_
      dsimp only [K, s]
      calc x ^ (-1 / 2 : ℝ) * (1 / 2) *
            ((2 + ‖((1 : ℂ) + Complex.I * (lam : ℂ)) / 2‖) / (2 * Real.pi * (m : ℝ)) *
              x ^ (-1 / 2 : ℝ))
          = (1 / 2) * ((2 + ‖((1 : ℂ) + Complex.I * (lam : ℂ)) / 2‖) /
              (2 * Real.pi * (m : ℝ))) * (x ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) := by ring
        _ = (1 / 2) * ((2 + ‖((1 : ℂ) + Complex.I * (lam : ℂ)) / 2‖) /
              (2 * Real.pi * (m : ℝ))) * x⁻¹ := by
          rw [← Real.rpow_add hx0, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num,
            Real.rpow_neg_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) hgx 2).trans_eq
      (by rw [mul_pow, Real.rpow_neg hx0.le, Real.rpow_two, inv_pow])

/-! ### 3. Linearly independent adjoint eigenmodes and real point spectrum `ℝ` -/

/-- `L²(ℝ₊)` class of the real-eigenvalue adjoint mode `g_λ^{(m)}`. -/
def realAdjointEigenmode (lam : ℝ) (m : ℕ+) : HalfLineL2 :=
  (memLp_realAdjointEigenfun lam m).toLp (realAdjointEigenfun lam m)
/-- Explicit formula for `realAdjointEigenmode`. -/
theorem realAdjointEigenmode_def (lam : ℝ) (m : ℕ+) : realAdjointEigenmode lam m =
    (memLp_realAdjointEigenfun lam m).toLp (realAdjointEigenfun lam m) := (rfl)
/-- Every `realAdjointEigenmode lam m` lies in `ker(T† - λ)`. -/
theorem realAdjointEigenmode_mem_deficiencySubspace (lam : ℝ) (m : ℕ+) :
    realAdjointEigenmode lam m ∈ transportedMinimalOp.deficiencySubspace (lam : ℂ) := by
  rw [realAdjointEigenmode_def]
  refine mem_deficiencySubspace_of_contDiffOn_period_one (contDiffOn_realAdjointEigenfun lam m)
    (memLp_realAdjointEigenfun lam m) fun x hx ↦ ?_
  rw [dilationDiffFun_sub_realAdjointEigenfun lam m (by linarith : 0 < x + 1),
    dilationDiffFun_sub_realAdjointEigenfun lam m hx, realForcingHarmonic_add_one]

private theorem eqOn_zero_of_sum_realAdjointEigenmode {lam : ℝ} {F : Finset ℕ+} {c : ℕ+ → ℂ}
    (hsum : ∑ m ∈ F, c m • realAdjointEigenmode lam m = 0) :
    EqOn (fun x : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m x) 0 (Set.Ioi (0 : ℝ)) := by
  have hae : (∑ m ∈ F, c m • realAdjointEigenmode lam m : HalfLineL2) =ᵐ[halfLineMeasure]
      fun x : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m x := by
    clear hsum; classical
    induction F using Finset.induction_on with
    | empty =>
      exact (Lp.coeFn_zero ℂ 2 halfLineMeasure).trans (Eventually.of_forall fun _ ↦ by simp)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • realAdjointEigenmode lam a)
        (∑ m ∈ s, c m • realAdjointEigenmode lam m), Lp.coeFn_smul (c a)
        (realAdjointEigenmode lam a), MemLp.coeFn_toLp (memLp_realAdjointEigenfun lam a),
        ih] with x hadd hsm hto hs
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, realAdjointEigenmode_def, hto, hs,
        Finset.sum_insert ha, smul_eq_mul]
  have hae0 : (fun x : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m x) =ᵐ[volume.restrict
      (Set.Ioi (0 : ℝ))] 0 := by
    rw [← halfLineMeasure_def]
    exact hae.symm.trans (hsum ▸ Lp.coeFn_zero ℂ 2 halfLineMeasure)
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m x)
      (Set.Ioi (0 : ℝ)) := by
    clear hsum hae hae0; classical
    induction F using Finset.induction_on with
    | empty =>
      rw [show (fun x : ℝ ↦ ∑ m ∈ (∅ : Finset ℕ+), c m * realAdjointEigenfun lam m x) =
        fun _ ↦ 0 by ext; simp]; exact continuousOn_const
    | @insert a s ha ih =>
      rw [show (fun x : ℝ ↦ ∑ m ∈ insert a s, c m * realAdjointEigenfun lam m x) =
        fun x ↦ c a * realAdjointEigenfun lam a x +
          ∑ m ∈ s, c m * realAdjointEigenfun lam m x by ext x; exact Finset.sum_insert ha]
      exact (continuousOn_const.mul (contDiffOn_realAdjointEigenfun lam a).continuousOn).add ih
  exact Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioi hcont continuousOn_const

private theorem continuous_finset_sum_pnat (s : Finset ℕ+) (g : ℕ+ → ℝ → ℂ)
    (hg : ∀ m ∈ s, Continuous (g m)) : Continuous (fun x : ℝ ↦ ∑ m ∈ s, g m x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : ℝ ↦ ∑ m ∈ (∅ : Finset ℕ+), g m x) = fun _ ↦ 0 by ext; simp]
    exact continuous_const
  | @insert a t ha ih =>
    rw [show (fun x : ℝ ↦ ∑ m ∈ insert a t, g m x) =
      fun x ↦ g a x + ∑ m ∈ t, g m x by ext x; exact Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm))

private theorem intervalIntegral_zero_one_sum_pnat (F : Finset ℕ+) (g : ℕ+ → ℝ → ℂ)
    (hg : ∀ m ∈ F, Continuous (g m)) :
    (∫ x in (0 : ℝ)..1, ∑ m ∈ F, g m x) = ∑ m ∈ F, ∫ x in (0 : ℝ)..1, g m x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hgs := continuous_finset_sum_pnat s g fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add ((hg a (Finset.mem_insert_self a s)).intervalIntegrable 0 1)
      (hgs.intervalIntegrable 0 1), ih fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)]

/-- Linear independence of `(realAdjointEigenmode lam m)_{m ∈ ℕ+}` in `L²(ℝ₊)`. -/
theorem linearIndependent_realAdjointEigenmode (lam : ℝ) :
    LinearIndependent ℂ (realAdjointEigenmode lam) := by
  classical
  rw [linearIndependent_iff']; intro F c hsum m₀ hm₀
  have heq := eqOn_zero_of_sum_realAdjointEigenmode hsum
  have hforc : ∀ x > (0 : ℝ), ∑ m ∈ F, c m * realForcingHarmonic lam m x = 0 := fun x hx ↦ by
    have hd_sum : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m y)
        (∑ m ∈ F, c m * deriv (realAdjointEigenfun lam m) x) x :=
      HasDerivAt.fun_sum fun m _ ↦ by
        have hd := hasDerivAt_realAdjointEigenfun lam m hx
        exact (hd.congr_deriv hd.deriv.symm).const_mul (c m)
    have hd_zero : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ F, c m * realAdjointEigenfun lam m y) 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦ heq hy)
    have hd_eq : ∑ m ∈ F, c m * deriv (realAdjointEigenfun lam m) x = 0 := hd_sum.unique hd_zero
    have hg_eq : ∑ m ∈ F, c m * realAdjointEigenfun lam m x = 0 := heq hx
    calc ∑ m ∈ F, c m * realForcingHarmonic lam m x
        = ∑ m ∈ F, c m * (dilationDiffFun (realAdjointEigenfun lam m) x -
            (lam : ℂ) * realAdjointEigenfun lam m x) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [dilationDiffFun_sub_realAdjointEigenfun lam m hx]
      _ = -Complex.I * (2 * (x : ℂ) * (∑ m ∈ F, c m * deriv (realAdjointEigenfun lam m) x) +
            ∑ m ∈ F, c m * realAdjointEigenfun lam m x) -
          (lam : ℂ) * ∑ m ∈ F, c m * realAdjointEigenfun lam m x := by
          simp only [dilationDiffFun_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hd_eq, hg_eq]; simp
  by_contra hc_ne
  let S : Finset ℕ+ := F.filter fun m ↦ c m ≠ 0
  have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨hm₀, hc_ne⟩⟩
  let M : ℕ+ := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hM_F : M ∈ F := (Finset.mem_filter.1 hM_mem).1
  have hcM_ne : c M ≠ 0 := (Finset.mem_filter.1 hM_mem).2
  let α : ℂ := (2 : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2)
  have hα_ne : α ≠ 0 := by
    dsimp [α]; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ofReal_cpow_pos two_pos]
    exact Complex.exp_ne_zero _
  let E : ℤ → ℝ → ℂ := fun k x ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  have hE_cont (k : ℤ) : Continuous (E k) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hint0 : (∫ x in (0 : ℝ)..1,
      (∑ m ∈ F, c m * realForcingHarmonic lam m x) * E (-2 * (M : ℤ)) x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hforc x hx.1, zero_mul]
  let gTerm : ℕ+ → ℝ → ℂ := fun m x ↦
    c m * E ((m : ℤ) - 2 * (M : ℤ)) x - c m * α * E (2 * (m : ℤ) - 2 * (M : ℤ)) x
  have hfun_eq : (fun x : ℝ ↦
      (∑ m ∈ F, c m * realForcingHarmonic lam m x) * E (-2 * (M : ℤ)) x) =
      fun x : ℝ ↦ ∑ m ∈ F, gTerm m x := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [realForcingHarmonic_apply]; dsimp only [gTerm, E, α]
    have e1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((-2 * (M : ℤ) : ℤ)) : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - 2 * (M : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (4 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((-2 * (M : ℤ) : ℤ)) : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((2 * (m : ℤ) - 2 * (M : ℤ) : ℤ)) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination c m * e1 -
      c m * (2 : ℂ) ^ (1 - ((1 : ℂ) + Complex.I * (lam : ℂ)) / 2) * e2
  rw [hfun_eq, intervalIntegral_zero_one_sum_pnat F gTerm (fun m _ ↦
    Continuous.sub ((hE_cont _).const_mul (c m)) ((hE_cont _).const_mul (c m * α)))] at hint0
  have hterm : ∀ m ∈ F, (∫ x in (0 : ℝ)..1, gTerm m x) =
      if m = M then -(c M * α) else 0 := fun m hm ↦ by
    dsimp only [gTerm]
    rw [intervalIntegral.integral_sub
      (((hE_cont _).const_mul (c m)).intervalIntegrable 0 1)
      (((hE_cont _).const_mul (c m * α)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [E]
    rw [integral_zero_one_exp_two_pi_I_int_mul ((m : ℤ) - 2 * (M : ℤ)),
      integral_zero_one_exp_two_pi_I_int_mul (2 * (m : ℤ) - 2 * (M : ℤ))]
    by_cases hcm : c m = 0
    · have hmM : m ≠ M := fun h ↦ hcM_ne (h ▸ hcm)
      simp [hcm, hmM]
    · have hm_le : (m : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast Finset.le_max' S m (Finset.mem_filter.2 ⟨hm, hcm⟩)
      have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.2
      have hne1 : (m : ℤ) - 2 * (M : ℤ) ≠ 0 := by omega
      by_cases hmM : m = M
      · subst hmM; simp [hne1]
      · have hne2 : 2 * (m : ℤ) - 2 * (M : ℤ) ≠ 0 := by
          have : (m : ℤ) ≠ (M : ℤ) := by exact_mod_cast hmM
          omega
        simp [hmM, hne1, hne2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F M] at hint0
  simp only [hM_F, ↓reduceIte, neg_eq_zero, mul_eq_zero] at hint0
  exact hint0.elim hcM_ne hα_ne

private theorem linearIndependent_submodule_pnat {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) {f : ℕ+ → M} (hf : LinearIndependent ℂ f) (hmem : ∀ m, f m ∈ S) :
    LinearIndependent ℂ (fun m ↦ (⟨f m, hmem m⟩ : S)) := by
  rw [linearIndependent_iff'] at hf ⊢; intro s c hc m hm
  exact hf s c (by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
      congrArg Subtype.val hc) m hm

/-- For every `λ ∈ ℝ`, `ker(T† - λ)` has dimension at least `ℵ₀`. -/
theorem aleph0_le_rank_adjoint_eigenspace_real (lam : ℝ) :
    Cardinal.aleph0 ≤ Module.rank ℂ (transportedMinimalOp.deficiencySubspace (lam : ℂ)) :=
  (linearIndependent_submodule_pnat (transportedMinimalOp.deficiencySubspace (lam : ℂ))
    (linearIndependent_realAdjointEigenmode lam)
    (realAdjointEigenmode_mem_deficiencySubspace lam)).aleph0_le_rank
/-- For every `λ ∈ ℝ`, the adjoint eigenspace `ker(T† - λ)` is infinite-dimensional. -/
theorem not_finiteDimensional_adjoint_eigenspace_real (lam : ℝ) :
    ¬ FiniteDimensional ℂ (transportedMinimalOp.deficiencySubspace (lam : ℂ)) := fun _ ↦
  not_lt_of_ge (aleph0_le_rank_adjoint_eigenspace_real lam)
    (Module.rank_lt_aleph0 ℂ (transportedMinimalOp.deficiencySubspace (lam : ℂ)))
/-- Every `λ ∈ ℝ` belongs to the point spectrum of `transportedMinimalOp†`. -/
theorem real_mem_pointSpectrum_adjoint_transportedMinimalOp (lam : ℝ) :
    (lam : ℂ) ∈ transportedMinimalOp†.pointSpectrum := by
  obtain ⟨hu, hAu⟩ := (LinearPMap.mem_deficiencySubspace_iff transportedMinimalOp (lam : ℂ)
    (realAdjointEigenmode lam 1)).1 (realAdjointEigenmode_mem_deficiencySubspace lam 1)
  exact LinearPMap.mem_pointSpectrum_iff.2 ⟨⟨realAdjointEigenmode lam 1, hu⟩,
    (linearIndependent_realAdjointEigenmode lam).ne_zero 1, hAu⟩
/-- The real point spectrum of `transportedMinimalOp†` is all of `ℝ`. -/
theorem realPointSpectrum_adjoint_transportedMinimalOp :
    transportedMinimalOp†.realPointSpectrum = Set.univ :=
  Set.eq_univ_of_forall fun lam ↦ LinearPMap.mem_realPointSpectrum_iff.2
    (real_mem_pointSpectrum_adjoint_transportedMinimalOp lam)

/-- For every `λ ∈ ℝ`, `ker(formalBbmCoreOp† - λ)` on `H̃_{η₀}` has dimension at least `ℵ₀`. -/
theorem aleph0_le_rank_formalBbmCoreOp_adjoint_eigenspace_real (lam : ℝ) :
    Cardinal.aleph0 ≤ Module.rank ℂ (formalBbmCoreOp.deficiencySubspace (lam : ℂ)) := by
  rw [← (formalBbmCoreOpDeficiencyEquiv (lam : ℂ)).rank_eq]
  exact aleph0_le_rank_adjoint_eigenspace_real lam
/-- For every `λ ∈ ℝ`, `ker(formalBbmCoreOp† - λ)` on `H̃_{η₀}` is infinite-dimensional. -/
theorem not_finiteDimensional_formalBbmCoreOp_adjoint_eigenspace_real (lam : ℝ) :
    ¬ FiniteDimensional ℂ (formalBbmCoreOp.deficiencySubspace (lam : ℂ)) := fun _ ↦
  not_lt_of_ge (aleph0_le_rank_formalBbmCoreOp_adjoint_eigenspace_real lam)
    (Module.rank_lt_aleph0 ℂ (formalBbmCoreOp.deficiencySubspace (lam : ℂ)))
/-- Every `λ ∈ ℝ` belongs to the point spectrum of `formalBbmCoreOp†` on `H̃_{η₀}`. -/
theorem real_mem_pointSpectrum_adjoint_formalBbmCoreOp (lam : ℝ) :
    (lam : ℂ) ∈ formalBbmCoreOp†.pointSpectrum := by
  let v₀ : transportedMinimalOp.deficiencySubspace (lam : ℂ) :=
    ⟨realAdjointEigenmode lam 1, realAdjointEigenmode_mem_deficiencySubspace lam 1⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ (linearIndependent_realAdjointEigenmode lam).ne_zero 1
    (congrArg Subtype.val h0)
  let w₀ := formalBbmCoreOpDeficiencyEquiv (lam : ℂ) v₀
  have hw₀_ne : (w₀ : BbmCompletion) ≠ 0 :=
    Subtype.coe_ne_coe.2 ((formalBbmCoreOpDeficiencyEquiv (lam : ℂ)).map_ne_zero_iff.2 hv₀_ne)
  obtain ⟨hw, hAw⟩ := (LinearPMap.mem_deficiencySubspace_iff formalBbmCoreOp (lam : ℂ)
    (w₀ : BbmCompletion)).1 w₀.2
  exact LinearPMap.mem_pointSpectrum_iff.2 ⟨⟨(w₀ : BbmCompletion), hw⟩, hw₀_ne, hAw⟩
/-- The real point spectrum of `formalBbmCoreOp†` on `H̃_{η₀}` is all of `ℝ`. -/
theorem realPointSpectrum_adjoint_formalBbmCoreOp :
    formalBbmCoreOp†.realPointSpectrum = Set.univ :=
  Set.eq_univ_of_forall fun lam ↦ LinearPMap.mem_realPointSpectrum_iff.2
    (real_mem_pointSpectrum_adjoint_formalBbmCoreOp lam)

end Papers.arxiv_2607_19067
