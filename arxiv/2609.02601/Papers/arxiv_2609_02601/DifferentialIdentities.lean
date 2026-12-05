/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differential identities for `log(-log|f|²)` and `(log(-log|f|²))⁻¹`

Formalization of the definitions, positivity bounds, smoothness, and classical first- and
second-order Wirtinger and Laplacian formulas in Subsection 3.1 of `arXiv:2609.02601v1`:
- `logLogU`, `logLogG`, `recipLogLogV`, `recipLogLogG`, `logLogUDeriv`, `recipLogLogVDeriv`,
  `recipLogLogVPureSecond`.
- Positivity, lower bounds (`log_log_100_pos`, `one_lt_neg_log_norm_sq`, `log_norm_sq_ne_zero`,
  `log(log 100) < u`), and `L^∞` upper bounds on `v` under `‖f z‖ < 1 / 10`.
- Eqs. (3.1)–(3.6) of Subsection 3.1.

Note: In the proof of Lemma 3.2 (Eq. (3.7)) and proof of Theorem 1.4(1) of `arXiv:2609.02601v1`,
the display for `∂_z u` and `∂_z̄ u` is printed with an extraneous minus sign; Eq. (3.1) and the
formalization here have the true sign `+f' / (f log|f|²)`. See `README.md#formalization-notes`.
-/

public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Laplacian Topology

namespace Papers.arxiv_2609_02601

section Setup

/-- Double-logarithmic profile `u(z) = log(-log|f(z)|²)`, equal to `0` on `{f = 0}` by total
convention of `Real.log`. -/
def logLogU (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log (-Real.log (‖f z‖ ^ 2))

theorem logLogU_def (f : ℂ → ℂ) (z : ℂ) :
    logLogU f z = Real.log (-Real.log (‖f z‖ ^ 2)) := by rfl

@[simp]
theorem logLogU_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) : logLogU f z = 0 := by
  simp [logLogU, hz]

/-- Classical Laplacian `g_u(z) = Δ u(z)` away from `Z(f)` and `0` on `Z(f)`. -/
def logLogG (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  if f z = 0 then 0 else Δ (logLogU f) z

theorem logLogG_def (f : ℂ → ℂ) (z : ℂ) :
    logLogG f z = if f z = 0 then 0 else Δ (logLogU f) z := by rfl

@[simp]
theorem logLogG_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) : logLogG f z = 0 := by
  simp [logLogG, hz]

@[simp]
theorem logLogG_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    logLogG f z = Δ (logLogU f) z := by
  simp [logLogG, hz]

/-- Reciprocal profile `v(z) = (log(-log|f(z)|²))⁻¹` away from `Z(f)` and `0` on `Z(f)`. -/
def recipLogLogV (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  if f z = 0 then 0 else (logLogU f z)⁻¹

theorem recipLogLogV_def (f : ℂ → ℂ) (z : ℂ) :
    recipLogLogV f z = if f z = 0 then 0 else (logLogU f z)⁻¹ := by rfl

@[simp]
theorem recipLogLogV_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) :
    recipLogLogV f z = 0 := by
  simp [recipLogLogV, hz]

@[simp]
theorem recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    recipLogLogV f z = (logLogU f z)⁻¹ := by
  simp [recipLogLogV, hz]

theorem recipLogLogV_eq_inv (f : ℂ → ℂ) (z : ℂ) : recipLogLogV f z = (logLogU f z)⁻¹ := by
  by_cases hz : f z = 0
  · simp [hz]
  · simp [hz]

/-- Classical Laplacian `g_v(z) = Δ v(z)` away from `Z(f)` and `0` on `Z(f)`. -/
def recipLogLogG (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  if f z = 0 then 0 else Δ (recipLogLogV f) z

theorem recipLogLogG_def (f : ℂ → ℂ) (z : ℂ) :
    recipLogLogG f z = if f z = 0 then 0 else Δ (recipLogLogV f) z := by rfl

@[simp]
theorem recipLogLogG_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) :
    recipLogLogG f z = 0 := by
  simp [recipLogLogG, hz]

@[simp]
theorem recipLogLogG_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    recipLogLogG f z = Δ (recipLogLogV f) z := by
  simp [recipLogLogG, hz]

/-- Candidate weak/classical `∂_z u` formula `f' / (f log|f|²)` extended by `0` on `{f = 0}`. -/
def logLogUDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if f z = 0 then 0 else deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ))

theorem logLogUDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    logLogUDeriv f z =
      if f z = 0 then 0 else deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ)) := by rfl

@[simp]
theorem logLogUDeriv_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) :
    logLogUDeriv f z = 0 := by
  simp [logLogUDeriv, hz]

@[simp]
theorem logLogUDeriv_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    logLogUDeriv f z = deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ)) := by
  simp [logLogUDeriv, hz]

/-- Candidate weak/classical `∂_z v` formula `-(f' / f) / (log|f|² u²)` extended by `0` on
`{f = 0}`. -/
def recipLogLogVDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if f z = 0 then 0 else -(logLogUDeriv f z * (recipLogLogV f z : ℂ) ^ 2)

theorem recipLogLogVDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    recipLogLogVDeriv f z =
      if f z = 0 then 0 else -(logLogUDeriv f z * (recipLogLogV f z : ℂ) ^ 2) := by rfl

@[simp]
theorem recipLogLogVDeriv_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) :
    recipLogLogVDeriv f z = 0 := by
  simp [recipLogLogVDeriv, hz]

@[simp]
theorem recipLogLogVDeriv_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    recipLogLogVDeriv f z = -(logLogUDeriv f z * (recipLogLogV f z : ℂ) ^ 2) := by
  simp [recipLogLogVDeriv, hz]

theorem recipLogLogVDeriv_eq (f : ℂ → ℂ) (z : ℂ) :
    recipLogLogVDeriv f z = -(logLogUDeriv f z * (recipLogLogV f z : ℂ) ^ 2) := by
  by_cases hz : f z = 0
  · simp [hz]
  · simp [hz]

/-- Candidate weak/classical pure second Wirtinger derivative `∂_z² v`, extended by `0` on
`{f = 0}`. -/
def recipLogLogVPureSecond (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if f z = 0 then 0 else
    -(deriv (deriv f) z / f z) / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
      (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
      (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 2) +
      2 * (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 3)

theorem recipLogLogVPureSecond_def (f : ℂ → ℂ) (z : ℂ) :
    recipLogLogVPureSecond f z =
      if f z = 0 then 0 else
        -(deriv (deriv f) z / f z) / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
          (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
          (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 2) +
          2 * (deriv f z / f z) ^ 2 /
            ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 3) := by rfl

@[simp]
theorem recipLogLogVPureSecond_of_eq_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z = 0) :
    recipLogLogVPureSecond f z = 0 := by
  simp [recipLogLogVPureSecond, hz]

@[simp]
theorem recipLogLogVPureSecond_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    recipLogLogVPureSecond f z =
      -(deriv (deriv f) z / f z) / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
        (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) * (logLogU f z : ℂ) ^ 2) +
        (deriv f z / f z) ^ 2 / ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 2) +
        2 * (deriv f z / f z) ^ 2 /
          ((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 * (logLogU f z : ℂ) ^ 3) := by
  simp [recipLogLogVPureSecond, hz]

end Setup

section BoundsAndSmoothness

theorem one_lt_log_100 : (1 : ℝ) < Real.log 100 := by
  have hexp : Real.exp 1 < 100 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, abs_one, one_pow,
      one_mul] at hb
    linarith [(abs_le.mp hb).2]
  rwa [Real.lt_log_iff_exp_lt (by norm_num)]

theorem log_log_100_pos : 0 < Real.log (Real.log 100) :=
  Real.log_pos one_lt_log_100

theorem log_norm_sq_lt_neg_log_100 {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 10) :
    Real.log (‖w‖ ^ 2) < -Real.log 100 := by
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  have hlt : ‖w‖ ^ 2 < (100 : ℝ)⁻¹ := by
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have h1 := (Real.log_lt_log_iff hpos (by norm_num : (0 : ℝ) < 100⁻¹)).mpr hlt
  rwa [Real.log_inv] at h1

theorem one_lt_neg_log_norm_sq {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 10) :
    1 < -Real.log (‖w‖ ^ 2) := by
  linarith [log_norm_sq_lt_neg_log_100 hw0 hw, one_lt_log_100]

theorem log_norm_sq_ne_zero {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 10) :
    Real.log (‖w‖ ^ 2) ≠ 0 := by
  linarith [one_lt_neg_log_norm_sq hw0 hw]

theorem log_log_100_lt_logLogU {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    Real.log (Real.log 100) < logLogU f z := by
  rw [logLogU_def]
  exact Real.log_lt_log (by linarith [one_lt_log_100])
    (by linarith [log_norm_sq_lt_neg_log_100 hfz hbd])

theorem logLogU_pos {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    0 < logLogU f z :=
  log_log_100_pos.trans (log_log_100_lt_logLogU hfz hbd)

theorem recipLogLogV_nonneg {f : ℂ → ℂ} {z : ℂ} (hbd : ‖f z‖ < 1 / 10) :
    0 ≤ recipLogLogV f z := by
  by_cases hfz : f z = 0
  · simp [hfz]
  · rw [recipLogLogV_of_ne_zero hfz]
    exact (inv_pos.mpr (logLogU_pos hfz hbd)).le

theorem recipLogLogV_le {f : ℂ → ℂ} {z : ℂ} (hbd : ‖f z‖ < 1 / 10) :
    recipLogLogV f z ≤ (Real.log (Real.log 100))⁻¹ := by
  by_cases hfz : f z = 0
  · simp [hfz, inv_nonneg.mpr log_log_100_pos.le]
  · rw [recipLogLogV_of_ne_zero hfz]
    exact inv_anti₀ log_log_100_pos (log_log_100_lt_logLogU hfz hbd).le

theorem logLogU_contDiffAt_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (logLogU f) z := by
  have hsq : ContDiffAt ℝ n (fun w ↦ ‖f w‖ ^ 2) z :=
    ((hf.contDiffAt (n := n)).restrict_scalars ℝ).norm_sq ℝ
  have hlog1 : ContDiffAt ℝ n (fun w ↦ -Real.log (‖f w‖ ^ 2)) z :=
    (hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))).neg
  have hne : -Real.log (‖f z‖ ^ 2) ≠ 0 := by linarith [one_lt_neg_log_norm_sq hfz hbd]
  exact hlog1.log hne

theorem recipLogLogV_contDiffAt_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (recipLogLogV f) z := by
  refine ((logLogU_contDiffAt_of_ne_zero hf hfz hbd).inv
    (logLogU_pos hfz hbd).ne').congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_ne hfz] with w hw
  exact recipLogLogV_of_ne_zero hw

theorem logLogU_contDiffOn_of_ne_zero {V : Set ℂ} {f : ℂ → ℂ} (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hnz : ∀ z ∈ V, f z ≠ 0) (hbd : ∀ z ∈ V, ‖f z‖ < 1 / 10)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (logLogU f) V := by
  rw [hVo.contDiffOn_iff]
  have han := hf.analyticOnNhd hVo
  exact fun z hz ↦ logLogU_contDiffAt_of_ne_zero (han z hz) (hnz z hz) (hbd z hz)

theorem recipLogLogV_contDiffOn_of_ne_zero {V : Set ℂ} {f : ℂ → ℂ} (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hnz : ∀ z ∈ V, f z ≠ 0) (hbd : ∀ z ∈ V, ‖f z‖ < 1 / 10)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (recipLogLogV f) V := by
  rw [hVo.contDiffOn_iff]
  have han := hf.analyticOnNhd hVo
  exact fun z hz ↦ recipLogLogV_contDiffAt_of_ne_zero (han z hz) (hnz z hz) (hbd z hz)

end BoundsAndSmoothness

section SmoothIdentities

private lemma conjWirtingerDeriv_star {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℝ H z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ star (H w)) z 1 =
      star (TauCeti.wirtingerDeriv H z 1) := by
  have hfd : fderiv ℝ (fun w ↦ star (H w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ H z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hH.hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.star_def, smul_eq_mul, mul_one, map_mul, map_sub,
    Complex.conj_I, map_inv₀, Complex.conj_ofNat]
  ring

private lemma differentiableAt_log_norm_sq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) : DifferentiableAt ℝ (fun w ↦ Real.log (‖f w‖ ^ 2)) z :=
  ((((hf.contDiffAt (n := 1)).restrict_scalars ℝ).norm_sq ℝ).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))).differentiableAt one_ne_zero

private lemma conjWirtingerDeriv_log_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z 1 =
      star (deriv f z) / star (f z) := by
  have hfR : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  rw [Complex.conjWirtingerDeriv_ofReal_comp_real
      (Real.differentiableAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz))) (hfR.norm_sq ℝ),
    Real.deriv_log]
  have hnorm_eq : (fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ f w * (Complex.conjCLE ∘ f) w := by
    ext w; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbar : TauCeti.conjWirtingerDeriv (Complex.conjCLE ∘ f) z 1 = starRingEnd ℂ (deriv f z) :=
    Complex.conjWirtingerDeriv_conj_holomorphic hf
  rw [hnorm_eq,
    TauCeti.conjWirtingerDeriv_fun_mul hfR (Complex.conjCLE.differentiableAt.comp z hfR),
    hf.conjWirtingerDeriv_eq_zero]
  simp only [smul_apply, smul_zero, add_zero, smul_eq_mul, Function.comp_apply,
    Complex.conjCLE_apply, hbar, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.ofReal_inv,
    ← Complex.mul_conj (f z)]
  field_simp [hfz, (map_ne_zero _).mpr hfz]

private lemma wirtingerDeriv_log_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (Real.log (‖f w‖ ^ 2) : ℂ)) z 1 = deriv f z / f z := by
  have hbar := conjWirtingerDeriv_log_norm_sq hf hfz
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply] at hbar
  simpa only [Complex.star_def, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply] using
    congrArg (starRingEnd ℂ) hbar

/-- **Equation `(eq:u-first-derivatives)`**: `∂_z u = f' / (f log|f|²)` away from `Z(f)`. -/
theorem wirtingerDeriv_logLogU_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.wirtingerDeriv (fun w ↦ (logLogU f w : ℂ)) z 1 = logLogUDeriv f z := by
  have hneg : -Real.log (‖f z‖ ^ 2) ≠ 0 := by linarith [one_lt_neg_log_norm_sq hfz hbd]
  have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (-t)) (Real.log (‖f z‖ ^ 2)) :=
    ((Real.hasDerivAt_log hneg).comp (Real.log (‖f z‖ ^ 2))
      (hasDerivAt_id _).neg).differentiableAt
  have hderiv : deriv (fun t : ℝ ↦ Real.log (-t)) (Real.log (‖f z‖ ^ 2)) =
      (Real.log (‖f z‖ ^ 2))⁻¹ := by
    have hd := ((Real.hasDerivAt_log hneg).comp (Real.log (‖f z‖ ^ 2))
      (hasDerivAt_id _).neg).deriv
    change deriv (fun t : ℝ ↦ Real.log (-t)) (Real.log (‖f z‖ ^ 2)) = _ at hd
    rw [hd]; field_simp [log_norm_sq_ne_zero hfz hbd]
  rw [show (fun w ↦ (logLogU f w : ℂ)) =
      fun w ↦ ((fun t : ℝ ↦ Real.log (-t)) (Real.log (‖f w‖ ^ 2)) : ℂ) from rfl,
    Complex.wirtingerDeriv_ofReal_comp_real hφ (differentiableAt_log_norm_sq hf hfz),
    hderiv, wirtingerDeriv_log_norm_sq hf.differentiableAt hfz, logLogUDeriv_of_ne_zero hfz]
  push_cast; ring

/-- **Equation `(eq:u-first-derivatives)`**: `∂_z̄ u = \overline{f'} / (\overline{f} log|f|²)`
away from `Z(f)`. -/
theorem conjWirtingerDeriv_logLogU_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (logLogU f w : ℂ)) z 1 = star (logLogUDeriv f z) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_logLogU_of_ne_zero hf hfz hbd,
    Complex.star_def]

private lemma wirtingerDeriv_inv_log_norm_sq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    DifferentiableAt ℝ (fun w ↦ ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ)) z ∧
      TauCeti.wirtingerDeriv (fun w ↦ ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ)) z 1 =
        -(Real.log (‖f z‖ ^ 2) : ℂ) ^ (-2 : ℤ) * (deriv f z / f z) := by
  have hLnz : Real.log (‖f z‖ ^ 2) ≠ 0 := log_norm_sq_ne_zero hfz hbd
  have hinv_diff : DifferentiableAt ℝ Inv.inv (Real.log (‖f z‖ ^ 2)) :=
    differentiableAt_inv hLnz
  have hL_diff : DifferentiableAt ℝ (fun w ↦ ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ)) z :=
    (Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_log_norm_sq hf hfz)).inv
      (Complex.ofReal_ne_zero.mpr hLnz)
  refine ⟨hL_diff, ?_⟩
  rw [show (fun w ↦ ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ)) =
      fun w ↦ ((Inv.inv (Real.log (‖f w‖ ^ 2)) : ℝ) : ℂ) from
        funext fun w ↦ (Complex.ofReal_inv (Real.log (‖f w‖ ^ 2))).symm,
    Complex.wirtingerDeriv_ofReal_comp_real hinv_diff (differentiableAt_log_norm_sq hf hfz),
    (hasDerivAt_inv hLnz).deriv, wirtingerDeriv_log_norm_sq hf.differentiableAt hfz]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hLnz]

/-- **Equation `(eq:u-pure-second-derivative)`**: pure second derivative `∂_z² u` away from
`Z(f)`. -/
theorem second_wirtingerDeriv_logLogU_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1 =
      deriv (deriv f) z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ)) -
        (deriv f z / f z) ^ 2 / (Real.log (‖f z‖ ^ 2) : ℂ) -
        (deriv f z / f z) ^ 2 / (Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 := by
  have hev : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (deriv f w / f w) • ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ) := by
    have hlt : ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 / 10 :=
      hf.continuousAt.norm.eventually (gt_mem_nhds hbd)
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hfz, hlt] with
      w hfw hwnz hwbd
    rw [wirtingerDeriv_logLogU_of_ne_zero hfw hwnz hwbd, logLogUDeriv_of_ne_zero hwnz, smul_eq_mul]
    ring
  have hq : DifferentiableAt ℂ (fun w ↦ deriv f w / f w) z :=
    hf.deriv.differentiableAt.div hf.differentiableAt hfz
  have hq_d : deriv (fun w ↦ deriv f w / f w) z =
      deriv (deriv f) z / f z - (deriv f z / f z) ^ 2 := by
    have hd := (hf.deriv.differentiableAt.hasDerivAt.div hf.differentiableAt.hasDerivAt hfz).deriv
    change deriv (fun w ↦ deriv f w / f w) z = _ at hd
    rw [hd]; field_simp [hfz]
  obtain ⟨hL_diff, hL_w⟩ := wirtingerDeriv_inv_log_norm_sq hf hfz hbd
  have hLnz : Real.log (‖f z‖ ^ 2) ≠ 0 := log_norm_sq_ne_zero hfz hbd
  rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply (hq.restrictScalars ℝ) hL_diff 1,
    hq.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv, one_smul, hq_d, hL_w]
  have hLc : (Real.log (‖f z‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLnz
  simp only [smul_eq_mul, zpow_neg, zpow_two]
  field_simp [hfz, hLc]; ring

/-- **Equation `(eq:u-pure-second-derivative)`**: conjugate pure second derivative
`∂_z̄² u = \overline{∂_z² u}` away from `Z(f)`. -/
theorem second_conjWirtingerDeriv_logLogU_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.conjWirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1 =
      star (TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1) := by
  have heq : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =
      fun w ↦ star (TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) := funext fun w ↦ by
    rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def]
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ (logLogU f y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (logLogU_contDiffAt_of_ne_zero hf hfz hbd)
  have h1d : DifferentiableAt ℝ
      (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z := by
    have hbar : DifferentiableAt ℝ
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z :=
      (hu2.conjWirtingerDeriv_apply (m := 1) le_rfl 1).differentiableAt one_ne_zero
    have heq' : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =
        fun w ↦ star (TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) :=
      funext fun w ↦ by
        rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def, starRingEnd_self_apply]
    rw [heq']; exact Complex.conjCLE.differentiableAt.comp z hbar
  rw [heq, conjWirtingerDeriv_star h1d]

/-- **Equation `(eq:u-laplacian)`**: `Δ u = -4 |f'/f|² / (log|f|²)² = -4 |∂_z u|²` away from
`Z(f)`. -/
theorem laplacian_logLogU_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    Δ (logLogU f) z = -4 * ‖logLogUDeriv f z‖ ^ 2 := by
  have hu2 : ContDiffAt ℝ 2 (logLogU f) z := logLogU_contDiffAt_of_ne_zero hf hfz hbd
  have hu2C : ContDiffAt ℝ 2 (fun w ↦ (logLogU f w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hu2
  have hev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (Complex.conjCLE ∘ fun y ↦ deriv f y / f y) w •
        ((Real.log (‖f w‖ ^ 2))⁻¹ : ℂ) := by
    have hlt : ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 / 10 :=
      hf.continuousAt.norm.eventually (gt_mem_nhds hbd)
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hfz, hlt] with
      w hfw hwnz hwbd
    rw [conjWirtingerDeriv_logLogU_of_ne_zero hfw hwnz hwbd, logLogUDeriv_of_ne_zero hwnz]
    simp only [Function.comp_apply, Complex.conjCLE_apply, smul_eq_mul]
    simp only [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal]
    ring
  have hq : DifferentiableAt ℂ (fun w ↦ deriv f w / f w) z :=
    hf.deriv.differentiableAt.div hf.differentiableAt hfz
  have hqc : DifferentiableAt ℝ (Complex.conjCLE ∘ fun w ↦ deriv f w / f w) z :=
    Complex.conjCLE.differentiableAt.comp z (hq.restrictScalars ℝ)
  obtain ⟨hL_diff, hL_w⟩ := wirtingerDeriv_inv_log_norm_sq hf hfz hbd
  have hLapC : (Δ (logLogU f) z : ℂ) = (-4 * ‖logLogUDeriv f z‖ ^ 2 : ℝ) := by
    rw [← Complex.laplacian_ofReal_comp hu2,
      ← Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hu2C,
      hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hqc hL_diff 1,
      show TauCeti.wirtingerDeriv (Complex.conjCLE ∘ fun w ↦ deriv f w / f w) z 1 = 0 from
        Complex.wirtingerDeriv_conj_holomorphic hq,
      zero_smul, add_zero, hL_w]
    simp only [Function.comp_apply, Complex.conjCLE_apply, smul_eq_mul,
      logLogUDeriv_of_ne_zero hfz]
    have hmul : starRingEnd ℂ (deriv f z / f z) * (deriv f z / f z) =
        ((‖deriv f z / f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ))‖ ^ 2 =
        ‖deriv f z / f z‖ ^ 2 / (Real.log (‖f z‖ ^ 2)) ^ 2 := by
      rw [show deriv f z / (f z * (Real.log (‖f z‖ ^ 2) : ℂ)) =
          (deriv f z / f z) / (Real.log (‖f z‖ ^ 2) : ℂ) by ring,
        norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    rw [zpow_neg, show (Real.log (‖f z‖ ^ 2) : ℂ) ^ (2 : ℤ) =
        (Real.log (‖f z‖ ^ 2) : ℂ) ^ (2 : ℕ) from zpow_ofNat _ 2,
      show 4 * ((starRingEnd ℂ (deriv f z / f z)) *
        (-((Real.log (‖f z‖ ^ 2) : ℂ) ^ 2)⁻¹ * (deriv f z / f z))) =
        (-4) * (starRingEnd ℂ (deriv f z / f z) * (deriv f z / f z)) /
          (Real.log (‖f z‖ ^ 2) : ℂ) ^ 2 by ring,
      hmul, hnorm]
    push_cast; ring
  exact Complex.ofReal_injective hLapC

theorem logLogG_eq_neg_four_mul_norm_sq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hbd : ‖f z‖ < 1 / 10) :
    logLogG f z = -4 * ‖logLogUDeriv f z‖ ^ 2 := by
  by_cases hfz : f z = 0
  · simp [hfz]
  · rw [logLogG_of_ne_zero hfz, laplacian_logLogU_of_ne_zero hf hfz hbd]

/-- **Equation `(eq:v-first-derivatives)`**: `∂_z v = -∂_z u / u²` away from `Z(f)`. -/
theorem wirtingerDeriv_recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.wirtingerDeriv (fun w ↦ (recipLogLogV f w : ℂ)) z 1 = recipLogLogVDeriv f z := by
  have hu_pos : 0 < logLogU f z := logLogU_pos hfz hbd
  have hev : (fun w ↦ (recipLogLogV f w : ℂ)) =ᶠ[𝓝 z] fun w ↦ ((logLogU f w)⁻¹ : ℝ) :=
    (hf.continuousAt.eventually_ne hfz).mono fun w hw ↦ by simp [recipLogLogV_of_ne_zero hw]
  have hu_diff : DifferentiableAt ℝ (logLogU f) z :=
    (logLogU_contDiffAt_of_ne_zero hf hfz hbd (n := 1)).differentiableAt one_ne_zero
  have hinv_diff : DifferentiableAt ℝ Inv.inv (logLogU f z) :=
    differentiableAt_inv hu_pos.ne'
  rw [hev.wirtingerDeriv_eq, Complex.wirtingerDeriv_ofReal_comp_real hinv_diff hu_diff,
    (hasDerivAt_inv hu_pos.ne').deriv, wirtingerDeriv_logLogU_of_ne_zero hf hfz hbd,
    recipLogLogVDeriv_of_ne_zero hfz, recipLogLogV_of_ne_zero hfz]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu_pos.ne']

/-- **Equation `(eq:v-first-derivatives)`**: `∂_z̄ v = -∂_z̄ u / u²` away from `Z(f)`. -/
theorem conjWirtingerDeriv_recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (recipLogLogV f w : ℂ)) z 1 =
      star (recipLogLogVDeriv f z) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply,
    wirtingerDeriv_recipLogLogV_of_ne_zero hf hfz hbd, Complex.star_def]

private lemma wirtingerDeriv_neg_recipLogLogV_sq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    DifferentiableAt ℝ (fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ)) z ∧
      TauCeti.wirtingerDeriv (fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ)) z 1 =
        -2 * (recipLogLogV f z : ℂ) * recipLogLogVDeriv f z := by
  have hv_cd : ContDiffAt ℝ 1 (recipLogLogV f) z :=
    recipLogLogV_contDiffAt_of_ne_zero hf hfz hbd
  have hv_d : DifferentiableAt ℝ (recipLogLogV f) z := hv_cd.differentiableAt one_ne_zero
  have hc_d : DifferentiableAt ℝ (fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ)) z :=
    ((Complex.ofRealCLM.differentiableAt.comp z hv_d).pow 2).neg
  refine ⟨hc_d, ?_⟩
  have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ -t ^ 2) (recipLogLogV f z) :=
    (differentiableAt_id.pow 2).neg
  have hd : deriv (fun t : ℝ ↦ -t ^ 2) (recipLogLogV f z) = -2 * recipLogLogV f z := by
    have hd0 := ((hasDerivAt_id (recipLogLogV f z)).pow 2).neg.deriv
    change deriv (fun t : ℝ ↦ -t ^ 2) _ = _ at hd0
    rw [hd0]; simp
  rw [show (fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ)) =
      fun w ↦ ((fun t : ℝ ↦ -t ^ 2) (recipLogLogV f w) : ℂ) from
        funext fun _ ↦ by simp only [Complex.ofReal_neg, Complex.ofReal_pow],
    Complex.wirtingerDeriv_ofReal_comp_real hφ hv_d, hd,
    wirtingerDeriv_recipLogLogV_of_ne_zero hf hfz hbd]
  push_cast; ring

/-- **Equation `(eq:v-pure-second-derivative)`**: pure second derivative `∂_z² v` away from
`Z(f)`. -/
theorem second_wirtingerDeriv_recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.wirtingerDeriv
        (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) z 1 =
      recipLogLogVPureSecond f z := by
  have hev : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ) •
        TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1 := by
    have hlt : ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 / 10 :=
      hf.continuousAt.norm.eventually (gt_mem_nhds hbd)
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hfz, hlt] with
      w hfw hwnz hwbd
    rw [wirtingerDeriv_recipLogLogV_of_ne_zero hfw hwnz hwbd, recipLogLogVDeriv_of_ne_zero hwnz,
      wirtingerDeriv_logLogU_of_ne_zero hfw hwnz hwbd, smul_eq_mul]
    ring
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ (logLogU f y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (logLogU_contDiffAt_of_ne_zero hf hfz hbd)
  obtain ⟨hc_d, hc_w⟩ := wirtingerDeriv_neg_recipLogLogV_sq hf hfz hbd
  have hdu_d : DifferentiableAt ℝ
      (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z := by
    have hbar : DifferentiableAt ℝ
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z :=
      (hu2.conjWirtingerDeriv_apply (m := 1) le_rfl 1).differentiableAt one_ne_zero
    have heq' : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) =
        fun w ↦ star (TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) :=
      funext fun w ↦ by
        rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def, starRingEnd_self_apply]
    rw [heq']; exact Complex.conjCLE.differentiableAt.comp z hbar
  rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hc_d hdu_d 1,
    second_wirtingerDeriv_logLogU_of_ne_zero hf hfz hbd,
    wirtingerDeriv_logLogU_of_ne_zero hf hfz hbd, hc_w,
    recipLogLogVDeriv_of_ne_zero hfz, logLogUDeriv_of_ne_zero hfz,
    recipLogLogVPureSecond_of_ne_zero hfz, recipLogLogV_of_ne_zero hfz]
  have hLnz : (Real.log (‖f z‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_norm_sq_ne_zero hfz hbd)
  have hUnz : (logLogU f z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (logLogU_pos hfz hbd).ne'
  simp only [smul_eq_mul]; push_cast; field_simp [hfz, hLnz, hUnz]; ring

/-- **Equation `(eq:v-pure-second-derivative)`**: conjugate pure second derivative
`∂_z̄² v = \overline{∂_z² v}` away from `Z(f)`. -/
theorem second_conjWirtingerDeriv_recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    TauCeti.conjWirtingerDeriv
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) z 1 =
      star (recipLogLogVPureSecond f z) := by
  have heq : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) =
      fun w ↦ star (TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) :=
    funext fun w ↦ by rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def]
  have hv2 : ContDiffAt ℝ 2 (fun y ↦ (recipLogLogV f y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (recipLogLogV_contDiffAt_of_ne_zero hf hfz hbd)
  have h1d : DifferentiableAt ℝ
      (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) z := by
    have hbar : DifferentiableAt ℝ
        (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) z :=
      (hv2.conjWirtingerDeriv_apply (m := 1) le_rfl 1).differentiableAt one_ne_zero
    have heq' : (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) =
        fun w ↦ star (TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) :=
      funext fun w ↦ by
        rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, Complex.star_def, starRingEnd_self_apply]
    rw [heq']; exact Complex.conjCLE.differentiableAt.comp z hbar
  rw [heq, conjWirtingerDeriv_star h1d, second_wirtingerDeriv_recipLogLogV_of_ne_zero hf hfz hbd]

/-- **Equation `(eq:v-laplacian)`**: `Δ v = 4 |∂_z u|² (v² + 2 v³)` away from `Z(f)`. -/
theorem laplacian_recipLogLogV_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) (hbd : ‖f z‖ < 1 / 10) :
    Δ (recipLogLogV f) z =
      4 * ‖logLogUDeriv f z‖ ^ 2 * (recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3) := by
  have hv2 : ContDiffAt ℝ 2 (recipLogLogV f) z := recipLogLogV_contDiffAt_of_ne_zero hf hfz hbd
  have hu2 : ContDiffAt ℝ 2 (logLogU f) z := logLogU_contDiffAt_of_ne_zero hf hfz hbd
  have hv2C : ContDiffAt ℝ 2 (fun w ↦ (recipLogLogV f w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hv2
  have hu2C : ContDiffAt ℝ 2 (fun w ↦ (logLogU f w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hu2
  have hev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (recipLogLogV f y : ℂ)) w 1) =ᶠ[𝓝 z]
      fun w ↦ (-(recipLogLogV f w) ^ 2 : ℂ) •
        TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1 := by
    have hlt : ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 / 10 :=
      hf.continuousAt.norm.eventually (gt_mem_nhds hbd)
    filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hfz, hlt] with
      w hfw hwnz hwbd
    rw [conjWirtingerDeriv_recipLogLogV_of_ne_zero hfw hwnz hwbd, recipLogLogVDeriv_of_ne_zero hwnz,
      conjWirtingerDeriv_logLogU_of_ne_zero hfw hwnz hwbd, smul_eq_mul]
    simp only [map_neg, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]; ring
  obtain ⟨hc_d, hc_w⟩ := wirtingerDeriv_neg_recipLogLogV_sq hf hfz hbd
  have hdub_d : DifferentiableAt ℝ
      (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z :=
    (hu2C.conjWirtingerDeriv_apply (m := 1) le_rfl 1).differentiableAt one_ne_zero
  have hLapU : 4 * TauCeti.wirtingerDeriv
      (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1 =
      ((-4 * ‖logLogUDeriv f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hu2C,
      Complex.laplacian_ofReal_comp hu2, laplacian_logLogU_of_ne_zero hf hfz hbd]
  have hLapC : (Δ (recipLogLogV f) z : ℂ) =
      (4 * ‖logLogUDeriv f z‖ ^ 2 * (recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3) : ℝ) := by
    rw [← Complex.laplacian_ofReal_comp hv2,
      ← Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hv2C,
      hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_smul_apply hc_d hdub_d 1]
    simp only [smul_eq_mul]
    rw [hc_w, conjWirtingerDeriv_logLogU_of_ne_zero hf hfz hbd, recipLogLogVDeriv_of_ne_zero hfz]
    have hmul : logLogUDeriv f z * star (logLogUDeriv f z) =
        ((‖logLogUDeriv f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have halg : 4 * (-(recipLogLogV f z : ℂ) ^ 2 * TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1 +
        -2 * (recipLogLogV f z : ℂ) * -(logLogUDeriv f z * (recipLogLogV f z : ℂ) ^ 2) *
          star (logLogUDeriv f z)) =
        8 * (recipLogLogV f z : ℂ) ^ 3 * (logLogUDeriv f z * star (logLogUDeriv f z)) -
        (recipLogLogV f z : ℂ) ^ 2 * (4 * TauCeti.wirtingerDeriv
          (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (logLogU f y : ℂ)) w 1) z 1) := by ring
    rw [halg, hmul, hLapU]
    push_cast; ring
  exact Complex.ofReal_injective hLapC

theorem recipLogLogG_eq {f : ℂ → ℂ} {z : ℂ} (hbd : ‖f z‖ < 1 / 10)
    (hf : AnalyticAt ℂ f z) :
    recipLogLogG f z =
      4 * ‖logLogUDeriv f z‖ ^ 2 * (recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3) := by
  by_cases hfz : f z = 0
  · simp [hfz]
  · rw [recipLogLogG_of_ne_zero hfz, laplacian_recipLogLogV_of_ne_zero hf hfz hbd]

end SmoothIdentities

end Papers.arxiv_2609_02601
