/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34248.Defs
public import Papers.arxiv_2609_34248.BKTFlow
public import PaperLib.Algebra.QuantumGroup.SixVertex
public import Mathlib.Analysis.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# Periodic Real-Time Dynamics, Doubled All-Orders Period, and Erratum 2 Repair

Formalizes Section 4 of `RGcycle.tex` (`arXiv:2609.34248v1`),
together with the standard-Lean-axioms refutation and sharp repairs of Erratum 2 (the
principal-branch `arccos` sign discrepancy in  and negative-half-cycle reversal
of $|g_\parallel| < |g_\perp|$), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* , : `cyclicRGTime`, `xxzRMatrix_wickRotation`,
  `xxzRMatrix_cyclic_wickRotation`, `xxzTrigRMatrix_cyclic_periodic`, `xxzTrigRMatrix_real_ybe`.
* , , ,
  : `weakCyclicParallel_eq_oneLoopCyclicCot`, `weakCyclic_rgInvariant`,
  `weakCyclic_regime`, `weakCyclic_hasDerivAt`, `weakCyclic_shift_pi`,
  `weakPhysicalPeriod_minimal`, `weakPhysicalPeriod_map_rg`, `weakCyclicPerp_tendsto_atTop`.
* , ,
  , ,
  : `exactDenom`, `exact_satisfiesCrossingRel`,
  `exact_half_period_shift`, `exact_half_period_distinct`, `exactPhysicalPeriod_minimal`,
  `exactPhysicalPeriod_map_rg`.
* `RGcycle.tex:611-619, 665` (Erratum 2): `exact_arccos_spectralRel_false`,
  `exact_arccos_regime_ineq_false`, `cyclic_standing_nonvacuous`,
  `sin_sq_exactParallel_lt_sin_sq_exactPerp`, `exactBranchCos`, `exactBranchSin`,
  `exactBranchPoint`, `exactParallelPhase`, `exactBranch_satisfiesSpectralRel`,
  `exactParallelPhase_weak_limit`, `exactPerp_weak_limit`.
* Regime comparison: `crossingRel_real_sin_sq_perp_lt_par`, `crossingRel_imag_sin_sq_par_lt_perp`,
  `xxzRMatrix_anisotropy_real_vs_trig`, `afPar_not_periodic_on_Ioi`, `wcPar_not_periodic_on_Iio`.
-/

public section

namespace Papers.arxiv_2609_34248

open Filter Topology

private lemma abs_eq_one_of_sq_eq_one {x : ℝ} (h : x ^ 2 = 1) : |x| = 1 := by
  rcases sq_eq_one_iff.mp h with rfl | rfl <;> norm_num

private lemma sin_pi_div_two_add (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 :=
  fun h ↦ hx (Real.sinh_injective (h.trans Real.sinh_zero.symm))

private lemma one_lt_cosh_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < Real.cosh x := by
  have hsq : 1 < Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq x, sq_pos_of_ne_zero (sinh_ne_zero_of_ne_zero hx)]
  nlinarith [Real.cosh_pos x]

private lemma phase_shift_pi (αI βI t : ℝ) (hα : αI ≠ 0) :
    (0 < αI ∧ αI * (t + weakPhysicalPeriod αI) + βI = (αI * t + βI) + Real.pi) ∨
      (αI < 0 ∧ αI * (t + weakPhysicalPeriod αI) + βI = (αI * t + βI) - Real.pi) := by
  rcases lt_or_gt_of_ne hα with h | h
  · right; exact ⟨h, by rw [weakPhysicalPeriod_apply, abs_of_neg h]; field_simp [hα]; ring⟩
  · left; exact ⟨h, by rw [weakPhysicalPeriod_apply, abs_of_pos h]; field_simp [hα]; ring⟩

private lemma phase_shift_two_pi (αI βI t : ℝ) (hα : αI ≠ 0) :
    (0 < αI ∧ αI * (t + exactPhysicalPeriod αI) + βI = (αI * t + βI) + 2 * Real.pi) ∨
      (αI < 0 ∧ αI * (t + exactPhysicalPeriod αI) + βI = (αI * t + βI) - 2 * Real.pi) := by
  rcases lt_or_gt_of_ne hα with h | h
  · right; exact ⟨h, by rw [exactPhysicalPeriod_apply, abs_of_neg h]; field_simp [hα]; ring⟩
  · left; exact ⟨h, by rw [exactPhysicalPeriod_apply, abs_of_pos h]; field_simp [hα]; ring⟩

/-! ### 1. Wick rotation to the trigonometric sector and RG-time map -/

/-- Logarithmic RG scale $\ell(t) = \ell_0 + \frac{|\alpha_I|}{h} t$. -/
noncomputable def cyclicRGTime (h αI ℓ₀ t : ℝ) : ℝ := ℓ₀ + (|αI| / h) * t

theorem cyclicRGTime_def (h αI ℓ₀ t : ℝ) : cyclicRGTime h αI ℓ₀ t = ℓ₀ + (|αI| / h) * t := by rfl

@[simp, grind =]
theorem cyclicRGTime_apply (h αI ℓ₀ t : ℝ) :
    cyclicRGTime h αI ℓ₀ t = ℓ₀ + (|αI| / h) * t := by rfl

theorem cyclicRGTime_zero (h αI ℓ₀ : ℝ) : cyclicRGTime h αI ℓ₀ 0 = ℓ₀ := by simp

theorem cyclicRGTime_sub (h αI ℓ₀ t : ℝ) :
    cyclicRGTime h αI ℓ₀ t - ℓ₀ = (|αI| / h) * t := by rw [cyclicRGTime_apply]; ring

/-- Wick rotation $(u, f) \mapsto (i\bar{u}, i\theta)$ sends `xxzRMatrix` to
`SixVertex.xxzTrigRMatrix`. -/
theorem xxzRMatrix_wickRotation (uBar θ : ℝ) :
    SixVertex.xxzRMatrix (Complex.I * uBar) (Complex.I * θ) =
      SixVertex.xxzTrigRMatrix uBar θ :=
  (SixVertex.xxzTrigRMatrix_def uBar θ).symm

/-- Wick rotation along the linear cyclic spectral trajectory $f(t) = i(\alpha_I t + \beta_I)$. -/
theorem xxzRMatrix_cyclic_wickRotation (uBar αI βI t : ℝ) :
    SixVertex.xxzRMatrix (Complex.I * (uBar : ℂ)) (Complex.I * ((αI * t + βI : ℝ) : ℂ)) =
      SixVertex.xxzTrigRMatrix (uBar : ℂ) ((αI * t + βI : ℝ) : ℂ) :=
  (SixVertex.xxzTrigRMatrix_def _ _).symm

/-- For real $\theta$ and nonzero $\bar{u}$, $\sin(\theta + i\bar{u}) \neq 0$. -/
theorem sin_ofReal_add_I_mul_ne_zero {θ uBar : ℝ} (hu : uBar ≠ 0) :
    Complex.sin ((θ : ℂ) + Complex.I * (uBar : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.sin ((θ : ℂ) + (uBar : ℂ) * Complex.I) = 0 := by rwa [mul_comm (uBar : ℂ)]
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  have hsin : Real.sin θ = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_right (Real.cosh_pos uBar).ne'
  have hcos : Real.cos θ = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_right (sinh_ne_zero_of_ne_zero hu)
  have hcs := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at hcs; norm_num at hcs

/-- Half-period action on `xxzTrigRMatrix`: diagonal weights stay invariant, swap negates. -/
theorem xxzTrigRMatrix_cyclic_half_period {uBar αI βI t : ℝ} (hα : αI ≠ 0) {i j : Fin 2}
    (hij : i ≠ j) :
    SixVertex.xxzTrigRMatrix uBar (αI * (t + weakPhysicalPeriod αI) + βI : ℝ) (i, j) (i, j) =
        SixVertex.xxzTrigRMatrix uBar (αI * t + βI : ℝ) (i, j) (i, j) ∧
      SixVertex.xxzTrigRMatrix uBar (αI * (t + weakPhysicalPeriod αI) + βI : ℝ) (i, j) (j, i) =
        -SixVertex.xxzTrigRMatrix uBar (αI * t + βI : ℝ) (i, j) (j, i) := by
  simp only [SixVertex.xxzTrigRMatrix_apply_diag _ _ hij,
    SixVertex.xxzTrigRMatrix_apply_swap _ _ hij]
  rcases phase_shift_pi αI βI t hα with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> push_cast
  · rw [Complex.sin_add_pi, add_right_comm, Complex.sin_add_pi, neg_div_neg_eq, div_neg]
    exact ⟨rfl, rfl⟩
  · rw [Complex.sin_sub_pi, sub_add_eq_add_sub, Complex.sin_sub_pi, neg_div_neg_eq, div_neg]
    exact ⟨rfl, rfl⟩

/-- `t ↦ SixVertex.xxzTrigRMatrix uBar (αI * t + βI)` has period
`exactPhysicalPeriod αI = 2 * π / |αI|`. -/
theorem xxzTrigRMatrix_cyclic_periodic (uBar αI βI : ℝ) :
    Function.Periodic
      (fun t : ℝ ↦ SixVertex.xxzTrigRMatrix (uBar : ℂ) ((αI * t + βI : ℝ) : ℂ))
      (exactPhysicalPeriod αI) := by
  intro t; by_cases hα : αI = 0
  · subst hα; simp
  · dsimp only; simp only [SixVertex.xxzTrigRMatrix_entries]
    rcases phase_shift_two_pi αI βI t hα with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> push_cast
    · rw [Complex.sin_add_two_pi, add_right_comm, Complex.sin_add_two_pi]
    · rw [Complex.sin_sub_two_pi, sub_add_eq_add_sub, Complex.sin_sub_two_pi]

/-- Globally nonsingular Yang--Baxter equation for `xxzTrigRMatrix` at real rapidities. -/
theorem xxzTrigRMatrix_real_ybe {uBar : ℝ} (hu : uBar ≠ 0) (θ₁ θ₂ : ℝ) :
    EllipticDynamicalRMatrix.embed12 (SixVertex.xxzTrigRMatrix uBar (θ₁ - θ₂)) *
        EllipticDynamicalRMatrix.embed13 (SixVertex.xxzTrigRMatrix uBar θ₁) *
        EllipticDynamicalRMatrix.embed23 (SixVertex.xxzTrigRMatrix uBar θ₂) =
      EllipticDynamicalRMatrix.embed23 (SixVertex.xxzTrigRMatrix uBar θ₂) *
        EllipticDynamicalRMatrix.embed13 (SixVertex.xxzTrigRMatrix uBar θ₁) *
        EllipticDynamicalRMatrix.embed12 (SixVertex.xxzTrigRMatrix uBar (θ₁ - θ₂)) := by
  have hsub : ((θ₁ : ℂ) - (θ₂ : ℂ)) = ((θ₁ - θ₂ : ℝ) : ℂ) := by push_cast; ring
  refine SixVertex.xxzTrigRMatrix_ybe ?_ (sin_ofReal_add_I_mul_ne_zero hu)
    (sin_ofReal_add_I_mul_ne_zero hu)
  rw [hsub]; exact sin_ofReal_add_I_mul_ne_zero hu

/-! ### 2. Weak-coupling cyclic trajectories, ODEs, singularities, and one-loop period -/

theorem weakCyclicParallel_eq_oneLoopCyclicCot {h αI : ℝ} (hh : h ≠ 0) (hα : 0 ≤ αI)
    (βI ℓ₀ t : ℝ) :
    weakCyclicParallel h αI βI t =
      oneLoopCyclicCot h (ℓ₀ - βI / h) (cyclicRGTime h αI ℓ₀ t) := by
  rw [weakCyclicParallel_apply, oneLoopCyclicCot_apply, cyclicRGTime_apply,
    show h * (ℓ₀ + |αI| / h * t - (ℓ₀ - βI / h)) = αI * t + βI by
      rw [abs_of_nonneg hα]; field_simp [hh]; ring]

theorem weakCyclicParallel_eq_neg_oneLoopCyclicCot {h αI : ℝ} (hh : h ≠ 0) (hα : αI ≤ 0)
    (βI ℓ₀ t : ℝ) :
    weakCyclicParallel h αI βI t =
      -oneLoopCyclicCot h (ℓ₀ + βI / h) (cyclicRGTime h αI ℓ₀ t) := by
  rw [weakCyclicParallel_apply, oneLoopCyclicCot_apply, cyclicRGTime_apply,
    show h * (ℓ₀ + |αI| / h * t - (ℓ₀ + βI / h)) = -(αI * t + βI) by
      rw [abs_of_nonpos hα]; field_simp [hh]; ring,
    Real.cos_neg, Real.sin_neg, div_neg]; ring

theorem weakCyclicPerp_eq_abs_oneLoopCyclicCsc {h αI : ℝ} (hh : 0 < h) (hα : 0 ≤ αI)
    (βI ℓ₀ t : ℝ) :
    weakCyclicPerp h αI βI t =
      |oneLoopCyclicCsc h (ℓ₀ - βI / h) (cyclicRGTime h αI ℓ₀ t)| := by
  rw [weakCyclicPerp_apply, oneLoopCyclicCsc_apply, cyclicRGTime_apply,
    show h * (ℓ₀ + |αI| / h * t - (ℓ₀ - βI / h)) = αI * t + βI by
      rw [abs_of_nonneg hα]; field_simp [hh.ne']; ring,
    div_eq_mul_one_div (h / 4), abs_mul, abs_of_pos (div_pos hh four_pos)]

theorem weakCyclicPerp_eq_oneLoopCyclicCsc_of_sin_pos {h αI : ℝ} (hh : h ≠ 0) (hα : 0 ≤ αI)
    {βI ℓ₀ t : ℝ} (hsin : 0 < Real.sin (αI * t + βI)) :
    weakCyclicPerp h αI βI t =
      oneLoopCyclicCsc h (ℓ₀ - βI / h) (cyclicRGTime h αI ℓ₀ t) := by
  rw [weakCyclicPerp_apply, oneLoopCyclicCsc_apply, cyclicRGTime_apply,
    show h * (ℓ₀ + |αI| / h * t - (ℓ₀ - βI / h)) = αI * t + βI by
      rw [abs_of_nonneg hα]; field_simp [hh]; ring,
    abs_of_pos (one_div_pos.mpr hsin), mul_one_div]

theorem weakCyclic_rgInvariant {h αI βI t : ℝ} (hsin : Real.sin (αI * t + βI) ≠ 0) :
    rgInvariant (weakCyclicParallel h αI βI t) (weakCyclicPerp h αI βI t) = -(h ^ 2 / 16) := by
  rw [rgInvariant_apply, weakCyclicParallel_apply, weakCyclicPerp_apply, mul_pow, mul_pow, sq_abs]
  field_simp [hsin]; rw [Real.cos_sq' (αI * t + βI)]; ring

theorem weakCyclic_regime {h αI βI t : ℝ} (hh : 0 < h) (hsin : Real.sin (αI * t + βI) ≠ 0) :
    |weakCyclicParallel h αI βI t| < |weakCyclicPerp h αI βI t| := by
  rw [weakCyclicParallel_apply, weakCyclicPerp_apply, abs_mul, abs_mul, abs_abs]
  refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr (div_ne_zero hh.ne' four_ne_zero))
  rw [abs_div, abs_div, abs_one]
  refine div_lt_div_of_pos_right ?_ (abs_pos.mpr hsin)
  have hsq : Real.cos (αI * t + βI) ^ 2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (αI * t + βI), sq_pos_of_ne_zero hsin]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem weakCyclicPerp_ge_quart {h αI βI t : ℝ} (hh : 0 < h)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    h / 4 ≤ weakCyclicPerp h αI βI t ∧
      (weakCyclicPerp h αI βI t = h / 4 ↔ weakCyclicParallel h αI βI t = 0) := by
  have h4 : 0 < h / 4 := div_pos hh four_pos
  have hinv : 1 ≤ |1 / Real.sin (αI * t + βI)| := by
    rw [abs_div, abs_one, one_le_div (abs_pos.mpr hsin)]; exact Real.abs_sin_le_one _
  refine ⟨by rw [weakCyclicPerp_apply]; exact le_mul_of_one_le_right h4.le hinv, ?_⟩
  rw [weakCyclicPerp_apply, weakCyclicParallel_apply]
  constructor
  · intro heq
    have h1 : |1 / Real.sin (αI * t + βI)| = 1 := mul_left_cancel₀ h4.ne' (by simpa using heq)
    rw [abs_div, abs_one, div_eq_one_iff_eq (abs_pos.mpr hsin).ne'] at h1
    have hcos0 : Real.cos (αI * t + βI) = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (αI * t + βI)
      rw [← sq_abs (Real.sin (αI * t + βI)), h1] at hcs; nlinarith
    simp [hcos0]
  · intro hpar
    have hcos0 : Real.cos (αI * t + βI) = 0 :=
      (div_eq_zero_iff.mp ((mul_eq_zero.mp hpar).resolve_left h4.ne')).resolve_right hsin
    have hsin1 : |Real.sin (αI * t + βI)| = 1 := abs_eq_one_of_sq_eq_one (by
      have hcs := Real.cos_sq_add_sin_sq (αI * t + βI); rw [hcos0] at hcs; linarith)
    rw [abs_div, abs_one, hsin1, div_one, mul_one]

theorem weakCyclic_time_coeff_eq {h : ℝ} (hh : h ≠ 0) (αI : ℝ) :
    -(Complex.I * (αI : ℂ)) / (Complex.I * ((h / 4 : ℝ) : ℂ)) = (-(4 * αI / h) : ℂ) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast; field_simp [Complex.I_ne_zero, hc]

/-- Both `weakCyclicParallel` and `weakCyclicPerp` satisfy the integrable time-evolution ODEs
at every time `t` with $\sin(\alpha_I t + \beta_I) \neq 0$. -/
theorem weakCyclic_hasDerivAt {h αI βI t : ℝ} (hh : h ≠ 0)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    HasDerivAt (weakCyclicParallel h αI βI)
        (-(4 * αI / h) * weakCyclicPerp h αI βI t ^ 2) t ∧
      HasDerivAt (weakCyclicPerp h αI βI)
        (-(4 * αI / h) * weakCyclicParallel h αI βI t * weakCyclicPerp h αI βI t) t := by
  have hθ : HasDerivAt (fun x : ℝ ↦ αI * x + βI) αI t := by
    simpa using ((hasDerivAt_id t).const_mul αI).add_const βI
  refine ⟨?_, ?_⟩
  · have hd := ((hθ.cos).div hθ.sin hsin).const_mul (h / 4)
    rw [weakCyclicPerp_apply, mul_pow, sq_abs]
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      (weakCyclicParallel_apply h αI βI x).symm)).congr_deriv ?_
    field_simp [hh, hsin]; rw [Real.cos_sq' (αI * t + βI)]; ring
  · rcases lt_or_gt_of_ne hsin with hs_neg | hs_pos
    · have hev : ∀ᶠ x in nhds t, Real.sin (αI * x + βI) < 0 :=
        hθ.sin.continuousAt.eventually (isOpen_Iio.mem_nhds hs_neg)
      refine (((hasDerivAt_const t (-(h / 4))).div hθ.sin hsin).congr_of_eventuallyEq
        (hev.mono fun x hx ↦ ?_)).congr_deriv ?_
      · dsimp only [Pi.div_apply]
        rw [weakCyclicPerp_apply, abs_of_neg (div_neg_of_pos_of_neg one_pos hx)]; ring
      · rw [weakCyclicParallel_apply, weakCyclicPerp_apply,
          abs_of_neg (div_neg_of_pos_of_neg one_pos hs_neg)]; field_simp [hh, hsin]; ring
    · have hev : ∀ᶠ x in nhds t, 0 < Real.sin (αI * x + βI) :=
        hθ.sin.continuousAt.eventually (isOpen_Ioi.mem_nhds hs_pos)
      refine (((hasDerivAt_const t (h / 4)).div hθ.sin hsin).congr_of_eventuallyEq
        (hev.mono fun x hx ↦ ?_)).congr_deriv ?_
      · dsimp only [Pi.div_apply]
        rw [weakCyclicPerp_apply, abs_of_pos (one_div_pos.mpr hx)]; ring
      · rw [weakCyclicParallel_apply, weakCyclicPerp_apply,
          abs_of_pos (one_div_pos.mpr hs_pos)]; field_simp [hh, hsin]; ring

theorem weakCyclicParallel_periodic (h αI βI : ℝ) :
    Function.Periodic (weakCyclicParallel h αI βI) (weakPhysicalPeriod αI) := by
  intro t; by_cases hα : αI = 0
  · subst hα; simp
  · rw [weakCyclicParallel_apply, weakCyclicParallel_apply]
    rcases phase_shift_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · rw [Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]
    · rw [Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]

theorem weakCyclicPerp_periodic (h αI βI : ℝ) :
    Function.Periodic (weakCyclicPerp h αI βI) (weakPhysicalPeriod αI) := by
  intro t; by_cases hα : αI = 0
  · subst hα; simp
  · rw [weakCyclicPerp_apply, weakCyclicPerp_apply]
    rcases phase_shift_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · rw [Real.sin_add_pi, div_neg, abs_neg]
    · rw [Real.sin_sub_pi, div_neg, abs_neg]

theorem weakCyclic_shift_pi (h αI βI t : ℝ) :
    weakCyclicParallel h αI βI (t + weakPhysicalPeriod αI) = weakCyclicParallel h αI βI t ∧
      weakCyclicPerp h αI βI (t + weakPhysicalPeriod αI) = weakCyclicPerp h αI βI t :=
  ⟨weakCyclicParallel_periodic h αI βI t, weakCyclicPerp_periodic h αI βI t⟩

private lemma weakPhysicalPeriod_le_of_sin_eq_zero {αI T : ℝ} (hα : αI ≠ 0) (hT : 0 < T)
    (hsin0 : Real.sin (αI * T) = 0) : weakPhysicalPeriod αI ≤ T := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hmul : |αI| * T = |(n : ℝ)| * Real.pi := by
    rw [← abs_of_pos hT, ← abs_mul, ← hn, abs_mul, abs_of_pos Real.pi_pos]
  have hn_ne : n ≠ 0 := fun h0 ↦ by
    subst h0; simp only [Int.cast_zero, abs_zero, zero_mul] at hmul
    exact (mul_pos (abs_pos.mpr hα) hT).ne' hmul
  have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (Int.one_le_abs hn_ne)
  rw [weakPhysicalPeriod_apply]
  exact (div_le_iff₀ (abs_pos.mpr hα)).mpr
    (by rw [mul_comm, hmul]; exact le_mul_of_one_le_left Real.pi_pos.le hn_ge)

theorem weakPhysicalPeriod_minimal {h αI βI T : ℝ} (hh : h ≠ 0) (hα : αI ≠ 0) (hT : 0 < T)
    (hper : Function.Periodic (weakCyclicParallel h αI βI) T) :
    weakPhysicalPeriod αI ≤ T := by
  let t₀ := (Real.pi / 2 - βI) / αI
  have ht₀ : αI * t₀ + βI = Real.pi / 2 := by dsimp [t₀]; field_simp [hα]; ring
  have hzero := hper t₀
  rw [weakCyclicParallel_apply, weakCyclicParallel_apply, ht₀, Real.cos_pi_div_two, zero_div,
    mul_zero, show αI * (t₀ + T) + βI = Real.pi / 2 + αI * T by dsimp [t₀]; field_simp [hα]; ring,
    cos_pi_div_two_add, sin_pi_div_two_add] at hzero
  have hcot0 : -Real.sin (αI * T) / Real.cos (αI * T) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (div_ne_zero hh four_ne_zero)
  have hcos_ne : Real.cos (αI * T) ≠ 0 := fun hcos0 ↦ by
    have hsin_pm : Real.sin (αI * T) ≠ 0 := by
      rcases Real.cos_eq_zero_iff_sin_eq.mp hcos0 with hs | hs <;> simp [hs]
    let t₁ := (Real.pi / 4 - βI) / αI
    have hq := hper t₁
    rw [weakCyclicParallel_apply, weakCyclicParallel_apply,
      show αI * t₁ + βI = Real.pi / 4 by dsimp [t₁]; field_simp [hα]; ring,
      show αI * (t₁ + T) + βI = Real.pi / 4 + αI * T by dsimp [t₁]; field_simp [hα]; ring,
      Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity), mul_one,
      Real.cos_add, Real.sin_add, hcos0, Real.cos_pi_div_four, Real.sin_pi_div_four] at hq
    have hsq2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
    have hratio : (√2 / 2 * 0 - √2 / 2 * Real.sin (αI * T)) /
        (√2 / 2 * 0 + √2 / 2 * Real.sin (αI * T)) = -1 := by field_simp [hsq2, hsin_pm]; ring
    rw [hratio, mul_neg_one] at hq; exact hh (by linarith)
  exact weakPhysicalPeriod_le_of_sin_eq_zero hα hT
    (neg_eq_zero.mp ((div_eq_zero_iff.mp hcot0).resolve_right hcos_ne))

theorem weakPhysicalPeriod_minimal_perp {h αI βI T : ℝ} (hh : h ≠ 0) (hα : αI ≠ 0) (hT : 0 < T)
    (hper : Function.Periodic (weakCyclicPerp h αI βI) T) :
    weakPhysicalPeriod αI ≤ T := by
  let t₀ := (Real.pi / 2 - βI) / αI
  have hq := hper t₀
  rw [weakCyclicPerp_apply, weakCyclicPerp_apply,
    show αI * t₀ + βI = Real.pi / 2 by dsimp [t₀]; field_simp [hα]; ring,
    Real.sin_pi_div_two, div_one, abs_one, mul_one,
    show αI * (t₀ + T) + βI = Real.pi / 2 + αI * T by dsimp [t₀]; field_simp [hα]; ring,
    sin_pi_div_two_add] at hq
  have h1 : |1 / Real.cos (αI * T)| = 1 :=
    mul_left_cancel₀ (div_ne_zero hh four_ne_zero) (by simpa using hq)
  have hcos_ne : Real.cos (αI * T) ≠ 0 := fun hc0 ↦ by
    rw [hc0, div_zero, abs_zero] at h1; norm_num at h1
  rw [abs_div, abs_one, div_eq_one_iff_eq (abs_pos.mpr hcos_ne).ne'] at h1
  have hcos_sq : Real.cos (αI * T) ^ 2 = 1 := by
    rw [← sq_abs (Real.cos (αI * T)), ← h1, one_pow]
  exact weakPhysicalPeriod_le_of_sin_eq_zero hα hT
    (by nlinarith [Real.cos_sq_add_sin_sq (αI * T), hcos_sq])

theorem weakPhysicalPeriod_map_rg {h αI : ℝ} (hα : αI ≠ 0) :
    (|αI| / h) * weakPhysicalPeriod αI = oneLoopPeriod h := by
  rw [weakPhysicalPeriod_apply, oneLoopPeriod_apply]; field_simp [(abs_pos.mpr hα).ne']

theorem cyclicRGTime_add_weakPhysicalPeriod {h αI : ℝ} (hα : αI ≠ 0) (ℓ₀ t : ℝ) :
    cyclicRGTime h αI ℓ₀ (t + weakPhysicalPeriod αI) - cyclicRGTime h αI ℓ₀ t =
      oneLoopPeriod h := by
  rw [cyclicRGTime_apply, cyclicRGTime_apply, ← weakPhysicalPeriod_map_rg hα]; ring

private lemma abs_sin_tendsto_nhdsGT_zero {αI βI t₀ : ℝ} (hα : αI ≠ 0)
    (hsin : Real.sin (αI * t₀ + βI) = 0) :
    Tendsto (fun t ↦ |Real.sin (αI * t + βI)|) (nhdsWithin t₀ {t | t ≠ t₀})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ |Real.sin (αI * t + βI)|) :=
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)).abs
    exact ((hcont.continuousAt (x := t₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {t | t ≠ t₀}))).trans_eq (by simp [hsin])
  · refine eventually_nhdsWithin_iff.mpr (Eventually.mono
      (Metric.ball_mem_nhds t₀ (div_pos Real.pi_pos (abs_pos.mpr hα))) fun t ht hne ↦ ?_)
    rw [Real.dist_eq] at ht
    have hcos_abs : |Real.cos (αI * t₀ + βI)| = 1 := abs_eq_one_of_sq_eq_one (by
      have hcs := Real.cos_sq_add_sin_sq (αI * t₀ + βI); rw [hsin] at hcs; linarith)
    rw [show αI * t + βI = (αI * t₀ + βI) + αI * (t - t₀) by ring, Real.sin_add, hsin,
      zero_mul, zero_add, abs_mul, hcos_abs, one_mul]
    refine abs_pos.mpr fun hsz ↦ ?_
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsz
    have hax_pos : 0 < |αI * (t - t₀)| := by
      rw [abs_mul]; exact mul_pos (abs_pos.mpr hα) (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hax_lt : |αI * (t - t₀)| < Real.pi := by
      rw [abs_mul]; exact (mul_lt_mul_of_pos_left ht (abs_pos.mpr hα)).trans_eq
        (mul_div_cancel₀ _ (abs_pos.mpr hα).ne')
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      subst hk0; simp only [Int.cast_zero, zero_mul] at hk; rw [← hk, abs_zero] at hax_pos
      exact hax_pos.false
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk_ne)
    have hpi_le : Real.pi ≤ |αI * (t - t₀)| := by
      rw [← hk, abs_mul, abs_of_pos Real.pi_pos]; exact le_mul_of_one_le_left Real.pi_pos.le hk1
    linarith

theorem abs_weakCyclicPerp_tendsto_atTop {h αI βI t₀ : ℝ} (hh : h ≠ 0) (hα : αI ≠ 0)
    (hsin : Real.sin (αI * t₀ + βI) = 0) :
    Tendsto (fun t ↦ |weakCyclicPerp h αI βI t|) (nhdsWithin t₀ {t | t ≠ t₀}) atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (abs_sin_tendsto_nhdsGT_zero hα hsin)
  refine (Filter.Tendsto.const_mul_atTop (abs_pos.mpr (div_ne_zero hh four_ne_zero))
    hinv).congr fun t ↦ ?_
  simp only [Function.comp_def, weakCyclicPerp_apply, abs_mul, abs_abs, abs_div, one_div, abs_inv]

theorem weakCyclicPerp_tendsto_atTop {h αI βI t₀ : ℝ} (hh : 0 < h) (hα : αI ≠ 0)
    (hsin : Real.sin (αI * t₀ + βI) = 0) :
    Tendsto (weakCyclicPerp h αI βI) (nhdsWithin t₀ {t | t ≠ t₀}) atTop := by
  refine (abs_weakCyclicPerp_tendsto_atTop hh.ne' hα hsin).congr fun t ↦ ?_
  rw [weakCyclicPerp_apply, abs_of_nonneg (mul_nonneg (div_pos hh four_pos).le (abs_nonneg _))]

theorem abs_weakCyclicParallel_tendsto_atTop {h αI βI t₀ : ℝ} (hh : h ≠ 0) (hα : αI ≠ 0)
    (hsin : Real.sin (αI * t₀ + βI) = 0) :
    Tendsto (fun t ↦ |weakCyclicParallel h αI βI t|) (nhdsWithin t₀ {t | t ≠ t₀}) atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (abs_sin_tendsto_nhdsGT_zero hα hsin)
  have hcos_abs : |Real.cos (αI * t₀ + βI)| = 1 := abs_eq_one_of_sq_eq_one (by
    have hcs := Real.cos_sq_add_sin_sq (αI * t₀ + βI); rw [hsin] at hcs; linarith)
  have hcont : Continuous (fun t : ℝ ↦ |h / 4| * |Real.cos (αI * t + βI)|) :=
    continuous_const.mul ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).abs)
  have hcos : Tendsto (fun t ↦ |h / 4| * |Real.cos (αI * t + βI)|)
      (nhdsWithin t₀ {t | t ≠ t₀}) (nhds (|h / 4| * 1)) :=
    ((hcont.continuousAt (x := t₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {t | t ≠ t₀}))).trans_eq (by rw [hcos_abs])
  have h4 : 0 < |h / 4| * 1 := by simpa using abs_pos.mpr (div_ne_zero hh four_ne_zero)
  refine (Filter.Tendsto.pos_mul_atTop h4 hcos hinv).congr fun t ↦ ?_
  dsimp only [Function.comp_def]; simp only [weakCyclicParallel_apply, abs_mul, abs_div]; ring

/-! ### 3. Exact cyclic couplings, half-period reflection, and doubled period -/

/-- Common positive denominator $D(\bar{u}, \theta) = \sqrt{\sinh^2\bar{u} + \sin^2\theta}$. -/
noncomputable def exactDenom (uBar θ : ℝ) : ℝ :=
  Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2)

theorem exactDenom_def (uBar θ : ℝ) :
    exactDenom uBar θ = Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := by rfl

@[simp, grind =] theorem exactDenom_apply (uBar θ : ℝ) :
    exactDenom uBar θ = Real.sqrt (Real.sinh uBar ^ 2 + Real.sin θ ^ 2) := by rfl

theorem exactDenom_pos {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) : 0 < exactDenom uBar θ := by
  rw [exactDenom_apply]; exact Real.sqrt_pos.mpr (by positivity [sinh_ne_zero_of_ne_zero hu])

theorem exactDenom_sq (uBar θ : ℝ) :
    exactDenom uBar θ ^ 2 = Real.sinh uBar ^ 2 + Real.sin θ ^ 2 := by
  rw [exactDenom_apply]; exact Real.sq_sqrt (by positivity)

theorem one_sub_exactPerpCosArg_sq {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    1 - exactPerpCosArg uBar θ ^ 2 = Real.sinh uBar ^ 2 / exactDenom uBar θ ^ 2 := by
  have hd : exactDenom uBar θ ≠ 0 := (exactDenom_pos hu θ).ne'
  rw [exactPerpCosArg_apply, ← exactDenom_apply, div_pow, one_sub_div (pow_ne_zero 2 hd),
    exactDenom_sq]; ring

theorem one_sub_exactParallelCosArg_sq {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    1 - exactParallelCosArg uBar θ ^ 2 =
      (Real.sinh uBar * Real.cos θ / exactDenom uBar θ) ^ 2 := by
  have hd : exactDenom uBar θ ≠ 0 := (exactDenom_pos hu θ).ne'
  rw [exactParallelCosArg_apply, ← exactDenom_apply, div_pow, div_pow, mul_pow,
    one_sub_div (pow_ne_zero 2 hd), exactDenom_sq, Real.cosh_sq uBar]
  congr 1; linear_combination -Real.sinh uBar ^ 2 * Real.cos_sq_add_sin_sq θ

theorem abs_exactPerpCosArg_lt_one {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    |exactPerpCosArg uBar θ| < 1 := by
  have hs : 0 < Real.sinh uBar ^ 2 / exactDenom uBar θ ^ 2 :=
    div_pos (sq_pos_of_ne_zero (sinh_ne_zero_of_ne_zero hu)) (sq_pos_of_pos (exactDenom_pos hu θ))
  have hsq : exactPerpCosArg uBar θ ^ 2 < 1 := by linarith [one_sub_exactPerpCosArg_sq hu θ]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem abs_exactParallelCosArg_le_one {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    |exactParallelCosArg uBar θ| ≤ 1 := by
  have hsq : exactParallelCosArg uBar θ ^ 2 ≤ 1 := by
    linarith [one_sub_exactParallelCosArg_sq hu θ,
      sq_nonneg (Real.sinh uBar * Real.cos θ / exactDenom uBar θ)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem sin_exactPerp {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    Real.sin (exactPerp uBar αI βI t) = |Real.sinh uBar| / exactDenom uBar (αI * t + βI) := by
  rw [exactPerp_apply, Real.sin_arccos, one_sub_exactPerpCosArg_sq hu,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (exactDenom_pos hu _).le]

theorem sin_exactParallel {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    Real.sin (exactParallel uBar αI βI t) =
      |Real.sinh uBar * Real.cos (αI * t + βI)| / exactDenom uBar (αI * t + βI) := by
  rw [exactParallel_apply, Real.sin_arccos, one_sub_exactParallelCosArg_sq hu,
    Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (exactDenom_pos hu _)]

/-- Exact cyclic couplings satisfy `SatisfiesCrossingRel (I * uBar)` globally for all `t : ℝ`.
-/
theorem exact_satisfiesCrossingRel {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    SatisfiesCrossingRel (Complex.I * (uBar : ℂ))
      (exactParallel uBar αI βI t : ℂ) (exactPerp uBar αI βI t : ℂ) := by
  rw [satisfiesCrossingRel_def, mul_comm Complex.I (uBar : ℂ), Complex.cos_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  congr 1
  have hperp := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  have hpar := abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * t + βI))
  rw [exactPerp_apply, exactParallel_apply, Real.cos_arccos hperp.1 hperp.2,
    Real.cos_arccos hpar.1 hpar.2, exactPerpCosArg_apply, exactParallelCosArg_apply]; ring

private lemma exactDenom_add_pi (uBar θ : ℝ) :
    exactDenom uBar (θ + Real.pi) = exactDenom uBar θ := by
  simp only [exactDenom_apply, Real.sin_add_pi, neg_sq]

private lemma exactDenom_sub_pi (uBar θ : ℝ) :
    exactDenom uBar (θ - Real.pi) = exactDenom uBar θ := by
  simp only [exactDenom_apply, Real.sin_sub_pi, neg_sq]

theorem exactPerp_half_period_shift {αI : ℝ} (hα : αI ≠ 0) (uBar βI t : ℝ) :
    exactPerp uBar αI βI (t + weakPhysicalPeriod αI) = Real.pi - exactPerp uBar αI βI t := by
  rw [exactPerp_apply, exactPerp_apply, exactPerpCosArg_apply, exactPerpCosArg_apply,
    ← exactDenom_apply, ← exactDenom_apply]
  rcases phase_shift_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
  · rw [exactDenom_add_pi, Real.sin_add_pi, neg_div, Real.arccos_neg]
  · rw [exactDenom_sub_pi, Real.sin_sub_pi, neg_div, Real.arccos_neg]

theorem exactParallel_half_period_shift {αI : ℝ} (hα : αI ≠ 0) (uBar βI t : ℝ) :
    exactParallel uBar αI βI (t + weakPhysicalPeriod αI) =
      Real.pi - exactParallel uBar αI βI t := by
  rw [exactParallel_apply, exactParallel_apply, exactParallelCosArg_apply,
    exactParallelCosArg_apply, ← exactDenom_apply, ← exactDenom_apply]
  rcases phase_shift_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
  · rw [exactDenom_add_pi, Real.sin_add_pi, mul_neg, neg_div, Real.arccos_neg]
  · rw [exactDenom_sub_pi, Real.sin_sub_pi, mul_neg, neg_div, Real.arccos_neg]

theorem exact_half_period_shift {αI : ℝ} (hα : αI ≠ 0) (uBar βI t : ℝ) :
    exactPerp uBar αI βI (t + weakPhysicalPeriod αI) = Real.pi - exactPerp uBar αI βI t ∧
      exactParallel uBar αI βI (t + weakPhysicalPeriod αI) =
        Real.pi - exactParallel uBar αI βI t :=
  ⟨exactPerp_half_period_shift hα uBar βI t, exactParallel_half_period_shift hα uBar βI t⟩

theorem exact_half_period_distinct {uBar αI βI t : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    exactPerp uBar αI βI (t + weakPhysicalPeriod αI) ≠ exactPerp uBar αI βI t ∧
      exactParallel uBar αI βI (t + weakPhysicalPeriod αI) ≠ exactParallel uBar αI βI t := by
  have hd : exactDenom uBar (αI * t + βI) ≠ 0 := (exactDenom_pos hu _).ne'
  have hperp_bnd := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  have hpar_bnd := abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * t + βI))
  refine ⟨?_, ?_⟩
  · rw [exactPerp_half_period_shift hα]; intro heq
    have hcos := congrArg Real.cos (show exactPerp uBar αI βI t = Real.pi / 2 by linarith)
    rw [exactPerp_apply, Real.cos_arccos hperp_bnd.1 hperp_bnd.2, Real.cos_pi_div_two,
      exactPerpCosArg_apply, ← exactDenom_apply, div_eq_zero_iff] at hcos
    exact hcos.elim hsin hd
  · rw [exactParallel_half_period_shift hα]; intro heq
    have hcos := congrArg Real.cos (show exactParallel uBar αI βI t = Real.pi / 2 by linarith)
    rw [exactParallel_apply, Real.cos_arccos hpar_bnd.1 hpar_bnd.2, Real.cos_pi_div_two,
      exactParallelCosArg_apply, ← exactDenom_apply, div_eq_zero_iff] at hcos
    exact hcos.elim (fun hmul ↦ hsin ((mul_eq_zero.mp hmul).resolve_left
      (Real.cosh_pos uBar).ne')) hd

theorem exactPerp_periodic (uBar αI βI : ℝ) :
    Function.Periodic (exactPerp uBar αI βI) (exactPhysicalPeriod αI) := fun t ↦ by
  by_cases hα : αI = 0
  · subst hα; simp
  · rw [exactPerp_apply, exactPerp_apply]
    rcases phase_shift_two_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · simp only [exactPerpCosArg_apply, Real.sin_add_two_pi]
    · simp only [exactPerpCosArg_apply, Real.sin_sub_two_pi]

theorem exactParallel_periodic (uBar αI βI : ℝ) :
    Function.Periodic (exactParallel uBar αI βI) (exactPhysicalPeriod αI) := fun t ↦ by
  by_cases hα : αI = 0
  · subst hα; simp
  · rw [exactParallel_apply, exactParallel_apply]
    rcases phase_shift_two_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · simp only [exactParallelCosArg_apply, Real.sin_add_two_pi]
    · simp only [exactParallelCosArg_apply, Real.sin_sub_two_pi]

theorem exactPhysicalPeriod_eq_two_mul_weak (αI : ℝ) :
    exactPhysicalPeriod αI = 2 * weakPhysicalPeriod αI := by
  rw [exactPhysicalPeriod_apply, weakPhysicalPeriod_apply]; ring

private lemma exactParallelCosArg_period_ge {uBar αI βI T : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0)
    (hT : 0 < T) (hper : Function.Periodic (fun t ↦ exactParallelCosArg uBar (αI * t + βI)) T) :
    exactPhysicalPeriod αI ≤ T := by
  let t₀ := -βI / αI
  have hzero := hper t₀; dsimp only at hzero
  rw [show αI * (t₀ + T) + βI = αI * T by dsimp [t₀]; field_simp [hα]; ring,
    show αI * t₀ + βI = 0 by dsimp [t₀]; field_simp [hα]; ring,
    exactParallelCosArg_apply, exactParallelCosArg_apply, Real.sin_zero, mul_zero, zero_div,
    ← exactDenom_apply, div_eq_zero_iff] at hzero
  have hsin0 : Real.sin (αI * T) = 0 :=
    (mul_eq_zero.mp (hzero.resolve_right (exactDenom_pos hu _).ne')).resolve_left
      (Real.cosh_pos uBar).ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
  let t₁ := (Real.pi / 2 - βI) / αI
  have hone := hper t₁; dsimp only at hone
  rw [show αI * (t₁ + T) + βI = Real.pi / 2 + αI * T by dsimp [t₁]; field_simp [hα]; ring,
    show αI * t₁ + βI = Real.pi / 2 by dsimp [t₁]; field_simp [hα]; ring,
    exactParallelCosArg_apply, exactParallelCosArg_apply, ← exactDenom_apply, ← exactDenom_apply,
    sin_pi_div_two_add, Real.sin_pi_div_two] at hone
  have hcos_sq : Real.cos (αI * T) ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq (αI * T); rw [hsin0] at hcs; linarith
  have hd_eq : exactDenom uBar (Real.pi / 2 + αI * T) = exactDenom uBar (Real.pi / 2) := by
    simp only [exactDenom_apply, sin_pi_div_two_add, Real.sin_pi_div_two, one_pow, hcos_sq]
  rw [hd_eq] at hone
  have hcos_one : Real.cos (αI * T) = 1 := by
    have h1 := mul_right_cancel₀ (inv_ne_zero (exactDenom_pos hu (Real.pi / 2)).ne')
      (by simpa [div_eq_mul_inv] using hone)
    exact mul_left_cancel₀ (Real.cosh_pos uBar).ne' (by simpa using h1)
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmul : |αI| * T = (2 * |(k : ℝ)|) * Real.pi := by
      rw [← abs_of_pos hT, ← abs_mul, ← hn, hk]; push_cast
      rw [show ((k : ℝ) + (k : ℝ)) * Real.pi = 2 * (k : ℝ) * Real.pi by ring,
        abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      subst hk0; simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul] at hmul
      exact (mul_pos (abs_pos.mpr hα) hT).ne' hmul
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk_ne)
    rw [exactPhysicalPeriod_apply]
    exact (div_le_iff₀ (abs_pos.mpr hα)).mpr
      (by rw [mul_comm T |αI|, hmul]; nlinarith [Real.pi_pos, hk_ge])
  · exfalso
    have hn' : αI * T = (k : ℝ) * (2 * Real.pi) + Real.pi := by rw [← hn, hk]; push_cast; ring
    rw [hn', Real.cos_add_pi, Real.cos_int_mul_two_pi] at hcos_one; norm_num at hcos_one

theorem exactPhysicalPeriod_minimal {uBar αI βI T : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0)
    (hT : 0 < T) (hper : Function.Periodic (exactParallel uBar αI βI) T) :
    exactPhysicalPeriod αI ≤ T := by
  refine exactParallelCosArg_period_ge (βI := βI) hu hα hT fun t ↦ ?_
  have hb1 := abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * (t + T) + βI))
  have hb2 := abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * t + βI))
  have hcos := congrArg Real.cos (hper t); simp only [exactParallel_apply] at hcos
  rwa [Real.cos_arccos hb1.1 hb1.2, Real.cos_arccos hb2.1 hb2.2] at hcos

theorem exactPhysicalPeriod_minimal_perp {uBar αI βI T : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0)
    (hT : 0 < T) (hper : Function.Periodic (exactPerp uBar αI βI) T) :
    exactPhysicalPeriod αI ≤ T := by
  refine exactParallelCosArg_period_ge (βI := βI) hu hα hT fun t ↦ ?_
  have hb1 := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * (t + T) + βI)).le
  have hb2 := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  have harg : exactPerpCosArg uBar (αI * (t + T) + βI) = exactPerpCosArg uBar (αI * t + βI) := by
    have hcos := congrArg Real.cos (hper t); simp only [exactPerp_apply] at hcos
    rwa [Real.cos_arccos hb1.1 hb1.2, Real.cos_arccos hb2.1 hb2.2] at hcos
  have hsin_sq : Real.sin (αI * (t + T) + βI) ^ 2 = Real.sin (αI * t + βI) ^ 2 := by
    have hsq : exactPerpCosArg uBar (αI * (t + T) + βI) ^ 2 =
        exactPerpCosArg uBar (αI * t + βI) ^ 2 := by rw [harg]
    rw [exactPerpCosArg_apply, exactPerpCosArg_apply, div_pow, div_pow, ← exactDenom_apply,
      ← exactDenom_apply, exactDenom_sq, exactDenom_sq] at hsq
    have hcross := (div_eq_div_iff
      (by positivity [sinh_ne_zero_of_ne_zero hu])
      (by positivity [sinh_ne_zero_of_ne_zero hu])).mp hsq
    exact mul_left_cancel₀ (pow_ne_zero 2 (sinh_ne_zero_of_ne_zero hu)) (by linarith)
  have hden_eq : exactDenom uBar (αI * (t + T) + βI) = exactDenom uBar (αI * t + βI) := by
    rw [exactDenom_apply, exactDenom_apply, hsin_sq]
  have hsin_eq : Real.sin (αI * (t + T) + βI) = Real.sin (αI * t + βI) := by
    rw [exactPerpCosArg_apply, exactPerpCosArg_apply, ← exactDenom_apply, ← exactDenom_apply,
      hden_eq] at harg
    exact mul_right_cancel₀ (inv_ne_zero (exactDenom_pos hu _).ne')
      (by simpa [div_eq_mul_inv] using harg)
  dsimp only
  rw [exactParallelCosArg_apply, exactParallelCosArg_apply, ← exactDenom_apply,
    ← exactDenom_apply, hden_eq, hsin_eq]

theorem exactPhysicalPeriod_map_rg {h αI : ℝ} (hα : αI ≠ 0) :
    (|αI| / h) * exactPhysicalPeriod αI = allOrdersPeriod h := by
  rw [exactPhysicalPeriod_apply, allOrdersPeriod_apply]; field_simp [(abs_pos.mpr hα).ne']

theorem allOrdersPeriod_eq_two_mul_oneLoop (h : ℝ) :
    allOrdersPeriod h = 2 * oneLoopPeriod h := by
  rw [allOrdersPeriod_apply, oneLoopPeriod_apply]; ring

theorem cyclicRGTime_add_exactPhysicalPeriod {h αI : ℝ} (hα : αI ≠ 0) (ℓ₀ t : ℝ) :
    cyclicRGTime h αI ℓ₀ (t + exactPhysicalPeriod αI) - cyclicRGTime h αI ℓ₀ t =
      allOrdersPeriod h := by
  rw [cyclicRGTime_apply, cyclicRGTime_apply, ← exactPhysicalPeriod_map_rg hα]; ring

/-! ### 4. Erratum 2 Disproof and Sharp Repairs (`RGcycle.tex:611-619, 665`) -/

private lemma exact_arccos_spectralRel_false_at {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : 0 < Real.sin (αI * t + βI)) (hneg : Real.sinh uBar * Real.cos (αI * t + βI) < 0) :
    ¬ SatisfiesSpectralRel (Complex.I * (uBar : ℂ))
      (Complex.I * ((αI * t + βI : ℝ) : ℂ))
      (exactParallel uBar αI βI t : ℂ) (exactPerp uBar αI βI t : ℂ) := by
  intro hs
  rw [satisfiesSpectralRel_def, mul_comm Complex.I (uBar : ℂ), Complex.sin_mul_I,
    mul_comm Complex.I ((αI * t + βI : ℝ) : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_sin] at hs
  have him := congrArg Complex.im hs
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_one,
    sub_zero] at him
  have hperp_bnd := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  rw [exactPerp_apply, Real.cos_arccos hperp_bnd.1 hperp_bnd.2, exactPerpCosArg_apply,
    ← exactDenom_apply, sin_exactParallel hu] at him
  have hlhs : Real.sinh uBar * Real.cos (αI * t + βI) *
      (Real.sin (αI * t + βI) / exactDenom uBar (αI * t + βI)) < 0 :=
    mul_neg_of_neg_of_pos hneg (div_pos hsin (exactDenom_pos hu _))
  have hrhs : 0 ≤ |Real.sinh uBar * Real.cos (αI * t + βI)| /
      exactDenom uBar (αI * t + βI) * Real.sin (αI * t + βI) :=
    mul_nonneg (div_nonneg (abs_nonneg _) (exactDenom_pos hu _).le) hsin.le
  linarith

/-- **Erratum 2 Disproof (Part 1)**: Principal-branch `Real.arccos` in `exactParallel` violates
`SatisfiesSpectralRel` whenever $\sinh(\bar{u})\cos(\alpha_I t + \beta_I) < 0$ and
$\sin(\alpha_I t + \beta_I) > 0$. -/
theorem exact_arccos_spectralRel_false {uBar αI : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0) (βI : ℝ) :
    ∃ t : ℝ, ¬ SatisfiesSpectralRel (Complex.I * (uBar : ℂ))
      (Complex.I * ((αI * t + βI : ℝ) : ℂ))
      (exactParallel uBar αI βI t : ℂ) (exactPerp uBar αI βI t : ℂ) := by
  rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · refine ⟨(Real.pi / 4 - βI) / αI, ?_⟩
    have hθ : αI * ((Real.pi / 4 - βI) / αI) + βI = Real.pi / 4 := by field_simp [hα]; ring
    refine exact_arccos_spectralRel_false_at hu ?_ ?_ <;> rw [hθ]
    · rw [Real.sin_pi_div_four]; positivity
    · rw [Real.cos_pi_div_four]
      exact mul_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hu_neg) (by positivity)
  · refine ⟨(3 * Real.pi / 4 - βI) / αI, ?_⟩
    have hθ : αI * ((3 * Real.pi / 4 - βI) / αI) + βI = 3 * Real.pi / 4 := by
      field_simp [hα]; ring
    refine exact_arccos_spectralRel_false_at hu ?_ ?_ <;> rw [hθ]
    · rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]; positivity
    · rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
      exact mul_neg_of_pos_of_neg (Real.sinh_pos_iff.mpr hu_pos) (neg_lt_zero.mpr (by positivity))

/-- **Erratum 2 Disproof (Part 2)**: At $\alpha_I t + \beta_I = -\pi/2$, principal-branch
`arccos` reverses $|g_\parallel| < |g_\perp|$ into $|g_\perp(t)| < |g_\parallel(t)| = \pi$. -/
theorem exact_arccos_regime_ineq_false {uBar αI : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0) (βI : ℝ) :
    ∃ t : ℝ, |exactPerp uBar αI βI t| < |exactParallel uBar αI βI t| := by
  refine ⟨(-Real.pi / 2 - βI) / αI, ?_⟩
  have hθ : αI * ((-Real.pi / 2 - βI) / αI) + βI = -(Real.pi / 2) := by field_simp [hα]; ring
  have hden : exactDenom uBar (-(Real.pi / 2)) = Real.cosh uBar := by
    rw [exactDenom_apply, Real.sin_neg, Real.sin_pi_div_two, neg_one_sq,
      ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos uBar).le]
  have hpar : exactParallel uBar αI βI ((-Real.pi / 2 - βI) / αI) = Real.pi := by
    rw [exactParallel_apply, hθ, exactParallelCosArg_apply, ← exactDenom_apply, hden,
      Real.sin_neg, Real.sin_pi_div_two, mul_neg_one, neg_div_self (Real.cosh_pos uBar).ne',
      Real.arccos_neg_one]
  have hgt : -1 < -1 / Real.cosh uBar := by
    rw [neg_div, neg_lt_neg_iff]
    exact (div_lt_one (Real.cosh_pos uBar)).mpr (one_lt_cosh_of_ne_zero hu)
  have hperp_lt_pi : exactPerp uBar αI βI ((-Real.pi / 2 - βI) / αI) < Real.pi := by
    rw [exactPerp_apply, hθ, exactPerpCosArg_apply, ← exactDenom_apply, hden,
      Real.sin_neg, Real.sin_pi_div_two, ← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
      ⟨hgt.le, (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.cosh_pos uBar).le).trans
        (by norm_num)⟩ hgt
  rw [hpar, abs_of_pos Real.pi_pos,
    abs_of_nonneg (by rw [exactPerp_apply]; exact Real.arccos_nonneg _)]
  exact hperp_lt_pi

/-- Standing-hypothesis non-vacuity witness for Erratum 2 at `uBar = 1, αI = 1, βI = 0`. -/
theorem cyclic_standing_nonvacuous :
    ∃ uBar αI βI t₁ t₂ : ℝ, uBar ≠ 0 ∧ αI ≠ 0 ∧
      SatisfiesCrossingRel (Complex.I * (uBar : ℂ))
        (exactParallel uBar αI βI t₁ : ℂ) (exactPerp uBar αI βI t₁ : ℂ) ∧
      ¬ SatisfiesSpectralRel (Complex.I * (uBar : ℂ))
          (Complex.I * ((αI * t₁ + βI : ℝ) : ℂ))
          (exactParallel uBar αI βI t₁ : ℂ) (exactPerp uBar αI βI t₁ : ℂ) ∧
      |exactPerp uBar αI βI t₂| < |exactParallel uBar αI βI t₂| := by
  obtain ⟨t₁, ht₁⟩ := exact_arccos_spectralRel_false (uBar := 1) one_ne_zero one_ne_zero 0
  obtain ⟨t₂, ht₂⟩ := exact_arccos_regime_ineq_false (uBar := 1) one_ne_zero one_ne_zero 0
  exact ⟨1, 1, 0, t₁, t₂, one_ne_zero, one_ne_zero, exact_satisfiesCrossingRel one_ne_zero 1 0 t₁,
    ht₁, ht₂⟩

theorem sin_sq_exactParallel_lt_sin_sq_exactPerp {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    Real.sin (exactParallel uBar αI βI t) ^ 2 < Real.sin (exactPerp uBar αI βI t) ^ 2 := by
  have hcos_lt : Real.cos (αI * t + βI) ^ 2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (αI * t + βI), sq_pos_of_ne_zero hsin]
  rw [sin_exactParallel hu, sin_exactPerp hu, div_pow, div_pow, sq_abs, sq_abs, mul_pow]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos (exactDenom_pos hu _))
  exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero (sinh_ne_zero_of_ne_zero hu)) hcos_lt

theorem abs_exactParallel_lt_abs_exactPerp_of_sin_pos {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : 0 < Real.sin (αI * t + βI)) :
    |exactParallel uBar αI βI t| < |exactPerp uBar αI βI t| := by
  have hlt_arg : exactPerpCosArg uBar (αI * t + βI) < exactParallelCosArg uBar (αI * t + βI) := by
    rw [exactPerpCosArg_apply, exactParallelCosArg_apply, ← exactDenom_apply]
    exact div_lt_div_of_pos_right (lt_mul_of_one_lt_left hsin (one_lt_cosh_of_ne_zero hu))
      (exactDenom_pos hu _)
  have hlt := Real.strictAntiOn_arccos
    (abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le)
    (abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * t + βI))) hlt_arg
  rw [exactParallel_apply, exactPerp_apply, abs_of_nonneg (Real.arccos_nonneg _),
    abs_of_nonneg (Real.arccos_nonneg _)]
  exact hlt

theorem abs_pi_sub_exactParallel_lt_of_sin_neg {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : Real.sin (αI * t + βI) < 0) :
    |Real.pi - exactParallel uBar αI βI t| < |Real.pi - exactPerp uBar αI βI t| := by
  have hlt_arg : exactParallelCosArg uBar (αI * t + βI) < exactPerpCosArg uBar (αI * t + βI) := by
    rw [exactParallelCosArg_apply, exactPerpCosArg_apply, ← exactDenom_apply]
    exact div_lt_div_of_pos_right
      (by simpa using mul_lt_mul_of_neg_right (one_lt_cosh_of_ne_zero hu) hsin)
      (exactDenom_pos hu _)
  have hlt := Real.strictAntiOn_arccos
    (abs_le.mp (abs_exactParallelCosArg_le_one hu (αI * t + βI)))
    (abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le) hlt_arg
  rw [exactPerp_apply, exactParallel_apply,
    abs_of_nonneg (sub_nonneg.mpr (Real.arccos_le_pi _)),
    abs_of_nonneg (sub_nonneg.mpr (Real.arccos_le_pi _))]
  linarith

/-- Cosine coordinate $\cosh\bar{u}\sin\theta / D(\bar{u}, \theta)$ of the $S^1$-branch. -/
noncomputable def exactBranchCos (uBar θ : ℝ) : ℝ := exactParallelCosArg uBar θ
theorem exactBranchCos_def (uBar θ : ℝ) :
    exactBranchCos uBar θ = exactParallelCosArg uBar θ := by rfl
@[simp, grind =] theorem exactBranchCos_apply (uBar θ : ℝ) :
    exactBranchCos uBar θ = exactParallelCosArg uBar θ := by rfl

/-- Sine coordinate $\sinh\bar{u}\cos\theta / D(\bar{u}, \theta)$ of the $S^1$-branch. -/
noncomputable def exactBranchSin (uBar θ : ℝ) : ℝ :=
  Real.sinh uBar * Real.cos θ / exactDenom uBar θ
theorem exactBranchSin_def (uBar θ : ℝ) :
    exactBranchSin uBar θ = Real.sinh uBar * Real.cos θ / exactDenom uBar θ := by rfl
@[simp, grind =] theorem exactBranchSin_apply (uBar θ : ℝ) :
    exactBranchSin uBar θ = Real.sinh uBar * Real.cos θ / exactDenom uBar θ := by rfl

/-- Continuous unit-circle trajectory $e^{i g_\parallel(t)} \in S^1 \subset \mathbb{C}$. -/
noncomputable def exactBranchPoint (uBar θ : ℝ) : ℂ :=
  (exactBranchCos uBar θ : ℂ) + Complex.I * (exactBranchSin uBar θ : ℂ)
theorem exactBranchPoint_def (uBar θ : ℝ) :
    exactBranchPoint uBar θ =
      (exactBranchCos uBar θ : ℂ) + Complex.I * (exactBranchSin uBar θ : ℂ) := by rfl
@[simp, grind =] theorem exactBranchPoint_apply (uBar θ : ℝ) :
    exactBranchPoint uBar θ =
      (exactBranchCos uBar θ : ℂ) + Complex.I * (exactBranchSin uBar θ : ℂ) := by rfl

theorem exactBranchPoint_re (uBar θ : ℝ) :
    (exactBranchPoint uBar θ).re = exactBranchCos uBar θ := by
  rw [exactBranchPoint_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem exactBranchPoint_im (uBar θ : ℝ) :
    (exactBranchPoint uBar θ).im = exactBranchSin uBar θ := by
  rw [exactBranchPoint_apply]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add]

/-- Signed $S^1$-phase angle
$g_\parallel^{\mathrm{branch}}(t) = \arg(\mathrm{exactBranchPoint})$. -/
noncomputable def exactParallelPhase (uBar αI βI t : ℝ) : ℝ :=
  Complex.arg (exactBranchPoint uBar (αI * t + βI))
theorem exactParallelPhase_def (uBar αI βI t : ℝ) :
    exactParallelPhase uBar αI βI t = Complex.arg (exactBranchPoint uBar (αI * t + βI)) := by rfl
@[simp, grind =] theorem exactParallelPhase_apply (uBar αI βI t : ℝ) :
    exactParallelPhase uBar αI βI t = Complex.arg (exactBranchPoint uBar (αI * t + βI)) := by rfl

theorem exactBranchCos_sq_add_sin_sq {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    exactBranchCos uBar θ ^ 2 + exactBranchSin uBar θ ^ 2 = 1 := by
  rw [exactBranchCos_apply, exactBranchSin_apply]; linarith [one_sub_exactParallelCosArg_sq hu θ]

theorem norm_exactBranchPoint {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    ‖exactBranchPoint uBar θ‖ = 1 := by
  have hsq : ‖exactBranchPoint uBar θ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, exactBranchPoint_re, exactBranchPoint_im,
      ← sq, ← sq]
    exact exactBranchCos_sq_add_sin_sq hu θ
  nlinarith [norm_nonneg (exactBranchPoint uBar θ)]

theorem exactBranchPoint_ne_zero {uBar : ℝ} (hu : uBar ≠ 0) (θ : ℝ) :
    exactBranchPoint uBar θ ≠ 0 := fun h0 ↦ by
  have hn := norm_exactBranchPoint hu θ; rw [h0, norm_zero] at hn; norm_num at hn

theorem exactBranchPoint_continuous {uBar : ℝ} (hu : uBar ≠ 0) (αI βI : ℝ) :
    Continuous (fun t : ℝ ↦ exactBranchPoint uBar (αI * t + βI)) := by
  have hθ : Continuous (fun t : ℝ ↦ αI * t + βI) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hden : Continuous (fun t : ℝ ↦ exactDenom uBar (αI * t + βI)) :=
    (continuous_const.add ((Real.continuous_sin.comp hθ).pow 2)).sqrt
  have hden0 : ∀ t : ℝ, exactDenom uBar (αI * t + βI) ≠ 0 := fun t ↦ (exactDenom_pos hu _).ne'
  simp only [exactBranchPoint_apply, exactBranchCos_apply, exactParallelCosArg_apply,
    exactBranchSin_apply, ← exactDenom_apply]
  exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_sin.comp hθ)).div hden hden0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_cos.comp hθ)).div hden hden0)))

theorem cos_exactParallelPhase {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    Real.cos (exactParallelPhase uBar αI βI t) = exactParallelCosArg uBar (αI * t + βI) := by
  rw [exactParallelPhase_apply, Complex.cos_arg (exactBranchPoint_ne_zero hu _),
    exactBranchPoint_re, norm_exactBranchPoint hu, div_one, exactBranchCos_apply]

theorem sin_exactParallelPhase {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    Real.sin (exactParallelPhase uBar αI βI t) = exactBranchSin uBar (αI * t + βI) := by
  rw [exactParallelPhase_apply, Complex.sin_arg, exactBranchPoint_im,
    norm_exactBranchPoint hu, div_one]

/-- **Sharp Repair (b1)**: `exactParallelPhase` satisfies `SatisfiesCrossingRel` globally. -/
theorem exactBranch_satisfiesCrossingRel {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    SatisfiesCrossingRel (Complex.I * (uBar : ℂ))
      (exactParallelPhase uBar αI βI t : ℂ) (exactPerp uBar αI βI t : ℂ) := by
  rw [satisfiesCrossingRel_def, mul_comm Complex.I (uBar : ℂ), Complex.cos_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  congr 1
  have hperp := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  rw [exactPerp_apply, Real.cos_arccos hperp.1 hperp.2, cos_exactParallelPhase hu,
    exactPerpCosArg_apply, exactParallelCosArg_apply]; ring

/-- **Sharp Repair (b2)**: `exactParallelPhase` satisfies `SatisfiesSpectralRel` **globally for
all `t : ℝ`**. -/
theorem exactBranch_satisfiesSpectralRel {uBar : ℝ} (hu : uBar ≠ 0) (αI βI t : ℝ) :
    SatisfiesSpectralRel (Complex.I * (uBar : ℂ)) (Complex.I * ((αI * t + βI : ℝ) : ℂ))
      (exactParallelPhase uBar αI βI t : ℂ) (exactPerp uBar αI βI t : ℂ) := by
  rw [satisfiesSpectralRel_def, mul_comm Complex.I (uBar : ℂ), Complex.sin_mul_I,
    mul_comm Complex.I ((αI * t + βI : ℝ) : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_sin]
  have hperp := abs_le.mp (abs_exactPerpCosArg_lt_one hu (αI * t + βI)).le
  rw [exactPerp_apply, Real.cos_arccos hperp.1 hperp.2, sin_exactParallelPhase hu,
    exactPerpCosArg_apply, exactBranchSin_apply, ← exactDenom_apply]
  push_cast; ring

theorem exactBranchPoint_half_period_shift {αI : ℝ} (hα : αI ≠ 0) (uBar βI t : ℝ) :
    exactBranchPoint uBar (αI * (t + weakPhysicalPeriod αI) + βI) =
      -exactBranchPoint uBar (αI * t + βI) := by
  simp only [exactBranchPoint_apply, exactBranchCos_apply, exactParallelCosArg_apply,
    exactBranchSin_apply, ← exactDenom_apply]
  rcases phase_shift_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
  · rw [exactDenom_add_pi, Real.sin_add_pi, Real.cos_add_pi]; push_cast; ring
  · rw [exactDenom_sub_pi, Real.sin_sub_pi, Real.cos_sub_pi]; push_cast; ring

theorem exactBranchPoint_periodic (uBar αI βI : ℝ) :
    Function.Periodic (fun t : ℝ ↦ exactBranchPoint uBar (αI * t + βI))
      (exactPhysicalPeriod αI) := by
  intro t; by_cases hα : αI = 0
  · subst hα; simp
  · dsimp only
    rcases phase_shift_two_pi αI βI t hα with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · simp only [exactBranchPoint_apply, exactBranchCos_apply, exactParallelCosArg_apply,
        exactBranchSin_apply, exactDenom_apply, Real.sin_add_two_pi, Real.cos_add_two_pi]
    · simp only [exactBranchPoint_apply, exactBranchCos_apply, exactParallelCosArg_apply,
        exactBranchSin_apply, exactDenom_apply, Real.sin_sub_two_pi, Real.cos_sub_two_pi]

theorem exactParallelPhase_periodic (uBar αI βI : ℝ) :
    Function.Periodic (exactParallelPhase uBar αI βI) (exactPhysicalPeriod αI) := fun t ↦ by
  simp only [exactParallelPhase_apply, exactBranchPoint_periodic uBar αI βI t]

theorem exactParallelPhase_minimal_period {uBar αI βI T : ℝ} (hu : uBar ≠ 0) (hα : αI ≠ 0)
    (hT : 0 < T) (hper : Function.Periodic (exactParallelPhase uBar αI βI) T) :
    exactPhysicalPeriod αI ≤ T := by
  refine exactParallelCosArg_period_ge (βI := βI) hu hα hT fun t ↦ ?_
  have hcos := congrArg Real.cos (hper t)
  rwa [cos_exactParallelPhase hu, cos_exactParallelPhase hu] at hcos

theorem exactBranch_tan_eq {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    Real.tan (exactParallelPhase uBar αI βI t) =
      Real.tanh uBar * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI)) := by
  rw [Real.tan_eq_sin_div_cos, sin_exactParallelPhase hu, cos_exactParallelPhase hu,
    exactBranchSin_apply, exactParallelCosArg_apply, ← exactDenom_apply,
    div_div_div_cancel_right₀ (exactDenom_pos hu _).ne', Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos uBar).ne', hsin]

theorem exactBranch_tan_eq_weakCyclic {uBar h αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : Real.sin (αI * t + βI) ≠ 0) :
    ((h / 4) / Real.tanh uBar) * Real.tan (exactParallelPhase uBar αI βI t) =
      weakCyclicParallel h αI βI t := by
  have hth : Real.tanh uBar ≠ 0 :=
    (Real.tanh_eq_sinh_div_cosh uBar) ▸ div_ne_zero (sinh_ne_zero_of_ne_zero hu)
      (Real.cosh_pos uBar).ne'
  rw [exactBranch_tan_eq hu hsin, weakCyclicParallel_apply]; field_simp [hth]

theorem exactBranch_cot_eq {uBar θ : ℝ} (hu : uBar ≠ 0) (hcos : Real.cos θ ≠ 0) :
    exactBranchCos uBar θ / exactBranchSin uBar θ = (1 / Real.tanh uBar) * Real.tan θ := by
  rw [exactBranchCos_apply, exactParallelCosArg_apply, exactBranchSin_apply,
    ← exactDenom_apply, div_div_div_cancel_right₀ (exactDenom_pos hu θ).ne',
    Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
  field_simp [sinh_ne_zero_of_ne_zero hu, hcos]

theorem exactParallelPhase_eq_arctan_of_sin_pos {uBar αI βI t : ℝ} (hu : uBar ≠ 0)
    (hsin : 0 < Real.sin (αI * t + βI)) :
    exactParallelPhase uBar αI βI t =
      Real.arctan (Real.tanh uBar * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI))) := by
  set c := exactBranchCos uBar (αI * t + βI)
  set s := exactBranchSin uBar (αI * t + βI)
  have hc_pos : 0 < c := by
    rw [show c = exactParallelCosArg uBar (αI * t + βI) from rfl, exactParallelCosArg_apply,
      ← exactDenom_apply]
    exact div_pos (mul_pos (Real.cosh_pos uBar) hsin) (exactDenom_pos hu _)
  have hcs : c ^ 2 + s ^ 2 = 1 := exactBranchCos_sq_add_sin_sq hu _
  have hx : s / c = Real.tanh uBar * (Real.cos (αI * t + βI) / Real.sin (αI * t + βI)) := by
    rw [show s = exactBranchSin uBar (αI * t + βI) from rfl,
      show c = exactBranchCos uBar (αI * t + βI) from rfl, exactBranchSin_apply,
      exactBranchCos_apply, exactParallelCosArg_apply, ← exactDenom_apply,
      div_div_div_cancel_right₀ (exactDenom_pos hu _).ne', Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos uBar).ne', hsin.ne']
  let φ := Real.arctan (s / c)
  have hsqrt : √(1 + (s / c) ^ 2) = c⁻¹ := by
    have h1 : 1 + (s / c) ^ 2 = (c⁻¹) ^ 2 := by field_simp [hc_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (inv_pos.mpr hc_pos).le]
  have hcos_φ : Real.cos φ = c := by simp [φ, Real.cos_arctan, hsqrt]
  have hsin_φ : Real.sin φ = s := by simp [φ, Real.sin_arctan, hsqrt, div_inv_eq_mul, hc_pos.ne']
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (s / c), Real.pi_pos],
     by linarith [Real.arctan_lt_pi_div_two (s / c), Real.pi_pos]⟩
  have hpt : exactBranchPoint uBar (αI * t + βI) =
      Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I := by
    change (c : ℂ) + Complex.I * (s : ℂ) = _
    rw [← hcos_φ, ← hsin_φ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [exactParallelPhase_apply, hpt, Complex.arg_cos_add_sin_mul_I hφ_mem,
    show φ = Real.arctan (s / c) from rfl, hx]

theorem exactParallelPhase_weak_limit {αI βI t : ℝ} (hsin : 0 < Real.sin (αI * t + βI)) :
    Tendsto (fun uBar : ℝ ↦ exactParallelPhase uBar αI βI t / uBar)
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.cos (αI * t + βI) / Real.sin (αI * t + βI))) := by
  let c := Real.cos (αI * t + βI) / Real.sin (αI * t + βI)
  let g : ℝ → ℝ := fun uBar ↦ Real.arctan (Real.tanh uBar * c)
  have htanh : HasDerivAt Real.tanh 1 0 := by
    have hd := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
    simp only [Real.cosh_zero, Real.sinh_zero, mul_zero, sub_zero, one_mul,
      one_pow, div_one] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.tanh_eq_sinh_div_cosh])
  have hg : HasDerivAt g c 0 := by
    simpa [g, Real.tanh_zero, zero_mul] using (htanh.mul_const c).arctan
  have hlim : Tendsto (fun uBar : ℝ ↦ g uBar / uBar) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    simpa [g, Real.tanh_zero, zero_mul, Real.arctan_zero, sub_zero, div_eq_inv_mul] using
      hg.tendsto_slope_zero
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun uBar hu ↦ ?_))
  exact (congrArg (· / uBar)
    (exactParallelPhase_eq_arctan_of_sin_pos (by simpa using hu) hsin)).symm

theorem exactPerp_weak_limit {αI βI t : ℝ} (hsin : 0 < Real.sin (αI * t + βI)) :
    Tendsto (fun uBar : ℝ ↦ exactPerp uBar αI βI t / |uBar|)
      (nhdsWithin 0 {0}ᶜ) (nhds |1 / Real.sin (αI * t + βI)|) := by
  let θ := αI * t + βI; let gp : ℝ → ℝ := fun uBar ↦ exactPerp uBar αI βI t
  have hden0 : exactDenom 0 θ = Real.sin θ := by
    rw [exactDenom_apply, Real.sinh_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hsin.le]
  have hden_cont : Continuous (fun uBar : ℝ ↦ exactDenom uBar θ) :=
    ((Real.continuous_sinh.pow 2).add continuous_const).sqrt
  have hden_lim : Tendsto (fun uBar : ℝ ↦ exactDenom uBar θ) (nhdsWithin 0 {0}ᶜ)
      (nhds (Real.sin θ)) :=
    ((hden_cont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).trans_eq (by rw [hden0])
  have hgp_lim : Tendsto gp (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hdiv := (tendsto_const_nhds (x := Real.sin θ)).div hden_lim hsin.ne'
    rw [div_self hsin.ne'] at hdiv
    have harg_lim : Tendsto (fun uBar : ℝ ↦ exactPerpCosArg uBar θ)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
      hdiv.congr fun uBar ↦ by
        dsimp only [Pi.div_apply]; rw [exactPerpCosArg_apply, ← exactDenom_apply]
    simpa [gp, Function.comp_def, exactPerp_apply, θ, Real.arccos_one] using
      (Real.continuous_arccos.continuousAt.tendsto.comp harg_lim)
  have hgp_ne : ∀ᶠ uBar in nhdsWithin 0 {0}ᶜ, gp uBar ≠ 0 := by
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun uBar hu ↦ ?_)
    have hne : uBar ≠ 0 := by simpa using hu
    have hlt : exactPerpCosArg uBar θ < 1 := (abs_lt.mp (abs_exactPerpCosArg_lt_one hne θ)).2
    have hlo := (abs_le.mp (abs_exactPerpCosArg_lt_one hne θ).le).1
    have hpos : 0 < gp uBar := by
      rw [show gp uBar = Real.arccos (exactPerpCosArg uBar θ) from rfl, ← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨hlo, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    exact hpos.ne'
  have hx_sin : Tendsto (fun uBar : ℝ ↦ gp uBar / Real.sin (gp uBar))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hsl : Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [Real.sin_zero, Real.cos_zero, sub_zero, div_eq_inv_mul] using
        (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [inv_div, inv_one] using
      (hsl.comp (tendsto_nhdsWithin_iff.mpr ⟨hgp_lim, hgp_ne⟩)).inv₀ one_ne_zero
  have hsinh_slope : Tendsto (fun uBar : ℝ ↦ |Real.sinh uBar| / |uBar|)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hsl : Tendsto (fun uBar : ℝ ↦ Real.sinh uBar / uBar) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [Real.sinh_zero, Real.cosh_zero, sub_zero, div_eq_inv_mul] using
        (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simpa [Function.comp_def, abs_div, abs_one] using
      (continuous_abs.continuousAt.tendsto.comp hsl)
  have hprod : Tendsto (fun uBar : ℝ ↦
      (gp uBar / Real.sin (gp uBar)) * (|Real.sinh uBar| / |uBar|) * (exactDenom uBar θ)⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds |1 / Real.sin θ|) := by
    have h := (hx_sin.mul hsinh_slope).mul (hden_lim.inv₀ hsin.ne')
    rwa [one_mul, one_mul, ← one_div, ← abs_of_pos (one_div_pos.mpr hsin)] at h
  refine hprod.congr' (eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun uBar hu ↦ ?_))
  have hne : uBar ≠ 0 := by simpa using hu
  dsimp only [gp]; rw [sin_exactPerp hne, show αI * t + βI = θ from rfl]
  field_simp [abs_ne_zero.mpr (sinh_ne_zero_of_ne_zero hne), abs_ne_zero.mpr hne,
    (exactDenom_pos hne θ).ne']
  exact mul_div_cancel_right₀ _ (exactDenom_pos hne θ).ne'

/-! ### 5. Regime comparison: monotonic hyperbolic vs. cyclic trigonometric -/

theorem crossingRel_real_sin_sq_perp_lt_par {u gPar gPerp : ℝ} (hu : Real.sin u ≠ 0)
    (hperp : Real.cos gPerp ≠ 0) (hc : SatisfiesCrossingRel (u : ℂ) (gPar : ℂ) (gPerp : ℂ)) :
    Real.sin gPerp ^ 2 < Real.sin gPar ^ 2 := by
  rw [satisfiesCrossingRel_def, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_cos, ← Complex.ofReal_mul] at hc
  have hcr : Real.cos u * Real.cos gPerp = Real.cos gPar := Complex.ofReal_inj.mp hc
  have hcu : Real.cos u ^ 2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq u, sq_pos_of_ne_zero hu]
  have hcos_lt : Real.cos gPar ^ 2 < Real.cos gPerp ^ 2 := by
    rw [← hcr, mul_pow]; exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hperp) hcu
  linarith [Real.cos_sq_add_sin_sq gPar, Real.cos_sq_add_sin_sq gPerp]

theorem crossingRel_imag_sin_sq_par_lt_perp {uBar gPar gPerp : ℝ} (hu : uBar ≠ 0)
    (hperp : Real.cos gPerp ≠ 0)
    (hc : SatisfiesCrossingRel (Complex.I * (uBar : ℂ)) (gPar : ℂ) (gPerp : ℂ)) :
    Real.sin gPar ^ 2 < Real.sin gPerp ^ 2 := by
  rw [satisfiesCrossingRel_def, mul_comm Complex.I (uBar : ℂ), Complex.cos_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_mul] at hc
  have hcr : Real.cosh uBar * Real.cos gPerp = Real.cos gPar := Complex.ofReal_inj.mp hc
  have hch : 1 < Real.cosh uBar ^ 2 := by
    linarith [Real.cosh_sq uBar, sq_pos_of_ne_zero (sinh_ne_zero_of_ne_zero hu)]
  have hcos_lt : Real.cos gPerp ^ 2 < Real.cos gPar ^ 2 := by
    rw [← hcr, mul_pow]; exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero hperp) hch
  linarith [Real.cos_sq_add_sin_sq gPar, Real.cos_sq_add_sin_sq gPerp]

/-- Baxter's anisotropy invariant splits the hyperbolic XXZ matrix (`|cos u| < 1` for real `u`)
from the trigonometric XXZ matrix (`1 < cosh uBar` for imaginary `I * uBar`). -/
theorem xxzRMatrix_anisotropy_real_vs_trig {u uBar θ lam : ℝ} (hu : Real.sin u ≠ 0)
    (huBar : uBar ≠ 0) (hlam : Real.sinh lam ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (1 + SixVertex.xxzRMatrix u lam (0, 1) (0, 1) ^ 2 -
        SixVertex.xxzRMatrix u lam (0, 1) (1, 0) ^ 2) /
      (2 * SixVertex.xxzRMatrix u lam (0, 1) (0, 1)) = (Real.cos u : ℂ) ∧
      |Real.cos u| < 1 ∧
    (1 + SixVertex.xxzTrigRMatrix uBar θ (0, 1) (0, 1) ^ 2 -
        SixVertex.xxzTrigRMatrix uBar θ (0, 1) (1, 0) ^ 2) /
      (2 * SixVertex.xxzTrigRMatrix uBar θ (0, 1) (0, 1)) = (Real.cosh uBar : ℂ) ∧
      1 < Real.cosh uBar := by
  have hden1 : Complex.sinh ((lam : ℂ) + Complex.I * (u : ℂ)) ≠ 0 := fun hz ↦ by
    rw [mul_comm Complex.I (u : ℂ), Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.zero_im] at him
    exact hu ((mul_eq_zero.mp him).resolve_left (Real.cosh_pos lam).ne')
  have h1 := SixVertex.xxzRMatrix_anisotropy (u := (u : ℂ)) (lam := (lam : ℂ))
    (by rw [← Complex.ofReal_sinh]; exact Complex.ofReal_ne_zero.mpr hlam) hden1
  have hs1 : Complex.sinh (Complex.I * (θ : ℂ)) ≠ 0 := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.sinh_mul_I, ← Complex.ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
  have hs2 :
      Complex.sinh (Complex.I * (θ : ℂ) + Complex.I * (Complex.I * (uBar : ℂ))) ≠ 0 := by
    rw [show Complex.I * (θ : ℂ) + Complex.I * (Complex.I * (uBar : ℂ)) =
        ((θ : ℂ) + Complex.I * (uBar : ℂ)) * Complex.I by ring, Complex.sinh_mul_I]
    exact mul_ne_zero (sin_ofReal_add_I_mul_ne_zero huBar) Complex.I_ne_zero
  have h2 := SixVertex.xxzRMatrix_anisotropy (u := Complex.I * (uBar : ℂ))
    (lam := Complex.I * (θ : ℂ)) hs1 hs2
  have hcu : |Real.cos u| < 1 := by
    have hsq : Real.cos u ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq u, sq_pos_of_ne_zero hu]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hij : (0 : Fin 2) ≠ 1 := by decide
  rw [SixVertex.xxzRMatrix_apply_diag _ _ hij, SixVertex.xxzRMatrix_apply_swap _ _ hij,
    SixVertex.xxzTrigRMatrix_def, SixVertex.xxzRMatrix_apply_diag _ _ hij,
    SixVertex.xxzRMatrix_apply_swap _ _ hij]
  refine ⟨by rwa [← Complex.ofReal_cos] at h1, hcu,
    h2.trans (by rw [mul_comm Complex.I (uBar : ℂ), Complex.cos_mul_I, ← Complex.ofReal_cosh]),
    one_lt_cosh_of_ne_zero huBar⟩

theorem afPar_strictAntiOn {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    StrictAntiOn (afPar c ℓ₀) (Set.Ioi ℓ₀) :=
  gPar_strictAntiOn_of_isBKTFlow (convex_Ioi ℓ₀) (afTrajectory_isBKTFlowOn hc ℓ₀)
    fun _ hℓ ↦ (afTrajectory_regime hc (interior_subset hℓ)).2.ne'

theorem wcPar_strictAntiOn {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    StrictAntiOn (wcPar c ℓ₀) (Set.Iio ℓ₀) :=
  gPar_strictAntiOn_of_isBKTFlow (convex_Iio ℓ₀) (wcTrajectory_isBKTFlowOn hc ℓ₀)
    fun _ hℓ ↦ (wcTrajectory_regime hc (interior_subset hℓ)).2.ne'

theorem afPar_not_periodic_on_Ioi {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ ℓ ∈ Set.Ioi ℓ₀, afPar c ℓ₀ (ℓ + T) ≠ afPar c ℓ₀ ℓ :=
  ⟨ℓ₀ + 1, by simp, ((afPar_strictAntiOn hc ℓ₀) (by simp)
    (by simp [show ℓ₀ < ℓ₀ + 1 + T by linarith]) (by linarith)).ne⟩

theorem wcPar_not_periodic_on_Iio {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ ℓ ∈ Set.Iio ℓ₀, wcPar c ℓ₀ (ℓ - T) ≠ wcPar c ℓ₀ ℓ :=
  ⟨ℓ₀ - 1, by simp, ((wcPar_strictAntiOn hc ℓ₀)
    (by simp [show ℓ₀ - 1 - T < ℓ₀ by linarith]) (by simp) (by linarith)).ne.symm⟩

end Papers.arxiv_2609_34248
