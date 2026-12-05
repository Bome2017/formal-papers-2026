module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Timoteo Carletti,
   Kevin P. O'Keeffe, "Delay-induced multistability in one-dimensional swarmalators with common
   intrinsic frequency", arXiv:2609.36293 (v1), https://arxiv.org/abs/2609.36293. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36293.Asynchronous
public import Papers.arxiv_2609_36293.Synchronized
public import Papers.arxiv_2609_36293.PhaseWave

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delay-Induced Bistability, Tristability, and Perturbation Norms

This module formalizes Section I (`Introduction`), Section III (`Numerics`, Table I),
Section V (`Discussion`, Fig. 3(d)), and Appendix D (`Numerical robustness, perturbation, and
convergence checks`, Eqs. (D1)–(D3)) of Rommel Tchinda Djeudjo, Timoteo Carletti, and
K. P. O'Keeffe, *Delay-induced multistability in one-dimensional swarmalators with common
intrinsic frequency* (`arXiv:2609.36293v1`).

## Main declarations

* `isAsyncActiveStable_zero_delay_iff`, `isSyncBranchStable_zero_delay_iff`, and
  `zero_delay_pairwise_disjoint`: exact zero-delay stability windows $K < 0$, $0 < K < J$, and
  $K > J$ for $J > 0$, and proof that the three canonical branches are pairwise mutually exclusive
  at $\tau = 0$.
* `exists_async_sync_bistable_repulsive_benchmark` and `exists_async_sync_bistable_repulsive`:
  simultaneous linear stability of the asynchronous state and a rotating synchronized branch in
  the doubly repulsive regime $0 < J$, $K < -J$ ($J' < 0$, $K' < 0$), verified at the Table I
  benchmark $(J, K, \omega, \tau) = (1, -8 / 5, \pi / 2, 1 / 2)$.
* `IsTristablePoint` and `exists_tristable_point_repulsive`: simultaneous linear stability of all
  three canonical branches (asynchronous, rotating synchronized, and phase wave) in the doubly
  repulsive regime $0 < J$, $K < -J$.
* `syncPerturbNorm`, `pwPerturbNorm`, and `asyncPerturbNorm`: Appendix D direct perturbation norms
  $\Delta_{\mathrm{sync}}$, $\Delta_{\mathrm{pw}}$, and $\Delta_{\mathrm{async}}$ (Eqs. (D1)–(D3)),
  together with nonnegativity and exact vanishing on the canonical collective states.

## Source correspondence

* Sections I, III (Table I), V (Fig. 3(d)), and Appendix D (Eqs. (D1)–(D3)),
  `OKeeffeEtAl.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36293

open Complex Real

/-! ### Zero-Delay Mutual Exclusion of Canonical Branches (Sections I and V) -/

/-- At zero delay $\tau = 0$, the asynchronous state is active-mode linearly stable if and only if
$K < 0$. -/
theorem isAsyncActiveStable_zero_delay_iff (K ω : ℝ) :
    IsAsyncActiveStable K ω 0 ↔ K < 0 := by
  constructor
  · intro hstab
    by_contra hK
    push Not at hK
    rcases eq_or_lt_of_le hK with rfl | hpos
    · have hchar : asyncCharEq 0 ω 0 (-Complex.I * (ω : ℂ)) := by
        rw [asyncCharEq_iff]
        simp
      have hre := hstab (-Complex.I * (ω : ℂ)) hchar
      simp at hre
    · exact not_isAsyncActiveStable_zero_delay_of_pos hpos ω hstab
  · intro hK lam hchar
    rw [asyncCharEq_iff] at hchar
    have hre := congr_arg Complex.re hchar
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_self, add_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hre
    linarith

/-- At zero delay $\tau = 0$ and $J > 0$, a synchronized branch is linearly stable if and only if
$J < K$. -/
theorem isSyncBranchStable_zero_delay_iff {J : ℝ} (hJ : 0 < J) (K Ω : ℝ) :
    IsSyncBranchStable J K 0 Ω ↔ J < K := by
  rw [isSyncBranchStable_def, syncCos_def]
  simp only [mul_zero, Real.cos_zero, one_mul]
  constructor
  · rintro ⟨_, hKmJ⟩
    linarith
  · intro hJK
    exact ⟨by linarith, by linarith⟩

/-- At zero delay $\tau = 0$ and $J > 0$, the three canonical stability regimes---asynchronous
($K < 0$), phase wave ($0 < K < J$), and synchronized ($K > J$)---are pairwise disjoint. -/
theorem zero_delay_pairwise_disjoint {J : ℝ} (hJ : 0 < J) (K ω Ω Ω_ξ : ℝ) :
    ¬ (IsAsyncActiveStable K ω 0 ∧ IsPwBranchStable J K 0 Ω_ξ 0) ∧
      ¬ (IsAsyncActiveStable K ω 0 ∧ IsSyncBranchStable J K 0 Ω) ∧
      ¬ (IsPwBranchStable J K 0 Ω_ξ 0 ∧ IsSyncBranchStable J K 0 Ω) := by
  rw [isAsyncActiveStable_zero_delay_iff, isPwBranchStable_zero_delay_iff hJ,
    isSyncBranchStable_zero_delay_iff hJ]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, _⟩; linarith
  · rintro ⟨h1, h2⟩; linarith
  · rintro ⟨⟨_, h1⟩, h2⟩; linarith

/-! ### Bistability in the Doubly Repulsive Negative-$K$ Regime (Section V and Table I) -/

/-- At the Table I / Fig. 1 benchmark point $(J, K, \omega, \tau) = (1, -8 / 5, \pi / 2, 1 / 2)$,
both physical couplings $J' = K + J = -3 / 5 < 0$ and $K' = K - J = -13 / 5 < 0$ are strictly
repulsive, and both the asynchronous branch and a rotating synchronized branch are simultaneously
linearly stable. -/
theorem exists_async_sync_bistable_repulsive_benchmark :
    origSpatialCoupling 1 (-8 / 5) < 0 ∧
      origPhaseCoupling 1 (-8 / 5) < 0 ∧
      IsAsyncActiveStable (-8 / 5) (Real.pi / 2) (1 / 2) ∧
      (∃ Ω : ℝ,
        syncSelfConsistency 1 (-8 / 5) (Real.pi / 2) (1 / 2) Ω ∧
          IsSyncBranchStable 1 (-8 / 5) (1 / 2) Ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [origSpatialCoupling_def]; norm_num
  · rw [origPhaseCoupling_def]; norm_num
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    refine isAsyncActiveStable_of_asyncNegStrip (by linarith) ?_
    rw [asyncNegStrip_iff]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · convert exists_stable_sync_at_repulsive_benchmark using 4 <;> norm_num

/-- Delay-induced asynchronous/synchronized bistability in the doubly repulsive regime: there
exist parameters $(J, K, \omega, \tau)$ with $0 < J$, $K < -J$ ($J' < 0$, $K' < 0$), $\omega > 0$,
and $\tau > 0$ at which both the asynchronous state and a rotating synchronized branch are
linearly stable. -/
theorem exists_async_sync_bistable_repulsive :
    ∃ J K ω τ : ℝ,
      0 < J ∧ K < -J ∧
        origSpatialCoupling J K < 0 ∧ origPhaseCoupling J K < 0 ∧
        0 < ω ∧ 0 < τ ∧
        IsAsyncActiveStable K ω τ ∧
        (∃ Ω : ℝ, syncSelfConsistency J K ω τ Ω ∧ IsSyncBranchStable J K τ Ω) := by
  obtain ⟨hJ', hK', hasync, hsync⟩ := exists_async_sync_bistable_repulsive_benchmark
  exact ⟨1, -8 / 5, Real.pi / 2, 1 / 2, by norm_num, by norm_num, hJ', hK',
    by linarith [Real.pi_pos], by norm_num, hasync, hsync⟩

/-! ### Full Tristability Theorem in the Doubly Repulsive Regime (Abstract, Sections I & V) -/

/-- A parameter tuple $(J, K, \omega, \tau)$ is *tristable* when the asynchronous branch, a
rotating synchronized branch, and a phase-wave branch are all simultaneously linearly stable. -/
def IsTristablePoint (J K ω τ : ℝ) : Prop :=
  IsAsyncActiveStable K ω τ ∧
    (∃ Ω : ℝ, syncSelfConsistency J K ω τ Ω ∧ IsSyncBranchStable J K τ Ω) ∧
    (∃ q : ℝ, pwBranchEq1 K ω τ q ∧ IsPwBranchStable J K τ (pwUniformFreq1 J ω q) q)

theorem isTristablePoint_def (J K ω τ : ℝ) :
    IsTristablePoint J K ω τ ↔
      IsAsyncActiveStable K ω τ ∧
        (∃ Ω : ℝ, syncSelfConsistency J K ω τ Ω ∧ IsSyncBranchStable J K τ Ω) ∧
        (∃ q : ℝ, pwBranchEq1 K ω τ q ∧ IsPwBranchStable J K τ (pwUniformFreq1 J ω q) q) :=
  Iff.rfl

private lemma sqrt_three_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  constructor
  · have h1 : (173 / 100 : ℝ) = Real.sqrt ((173 / 100) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num)]
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h2 : (174 / 100 : ℝ) = Real.sqrt ((174 / 100) ^ 2) := by
      rw [Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma tristable_param_bounds :
    let ε : ℝ := 400 * Real.pi / (3 * Real.sqrt 3)
    let M : ℝ := 1 + ε
    let a : ℝ := M * (1 / 100)
    (240 : ℝ) < ε ∧ (241 / 100 : ℝ) < a ∧ a < 244 / 100 := by
  intro ε M a
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hε_lo : (240 : ℝ) < ε := by
    dsimp [ε]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have ha_lo : (241 / 100 : ℝ) < a := by
    dsimp [a, M, ε]
    have hdiv : (240 : ℝ) < 400 * Real.pi / (3 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have ha_hi : a < 244 / 100 := by
    dsimp [a, M, ε]
    have hdiv : 400 * Real.pi / (3 * Real.sqrt 3) < 243 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨hε_lo, ha_lo, ha_hi⟩

private lemma rescaled_pw_root_case_large_norm {a η : ℝ} {z : ℂ}
    (ha_pos : 0 < a) (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / 2) (hx : 0 ≤ z.re)
    (hnorm : 121 / 100 ≤ ‖z‖) :
    2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z) ≠ 0 := by
  intro heq
  let E : ℂ := Complex.exp (-(a : ℂ) * z)
  have hE_le : ‖E‖ ≤ 1 := by
    dsimp [E]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(a : ℂ) * z).re = -a * z.re := by simp
    rw [hre]
    nlinarith
  have hquad_eq : 2 * z ^ 2 + z = -(z + (η : ℂ)) * E := by
    linear_combination heq
  have hlhs : ‖z‖ * (2 * ‖z‖ - 1) ≤ ‖2 * z ^ 2 + z‖ := by
    have hfac : 2 * z ^ 2 + z = z * (2 * z + 1) := by ring
    rw [hfac, norm_mul]
    have htri : 2 * ‖z‖ - 1 ≤ ‖2 * z + 1‖ := by
      have h1 : ‖(2 : ℂ) * z‖ ≤ ‖2 * z + 1‖ + ‖(1 : ℂ)‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (2 * z + 1) 1
      rw [norm_mul, Complex.norm_ofNat, norm_one] at h1
      linarith
    exact mul_le_mul_of_nonneg_left htri (norm_nonneg z)
  have hrhs : ‖-(z + (η : ℂ)) * E‖ ≤ ‖z‖ + 1 / 2 := by
    rw [norm_mul, norm_neg]
    have hzη : ‖z + (η : ℂ)‖ ≤ ‖z‖ + 1 / 2 := by
      calc
        ‖z + (η : ℂ)‖ ≤ ‖z‖ + ‖(η : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + |η| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖z‖ + 1 / 2 := by
              rw [abs_of_nonneg hη_nonneg]
              linarith
    calc
      ‖z + (η : ℂ)‖ * ‖E‖ ≤ ‖z + (η : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hE_le (norm_nonneg _)
      _ = ‖z + (η : ℂ)‖ := mul_one _
      _ ≤ ‖z‖ + 1 / 2 := hzη
  rw [hquad_eq] at hlhs
  nlinarith

private lemma rescaled_pw_root_case_large_im {a η : ℝ} {z : ℂ}
    (ha_pos : 0 < a) (hη_lo : 49999 / 100000 < η) (hη_le : η ≤ 1 / 2)
    (hx : 0 ≤ z.re) (hy : 65 / 100 ≤ |z.im|) :
    2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z) ≠ 0 := by
  intro heq
  let E : ℂ := Complex.exp (-(a : ℂ) * z)
  have hE_le : ‖E‖ ≤ 1 := by
    dsimp [E]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(a : ℂ) * z).re = -a * z.re := by simp
    rw [hre]
    nlinarith
  have hid : (2 * z + 1) * (z + (1 / 2 : ℂ) * E) = (((1 / 2 - η : ℝ) : ℂ)) * E := by
    have h0 : 2 * z ^ 2 + z + (z + (η : ℂ)) * E = 0 := heq
    push_cast
    linear_combination h0
  have hnorm_eq := congr_arg norm hid
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  have h1 : 13 / 10 ≤ ‖2 * z + 1‖ := by
    have him : |(2 * z + 1).im| ≤ ‖2 * z + 1‖ := Complex.abs_im_le_norm _
    have him_eq : (2 * z + 1).im = 2 * z.im := by simp
    rw [him_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at him
    linarith
  have h2 : 15 / 100 ≤ ‖z + (1 / 2 : ℂ) * E‖ := by
    have hz_ge : 65 / 100 ≤ ‖z‖ := le_trans hy (Complex.abs_im_le_norm z)
    have hhalf_le : ‖(1 / 2 : ℂ) * E‖ ≤ 1 / 2 := by
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
        rw [← this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [hhalf]
      nlinarith
    have htri : ‖z‖ ≤ ‖z + (1 / 2 : ℂ) * E‖ + ‖(1 / 2 : ℂ) * E‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (z + (1 / 2 : ℂ) * E) ((1 / 2 : ℂ) * E)
    linarith
  have hrhs : |1 / 2 - η| * ‖E‖ < 1 / 10000 := by
    have habs : |1 / 2 - η| = 1 / 2 - η := abs_of_nonneg (by linarith)
    rw [habs]
    nlinarith [norm_nonneg E]
  nlinarith

private lemma rescaled_pw_root_case_small_im {a η : ℝ} {z : ℂ}
    (ha_lo : 241 / 100 < a) (ha_hi : a < 244 / 100)
    (hη_lo : 49999 / 100000 < η) (hx : 0 ≤ z.re) (hy : |z.im| ≤ 28 / 100) :
    2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z) ≠ 0 := by
  intro heq
  have hre := congr_arg Complex.re heq
  have hexp_re : (Complex.exp (-(a : ℂ) * z)).re =
      Real.exp (-a * z.re) * Real.cos (a * z.im) := by
    rw [Complex.exp_re]
    have hr : (-(a : ℂ) * z).re = -a * z.re := by simp
    have hi : (-(a : ℂ) * z).im = -(a * z.im) := by simp
    rw [hr, hi, Real.cos_neg]
  have hexp_im : (Complex.exp (-(a : ℂ) * z)).im =
      -Real.exp (-a * z.re) * Real.sin (a * z.im) := by
    rw [Complex.exp_im]
    have hr : (-(a : ℂ) * z).re = -a * z.re := by simp
    have hi : (-(a : ℂ) * z).im = -(a * z.im) := by simp
    rw [hr, hi, Real.sin_neg]
    ring
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, sub_zero, add_zero,
    hexp_re, hexp_im, Complex.zero_re] at hre
  have hθ_abs : |a * z.im| ≤ 7 / 10 := by
    rw [abs_mul, abs_of_pos (by linarith)]
    have hy0 := abs_nonneg z.im
    nlinarith
  have hcos_ge : 3 / 4 ≤ Real.cos (a * z.im) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a * z.im)
    have hsq : (a * z.im) ^ 2 ≤ (7 / 10) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (a * z.im)]
    linarith
  have hysin_nonneg : 0 ≤ z.im * Real.sin (a * z.im) := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [abs_le] at hθ_abs
    rcases le_or_gt 0 z.im with hy_pos | hy_neg
    · exact mul_nonneg hy_pos (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith))
    · have hsin_neg : Real.sin (a * z.im) ≤ 0 := by
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(a * z.im))
          (by nlinarith) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hy_neg.le hsin_neg
  have hexp_pos : 0 < Real.exp (-a * z.re) := Real.exp_pos _
  have hinner : 36 / 100 ≤ (z.re + η) * Real.cos (a * z.im) + z.im * Real.sin (a * z.im) := by
    nlinarith
  have hysq : z.im ^ 2 ≤ (28 / 100) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z.im]
  rcases le_or_gt (16 / 100 : ℝ) z.re with hx_big | hx_small
  · have hpoly : 0 < 2 * (z.re * z.re - z.im * z.im) + z.re := by nlinarith
    have hexp_term : 0 < Real.exp (-a * z.re) *
        ((z.re + η) * Real.cos (a * z.im) + z.im * Real.sin (a * z.im)) :=
      mul_pos hexp_pos (by linarith)
    linarith
  · have hzre_sq : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    have hexp_ge : 6 / 10 ≤ Real.exp (-a * z.re) := by
      have h1 := Real.add_one_le_exp (-a * z.re)
      nlinarith
    have hexp_term : 216 / 1000 ≤ Real.exp (-a * z.re) *
        ((z.re + η) * Real.cos (a * z.im) + z.im * Real.sin (a * z.im)) := by
      nlinarith
    linarith

private lemma rescaled_pw_root_case_mid_im {a η : ℝ} {z : ℂ}
    (ha_lo : 241 / 100 < a) (ha_hi : a < 244 / 100)
    (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / 2) (hx : 0 ≤ z.re)
    (hy_lo : 28 / 100 ≤ |z.im|) (hy_hi : |z.im| ≤ 65 / 100) :
    2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z) ≠ 0 := by
  intro heq
  have him := congr_arg Complex.im heq
  have hexp_re : (Complex.exp (-(a : ℂ) * z)).re =
      Real.exp (-a * z.re) * Real.cos (a * z.im) := by
    rw [Complex.exp_re]
    have hr : (-(a : ℂ) * z).re = -a * z.re := by simp
    have hi : (-(a : ℂ) * z).im = -(a * z.im) := by simp
    rw [hr, hi, Real.cos_neg]
  have hexp_im : (Complex.exp (-(a : ℂ) * z)).im =
      -Real.exp (-a * z.re) * Real.sin (a * z.im) := by
    rw [Complex.exp_im]
    have hr : (-(a : ℂ) * z).re = -a * z.re := by simp
    have hi : (-(a : ℂ) * z).im = -(a * z.im) := by simp
    rw [hr, hi, Real.sin_neg]
    ring
  simp only [Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, add_zero,
    hexp_re, hexp_im, Complex.zero_im] at him
  set θ : ℝ := a * |z.im|
  have ha_pos : 0 < a := by linarith
  have hy_pos_abs : 0 < |z.im| := by linarith
  have hθ_lo : 67 / 100 ≤ θ := by
    calc
      (67 / 100 : ℝ) ≤ (241 / 100) * (28 / 100) := by norm_num
      _ ≤ a * |z.im| := mul_le_mul ha_lo.le hy_lo (by norm_num) (by linarith)
  have hθ_hi : θ ≤ 159 / 100 := by
    calc
      a * |z.im| ≤ (244 / 100) * (65 / 100) :=
        mul_le_mul ha_hi.le hy_hi (abs_nonneg _) (by norm_num)
      _ ≤ 159 / 100 := by norm_num
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hcos_eq : Real.cos (a * z.im) = Real.cos θ := by
    dsimp [θ]
    rcases le_or_gt 0 z.im with hy_pos | hy_neg
    · rw [abs_of_nonneg hy_pos]
    · rw [abs_of_neg hy_neg, mul_neg, Real.cos_neg]
  have hsin_abs : |z.im| * Real.sin θ = z.im * Real.sin (a * z.im) := by
    dsimp [θ]
    rcases le_or_gt 0 z.im with hy_pos | hy_neg
    · rw [abs_of_nonneg hy_pos]
    · rw [abs_of_neg hy_neg, mul_neg, Real.sin_neg]
      ring
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hexp_pos : 0 < Real.exp (-a * z.re) := Real.exp_pos _
  have hexp_le : Real.exp (-a * z.re) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hsin_le_θ : Real.sin θ ≤ θ := (Real.sin_lt (by linarith)).le
  have hterm_x : Real.exp (-a * z.re) * z.re * Real.sin θ ≤ (244 / 100) * z.re * |z.im| := by
    calc
      Real.exp (-a * z.re) * z.re * Real.sin θ
          ≤ (1 * z.re) * θ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_le hx) hsin_le_θ hsin_pos.le
              (by positivity)
      _ = (a * z.re) * |z.im| := by dsimp [θ]; ring
      _ ≤ ((244 / 100) * z.re) * |z.im| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_hi.le hx) (abs_nonneg _)
      _ = (244 / 100) * z.re * |z.im| := by ring
  have hkey : 0 < |z.im| + Real.exp (-a * z.re) * |z.im| * Real.cos θ -
      Real.exp (-a * z.re) * η * Real.sin θ := by
    rcases le_or_gt |z.im| (40 / 100) with h40 | h40
    · have hθ_le40 : θ ≤ 98 / 100 := by
        calc
          a * |z.im| ≤ (244 / 100) * (40 / 100) :=
            mul_le_mul ha_hi.le h40 (abs_nonneg _) (by norm_num)
          _ ≤ 98 / 100 := by norm_num
      have hθ_le1 : |θ| ≤ 1 := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hθ_sq : θ ^ 2 ≤ 1 := by
        have h1 : θ * θ ≤ 1 * 1 :=
          mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
        linarith
      have hcos_ge : 1 / 2 ≤ Real.cos θ := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
        linarith
      have hsb := Real.sin_bound hθ_le1
      rw [abs_le] at hsb
      have hθ_abs : |θ| = θ := abs_of_pos (by linarith)
      rw [hθ_abs] at hsb
      have hθ_sq_lo : (67 / 100 : ℝ) ^ 2 ≤ θ ^ 2 := by
        have h1 : (67 / 100 : ℝ) * (67 / 100) ≤ θ * θ :=
          mul_le_mul hθ_lo hθ_lo (by norm_num) (by linarith)
        linarith
      have hθ3 : (67 / 100 : ℝ) ^ 2 * θ ≤ θ ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_right hθ_sq_lo (by linarith : 0 ≤ θ)
        linarith
      have hθ4 : θ ^ 4 ≤ 1 := by
        have h1 : θ ^ 2 * θ ^ 2 ≤ 1 * 1 := mul_le_mul hθ_sq hθ_sq (sq_nonneg _) zero_le_one
        linarith
      have hθ5 : θ ^ 5 ≤ θ := by
        have h1 := mul_le_mul_of_nonneg_right hθ4 (by linarith : 0 ≤ θ)
        linarith
      have hsin_sharp : Real.sin θ ≤ (94 / 100) * θ := by linarith
      have hη_term : Real.exp (-a * z.re) * η * Real.sin θ ≤ (1147 / 1000) * |z.im| := by
        have h1 : Real.exp (-a * z.re) * η ≤ 1 * (1 / 2) :=
          mul_le_mul hexp_le hη_le hη_nonneg zero_le_one
        calc
          Real.exp (-a * z.re) * η * Real.sin θ
              ≤ (1 * (1 / 2)) * ((94 / 100) * θ) :=
                mul_le_mul h1 hsin_sharp hsin_pos.le (by norm_num)
          _ = ((47 / 100) * a) * |z.im| := by dsimp [θ]; ring
          _ ≤ ((47 / 100) * (244 / 100)) * |z.im| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ (1147 / 1000) * |z.im| :=
                mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have hcos_term : (1 / 2) * (Real.exp (-a * z.re) * |z.im|) ≤
          Real.exp (-a * z.re) * |z.im| * Real.cos θ := by
        have h1 :=
          mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ Real.exp (-a * z.re) * |z.im|)
        linarith
      rcases le_or_gt (3 / 10 : ℝ) (Real.exp (-a * z.re)) with hexp_big | hexp_small
      · have hprod : (3 / 10) * |z.im| ≤ Real.exp (-a * z.re) * |z.im| :=
          mul_le_mul_of_nonneg_right hexp_big (abs_nonneg _)
        linarith
      · have hη_small : Real.exp (-a * z.re) * η * Real.sin θ ≤ (37 / 100) * |z.im| := by
          have h1 : Real.exp (-a * z.re) * η ≤ (3 / 10) * (1 / 2) :=
            mul_le_mul hexp_small.le hη_le hη_nonneg (by norm_num)
          calc
            Real.exp (-a * z.re) * η * Real.sin θ
                ≤ ((3 / 10) * (1 / 2)) * θ :=
                  mul_le_mul h1 hsin_le_θ hsin_pos.le (by norm_num)
            _ = ((3 / 20) * a) * |z.im| := by dsimp [θ]; ring
            _ ≤ ((3 / 20) * (244 / 100)) * |z.im| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ ≤ (37 / 100) * |z.im| :=
                  mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
        have hcos_nonneg : 0 ≤ Real.exp (-a * z.re) * |z.im| * Real.cos θ := by positivity
        linarith
    · rcases le_or_gt |z.im| (50 / 100) with h50 | h50
      · have hθ_b : θ ≤ 122 / 100 := by
          calc
            a * |z.im| ≤ (244 / 100) * (50 / 100) :=
              mul_le_mul ha_hi.le h50 (abs_nonneg _) (by norm_num)
            _ ≤ 122 / 100 := by norm_num
        have hθ_sq_b : θ ^ 2 ≤ (122 / 100) ^ 2 := by
          have h1 : θ * θ ≤ (122 / 100) * (122 / 100) :=
            mul_le_mul hθ_b hθ_b (by linarith) (by norm_num)
          linarith
        have hcos_ge : 1 / 4 ≤ Real.cos θ := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
          linarith
        have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
        have hdiff_lo : -(2 / 5 : ℝ) ≤ |z.im| * Real.cos θ - η * Real.sin θ := by
          have h1 : (40 / 100 : ℝ) * (1 / 4) ≤ |z.im| * Real.cos θ :=
            mul_le_mul h40.le hcos_ge (by norm_num) (abs_nonneg _)
          have h2 : η * Real.sin θ ≤ (1 / 2) * 1 :=
            mul_le_mul hη_le hsin_le1 hsin_pos.le (by norm_num)
          linarith
        have hexp_diff : -(2 / 5 : ℝ) ≤
            Real.exp (-a * z.re) * (|z.im| * Real.cos θ - η * Real.sin θ) := by
          calc
            -(2 / 5 : ℝ) = 1 * (-(2 / 5 : ℝ)) := by ring
            _ ≤ Real.exp (-a * z.re) * (-(2 / 5 : ℝ)) := by nlinarith
            _ ≤ Real.exp (-a * z.re) * (|z.im| * Real.cos θ - η * Real.sin θ) :=
                  mul_le_mul_of_nonneg_left hdiff_lo hexp_pos.le
        have hrewrite :
            |z.im| + Real.exp (-a * z.re) * |z.im| * Real.cos θ -
              Real.exp (-a * z.re) * η * Real.sin θ =
            |z.im| + Real.exp (-a * z.re) * (|z.im| * Real.cos θ - η * Real.sin θ) := by ring
        rw [hrewrite]
        linarith
      · have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
        have hη_term : Real.exp (-a * z.re) * η * Real.sin θ ≤ 1 / 2 := by
          have h1 : Real.exp (-a * z.re) * η ≤ 1 * (1 / 2) :=
            mul_le_mul hexp_le hη_le hη_nonneg zero_le_one
          have h2 := mul_le_mul h1 hsin_le1 hsin_pos.le (by norm_num)
          linarith
        rcases le_or_gt |z.im| (64 / 100) with h64 | h64
        · have hθ_lt_half_pi : θ < Real.pi / 2 := by
            calc
              a * |z.im| ≤ (244 / 100) * (64 / 100) :=
                mul_le_mul ha_hi.le h64 (abs_nonneg _) (by norm_num)
              _ < Real.pi / 2 := by linarith
          have hcos_pos : 0 < Real.cos θ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_half_pi⟩
          have hcos_nonneg : 0 ≤ Real.exp (-a * z.re) * |z.im| * Real.cos θ := by positivity
          linarith
        · have hθ_lo64 : 154 / 100 ≤ θ := by
            calc
              (154 / 100 : ℝ) ≤ (241 / 100) * (64 / 100) := by norm_num
              _ ≤ a * |z.im| := mul_le_mul ha_lo.le h64.le (by norm_num) (by linarith)
          have hcos_ge : -(1 / 25 : ℝ) ≤ Real.cos θ := by
            rw [← Real.sin_pi_div_two_sub]
            have habs := Real.abs_sin_le_abs (x := Real.pi / 2 - θ)
            rw [abs_le] at habs
            have habs_bound : |Real.pi / 2 - θ| ≤ 1 / 25 :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          have hcos_term : -(1 / 25 : ℝ) * |z.im| ≤
              Real.exp (-a * z.re) * |z.im| * Real.cos θ := by
            have h1 : Real.exp (-a * z.re) * |z.im| ≤ 1 * |z.im| :=
              mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
            calc
              -(1 / 25 : ℝ) * |z.im| = (1 * |z.im|) * (-(1 / 25 : ℝ)) := by ring
              _ ≤ (Real.exp (-a * z.re) * |z.im|) * (-(1 / 25 : ℝ)) := by nlinarith
              _ ≤ (Real.exp (-a * z.re) * |z.im|) * Real.cos θ :=
                    mul_le_mul_of_nonneg_left hcos_ge (by positivity)
          linarith
  have hp1 : 0 ≤ (4 - 244 / 100) * z.re * |z.im| := by positivity
  have hp2 : 0 ≤ (244 / 100) * z.re * |z.im| - Real.exp (-a * z.re) * z.re * Real.sin θ := by
    linarith
  have hIm_mag : 0 < (4 - 244 / 100) * z.re * |z.im| +
      ((244 / 100) * z.re * |z.im| - Real.exp (-a * z.re) * z.re * Real.sin θ) +
      (|z.im| + Real.exp (-a * z.re) * |z.im| * Real.cos θ -
        Real.exp (-a * z.re) * η * Real.sin θ) := by
    linarith
  rcases le_or_gt 0 z.im with hy_pos | hy_neg
  · have habs_y : |z.im| = z.im := abs_of_nonneg hy_pos
    have hsin_y : Real.sin (a * z.im) = Real.sin θ := by
      dsimp [θ]
      rw [habs_y]
    have him_eq :
        2 * (z.re * z.im + z.im * z.re) + z.im +
          ((z.re + η) * (-Real.exp (-a * z.re) * Real.sin (a * z.im)) +
            z.im * (Real.exp (-a * z.re) * Real.cos (a * z.im))) =
        (4 - 244 / 100) * z.re * |z.im| +
          ((244 / 100) * z.re * |z.im| - Real.exp (-a * z.re) * z.re * Real.sin θ) +
          (|z.im| + Real.exp (-a * z.re) * |z.im| * Real.cos θ -
            Real.exp (-a * z.re) * η * Real.sin θ) := by
      rw [hcos_eq, hsin_y, habs_y]
      ring
    linarith
  · have habs_y : |z.im| = -z.im := abs_of_neg hy_neg
    have hsin_y : Real.sin (a * z.im) = -Real.sin θ := by
      dsimp [θ]
      rw [habs_y, mul_neg, Real.sin_neg]
      ring
    have him_eq :
        -(2 * (z.re * z.im + z.im * z.re) + z.im +
          ((z.re + η) * (-Real.exp (-a * z.re) * Real.sin (a * z.im)) +
            z.im * (Real.exp (-a * z.re) * Real.cos (a * z.im)))) =
        (4 - 244 / 100) * z.re * |z.im| +
          ((244 / 100) * z.re * |z.im| - Real.exp (-a * z.re) * z.re * Real.sin θ) +
          (|z.im| + Real.exp (-a * z.re) * |z.im| * Real.cos θ -
            Real.exp (-a * z.re) * η * Real.sin θ) := by
      rw [hcos_eq, hsin_y, habs_y]
      ring
    linarith

/-- Simultaneous linear stability of all three canonical branches in the doubly repulsive regime
$0 < J$, $K < -J$ ($J' = K + J < 0$, $K' = K - J < 0$), proved constructively at
$J = 1$, $\omega = \sqrt{3} / 2$, $\tau = 1 / 100$, and $K = -1 - 400\pi / (3\sqrt{3})$. -/
theorem exists_tristable_point_repulsive :
    ∃ J K ω τ : ℝ,
      0 < J ∧ K < -J ∧
        origSpatialCoupling J K < 0 ∧ origPhaseCoupling J K < 0 ∧
        0 < ω ∧ 0 < τ ∧ IsTristablePoint J K ω τ := by
  let ε : ℝ := 400 * Real.pi / (3 * Real.sqrt 3)
  let K : ℝ := -1 - ε
  let ω : ℝ := Real.sqrt 3 / 2
  let τ : ℝ := 1 / 100
  obtain ⟨hε_lo, ha_lo, ha_hi⟩ := tristable_param_bounds
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hω_pos : 0 < ω := by dsimp [ω]; linarith
  have hK_lt : K < -1 := by dsimp [K]; linarith
  refine ⟨1, K, ω, τ, zero_lt_one, hK_lt, ?_, ?_, hω_pos, by norm_num, ?_⟩
  · rw [origSpatialCoupling_def]; linarith
  · rw [origPhaseCoupling_def]; linarith
  · rw [isTristablePoint_def]
    refine ⟨?_, ?_, ?_⟩
    · -- 1. Asynchronous active-mode stability via the negative-K strip
      refine isAsyncActiveStable_of_asyncNegStrip hω_pos.le ?_
      rw [asyncNegStrip_iff]
      refine ⟨by linarith, by norm_num, ?_⟩
      have hden_pos : 0 < 2 * ω - K := by linarith
      rw [lt_div_iff₀ hden_pos]
      have ha_eq : (1 + ε) * (1 / 100) < 244 / 100 := ha_hi
      dsimp [ω, K, τ]
      linarith
    · -- 2. Rotating synchronized branch existence & linear stability
      let a_s : ℝ := Real.pi / 2
      let b_s : ℝ := Real.pi
      let f_s : ℝ → ℝ := fun q_s ↦ q_s - ω * τ - (1 - K) * τ * Real.sin q_s
      have hf_cont : ContinuousOn f_s (Set.Icc a_s b_s) := by
        dsimp [f_s]
        fun_prop
      have h1K_τ : (242 / 100 : ℝ) < (1 - K) * τ := by
        have ha_eq : (241 / 100 : ℝ) < (1 + ε) * (1 / 100) := ha_lo
        dsimp [K, τ]
        linarith
      have hfa : f_s a_s ≤ 0 := by
        dsimp [f_s, a_s]
        rw [Real.sin_pi_div_two]
        dsimp [ω, τ]
        linarith
      have hfb : 0 ≤ f_s b_s := by
        dsimp [f_s, b_s]
        rw [Real.sin_pi]
        dsimp [ω, τ]
        linarith
      obtain ⟨q_s, hq_mem, hq_root⟩ :=
        intermediate_value_Icc (by dsimp [a_s, b_s]; linarith [Real.pi_pos]) hf_cont ⟨hfa, hfb⟩
      have hq_ne_a : q_s ≠ a_s := by
        intro h
        subst h
        dsimp [f_s, a_s] at hq_root
        rw [Real.sin_pi_div_two] at hq_root
        dsimp [ω, τ] at hq_root
        linarith
      have hq_ne_b : q_s ≠ b_s := by
        intro h
        subst h
        dsimp [f_s, b_s] at hq_root
        rw [Real.sin_pi] at hq_root
        dsimp [ω, τ] at hq_root
        linarith
      have hq_gt : Real.pi / 2 < q_s := lt_of_le_of_ne hq_mem.1 (Ne.symm hq_ne_a)
      have hq_lt : q_s < Real.pi + Real.pi / 2 := by
        have hq_lt_pi : q_s < Real.pi := lt_of_le_of_ne hq_mem.2 hq_ne_b
        linarith [Real.pi_pos]
      have hcos_neg : Real.cos q_s < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hq_gt hq_lt
      refine ⟨q_s / τ, ?_, ?_⟩
      · rw [syncSelfConsistency_def]
        have hqτ : (q_s / τ) * τ = q_s := div_mul_cancel₀ q_s (by norm_num [τ])
        rw [hqτ]
        dsimp [f_s] at hq_root
        have hmul : (q_s / τ - (ω + (1 - K) * Real.sin q_s)) * τ = 0 := by
          calc
            (q_s / τ - (ω + (1 - K) * Real.sin q_s)) * τ
                = (q_s / τ) * τ - ω * τ - (1 - K) * τ * Real.sin q_s := by ring
            _ = q_s - ω * τ - (1 - K) * τ * Real.sin q_s := by rw [hqτ]
            _ = 0 := hq_root
        have hzero : q_s / τ - (ω + (1 - K) * Real.sin q_s) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (by norm_num [τ])
        linarith
      · rw [isSyncBranchStable_def, syncCos_def]
        have hqτ : (q_s / τ) * τ = q_s := div_mul_cancel₀ q_s (by norm_num [τ])
        rw [hqτ]
        exact ⟨by nlinarith, by nlinarith⟩
    · -- 3. Phase-wave branch existence & full zeroth-mode + resonant stability at q = 2π / 3
      refine ⟨2 * Real.pi / 3, ?_, ?_⟩
      · rw [pwBranchEq1_iff, sin_two_pi_div_three]
        dsimp [K, ω, τ, ε]
        field_simp [hs3_pos.ne']
        ring
      · have hΩ_ξ : pwUniformFreq1 1 ω (2 * Real.pi / 3) = 0 := by
          rw [pwUniformFreq1_def, sin_two_pi_div_three]
          dsimp [ω]
          ring
        rw [hΩ_ξ]
        refine ⟨?_, fun lam hroot ↦ ?_⟩
        · rw [pwZerothStable_iff, cos_two_pi_div_three]
          linarith
        · by_contra! hre_nonneg
          let M : ℝ := 1 + ε
          have hM_pos : 0 < M := by dsimp [M]; linarith
          let a : ℝ := M * (1 / 100)
          have ha_pos : 0 < a := by dsimp [a]; linarith
          let η : ℝ := 1 / 2 - 1 / (2 * M ^ 2)
          have hη_lo : 49999 / 100000 < η := by
            have hMsq : (100000 : ℝ) < 2 * (1 + ε) ^ 2 := by nlinarith
            have hdiv : 1 / (2 * (1 + ε) ^ 2) < 1 / 100000 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              linarith
            dsimp [η, M]
            linarith
          have hη_le : η ≤ 1 / 2 := by
            dsimp [η]
            have : 0 ≤ 1 / (2 * M ^ 2) := by positivity
            linarith
          let z : ℂ := lam / (M : ℂ)
          have hlam_eq : lam = (M : ℂ) * z := by
            dsimp [z]
            exact (mul_div_cancel₀ lam (Complex.ofReal_ne_zero.mpr hM_pos.ne')).symm
          have hz_re : 0 ≤ z.re := by
            have hre_z : z.re = lam.re / M := by
              dsimp [z]
              rw [Complex.div_ofReal_re]
            rw [hre_z]
            exact div_nonneg hre_nonneg hM_pos.le
          have hz_eq : 2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z) = 0 := by
            have hpoly :
                2 * lam ^ 2 + 2 * (K : ℂ) * (Real.cos (2 * Real.pi / 3) : ℂ) * lam +
                  (((Real.cos (2 * Real.pi / 3) * (1 ^ 2 - K ^ 2) : ℝ) : ℂ) - (K : ℂ) * lam) *
                    Complex.exp (-(lam + Complex.I * (0 : ℂ)) * (τ : ℂ)) = 0 := hroot
            simp only [cos_two_pi_div_three, mul_zero, add_zero] at hpoly
            have hK_eq : K = -M := by dsimp [K, M]; ring
            have hexp_eq : Complex.exp (-lam * (τ : ℂ)) = Complex.exp (-(a : ℂ) * z) := by
              congr 1
              rw [hlam_eq]
              dsimp [a, τ]
              push_cast
              ring
            have hscaled : ((M : ℂ) ^ 2) *
                (2 * z ^ 2 + z + (z + (η : ℂ)) * Complex.exp (-(a : ℂ) * z)) = 0 := by
              rw [← hexp_eq, ← hpoly, hlam_eq, hK_eq]
              dsimp [η]
              push_cast
              field_simp [Complex.ofReal_ne_zero.mpr hM_pos.ne']
              ring
            exact (mul_eq_zero.mp hscaled).resolve_left
              (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hM_pos.ne'))
          by_cases hnorm : 121 / 100 ≤ ‖z‖
          · exact rescaled_pw_root_case_large_norm ha_pos (by linarith) hη_le hz_re hnorm hz_eq
          · by_cases hy_big : 65 / 100 ≤ |z.im|
            · exact rescaled_pw_root_case_large_im ha_pos hη_lo hη_le hz_re hy_big hz_eq
            · push Not at hy_big
              by_cases hy_small : |z.im| ≤ 28 / 100
              · exact rescaled_pw_root_case_small_im ha_lo ha_hi hη_lo hz_re hy_small hz_eq
              · push Not at hy_small
                exact rescaled_pw_root_case_mid_im ha_lo ha_hi (by linarith) hη_le hz_re
                  hy_small.le hy_big.le hz_eq

/-! ### Appendix D Direct Perturbation Norms (Eqs. (D1)–(D3)) -/

/-- Synchronized-branch direct perturbation norm (Eq. (D1)):
$\Delta_{\mathrm{sync}} =
\bigl[N^{-1}\sum_{i=0}^{N-1}\{(u_i - \bar u)^2 + (v_i - \bar v)^2\}\bigr]^{1/2}$,
quotienting out the two neutral rigid phase shifts. -/
@[expose] noncomputable def syncPerturbNorm (N : ℕ) (u v : Fin N → ℝ) : ℝ :=
  Real.sqrt (((N : ℝ)⁻¹) *
    ∑ i : Fin N, ((u i - ensembleMean N u) ^ 2 + (v i - ensembleMean N v) ^ 2))

theorem syncPerturbNorm_def (N : ℕ) (u v : Fin N → ℝ) :
    syncPerturbNorm N u v =
      Real.sqrt (((N : ℝ)⁻¹) *
        ∑ i : Fin N, ((u i - ensembleMean N u) ^ 2 + (v i - ensembleMean N v) ^ 2)) := rfl

theorem syncPerturbNorm_nonneg (N : ℕ) (u v : Fin N → ℝ) :
    0 ≤ syncPerturbNorm N u v :=
  Real.sqrt_nonneg _

/-- The synchronized perturbation norm vanishes identically on spatially uniform (rigidly shifted)
configurations. -/
@[simp]
theorem syncPerturbNorm_const (N : ℕ) (u₀ v₀ : ℝ) :
    syncPerturbNorm N (fun _ ↦ u₀) (fun _ ↦ v₀) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [syncPerturbNorm]
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hmean_u : ensembleMean N (fun _ ↦ u₀) = u₀ := by
      rw [ensembleMean_def]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hmean_v : ensembleMean N (fun _ ↦ v₀) = v₀ := by
      rw [ensembleMean_def]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp [syncPerturbNorm, hmean_u, hmean_v]

/-- The synchronized perturbation norm vanishes along every rotating synchronized trajectory. -/
theorem syncPerturbNorm_syncTraj (N : ℕ) (Ω ξ₀ η₀ t : ℝ) :
    syncPerturbNorm N (fun _ ↦ syncTrajSum Ω ξ₀ t) (fun _ ↦ syncTrajDiff Ω η₀ t) = 0 :=
  syncPerturbNorm_const N _ _

/-- Phase-wave direct perturbation norm (Eq. (D2)):
$\Delta_{\mathrm{pw}} = \bigl[\lvert U\rvert^2 + N^{-1}\sum_{i=0}^{N-1}(v_i - \bar v)^2\bigr]^{1/2}$
combining the active first-Fourier amplitude $U$ of the uniform coordinate with the spread of the
locked coordinate. -/
@[expose] noncomputable def pwPerturbNorm (N : ℕ) (u v : Fin N → ℝ) : ℝ :=
  Real.sqrt (‖resonantAmp N u‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, (v i - ensembleMean N v) ^ 2)

theorem pwPerturbNorm_def (N : ℕ) (u v : Fin N → ℝ) :
    pwPerturbNorm N u v =
      Real.sqrt (‖resonantAmp N u‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, (v i - ensembleMean N v) ^ 2) :=
  rfl

theorem pwPerturbNorm_nonneg (N : ℕ) (u v : Fin N → ℝ) :
    0 ≤ pwPerturbNorm N u v :=
  Real.sqrt_nonneg _

/-- The resonant first-Fourier amplitude of a constant perturbation vanishes for all $N \ge 2$. -/
@[simp]
theorem resonantAmp_const {N : ℕ} (hN : 2 ≤ N) (u₀ : ℝ) :
    resonantAmp N (fun _ ↦ u₀) = 0 := by
  rw [resonantAmp_def, ← Finset.mul_sum]
  have hmean := kuramotoMeanField_uniformLattice hN
  rw [Dynamics.kuramotoMeanField_def] at hmean
  have hsum : (∑ j : Fin N, Complex.exp (Complex.I * (uniformLattice N j : ℂ))) = 0 :=
    (mul_eq_zero.mp hmean).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  rw [hsum, mul_zero, mul_zero]

/-- The phase-wave perturbation norm vanishes on zero deviations $(u, v) = (0, 0)$. -/
@[simp]
theorem pwPerturbNorm_zero (N : ℕ) :
    pwPerturbNorm N (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  rw [pwPerturbNorm_def, resonantAmp_def]
  simp [ensembleMean_def]

/-- For $N \ge 2$, the phase-wave perturbation norm vanishes on neutral relabeling and locked-phase
shifts $(u_i, v_i) = (u_0, v_0)$. -/
@[simp]
theorem pwPerturbNorm_const {N : ℕ} (hN : 2 ≤ N) (u₀ v₀ : ℝ) :
    pwPerturbNorm N (fun _ ↦ u₀) (fun _ ↦ v₀) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_v : ensembleMean N (fun _ ↦ v₀) = v₀ := by
    rw [ensembleMean_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp [pwPerturbNorm, resonantAmp_const hN u₀, hmean_v]

/-- Asynchronous direct perturbation norm (Eq. (D3)):
$\Delta_{\mathrm{async}} = (r^2 + s^2)^{1/2}$. -/
@[expose] noncomputable def asyncPerturbNorm (N : ℕ) (ξ η : Fin N → ℝ) : ℝ :=
  Real.sqrt (sumOrderParam N ξ ^ 2 + diffOrderParam N η ^ 2)

theorem asyncPerturbNorm_def (N : ℕ) (ξ η : Fin N → ℝ) :
    asyncPerturbNorm N ξ η = Real.sqrt (sumOrderParam N ξ ^ 2 + diffOrderParam N η ^ 2) := rfl

theorem asyncPerturbNorm_nonneg (N : ℕ) (ξ η : Fin N → ℝ) :
    0 ≤ asyncPerturbNorm N ξ η :=
  Real.sqrt_nonneg _

/-- The asynchronous perturbation norm vanishes on the uniform $N$-point lattice for $N \ge 2$. -/
@[simp]
theorem asyncPerturbNorm_uniformLattice {N : ℕ} (hN : 2 ≤ N) :
    asyncPerturbNorm N (uniformLattice N) (uniformLattice N) = 0 := by
  simp [asyncPerturbNorm, sumOrderParam_def, diffOrderParam_def,
    kuramotoOrderParam_uniformLattice hN]

/-- The asynchronous perturbation norm vanishes along every co-moving uniform asynchronous
trajectory for $N \ge 2$. -/
@[simp]
theorem asyncPerturbNorm_asyncTraj {N : ℕ} (hN : 2 ≤ N) (ω t : ℝ) :
    asyncPerturbNorm N (asyncTrajSum N ω t) (asyncTrajDiff N ω t) = 0 := by
  simp [asyncPerturbNorm, sumOrderParam_asyncTrajSum hN, diffOrderParam_asyncTrajDiff hN]

end Papers.arxiv_2609_36293
