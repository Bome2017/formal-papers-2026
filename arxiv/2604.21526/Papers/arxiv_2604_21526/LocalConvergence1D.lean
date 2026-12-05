module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_21526.Schemes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Local Higher-Order Convergence in One Dimension (Corollary 1)

Local convergence order theorems in dimension `n = 1` for the super-schemes `SS1`, `SS2`, and
`SS3` from `arXiv:2604.21526` (`Corollary 1`, `lines 236–238`):

- `ss1Step_1d_quadratic_local`: `SS1` (`\eqref{UNCO-6}`) achieves local order `2` whenever
  `g(x^*) = 0`, `g'(x^*) ≠ 0`, and `g'` is locally Lipschitz.
- `ss2Step_1d_quartic_local_of_second_deriv_zero`: `SS2` (`\eqref{UNCO-20}`) achieves local
  order `4` for `C^3` maps with `g(x^*) = 0`, `g'(x^*) ≠ 0`, and `g''(x^*) = 0`
  (including `1 + g'(x^*) = 0`).

The general `C^3`/`C^4` fourth- and sixth-order theorems (`ss2Step_1d_quartic_local` and
`ss3Step_1d_sextic_local`) are proved in `LocalConvergence1DHighOrder.lean`.
-/

public section

open scoped InnerProductSpace Topology
open Filter Metric Set

namespace Papers.arxiv_2604_21526

section OneDimensionalRates

private lemma optStepBB1_real (g : ℝ → ℝ) (x : ℝ) :
    optStepBB1 g x = g x / (g (x + g x) - g x) := by
  rw [optStepBB1_def, auxPoint_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  set d := g (x + g x) - g x
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [hd]

lemma ss1Step_real (g : ℝ → ℝ) (x : ℝ) :
    ss1Step g x = x - g x ^ 2 / (g (x + g x) - g x) := by
  rw [ss1Step_def, Optimization.steepestDescentStep_def, optStepBB1_real, smul_eq_mul]
  ring

lemma ss2Step_real (g : ℝ → ℝ) (x : ℝ) :
    ss2Step g x =
      let y := ss1Step g x
      let w := x + g x
      y - (g x / (g w - g x)) * (1 + g y / g x + g y / g w) * g y := by
  dsimp only
  rw [ss2Step_def, Optimization.steepestDescentStep_def, optStepBB1_real, accelParamT_def,
    auxPoint_def, smul_eq_mul]
  set y := ss1Step g x
  set w := x + g x
  have h1 : ⟪g x, g y⟫_ℝ / ‖g x‖ ^ 2 = g y / g x := by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    by_cases hgx : g x = 0
    · simp [hgx]
    · field_simp [hgx]
  have h2 : ⟪g w, g y⟫_ℝ / ‖g w‖ ^ 2 = g y / g w := by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    by_cases hgw : g w = 0
    · simp [hgw]
    · field_simp [hgw]
  rw [h1, h2]

lemma ss3Step_real (g : ℝ → ℝ) (x : ℝ) :
    ss3Step g x =
      let y := ss1Step g x
      let z := ss2Step g x
      let w := x + g x
      z - (g x / (g w - g x)) * (1 + g y / g x + g y / g w) * g z := by
  dsimp only
  rw [ss3Step_def, Optimization.steepestDescentStep_def, optStepBB1_real, accelParamT_def,
    auxPoint_def, smul_eq_mul]
  set y := ss1Step g x
  set w := x + g x
  have h1 : ⟪g x, g y⟫_ℝ / ‖g x‖ ^ 2 = g y / g x := by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    by_cases hgx : g x = 0
    · simp [hgx]
    · field_simp [hgx]
  have h2 : ⟪g w, g y⟫_ℝ / ‖g w‖ ^ 2 = g y / g w := by
    rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    by_cases hgw : g w = 0
    · simp [hgw]
    · field_simp [hgw]
  rw [h1, h2]

private lemma uIcc_ball_subset {xStar r a b : ℝ} (ha : a ∈ ball xStar r) (hb : b ∈ ball xStar r) :
    uIcc a b ⊆ ball xStar r := by
  intro u hu
  rw [mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
  rcases le_total a b with hle | hle
  · rw [uIcc_of_le hle] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [uIcc_of_ge hle] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

private lemma mvt_ball_bound {g : ℝ → ℝ} {xStar r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hdiff : ∀ u ∈ ball xStar r, DifferentiableAt ℝ g u)
    (hlip : ∀ u ∈ ball xStar r, ∀ v ∈ ball xStar r, ‖deriv g u - deriv g v‖ ≤ M * |u - v|)
    {a b : ℝ} (ha : a ∈ ball xStar r) (hb : b ∈ ball xStar r) :
    |g b - g a - deriv g xStar * (b - a)| ≤
      M * max |a - xStar| |b - xStar| * |b - a| := by
  by_cases hab : a = b
  · subst hab; simp
  · have hseg : uIcc a b ⊆ ball xStar r := uIcc_ball_subset ha hb
    have hcont : ContinuousOn g (uIcc a b) := fun u hu ↦
      (hdiff u (hseg hu)).continuousAt.continuousWithinAt
    have hd : ∀ u ∈ uIoo a b, HasDerivAt g (deriv g u) u := fun u hu ↦
      (hdiff u (hseg ⟨le_of_lt hu.1, le_of_lt hu.2⟩)).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope g (deriv g) (min_lt_max.mpr hab) hcont hd
    have hξ_ball : ξ ∈ ball xStar r := hseg ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have hξ_dist : |ξ - xStar| ≤ max |a - xStar| |b - xStar| := by
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hξ
        rw [abs_le]
        exact ⟨by linarith [hξ.1, neg_le_of_abs_le (le_max_left |a - xStar| |b - xStar|)],
          by linarith [hξ.2,
            le_trans (le_abs_self (b - xStar)) (le_max_right |a - xStar| |b - xStar|)]⟩
      · rw [min_eq_right hle, max_eq_left hle] at hξ
        rw [abs_le]
        exact ⟨by linarith [hξ.1, neg_le_of_abs_le (le_max_right |a - xStar| |b - xStar|)],
          by linarith [hξ.2,
            le_trans (le_abs_self (a - xStar)) (le_max_left |a - xStar| |b - xStar|)]⟩
    have hderiv_diff : |deriv g ξ - deriv g xStar| ≤ M * max |a - xStar| |b - xStar| := by
      have h1 := hlip ξ hξ_ball xStar (mem_ball_self hr)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hξ_dist hM)
    have hslope_ab : deriv g ξ = (g b - g a) / (b - a) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hslope
      · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
        rw [min_eq_right hle, max_eq_left hle] at hslope
        rw [hslope]
        field_simp [hba, hab']
        ring
    have hgb : g b - g a = deriv g ξ * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hab))] at hslope_ab
      exact hslope_ab.symm
    calc
      |g b - g a - deriv g xStar * (b - a)|
          = |(deriv g ξ - deriv g xStar) * (b - a)| := by rw [hgb]; ring_nf
      _ = |deriv g ξ - deriv g xStar| * |b - a| := abs_mul _ _
      _ ≤ M * max |a - xStar| |b - xStar| * |b - a| :=
          mul_le_mul_of_nonneg_right hderiv_diff (abs_nonneg _)

/-- Local quadratic convergence of `SS1` in 1D (`Corollary 1`): if `g xStar = 0`,
`deriv g xStar ≠ 0`, and `deriv g` is `M`-Lipschitz on `ball xStar r`, then
`|ss1Step g x - xStar| ≤ C * |x - xStar|²` for all `x` sufficiently close to `xStar`. -/
theorem ss1Step_1d_quadratic_local {g : ℝ → ℝ} {xStar r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hroot : g xStar = 0) (hc₁ : deriv g xStar ≠ 0)
    (hdiff : ∀ u ∈ ball xStar r, DifferentiableAt ℝ g u)
    (hlip : ∀ u ∈ ball xStar r, ∀ v ∈ ball xStar r, ‖deriv g u - deriv g v‖ ≤ M * |u - v|) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ → |ss1Step g x - xStar| ≤ C * |x - xStar| ^ 2 := by
  let c₁ := deriv g xStar
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  let Bw : ℝ := 1 + (3 / 2 : ℝ) * |c₁|
  have hBw_ge : 1 ≤ Bw := by
    dsimp [Bw]
    have h0 : 0 ≤ (3 / 2 : ℝ) * |c₁| := by positivity
    linarith only [h0]
  have hBw_pos : 0 < Bw := by linarith only [hBw_ge]
  let δ : ℝ := min (r / (2 * Bw)) (|c₁| / (4 * M * Bw + 1))
  let C : ℝ := 2 * M * (Bw + 1) / |c₁| + 1
  refine ⟨δ, lt_min (by positivity) (by positivity), C, by positivity, fun x hx ↦ ?_⟩
  by_cases hxeq : x = xStar
  · subst hxeq
    simp [hroot]
  · have hδ1 : |x - xStar| * (2 * Bw) < r := by
      have h1 : |x - xStar| < r / (2 * Bw) := lt_of_lt_of_le hx (min_le_left _ _)
      exact (lt_div_iff₀ (by positivity)).mp h1
    have hδ2 : |x - xStar| * (4 * M * Bw + 1) < |c₁| := by
      have h1 : |x - xStar| < |c₁| / (4 * M * Bw + 1) := lt_of_lt_of_le hx (min_le_right _ _)
      exact (lt_div_iff₀ (by positivity)).mp h1
    have hx_ball : x ∈ ball xStar r := by
      rw [mem_ball, Real.dist_eq]; nlinarith [abs_nonneg (x - xStar)]
    have hgx_err : |g x - c₁ * (x - xStar)| ≤ M * |x - xStar| ^ 2 := by
      have hm := mvt_ball_bound hr hM hdiff hlip (mem_ball_self hr) hx_ball
      rw [hroot, sub_zero, max_eq_right (by simp)] at hm
      nlinarith
    have hM_small : M * |x - xStar| ≤ |c₁| / 2 := by nlinarith [abs_nonneg (x - xStar)]
    have hgx_ub : |g x| ≤ (3 / 2 : ℝ) * |c₁| * |x - xStar| := by
      have htri := abs_add_le (c₁ * (x - xStar)) (g x - c₁ * (x - xStar))
      rw [add_sub_cancel, abs_mul] at htri
      nlinarith [abs_nonneg (x - xStar)]
    have hgx_lb : (|c₁| / 2) * |x - xStar| ≤ |g x| := by
      have htri := abs_add_le (g x) (c₁ * (x - xStar) - g x)
      rw [add_sub_cancel, abs_sub_comm, abs_mul] at htri
      nlinarith [abs_nonneg (x - xStar)]
    have hw_dist : |x + g x - xStar| ≤ Bw * |x - xStar| := by
      calc
        |x + g x - xStar| = |(x - xStar) + g x| := by ring_nf
        _ ≤ |x - xStar| + |g x| := abs_add_le _ _
        _ ≤ Bw * |x - xStar| := by dsimp [Bw]; linarith
    have hw_ball : x + g x ∈ ball xStar r := by
      rw [mem_ball, Real.dist_eq]; nlinarith [abs_nonneg (x - xStar)]
    have hseg : uIcc x (x + g x) ⊆ ball xStar r := uIcc_ball_subset hx_ball hw_ball
    have hgx_ne : g x ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (mul_pos (half_pos hc₁_pos) (abs_pos.mpr (sub_ne_zero.mpr hxeq)))
        hgx_lb)
    have hxw_ne : x ≠ x + g x := fun h ↦ hgx_ne (by linarith)
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) (min_lt_max.mpr hxw_ne)
      (fun u hu ↦ (hdiff u (hseg hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdiff u (hseg ⟨le_of_lt hu.1, le_of_lt hu.2⟩)).hasDerivAt)
    have hη_ball : η ∈ ball xStar r := hseg ⟨le_of_lt hη.1, le_of_lt hη.2⟩
    have hη_dist : |η - xStar| ≤ Bw * |x - xStar| := by
      have hmem : η ∈ uIcc x (x + g x) := ⟨le_of_lt hη.1, le_of_lt hη.2⟩
      rcases le_total x (x + g x) with hle | hle
      · rw [uIcc_of_le hle] at hmem
        rw [abs_le]
        exact ⟨by nlinarith [hmem.1, neg_le_of_abs_le (le_refl |x - xStar|),
            abs_nonneg (x - xStar)],
          by linarith [hmem.2, le_trans (le_abs_self (x + g x - xStar)) hw_dist]⟩
      · rw [uIcc_of_ge hle] at hmem
        rw [abs_le]
        exact ⟨by linarith [hmem.1, neg_le_of_abs_le hw_dist],
          by nlinarith [hmem.2, le_abs_self (x - xStar), abs_nonneg (x - xStar)]⟩
    have hdη_diff : |deriv g η - c₁| ≤ M * Bw * |x - xStar| := by
      have h1 := hlip η hη_ball xStar (mem_ball_self hr)
      rw [Real.norm_eq_abs] at h1
      calc
        |deriv g η - c₁| ≤ M * |η - xStar| := h1
        _ ≤ M * (Bw * |x - xStar|) := mul_le_mul_of_nonneg_left hη_dist hM
        _ = M * Bw * |x - xStar| := by ring
    have hdη_lb : |c₁| / 2 ≤ |deriv g η| := by
      have hMB_small : M * Bw * |x - xStar| ≤ |c₁| / 2 := by nlinarith [abs_nonneg (x - xStar)]
      have htri := abs_add_le (deriv g η) (c₁ - deriv g η)
      rw [add_sub_cancel, abs_sub_comm] at htri
      linarith
    have hdη_ne : deriv g η ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos hc₁_pos) hdη_lb)
    have hdiff_eq : g (x + g x) - g x = deriv g η * g x := by
      have hslope' : deriv g η = (g (x + g x) - g x) / ((x + g x) - x) := by
        rcases le_total x (x + g x) with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using hslope
        · have h1 : (x + g x) - x ≠ 0 := by rw [add_sub_cancel_left]; exact hgx_ne
          have h2 : x - (x + g x) ≠ 0 := by
            rw [sub_add_cancel_left]; exact neg_ne_zero.mpr hgx_ne
          rw [min_eq_right hle, max_eq_left hle] at hslope
          rw [hslope]
          field_simp [h1, h2]
          ring
      rw [add_sub_cancel_left, eq_div_iff hgx_ne] at hslope'
      exact hslope'.symm
    have hstep_eq :
        ss1Step g x - xStar = (deriv g η * (x - xStar) - g x) / deriv g η := by
      rw [ss1Step_real, hdiff_eq]
      field_simp [hdη_ne, hgx_ne]
      ring
    have hnum_le : |deriv g η * (x - xStar) - g x| ≤ M * (Bw + 1) * |x - xStar| ^ 2 := by
      have hdecomp :
          deriv g η * (x - xStar) - g x =
            (deriv g η - c₁) * (x - xStar) - (g x - c₁ * (x - xStar)) := by ring
      rw [hdecomp]
      calc
        |(deriv g η - c₁) * (x - xStar) - (g x - c₁ * (x - xStar))|
            ≤ |(deriv g η - c₁) * (x - xStar)| + |g x - c₁ * (x - xStar)| := abs_sub _ _
        _ = |deriv g η - c₁| * |x - xStar| + |g x - c₁ * (x - xStar)| := by
            rw [abs_mul (deriv g η - c₁) (x - xStar)]
        _ ≤ (M * Bw * |x - xStar|) * |x - xStar| + M * |x - xStar| ^ 2 := by gcongr
        _ = M * (Bw + 1) * |x - xStar| ^ 2 := by ring
    rw [hstep_eq, abs_div, div_le_iff₀ (abs_pos.mpr hdη_ne)]
    calc
      |deriv g η * (x - xStar) - g x| ≤ M * (Bw + 1) * |x - xStar| ^ 2 := hnum_le
      _ = (2 * M * (Bw + 1) / |c₁| * |x - xStar| ^ 2) * (|c₁| / 2) := by
          field_simp [hc₁_pos.ne']
      _ ≤ (C * |x - xStar| ^ 2) * |deriv g η| := by
          have hC_le : 2 * M * (Bw + 1) / |c₁| ≤ C := by dsimp [C]; linarith
          gcongr

lemma taylor_cubic_bound_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (xStar : ℝ) :
    ∃ K ≥ 0, ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (g xStar + deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := by
  have hcont3 : Continuous (iteratedDeriv 3 g) := hg.continuous_iteratedDeriv 3 le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (xStar - 1) (xStar + 1)) hcont3.continuousOn
  refine ⟨max B 0 / 6, by positivity, fun u hu ↦ ?_⟩
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 2) (M := max B 0)
    (x₀ := xStar) (x := u) (fun _ _ ↦ hg.contDiffAt) fun t ht ↦ ?_
  · rw [TauCeti.taylorWithinEval_univ_two] at hrem
    have hpoly :
        g xStar + deriv g xStar * (u - xStar) + 1 / 2 * deriv (deriv g) xStar * (u - xStar) ^ 2 =
          g xStar + deriv g xStar * (u - xStar) +
            (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2 := by ring
    have hfac : (((2 + 1).factorial : ℕ) : ℝ) = 6 := by norm_num
    rw [hpoly, hfac] at hrem
    calc
      |g u - (g xStar + deriv g xStar * (u - xStar) +
          (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)|
          ≤ max B 0 * |u - xStar| ^ 3 / 6 := hrem
      _ = (max B 0 / 6) * |u - xStar| ^ 3 := by ring
  · have ht_mem : t ∈ Icc (xStar - 1) (xStar + 1) := by
      have ht' := Ioo_subset_Icc_self ht
      rw [abs_le] at hu
      rcases le_total xStar u with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at ht'
        exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      · rw [min_eq_right hle, max_eq_left hle] at ht'
        exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    exact (Real.norm_eq_abs _ ▸ hB t ht_mem).trans (le_max_left B 0)

lemma local_g_bounds {g : ℝ → ℝ} {xStar c₁ c₂ K r₁ u : ℝ}
    (hK : 0 ≤ K) (hr₁ : r₁ ≤ 1) (hsmall : (|c₂| + K) * r₁ ≤ |c₁| / 2)
    (htay : |g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3)
    (hu : |u - xStar| ≤ r₁) :
    (|c₁| / 2) * |u - xStar| ≤ |g u| ∧ |g u| ≤ (3 / 2 : ℝ) * |c₁| * |u - xStar| := by
  have hu1 : |u - xStar| ≤ 1 := hu.trans hr₁
  have hu_cu : |u - xStar| ^ 3 ≤ |u - xStar| ^ 2 :=
    pow_le_pow_of_le_one (abs_nonneg _) hu1 (by omega)
  have herr1 : |g u - c₁ * (u - xStar)| ≤ (|c₂| + K) * |u - xStar| ^ 2 := by
    have htay' : |g u - c₁ * (u - xStar) - c₂ * (u - xStar) ^ 2| ≤ K * |u - xStar| ^ 3 := by
      simpa [sub_add_eq_sub_sub] using htay
    have htri := abs_add_le (g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2))
      (c₂ * (u - xStar) ^ 2)
    simp only [sub_add_eq_sub_sub, sub_add_cancel, abs_mul, abs_pow] at htri
    calc
      |g u - c₁ * (u - xStar)|
          ≤ |g u - c₁ * (u - xStar) - c₂ * (u - xStar) ^ 2| + |c₂| * |u - xStar| ^ 2 := htri
      _ ≤ K * |u - xStar| ^ 3 + |c₂| * |u - xStar| ^ 2 := by linarith only [htay']
      _ ≤ K * |u - xStar| ^ 2 + |c₂| * |u - xStar| ^ 2 := by gcongr
      _ = (|c₂| + K) * |u - xStar| ^ 2 := by ring
  have herr2 : |g u - c₁ * (u - xStar)| ≤ (|c₁| / 2) * |u - xStar| := by
    calc
      |g u - c₁ * (u - xStar)| ≤ (|c₂| + K) * |u - xStar| ^ 2 := herr1
      _ = ((|c₂| + K) * |u - xStar|) * |u - xStar| := by ring
      _ ≤ ((|c₂| + K) * r₁) * |u - xStar| := by gcongr
      _ ≤ (|c₁| / 2) * |u - xStar| := by gcongr
  refine ⟨?_, ?_⟩
  · have htri := abs_add_le (g u) (c₁ * (u - xStar) - g u)
    rw [add_sub_cancel, abs_sub_comm, abs_mul] at htri
    linarith
  · have htri := abs_add_le (c₁ * (u - xStar)) (g u - c₁ * (u - xStar))
    rw [add_sub_cancel, abs_mul] at htri
    linarith

private lemma forward_diff_local_bounds {g : ℝ → ℝ} {xStar c₁ c₂ K e : ℝ}
    (hc₁ : c₁ ≠ 0) (hK : 0 ≤ K) (he1 : |e| ≤ 1)
    (hgx_lb : (|c₁| / 2) * |e| ≤ |g (xStar + e)|)
    (hgx_ub : |g (xStar + e)| ≤ (3 / 2 : ℝ) * |c₁| * |e|)
    (hRx : |g (xStar + e) - (c₁ * e + c₂ * e ^ 2)| ≤ K * |e| ^ 3)
    (hRw : |g (xStar + e + g (xStar + e)) -
      (c₁ * (e + g (xStar + e)) + c₂ * (e + g (xStar + e)) ^ 2)| ≤
      K * ((1 + (3 / 2 : ℝ) * |c₁|) * |e|) ^ 3)
    (hM_small : ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
      K * (1 + (3 / 2 : ℝ) * |c₁|) ^ 3 + K) * |e| ≤ c₁ ^ 2 / 4) :
    let Bw := 1 + (3 / 2 : ℝ) * |c₁|
    let M₁ := (3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) + K * Bw ^ 3 + K
    let w := (xStar + e) + g (xStar + e)
    let x := xStar + e
    |(g w - g x) - c₁ * g x| ≤ M₁ * |e| ^ 2 ∧
    (c₁ ^ 2 / 4) * |e| ≤ |g w - g x| ∧
    (e ≠ 0 → |g x / (g w - g x) - 1 / c₁| ≤ (4 * M₁ / |c₁| ^ 3) * |e|) := by
  dsimp only
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  set Bw := 1 + (3 / 2 : ℝ) * |c₁|
  set M₁ := (3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) + K * Bw ^ 3 + K
  set x := xStar + e
  set w := x + g x
  set Rx := g x - (c₁ * e + c₂ * e ^ 2)
  set Rw := g w - (c₁ * (e + g x) + c₂ * (e + g x) ^ 2)
  have hdiff_id : g w - g x = c₁ * g x + c₂ * g x * (2 * e + g x) + (Rw - Rx) := by
    dsimp [Rw, Rx]; ring
  have hdiff_dev : |(g w - g x) - c₁ * g x| ≤ M₁ * |e| ^ 2 := by
    have hrew : (g w - g x) - c₁ * g x = c₂ * g x * (2 * e + g x) + (Rw - Rx) := by
      linarith [hdiff_id]
    rw [hrew]
    have h2e : |2 * e + g x| ≤ (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by
      calc
        |2 * e + g x| ≤ |2 * e| + |g x| := abs_add_le _ _
        _ = 2 * |e| + |g x| := by rw [abs_mul]; norm_num
        _ ≤ (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by linarith
    have h1 : |c₂ * g x * (2 * e + g x)| ≤
        ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|)) * |e| ^ 2 := by
      calc
        |c₂ * g x * (2 * e + g x)| = |c₂| * |g x| * |2 * e + g x| := by rw [abs_mul, abs_mul]
        _ ≤ |c₂| * ((3 / 2 : ℝ) * |c₁| * |e|) * ((2 + (3 / 2 : ℝ) * |c₁|) * |e|) := by gcongr
        _ = ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|)) * |e| ^ 2 := by ring
    have h3 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
    have hRw_le : |Rw| ≤ K * Bw ^ 3 * |e| ^ 2 := by
      calc
        |Rw| ≤ K * (Bw * |e|) ^ 3 := hRw
        _ = K * Bw ^ 3 * |e| ^ 3 := by ring
        _ ≤ K * Bw ^ 3 * |e| ^ 2 := by gcongr
    have hRx_le : |Rx| ≤ K * |e| ^ 2 := hRx.trans (mul_le_mul_of_nonneg_left h3 hK)
    calc
      |c₂ * g x * (2 * e + g x) + (Rw - Rx)|
          ≤ |c₂ * g x * (2 * e + g x)| + |Rw - Rx| := abs_add_le _ _
      _ ≤ |c₂ * g x * (2 * e + g x)| + (|Rw| + |Rx|) := add_le_add_right (abs_sub _ _) _
      _ ≤ ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|)) * |e| ^ 2 +
            (K * Bw ^ 3 * |e| ^ 2 + K * |e| ^ 2) :=
          add_le_add h1 (add_le_add hRw_le hRx_le)
      _ = M₁ * |e| ^ 2 := by dsimp [M₁]; ring
  have hdiff_lb : (c₁ ^ 2 / 4) * |e| ≤ |g w - g x| := by
    have hc1gx : (c₁ ^ 2 / 2) * |e| ≤ |c₁ * g x| := by
      rw [abs_mul]
      calc
        (c₁ ^ 2 / 2) * |e| = |c₁| * ((|c₁| / 2) * |e|) := by
          have : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
          nlinarith
        _ ≤ |c₁| * |g x| := by gcongr
    have htri := abs_add_le (g w - g x) (c₁ * g x - (g w - g x))
    rw [add_sub_cancel, abs_sub_comm (c₁ * g x)] at htri
    nlinarith [abs_nonneg e]
  have hopt_diff : e ≠ 0 → |g x / (g w - g x) - 1 / c₁| ≤ (4 * M₁ / |c₁| ^ 3) * |e| := by
    intro he0
    have he_pos : 0 < |e| := abs_pos.mpr he0
    have hdiff_ne : g w - g x ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) he_pos) hdiff_lb)
    have hrew :
        g x / (g w - g x) - 1 / c₁ =
          (c₁ * g x - (g w - g x)) / (c₁ * (g w - g x)) := by
      field_simp [hdiff_ne, hc₁]
    rw [hrew, abs_div, abs_mul, div_le_iff₀ (mul_pos hc₁_pos (abs_pos.mpr hdiff_ne))]
    have hnum : |c₁ * g x - (g w - g x)| ≤ M₁ * |e| ^ 2 := by rwa [abs_sub_comm]
    have hden : (|c₁| ^ 3 / 4) * |e| ≤ |c₁| * |g w - g x| := by
      have hc1_sq : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
      calc
        (|c₁| ^ 3 / 4) * |e| = |c₁| * ((c₁ ^ 2 / 4) * |e|) := by
          rw [← hc1_sq]; ring
        _ ≤ |c₁| * |g w - g x| := by gcongr
    calc
      |c₁ * g x - (g w - g x)| ≤ M₁ * |e| ^ 2 := hnum
      _ = ((4 * M₁ / |c₁| ^ 3) * |e|) * ((|c₁| ^ 3 / 4) * |e|) := by
          field_simp [hc₁_pos.ne']
      _ ≤ ((4 * M₁ / |c₁| ^ 3) * |e|) * (|c₁| * |g w - g x|) := by gcongr
  exact ⟨hdiff_dev, hdiff_lb, hopt_diff⟩

private lemma ss1_step_error_local {g : ℝ → ℝ} {xStar c₁ c₂ K e : ℝ}
    (hc₁ : c₁ ≠ 0) (hK : 0 ≤ K) (he1 : |e| ≤ 1)
    (hgx_ub : |g (xStar + e)| ≤ (3 / 2 : ℝ) * |c₁| * |e|)
    (hRx : |g (xStar + e) - (c₁ * e + c₂ * e ^ 2)| ≤ K * |e| ^ 3)
    (hRw : |g (xStar + e + g (xStar + e)) -
      (c₁ * (e + g (xStar + e)) + c₂ * (e + g (xStar + e)) ^ 2)| ≤
      K * ((1 + (3 / 2 : ℝ) * |c₁|) * |e|) ^ 3)
    (hdiff_lb : (c₁ ^ 2 / 4) * |e| ≤ |g (xStar + e + g (xStar + e)) - g (xStar + e)|) :
    let Bw := 1 + (3 / 2 : ℝ) * |c₁|
    let Cy := 4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) /
      c₁ ^ 2 + 1
    let Cy0 := 4 * (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2 + 1
    |ss1Step g (xStar + e) - xStar| ≤ Cy * |e| ^ 2 ∧
    (c₂ = 0 → |ss1Step g (xStar + e) - xStar| ≤ Cy0 * |e| ^ 3) := by
  dsimp only
  set Bw := 1 + (3 / 2 : ℝ) * |c₁|
  set Cy := 4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) /
    c₁ ^ 2 + 1
  set Cy0 := 4 * (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2 + 1
  set x := xStar + e
  set w := x + g x
  set y := ss1Step g x
  by_cases he0 : e = 0
  · have hgx0 : g xStar = 0 := abs_nonpos_iff.mp (by simpa [x, he0] using hgx_ub)
    simp [y, x, he0, hgx0]
  · have he_pos : 0 < |e| := abs_pos.mpr he0
    have hdiff_ne : g w - g x ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) he_pos) hdiff_lb)
    set Rx := g x - (c₁ * e + c₂ * e ^ 2)
    set Rw := g w - (c₁ * (e + g x) + c₂ * (e + g x) ^ 2)
    have hdiff_id : g w - g x = c₁ * g x + c₂ * g x * (2 * e + g x) + (Rw - Rx) := by
      dsimp [Rw, Rx]; ring
    have hy_eq : y - xStar = (e * (g w - g x) - g x ^ 2) / (g w - g x) := by
      have hy_def : y = x - g x ^ 2 / (g w - g x) := by
        dsimp [y, w]; exact ss1Step_real g x
      have hx_sub : x - xStar = e := by dsimp [x]; ring
      rw [hy_def, show x - g x ^ 2 / (g w - g x) - xStar =
        (x - xStar) - g x ^ 2 / (g w - g x) by ring, hx_sub]
      field_simp [hdiff_ne]
    have hN1 :
        e * (g w - g x) - g x ^ 2 =
          c₂ * g x * e * (e + g x) + e * (Rw - Rx) - g x * Rx := by
      have hgx_id : g x = c₁ * e + c₂ * e ^ 2 + Rx := by dsimp [Rx]; ring
      calc
        e * (g w - g x) - g x ^ 2
            = e * (c₁ * g x + c₂ * g x * (2 * e + g x) + (Rw - Rx)) -
                g x * (c₁ * e + c₂ * e ^ 2 + Rx) := by rw [hdiff_id]; nth_rw 3 [hgx_id]; ring
        _ = c₂ * g x * e * (e + g x) + e * (Rw - Rx) - g x * Rx := by ring
    have htail :
        |e * (Rw - Rx) - g x * Rx| ≤
          (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := by
      have h1 : |e * (Rw - Rx)| ≤ (K * Bw ^ 3 + K) * |e| ^ 4 := by
        calc
          |e * (Rw - Rx)| = |e| * |Rw - Rx| := abs_mul _ _
          _ ≤ |e| * (|Rw| + |Rx|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ ≤ |e| * (K * (Bw * |e|) ^ 3 + K * |e| ^ 3) :=
              mul_le_mul_of_nonneg_left (add_le_add hRw hRx) (abs_nonneg _)
          _ = (K * Bw ^ 3 + K) * |e| ^ 4 := by ring
      have h2 : |g x * Rx| ≤ ((3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := by
        calc
          |g x * Rx| = |g x| * |Rx| := abs_mul _ _
          _ ≤ ((3 / 2 : ℝ) * |c₁| * |e|) * (K * |e| ^ 3) :=
              mul_le_mul hgx_ub hRx (abs_nonneg _) (by positivity)
          _ = ((3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := by ring
      calc
        |e * (Rw - Rx) - g x * Rx| ≤ |e * (Rw - Rx)| + |g x * Rx| := abs_sub _ _
        _ ≤ (K * Bw ^ 3 + K) * |e| ^ 4 + ((3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 :=
            add_le_add h1 h2
        _ = (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := by ring
    refine ⟨?_, fun hc2_zero ↦ ?_⟩
    · have hnum1 :
          |e * (g w - g x) - g x ^ 2| ≤
            ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) *
              |e| ^ 3 := by
        rw [hN1]
        have hfirst : |c₂ * g x * e * (e + g x)| ≤
            ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw) * |e| ^ 3 := by
          have hew : |e + g x| ≤ Bw * |e| := by
            calc
              |e + g x| ≤ |e| + |g x| := abs_add_le _ _
              _ ≤ Bw * |e| := by dsimp [Bw]; linarith
          calc
            |c₂ * g x * e * (e + g x)| = |c₂| * |g x| * |e| * |e + g x| := by
              rw [abs_mul, abs_mul, abs_mul]
            _ ≤ |c₂| * ((3 / 2 : ℝ) * |c₁| * |e|) * |e| * (Bw * |e|) := by gcongr
            _ = ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw) * |e| ^ 3 := by ring
        have h43 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        have htail3 : |e * (Rw - Rx) - g x * Rx| ≤
            (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 3 :=
          htail.trans (mul_le_mul_of_nonneg_left h43 (by positivity))
        have htri := abs_add_le (c₂ * g x * e * (e + g x)) (e * (Rw - Rx) - g x * Rx)
        calc
          |c₂ * g x * e * (e + g x) + e * (Rw - Rx) - g x * Rx|
              = |c₂ * g x * e * (e + g x) + (e * (Rw - Rx) - g x * Rx)| := by rw [add_sub_assoc]
          _ ≤ |c₂ * g x * e * (e + g x)| + |e * (Rw - Rx) - g x * Rx| := htri
          _ ≤ ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw) * |e| ^ 3 +
                (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 3 :=
              add_le_add hfirst htail3
          _ = ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) *
                |e| ^ 3 := by ring
      rw [hy_eq, abs_div, div_le_iff₀ (abs_pos.mpr hdiff_ne)]
      calc
        |e * (g w - g x) - g x ^ 2|
            ≤ ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) *
                |e| ^ 3 := hnum1
        _ = ((4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K +
              (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2) * |e| ^ 2) * ((c₁ ^ 2 / 4) * |e|) := by
            field_simp [hc₁]
        _ ≤ (Cy * |e| ^ 2) * |g w - g x| := by
            have hCy_le :
                4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K +
                  (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2 ≤ Cy := by dsimp [Cy]; linarith
            gcongr
    · have hN1_0 :
          |e * (g w - g x) - g x ^ 2| ≤
            (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := by
        rw [hN1, hc2_zero]; simpa using htail
      rw [hy_eq, abs_div, div_le_iff₀ (abs_pos.mpr hdiff_ne)]
      calc
        |e * (g w - g x) - g x ^ 2|
            ≤ (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) * |e| ^ 4 := hN1_0
        _ = ((4 * (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2) * |e| ^ 3) *
              ((c₁ ^ 2 / 4) * |e|) := by field_simp [hc₁]
        _ ≤ (Cy0 * |e| ^ 3) * |g w - g x| := by
            have hCy0_le :
                4 * (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2 ≤ Cy0 := by
              dsimp [Cy0]; linarith
            gcongr

lemma step_one_estimates {g : ℝ → ℝ} {xStar K : ℝ}
    (hK : 0 ≤ K) (hc₁ : deriv g xStar ≠ 0)
    (htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3) :
    ∃ δ₁ > 0, ∃ Cy > 0, ∃ Cy0 > 0,
      ∀ x : ℝ, |x - xStar| < δ₁ →
        let c₁ := deriv g xStar
        let c₂ := deriv (deriv g) xStar / 2
        let y := ss1Step g x
        let w := x + g x
        (|x - xStar| ≤ 1 ∧ |w - xStar| ≤ 1 ∧ |y - xStar| ≤ 1) ∧
        ((|c₁| / 2) * |x - xStar| ≤ |g x| ∧ |g x| ≤ (3 / 2 : ℝ) * |c₁| * |x - xStar|) ∧
        ((|c₁| / 2) * |w - xStar| ≤ |g w| ∧ |g w| ≤ (3 / 2 : ℝ) * |c₁| * |w - xStar|) ∧
        ((|c₁| / 2) * |y - xStar| ≤ |g y| ∧ |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar|) ∧
        (c₁ ^ 2 / 4) * |x - xStar| ≤ |g w - g x| ∧
        (x ≠ xStar → |g x / (g w - g x) - 1 / c₁| ≤
          (4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
            K * (1 + (3 / 2 : ℝ) * |c₁|) ^ 3 + K) / |c₁| ^ 3) * |x - xStar|) ∧
        |y - xStar| ≤ Cy * |x - xStar| ^ 2 ∧
        (c₂ = 0 → |y - xStar| ≤ Cy0 * |x - xStar| ^ 3) := by
  let c₁ := deriv g xStar
  let c₂ := deriv (deriv g) xStar / 2
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  let Bw := 1 + (3 / 2 : ℝ) * |c₁|
  have hBw_ge : 1 ≤ Bw := by
    dsimp [Bw]
    have h0 : 0 ≤ (3 / 2 : ℝ) * |c₁| := by positivity
    linarith only [h0]
  have hBw_pos : 0 < Bw := by linarith only [hBw_ge]
  let M₁ := (3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) + K * Bw ^ 3 + K
  let Cy := 4 * ((3 / 2 : ℝ) * |c₂| * |c₁| * Bw + K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) /
    c₁ ^ 2 + 1
  let Cy0 := 4 * (K * Bw ^ 3 + K + (3 / 2 : ℝ) * |c₁| * K) / c₁ ^ 2 + 1
  have hCy_pos : 0 < Cy := by dsimp [Cy]; positivity
  let r₁ := min 1 (|c₁| / (2 * (|c₂| + K + 1)))
  let δ₁ := min (r₁ / (2 * Bw)) (min (c₁ ^ 2 / (4 * M₁ + 1)) (r₁ / (2 * Cy + 1)))
  have hr₁_pos : 0 < r₁ := lt_min zero_lt_one (by positivity)
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₁_small : (|c₂| + K) * r₁ ≤ |c₁| / 2 := by
    have hmul := (le_div_iff₀ (by positivity)).mp (min_le_right 1 (|c₁| / (2 * (|c₂| + K + 1))))
    nlinarith [hr₁_pos]
  refine ⟨δ₁, hδ₁_pos, Cy, hCy_pos, Cy0, by positivity, fun x hx ↦ ?_⟩
  dsimp only
  set e := x - xStar
  have hxe : xStar + e = x := by dsimp [e]; ring
  have h1 : |e| * (2 * Bw) ≤ r₁ := by
    have hlt := lt_of_lt_of_le hx (min_le_left _ _)
    exact ((lt_div_iff₀ (by positivity)).mp hlt).le
  have h2 : M₁ * |e| ≤ c₁ ^ 2 / 4 := by
    have hlt := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := (lt_div_iff₀ (by positivity)).mp hlt
    nlinarith [abs_nonneg e]
  have h3 : |e| * (2 * Cy + 1) ≤ r₁ := by
    have hlt := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
    exact ((lt_div_iff₀ (by positivity)).mp hlt).le
  have he_lt_r₁ : |e| ≤ r₁ := by nlinarith [abs_nonneg e]
  have he1 : |e| ≤ 1 := he_lt_r₁.trans hr₁_le1
  obtain ⟨hgx_lb, hgx_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay x he1) he_lt_r₁
  have hw_dist : |x + g x - xStar| ≤ Bw * |e| := by
    calc
      |x + g x - xStar| = |e + g x| := by dsimp [e]; ring_nf
      _ ≤ |e| + |g x| := abs_add_le _ _
      _ ≤ Bw * |e| := by dsimp [Bw]; linarith
  have hw_lt_r₁ : |x + g x - xStar| ≤ r₁ := by nlinarith [abs_nonneg e]
  have hw1 : |x + g x - xStar| ≤ 1 := hw_lt_r₁.trans hr₁_le1
  obtain ⟨hgw_lb, hgw_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay (x + g x) hw1) hw_lt_r₁
  have hRx : |g (xStar + e) - (c₁ * e + c₂ * e ^ 2)| ≤ K * |e| ^ 3 := by
    rw [hxe]; exact htay x he1
  have hRw : |g (xStar + e + g (xStar + e)) -
      (c₁ * (e + g (xStar + e)) + c₂ * (e + g (xStar + e)) ^ 2)| ≤ K * (Bw * |e|) ^ 3 := by
    rw [hxe]
    have hwe : (x + g x) - xStar = e + g x := by dsimp [e]; ring
    rw [← hwe]
    have hpow : |x + g x - xStar| ^ 3 ≤ (Bw * |e|) ^ 3 := by gcongr
    exact (htay (x + g x) hw1).trans (mul_le_mul_of_nonneg_left hpow hK)
  have hgx_lb' : (|c₁| / 2) * |e| ≤ |g (xStar + e)| := by rwa [hxe]
  have hgx_ub' : |g (xStar + e)| ≤ (3 / 2 : ℝ) * |c₁| * |e| := by rwa [hxe]
  obtain ⟨_, hdiff_lb0, hopt_diff0⟩ :=
    forward_diff_local_bounds hc₁ hK he1 hgx_lb' hgx_ub' hRx hRw h2
  obtain ⟨hy_quad0, hy_cub0⟩ := ss1_step_error_local hc₁ hK he1 hgx_ub' hRx hRw hdiff_lb0
  have hdiff_lb : (c₁ ^ 2 / 4) * |e| ≤ |g (x + g x) - g x| := by rwa [hxe] at hdiff_lb0
  have hopt_diff :
      x ≠ xStar → |g x / (g (x + g x) - g x) - 1 / c₁| ≤ (4 * M₁ / |c₁| ^ 3) * |e| := by
    intro hxeq
    have h1 := hopt_diff0 (sub_ne_zero.mpr hxeq)
    rwa [hxe] at h1
  have hy_quad : |ss1Step g x - xStar| ≤ Cy * |e| ^ 2 := by rwa [hxe] at hy_quad0
  have hy_cub : c₂ = 0 → |ss1Step g x - xStar| ≤ Cy0 * |e| ^ 3 := by rwa [hxe] at hy_cub0
  have hy_lt_r₁ : |ss1Step g x - xStar| ≤ r₁ := by
    have hCy_e : Cy * |e| ≤ 2 * Cy + 1 := by nlinarith [he1]
    calc
      |ss1Step g x - xStar| ≤ Cy * |e| ^ 2 := hy_quad
      _ = (Cy * |e|) * |e| := by ring
      _ ≤ (2 * Cy + 1) * |e| := by gcongr
      _ = |e| * (2 * Cy + 1) := by ring
      _ ≤ r₁ := h3
  have hy1 : |ss1Step g x - xStar| ≤ 1 := hy_lt_r₁.trans hr₁_le1
  obtain ⟨hgy_lb, hgy_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay (ss1Step g x) hy1) hy_lt_r₁
  exact ⟨⟨he1, hw1, hy1⟩, ⟨hgx_lb, hgx_ub⟩, ⟨hgw_lb, hgw_ub⟩, ⟨hgy_lb, hgy_ub⟩,
    hdiff_lb, hopt_diff, hy_quad, hy_cub⟩

lemma opt_ratio_bound {g : ℝ → ℝ} {xStar x c₁ : ℝ} (hc₁ : c₁ ≠ 0) (hxeq : x ≠ xStar)
    (hgx_ub : |g x| ≤ (3 / 2 : ℝ) * |c₁| * |x - xStar|)
    (hdiff_lb : c₁ ^ 2 / 4 * |x - xStar| ≤ |g (x + g x) - g x|) :
    g (x + g x) - g x ≠ 0 ∧ |g x / (g (x + g x) - g x)| ≤ 6 / |c₁| := by
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  have he_pos : 0 < |x - xStar| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
  have hdiff_ne : g (x + g x) - g x ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) he_pos) hdiff_lb)
  refine ⟨hdiff_ne, ?_⟩
  have hdiff_pos : 0 < |g (x + g x) - g x| := abs_pos.mpr hdiff_ne
  rw [abs_div, div_le_iff₀ hdiff_pos]
  calc
    |g x| ≤ (3 / 2 : ℝ) * |c₁| * |x - xStar| := hgx_ub
    _ = (6 / |c₁|) * ((c₁ ^ 2 / 4) * |x - xStar|) := by
        have : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
        field_simp [hc₁_pos.ne']; linarith only [this]
    _ ≤ (6 / |c₁|) * |g (x + g x) - g x| := by gcongr

lemma step_gw_lower_bound {g : ℝ → ℝ} {xStar x c₁ c₂ K : ℝ}
    (hK : 0 ≤ K) (he1 : |x - xStar| ≤ 1)
    (hsmall_in : (|c₂| + K) * |x - xStar| ≤ |1 + c₁| / 2)
    (htay : |g x - (c₁ * (x - xStar) + c₂ * (x - xStar) ^ 2)| ≤ K * |x - xStar| ^ 3)
    (hgw_lb : (|c₁| / 2) * |x + g x - xStar| ≤ |g (x + g x)|) :
    (|c₁| * |1 + c₁| / 4) * |x - xStar| ≤ |g (x + g x)| := by
  set e := x - xStar
  set w := x + g x
  have hwe : w - xStar = (1 + c₁) * e + (g x - c₁ * e) := by dsimp [w, e]; ring
  have herr : |g x - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2 := by
    have ht : |g x - c₁ * e - c₂ * e ^ 2| ≤ K * |e| ^ 3 := by
      simpa [sub_add_eq_sub_sub] using htay
    have he32 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
    have htri := abs_add_le (g x - (c₁ * e + c₂ * e ^ 2)) (c₂ * e ^ 2)
    simp only [sub_add_eq_sub_sub, sub_add_cancel, abs_mul, abs_pow] at htri
    calc
      |g x - c₁ * e| ≤ |g x - c₁ * e - c₂ * e ^ 2| + |c₂| * |e| ^ 2 := htri
      _ ≤ K * |e| ^ 3 + |c₂| * |e| ^ 2 := by linarith only [ht]
      _ ≤ K * |e| ^ 2 + |c₂| * |e| ^ 2 := by gcongr
      _ = (|c₂| + K) * |e| ^ 2 := by ring
  have herr_lin : |g x - c₁ * e| ≤ (|1 + c₁| / 2) * |e| := by
    calc
      |g x - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2 := herr
      _ = ((|c₂| + K) * |e|) * |e| := by ring
      _ ≤ (|1 + c₁| / 2) * |e| := by gcongr
  have htri := abs_add_le (w - xStar) (-(g x - c₁ * e))
  rw [abs_neg, show (w - xStar) + -(g x - c₁ * e) = (1 + c₁) * e by linarith only [hwe],
    abs_mul] at htri
  have hw_lb : (|1 + c₁| / 2) * |e| ≤ |w - xStar| := by linarith only [htri, herr_lin]
  calc
    (|c₁| * |1 + c₁| / 4) * |e| = (|c₁| / 2) * ((|1 + c₁| / 2) * |e|) := by ring
    _ ≤ (|c₁| / 2) * |w - xStar| := by gcongr
    _ ≤ |g w| := hgw_lb

private lemma ss2_hp3_neg_one_case {g : ℝ → ℝ} {xStar K x : ℝ}
    (hK : 0 ≤ K) (hc1_val : deriv g xStar = -1)
    (htay0 : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar))| ≤ K * |u - xStar| ^ 3)
    (he1 : |x - xStar| ≤ 1) (hw1 : |x + g x - xStar| ≤ 1)
    (hgw_lb : (|deriv g xStar| / 2) * |x + g x - xStar| ≤ |g (x + g x)|)
    (hgy_ub : |g (ss1Step g x)| ≤ (3 / 2 : ℝ) * |deriv g xStar| * |ss1Step g x - xStar|)
    (hdiff_lb : (deriv g xStar ^ 2 / 4) * |x - xStar| ≤ |g (x + g x) - g x|)
    (hopt_ub : |g x / (g (x + g x) - g x)| ≤ 6 / |deriv g xStar|) :
    let c₁ := deriv g xStar
    let Ch := 4 * (K ^ 3 + K) / c₁ ^ 2 + 1
    let C3 := max (9 * |c₁| * Ch ^ 2) 1
    let y := ss1Step g x
    let w := x + g x
    let e := x - xStar
    |(g x / (g w - g x)) * (g y / g w) * g y| ≤ (6 / |c₁|) * C3 * K * |e| ^ 4 := by
  dsimp only
  set c₁ := deriv g xStar
  set Ch := 4 * (K ^ 3 + K) / c₁ ^ 2 + 1
  set C3 := max (9 * |c₁| * Ch ^ 2) 1
  set y := ss1Step g x
  set w := x + g x
  set e := x - xStar
  have hc₁ : c₁ ≠ 0 := by rw [hc1_val]; norm_num
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  have hc1_abs : |c₁| = 1 := by rw [hc1_val]; norm_num
  by_cases hx0 : x = xStar
  · subst hx0
    have hgx0 : g x = 0 := abs_nonpos_iff.mp (by simpa using htay0 x (by simp))
    have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hzero : |(g x / (g w - g x)) * (g y / g w) * g y| = 0 := by simp [y, hgx0]
    rw [hzero]; positivity
  · have he_ne : e ≠ 0 := sub_ne_zero.mpr hx0
    have he_pos : 0 < |e| := abs_pos.mpr he_ne
    have hw_err : |w - xStar| ≤ K * |e| ^ 3 := by
      have hwe : w - xStar = g x - c₁ * e := by rw [hc1_val]; dsimp [w, e]; ring
      rw [hwe]; exact htay0 x he1
    by_cases hgw0 : g w = 0
    · have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hzero : |(g x / (g w - g x)) * (g y / g w) * g y| = 0 := by simp [hgw0]
      rw [hzero]; positivity
    · have hgw_pos : 0 < |g w| := abs_pos.mpr hgw0
      have hdiff_ne : g w - g x ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) he_pos) hdiff_lb)
      have hN1_hw : |e * (g w - g x) - g x ^ 2| ≤ (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := by
        have hwe : w - xStar = e + g x := by dsimp [w, e]; ring
        set Rx0 := g x - c₁ * e
        set Rw0 := g w - c₁ * (w - xStar)
        have hRx0 : |Rx0| ≤ K * |e| ^ 3 := htay0 x he1
        have hRw0 : |Rw0| ≤ K * |w - xStar| ^ 3 := htay0 w hw1
        have hrew :
            e * (g w - g x) - g x ^ 2 = e * Rw0 - Rx0 * (w - xStar) := by
          have hgx_eq : g x = -e + Rx0 := by dsimp [Rx0]; rw [hc1_val]; ring
          have hgw_eq : g w = -(w - xStar) + Rw0 := by dsimp [Rw0]; rw [hc1_val]; ring
          rw [hgw_eq, hwe, hgx_eq]; ring
        rw [hrew]
        have hw_sq_le : |w - xStar| ^ 2 ≤ (K * |e| ^ 3) ^ 2 := by gcongr
        have he62 : |e| ^ 6 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        have hRw0' : |Rw0| ≤ K ^ 3 * |e| ^ 2 * |w - xStar| := by
          calc
            |Rw0| ≤ K * |w - xStar| ^ 3 := hRw0
            _ = K * |w - xStar| ^ 2 * |w - xStar| := by ring
            _ ≤ K * (K * |e| ^ 3) ^ 2 * |w - xStar| := by gcongr
            _ = K ^ 3 * |e| ^ 6 * |w - xStar| := by ring
            _ ≤ K ^ 3 * |e| ^ 2 * |w - xStar| := by gcongr
        calc
          |e * Rw0 - Rx0 * (w - xStar)|
              ≤ |e * Rw0| + |Rx0 * (w - xStar)| := abs_sub _ _
          _ = |e| * |Rw0| + |Rx0| * |w - xStar| := by rw [abs_mul, abs_mul]
          _ ≤ |e| * (K ^ 3 * |e| ^ 2 * |w - xStar|) + (K * |e| ^ 3) * |w - xStar| := by gcongr
          _ = (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := by ring
      have hy_hw : |y - xStar| ≤ Ch * |e| ^ 2 * |w - xStar| := by
        have hy_eq : y - xStar = (e * (g w - g x) - g x ^ 2) / (g w - g x) := by
          dsimp [y, e]
          rw [ss1Step_real]
          change (x - g x ^ 2 / (g w - g x)) - xStar =
            ((x - xStar) * (g w - g x) - g x ^ 2) / (g w - g x)
          field_simp [hdiff_ne]; ring
        rw [hy_eq, abs_div, div_le_iff₀ (abs_pos.mpr hdiff_ne)]
        calc
          |e * (g w - g x) - g x ^ 2|
              ≤ (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := hN1_hw
          _ = ((4 * (K ^ 3 + K) / c₁ ^ 2) * |e| ^ 2 * |w - xStar|) *
                ((c₁ ^ 2 / 4) * |e|) := by field_simp [hc₁]
          _ ≤ (Ch * |e| ^ 2 * |w - xStar|) * |g w - g x| := by
              have hCh_le : 4 * (K ^ 3 + K) / c₁ ^ 2 ≤ Ch := by dsimp [Ch]; linarith only
              gcongr
      have hgy_hw : |g y| ≤ (3 / 2 : ℝ) * |c₁| * Ch * |e| ^ 2 * |w - xStar| := by
        calc
          |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar| := hgy_ub
          _ ≤ (3 / 2 : ℝ) * |c₁| * (Ch * |e| ^ 2 * |w - xStar|) := by gcongr
          _ = (3 / 2 : ℝ) * |c₁| * Ch * |e| ^ 2 * |w - xStar| := by ring
      have hdiv_hw : |g y| ^ 2 / |g w| ≤ C3 * K * |e| ^ 4 := by
        rw [div_le_iff₀ hgw_pos]
        have hC3_ge : 9 * |c₁| * Ch ^ 2 ≤ C3 := le_max_left _ _
        have hhalf_le : (9 / 2 : ℝ) * |c₁| * Ch ^ 2 * K * |e| ^ 7 ≤
            9 * |c₁| * Ch ^ 2 * K * |e| ^ 7 := by
          have hnonneg : 0 ≤ |c₁| * Ch ^ 2 * K * |e| ^ 7 := by positivity
          linarith only [hnonneg]
        have he74 : |e| ^ 7 ≤ |e| ^ 4 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        calc
          |g y| ^ 2 ≤ ((3 / 2 : ℝ) * |c₁| * Ch * |e| ^ 2 * |w - xStar|) ^ 2 := by gcongr
          _ = ((9 / 2 : ℝ) * |c₁| * Ch ^ 2 * |e| ^ 4 * |w - xStar|) *
                ((|c₁| / 2) * |w - xStar|) := by
              rw [hc1_abs]; ring
          _ ≤ ((9 / 2 : ℝ) * |c₁| * Ch ^ 2 * |e| ^ 4 * (K * |e| ^ 3)) * |g w| := by
              gcongr
          _ = ((9 / 2 : ℝ) * |c₁| * Ch ^ 2 * K * |e| ^ 7) * |g w| := by ring
          _ ≤ (9 * |c₁| * Ch ^ 2 * K * |e| ^ 7) * |g w| := by gcongr
          _ ≤ (C3 * K * |e| ^ 4) * |g w| := by gcongr
      rw [abs_mul, abs_mul, abs_div (g y) (g w)]
      calc
        |g x / (g w - g x)| * (|g y| / |g w|) * |g y|
            = |g x / (g w - g x)| * (|g y| ^ 2 / |g w|) := by ring
        _ ≤ (6 / |c₁|) * (C3 * K * |e| ^ 4) := by gcongr
        _ = (6 / |c₁|) * C3 * K * |e| ^ 4 := by ring

/-- Local fourth-order convergence of `SS2` in 1D (`Corollary 1`) when the second derivative
`deriv (deriv g) xStar = 0`: for `ContDiff ℝ 3 g` with `g xStar = 0`, `deriv g xStar ≠ 0`, and
`deriv (deriv g) xStar = 0`, `|ss2Step g x - xStar| ≤ C * |x - xStar| ^ 4` near `xStar`. -/
theorem ss2Step_1d_quartic_local_of_second_deriv_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {xStar : ℝ}
    (hroot : g xStar = 0) (hc₁ : deriv g xStar ≠ 0) (hc₂ : deriv (deriv g) xStar = 0) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ → |ss2Step g x - xStar| ≤ C * |x - xStar| ^ 4 := by
  obtain ⟨K, hK, htay_raw⟩ := taylor_cubic_bound_of_contDiff hg xStar
  have htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := fun u hu ↦ by
    simpa [hroot] using htay_raw u hu
  have htay0 : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar))| ≤ K * |u - xStar| ^ 3 := fun u hu ↦ by
    simpa [hroot, hc₂] using htay_raw u hu
  obtain ⟨δ₁, hδ₁_pos, _, _, Cy0, _, hest⟩ := step_one_estimates hK hc₁ htay
  let c₁ := deriv g xStar
  have hc₁_ne' : c₁ ≠ 0 := hc₁
  have hc₂' : deriv (deriv g) xStar / 2 = 0 := by simp [hc₂]
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  let Bw := 1 + (3 / 2 : ℝ) * |c₁|
  let M₁ := K * Bw ^ 3 + K
  let Mopt := 4 * M₁ / |c₁| ^ 3
  let Ch := 4 * (K ^ 3 + K) / c₁ ^ 2 + 1
  let C3 := max (9 * |c₁| * Ch ^ 2) 1
  let δ := min δ₁ (if h : 1 + c₁ = 0 then 1 else |1 + c₁| / (2 * (K + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₁_pos ?_
    split_ifs with h
    · exact zero_lt_one
    · positivity
  let C :=
    (K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 +
      27 * Cy0 ^ 2 +
      (if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K else (54 / |1 + c₁|) * Cy0 ^ 2) + 1
  have h4_nonneg : 0 ≤
      if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K else (54 / |1 + c₁|) * Cy0 ^ 2 := by
    split_ifs with h
    · positivity
    · have : 0 < |1 + c₁| := abs_pos.mpr h; positivity
  have hMopt_nonneg : 0 ≤ Mopt := by positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hC_ge :
      (K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 +
        27 * Cy0 ^ 2 +
        (if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K
          else (54 / |1 + c₁|) * Cy0 ^ 2) ≤ C := by
    dsimp [C]; linarith only
  refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
  by_cases hxeq : x = xStar
  · subst hxeq
    simp [hroot]
  · obtain ⟨⟨he1, hw1, hy1⟩, ⟨hgx_lb, hgx_ub⟩, ⟨hgw_lb, _⟩, ⟨_, hgy_ub⟩,
      hdiff_lb, hopt_diff, _, hy0_fn⟩ := hest x (lt_of_lt_of_le hx (min_le_left _ _))
    have hy_le : |ss1Step g x - xStar| ≤ Cy0 * |x - xStar| ^ 3 := hy0_fn hc₂'
    have hopt_diff' : |g x / (g (x + g x) - g x) - 1 / c₁| ≤ Mopt * |x - xStar| := by
      simpa [c₁, hc₂', M₁, Mopt] using hopt_diff hxeq
    clear_value C Mopt M₁ Bw
    set e := x - xStar
    set y := ss1Step g x
    set w := x + g x
    have he_ne : e ≠ 0 := sub_ne_zero.mpr hxeq
    have he_pos : 0 < |e| := abs_pos.mpr he_ne
    obtain ⟨hdiff_ne, hopt_ub⟩ := opt_ratio_bound hc₁_ne' hxeq hgx_ub hdiff_lb
    have hgy_err : |g y - c₁ * (y - xStar)| ≤ K * |y - xStar| ^ 3 := htay0 y hy1
    have hgy_le3 : |g y| ≤ (3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3) := by
      calc
        |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar| := hgy_ub
        _ ≤ (3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3) := by gcongr
    have hp1 :
        |(y - xStar) - (g x / (g w - g x)) * g y| ≤
          ((K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0) * |e| ^ 4 := by
      have hdecomp :
          (y - xStar) - (g x / (g w - g x)) * g y =
            (1 / c₁) * (c₁ * (y - xStar) - g y) + (1 / c₁ - g x / (g w - g x)) * g y := by
        field_simp [hc₁_ne', hdiff_ne]; ring
      rw [hdecomp]
      have hy32 : |y - xStar| ^ 3 ≤ |y - xStar| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg (y - xStar)) hy1 (by omega)
      have hy2 : |y - xStar| ^ 2 ≤ (Cy0 * |e| ^ 3) ^ 2 := by gcongr
      have he64 : |e| ^ 6 ≤ |e| ^ 4 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
      have ha_coeff : 0 ≤ (K / |c₁|) * Cy0 ^ 2 := by positivity
      have ha : |(1 / c₁) * (c₁ * (y - xStar) - g y)| ≤ (K / |c₁|) * Cy0 ^ 2 * |e| ^ 4 := by
        rw [abs_mul, abs_div, abs_one, abs_sub_comm]
        calc
          1 / |c₁| * |g y - c₁ * (y - xStar)| ≤ 1 / |c₁| * (K * |y - xStar| ^ 3) := by gcongr
          _ ≤ 1 / |c₁| * (K * |y - xStar| ^ 2) := by gcongr
          _ ≤ 1 / |c₁| * (K * (Cy0 * |e| ^ 3) ^ 2) := by gcongr
          _ = (K / |c₁|) * Cy0 ^ 2 * |e| ^ 6 := by ring
          _ ≤ (K / |c₁|) * Cy0 ^ 2 * |e| ^ 4 := mul_le_mul_of_nonneg_left he64 ha_coeff
      have hb : |(1 / c₁ - g x / (g w - g x)) * g y| ≤
          (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 * |e| ^ 4 := by
        rw [abs_mul, abs_sub_comm]
        calc
          |g x / (g w - g x) - 1 / c₁| * |g y|
              ≤ (Mopt * |e|) * ((3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3)) :=
                mul_le_mul hopt_diff' hgy_le3 (abs_nonneg _) (by positivity)
          _ = (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 * |e| ^ 4 := by ring
      calc
        |(1 / c₁) * (c₁ * (y - xStar) - g y) + (1 / c₁ - g x / (g w - g x)) * g y|
            ≤ |(1 / c₁) * (c₁ * (y - xStar) - g y)| +
                |(1 / c₁ - g x / (g w - g x)) * g y| := abs_add_le _ _
        _ ≤ ((K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0) * |e| ^ 4 := by
            have hab := add_le_add ha hb
            linarith only [hab]
    have hp2 :
        |(g x / (g w - g x)) * (g y / g x) * g y| ≤ 27 * Cy0 ^ 2 * |e| ^ 4 := by
      have hgx_pos : 0 < |g x| := lt_of_lt_of_le (mul_pos (half_pos hc₁_pos) he_pos) hgx_lb
      rw [abs_mul, abs_mul, abs_div (g y) (g x)]
      have hgy_sq : |g y| ^ 2 ≤ ((3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3)) ^ 2 := by gcongr
      have he54 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
      have hdiv_le : |g y| ^ 2 / |g x| ≤ (9 / 2 : ℝ) * |c₁| * Cy0 ^ 2 * |e| ^ 4 := by
        rw [div_le_iff₀ hgx_pos]
        calc
          |g y| ^ 2 ≤ ((3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3)) ^ 2 := hgy_sq
          _ = ((9 / 2 : ℝ) * |c₁| * Cy0 ^ 2 * |e| ^ 5) * ((|c₁| / 2) * |e|) := by ring
          _ ≤ ((9 / 2 : ℝ) * |c₁| * Cy0 ^ 2 * |e| ^ 4) * ((|c₁| / 2) * |e|) := by gcongr
          _ ≤ ((9 / 2 : ℝ) * |c₁| * Cy0 ^ 2 * |e| ^ 4) * |g x| := by gcongr
      calc
        |g x / (g w - g x)| * (|g y| / |g x|) * |g y|
            = |g x / (g w - g x)| * (|g y| ^ 2 / |g x|) := by ring
        _ ≤ (6 / |c₁|) * ((9 / 2 : ℝ) * |c₁| * Cy0 ^ 2 * |e| ^ 4) := by gcongr
        _ = 27 * Cy0 ^ 2 * |e| ^ 4 := by field_simp [hc₁_pos.ne']; ring
    have hp3 :
        |(g x / (g w - g x)) * (g y / g w) * g y| ≤
          (if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K else
            (54 / |1 + c₁|) * Cy0 ^ 2) * |e| ^ 4 := by
      split_ifs with hc1_neg
      · have hc1_val : c₁ = -1 := by linarith only [hc1_neg]
        exact ss2_hp3_neg_one_case hK hc1_val htay0 he1 hw1 hgw_lb hgy_ub hdiff_lb hopt_ub
      · have hc11_pos : 0 < |1 + c₁| := abs_pos.mpr hc1_neg
        have hw_lb : (|1 + c₁| / 2) * |e| ≤ |w - xStar| := by
          have hwe : w - xStar = (1 + c₁) * e + (g x - c₁ * e) := by dsimp [w, e]; ring
          have herr : |g x - c₁ * e| ≤ K * |e| ^ 3 := htay0 x he1
          have hsmall : K * |e| ≤ |1 + c₁| / 2 := by
            have h1 : |e| < |1 + c₁| / (2 * (K + 1)) := by
              have h2 := lt_of_lt_of_le hx (min_le_right _ _)
              simpa [hc1_neg] using h2
            have h2 := (lt_div_iff₀ (by positivity)).mp h1
            have h3 : 0 ≤ 2 * |e| := by positivity
            linarith only [h2, h3]
          have he32 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
          have he21 : |e| ^ 2 ≤ |e| := by
            simpa using pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega : 1 ≤ 2)
          have herr_lin : |g x - c₁ * e| ≤ (|1 + c₁| / 2) * |e| := by
            calc
              |g x - c₁ * e| ≤ K * |e| ^ 3 := herr
              _ ≤ K * |e| ^ 2 := by gcongr
              _ = (K * |e|) * |e| := by ring
              _ ≤ (|1 + c₁| / 2) * |e| := by gcongr
          have htri := abs_add_le (w - xStar) (-(g x - c₁ * e))
          rw [abs_neg, show (w - xStar) + -(g x - c₁ * e) = (1 + c₁) * e by linarith only [hwe],
            abs_mul] at htri
          linarith only [htri, herr_lin]
        have hgw_lb' : (|c₁| * |1 + c₁| / 4) * |e| ≤ |g w| := by
          calc
            (|c₁| * |1 + c₁| / 4) * |e| = (|c₁| / 2) * ((|1 + c₁| / 2) * |e|) := by ring
            _ ≤ (|c₁| / 2) * |w - xStar| := by gcongr
            _ ≤ |g w| := hgw_lb
        have hgw_pos : 0 < |g w| := lt_of_lt_of_le (mul_pos (by positivity) he_pos) hgw_lb'
        rw [abs_mul, abs_mul, abs_div (g y) (g w)]
        have hgy_sq : |g y| ^ 2 ≤ ((3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3)) ^ 2 := by gcongr
        have he54 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        have hdiv_le : |g y| ^ 2 / |g w| ≤ (9 * |c₁| / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 4 := by
          rw [div_le_iff₀ hgw_pos]
          calc
            |g y| ^ 2 ≤ ((3 / 2 : ℝ) * |c₁| * (Cy0 * |e| ^ 3)) ^ 2 := hgy_sq
            _ = ((9 * |c₁| / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 5) *
                  ((|c₁| * |1 + c₁| / 4) * |e|) := by field_simp [hc11_pos.ne']; ring
            _ ≤ ((9 * |c₁| / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 4) *
                  ((|c₁| * |1 + c₁| / 4) * |e|) := by gcongr
            _ ≤ ((9 * |c₁| / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 4) * |g w| := by gcongr
        calc
          |g x / (g w - g x)| * (|g y| / |g w|) * |g y|
              = |g x / (g w - g x)| * (|g y| ^ 2 / |g w|) := by ring
          _ ≤ (6 / |c₁|) * ((9 * |c₁| / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 4) := by gcongr
          _ = (54 / |1 + c₁|) * Cy0 ^ 2 * |e| ^ 4 := by
              field_simp [hc₁_pos.ne', hc11_pos.ne']; ring
    have hstep_decomp :
        ss2Step g x - xStar =
          ((y - xStar) - (g x / (g w - g x)) * g y) -
            (g x / (g w - g x)) * (g y / g x) * g y -
            (g x / (g w - g x)) * (g y / g w) * g y := by
      rw [ss2Step_real]; dsimp only; ring
    rw [hstep_decomp]
    have hsum :
        |(y - xStar) - (g x / (g w - g x)) * g y| +
          |(g x / (g w - g x)) * (g y / g x) * g y| +
          |(g x / (g w - g x)) * (g y / g w) * g y| ≤
        ((K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 +
          27 * Cy0 ^ 2 +
          (if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K
            else (54 / |1 + c₁|) * Cy0 ^ 2)) * |e| ^ 4 := by
      have h123 := add_le_add (add_le_add hp1 hp2) hp3
      linarith only [h123]
    have htri1 := abs_sub ((y - xStar) - (g x / (g w - g x)) * g y -
      (g x / (g w - g x)) * (g y / g x) * g y) ((g x / (g w - g x)) * (g y / g w) * g y)
    have htri2 := abs_sub ((y - xStar) - (g x / (g w - g x)) * g y)
      ((g x / (g w - g x)) * (g y / g x) * g y)
    calc
      |((y - xStar) - (g x / (g w - g x)) * g y) -
          (g x / (g w - g x)) * (g y / g x) * g y -
          (g x / (g w - g x)) * (g y / g w) * g y|
          ≤ |(y - xStar) - (g x / (g w - g x)) * g y| +
              |(g x / (g w - g x)) * (g y / g x) * g y| +
              |(g x / (g w - g x)) * (g y / g w) * g y| := by linarith only [htri1, htri2]
      _ ≤ ((K / |c₁|) * Cy0 ^ 2 + (3 / 2 : ℝ) * |c₁| * Mopt * Cy0 +
            27 * Cy0 ^ 2 +
            (if h : 1 + c₁ = 0 then (6 / |c₁|) * C3 * K
              else (54 / |1 + c₁|) * Cy0 ^ 2)) * |e| ^ 4 := hsum
      _ ≤ C * |e| ^ 4 := by gcongr

end OneDimensionalRates

end Papers.arxiv_2604_21526
