module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.RightCovering

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Left Exit Times and Bounded Distortion

This module formalizes the left-half-plane exit times $t_k$, exit radii $r_k$, and bounded
distortion estimates on rectangles $R_{-k}^p$ from Subsections 3.3 and 3.4 (`lines 595--605`,
`815--845`) of `arXiv:2608.16445`:

* `leftExitTime k` ($t_k$) and `leftExitRadius k` ($r_k$), proving `leftExitTime_spec`,
  `pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect`, `leftExitRadius_gt_succ`, and
  `mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane`.
* Bounded distortion of $\exp^{[t_k + 1]}$ on $R_{-k}^p$ (`\label{lem:distortion}`,
  `leftIter_norm_deriv_le_mul`, `leftIter_distortion_le`) and the reciprocal infimum-derivative
  bound (`\label{cor:dist}`, `leftIter_inv_deriv_le_diam_ratio`).

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.3--3.4):

* Lines 595--602 and `\eqref{eq:r_k>k}`: `leftExitTime`, `leftExitRadius`, `leftExitTime_spec`,
  `leftExitRadius_gt_succ`, `mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane`.
* `\label{lem:distortion}` (`lines 817--834`): `leftIter_norm_deriv_le_mul`,
  `leftIter_distortion_le`.
* `\label{cor:dist}` (`lines 835--838`): `leftIter_inv_deriv_le_diam_ratio`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Left Exit Time $t_k$ and Exit Radius $r_k$ -/

/-- Left-half-plane exit time
$t_k = \min\{n \ge 1 : \mathrm{diam}(f^n(B(0, e^{-k+1}))) \ge \pi/6\}$ (`final.tex:596`). -/
noncomputable def leftExitTime (k : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧
    Real.pi / 6 ≤ Metric.diam (iterExp n '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1)))}

lemma leftExitTime_def (k : ℕ) :
    leftExitTime k = sInf {n : ℕ | 1 ≤ n ∧
      Real.pi / 6 ≤ Metric.diam (iterExp n '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1)))} := by
  unfold leftExitTime; rfl

/-- Guaranteed real-part threshold $r_k = \frac{\sqrt{3}}{2} e^{-\pi/6} \exp^{[t_k]}(0)$ entered
by $\exp^{[t_k+1]}(R_{-k}^{c_0})$ (`final.tex:598`). -/
noncomputable def leftExitRadius (k : ℕ) : ℝ :=
  (Real.sqrt 3 / 2) * Real.exp (-(Real.pi / 6)) * iterRealExp (leftExitTime k) 0

lemma leftExitRadius_def (k : ℕ) :
    leftExitRadius k =
      (Real.sqrt 3 / 2) * Real.exp (-(Real.pi / 6)) * iterRealExp (leftExitTime k) 0 := by
  unfold leftExitRadius; rfl

private noncomputable def lrRad (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((m : ℝ) * (Real.pi / 6) - x) * ∏ j ∈ Finset.range m, iterRealExp (j + 1) 0

private lemma exists_le_iterRealExp (y : ℝ) :
    {n : ℕ | 1 ≤ n ∧ y ≤ iterRealExp n 0}.Nonempty := by
  refine ⟨Nat.ceil y + 4, by omega, ?_⟩
  have h1 : y ≤ ((Nat.ceil y + 4 : ℕ) : ℝ) := by have := Nat.le_ceil y; push_cast; linarith
  have h2 : ((Nat.ceil y + 4 : ℕ) : ℝ) ≤ Real.exp ((Nat.ceil y + 4 : ℕ) : ℝ) := by
    linarith [Real.add_one_le_exp ((Nat.ceil y + 4 : ℕ) : ℝ)]
  exact h1.trans (h2.trans (exp_lt_iterRealExp_of_four_le (by omega)).le)

private lemma nat_ge_of_floor_le {M : ℝ} {N_M k : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hk : ⌊M⌋ ≤ (k : ℤ)) : 10000 ≤ k := by
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have h1 : ((10000 : ℤ) : ℝ) ≤ M := by norm_num; linarith [ten_thousand_le_iterRealExp_four]
  have h2 : (10000 : ℤ) ≤ ⌊M⌋ := Int.le_floor.mpr h1
  omega

private lemma nPrev_spec {x : ℝ} (hx : 100 < x) :
    let n_x := sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}
    4 ≤ n_x ∧ iterRealExp (n_x - 1) 0 < x / 3 := by
  intro n_x
  have hn_mem := Nat.sInf_mem (exists_le_iterRealExp (x / 3))
  change 1 ≤ n_x ∧ x / 3 ≤ iterRealExp n_x 0 at hn_mem
  have hn4 : 4 ≤ n_x := by
    by_contra hlt; push Not at hlt
    have hmono : iterRealExp n_x 0 ≤ iterRealExp 3 0 := by
      rcases eq_or_lt_of_le (by omega : n_x ≤ 3) with heq | hlt3
      · rw [heq]
      · exact (iterRealExp_zero_strictMono hlt3).le
    linarith [iterRealExp_three_le_twenty_seven, ten_thousand_le_iterRealExp_four]
  have hprev : iterRealExp (n_x - 1) 0 < x / 3 := by
    by_contra hge; push Not at hge
    have hle := Nat.sInf_le (s := {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}) ⟨by omega, hge⟩
    omega
  exact ⟨hn4, hprev⟩

private lemma lrRad_le_one_div_sixteen {x : ℝ} (hx : 100 < x) {m : ℕ}
    (hm : m ≤ sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}) :
    lrRad m x ≤ 1 / 16 := by
  let n_x := sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}
  obtain ⟨hn4, hprev_lt⟩ := nPrev_spec hx
  have hval_lt : iterRealExp n_x 0 < Real.exp (x / 3) := by
    rw [show n_x = (n_x - 1) + 1 by omega, iterRealExp_succ]; exact Real.exp_strictMono hprev_lt
  have hn_lt : (n_x : ℝ) < x / 3 := by
    rw [← Real.exp_lt_exp]; exact (exp_lt_iterRealExp_of_four_le hn4).trans hval_lt
  have hmono_rad : Monotone (fun r ↦ lrRad r x) := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    dsimp [lrRad]; rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hexp : Real.exp (((r : ℝ) + 1) * (Real.pi / 6) - x) =
        Real.exp (Real.pi / 6) * Real.exp ((r : ℝ) * (Real.pi / 6) - x) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have h1 : 1 ≤ Real.exp (Real.pi / 6) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ iterRealExp (r + 1) 0 := by
      rw [iterRealExp_succ]; exact Real.one_le_exp (self_le_iterRealExp 0 r)
    have hpos : 0 ≤ Real.exp ((r : ℝ) * (Real.pi / 6) - x) *
        ∏ j ∈ Finset.range r, iterRealExp (j + 1) 0 :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ (iterRealExp_zero_pos j).le)
    calc Real.exp ((r : ℝ) * (Real.pi / 6) - x) * ∏ j ∈ Finset.range r, iterRealExp (j + 1) 0
        ≤ (Real.exp (Real.pi / 6) * iterRealExp (r + 1) 0) *
          (Real.exp ((r : ℝ) * (Real.pi / 6) - x) *
            ∏ j ∈ Finset.range r, iterRealExp (j + 1) 0) :=
          le_mul_of_one_le_left hpos (by nlinarith)
      _ = _ := by ring
  have hnx0 : 0 ≤ iterRealExp n_x 0 := by
    rw [show n_x = (n_x - 1) + 1 by omega]; exact (iterRealExp_zero_pos _).le
  have hsq : (iterRealExp n_x 0) ^ 2 ≤ Real.exp (2 * x / 3) := by
    have h1 := pow_le_pow_left₀ hnx0 hval_lt.le 2
    have h2 : Real.exp (x / 3) ^ 2 = Real.exp (2 * x / 3) := by rw [← Real.exp_nat_mul]; ring_nf
    linarith
  have hstep1 : lrRad n_x x ≤ Real.exp ((n_x : ℝ) * (Real.pi / 6) - x + 2 * x / 3) := by
    dsimp [lrRad]; rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((prod_iterRealExp_le_sq (by omega)).trans hsq)
      (Real.exp_pos _).le
  have harg : (n_x : ℝ) * (Real.pi / 6) - x + 2 * x / 3 ≤ -15 := by
    have := mul_le_mul_of_nonneg_right hn_lt.le (show 0 ≤ Real.pi / 6 by positivity)
    have := Real.pi_lt_d2; nlinarith
  have hexp15 : Real.exp (-15 : ℝ) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (15 : ℝ)])
  exact (hmono_rad hm).trans (hstep1.trans ((Real.exp_le_exp.mpr harg).trans hexp15))

private lemma iterExp_mem_ball_lrRad {x : ℝ} (hx : 100 < x) :
    ∀ m ≤ sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0},
      ∀ w ∈ Metric.ball 0 (Real.exp (-x)), dist (iterExp m w) (iterExp m 0) < lrRad m x
  | 0, _, w, hw => by rw [Metric.mem_ball, dist_zero_right] at hw; simpa [lrRad] using hw
  | m + 1, hm, w, hw => by
    have hm_le : m ≤ sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0} := Nat.le_of_succ_le hm
    have ih := iterExp_mem_ball_lrRad hx m hm_le w hw
    have hrad_le : lrRad m x ≤ Real.pi / 6 :=
      (lrRad_le_one_div_sixteen hx hm_le).trans (by linarith [Real.two_le_pi])
    rw [dist_eq_norm] at ih ⊢; set h : ℂ := iterExp m w - iterExp m 0
    have hexp_h := norm_exp_sub_one_le_of_norm_le (by positivity) (ih.le.trans hrad_le)
    have hdecomp : iterExp (m + 1) w - iterExp (m + 1) 0 =
        ((iterRealExp (m + 1) 0 : ℝ) : ℂ) * (Complex.exp h - 1) := by
      have h1 : iterExp (m + 1) w = Complex.exp (iterExp m 0 + h) := by
        rw [iterExp_succ]; congr 1; dsimp [h]; ring
      have h2 : iterExp (m + 1) (0 : ℂ) = ((iterRealExp (m + 1) 0 : ℝ) : ℂ) := by
        simpa using iterExp_ofReal (m + 1) 0
      have h3 : Complex.exp (iterExp m 0) = ((iterRealExp (m + 1) 0 : ℝ) : ℂ) := by
        rw [← iterExp_succ]; exact h2
      rw [h1, h2, Complex.exp_add, h3]; ring
    rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (iterRealExp_zero_pos m).le]
    have hsucc_rad : lrRad (m + 1) x =
        iterRealExp (m + 1) 0 * (Real.exp (Real.pi / 6) * lrRad m x) := by
      dsimp [lrRad]; rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
      have hexp : Real.exp (((m : ℝ) + 1) * (Real.pi / 6) - x) =
          Real.exp (Real.pi / 6) * Real.exp ((m : ℝ) * (Real.pi / 6) - x) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [hsucc_rad]
    exact (mul_le_mul_of_nonneg_left hexp_h (iterRealExp_zero_pos m).le).trans_lt
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ih (Real.exp_pos (Real.pi / 6)))
        (iterRealExp_zero_pos m))

private lemma exists_pi_div_six_le_diam_iterExp_ball (k : ℕ) :
    {n : ℕ | 1 ≤ n ∧ Real.pi / 6 ≤
      Metric.diam (iterExp n '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1)))}.Nonempty := by
  let u : ℝ := Real.exp (-(k : ℝ) + 1) / 2
  have hu_pos : 0 < u := by positivity
  have hdiff_ge : ∀ n : ℕ, u ≤ iterRealExp n u - iterRealExp n 0 := by
    intro n; induction n with
    | zero => simp [iterRealExp_zero]
    | succ n ih =>
      rw [iterRealExp_succ, iterRealExp_succ]
      have h0 : 0 ≤ iterRealExp n 0 := by
        cases n with | zero => simp | succ m => exact (iterRealExp_zero_pos m).le
      have hsub : Real.exp (iterRealExp n u) - Real.exp (iterRealExp n 0) =
          Real.exp (iterRealExp n 0) * (Real.exp (iterRealExp n u - iterRealExp n 0) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [hsub]; have := Real.one_le_exp h0
      have := Real.add_one_le_exp (iterRealExp n u - iterRealExp n 0); nlinarith
  have hgrow : ∀ m : ℕ, (15 : ℝ) ^ m * u ≤ iterRealExp (m + 3) u - iterRealExp (m + 3) 0 := by
    intro m; induction m with
    | zero => simpa using hdiff_ge 3
    | succ m ih =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega,
        iterRealExp_succ (m + 3) u, iterRealExp_succ (m + 3) 0]
      have h3 : (15 : ℝ) ≤ iterRealExp (m + 3) 0 :=
        fifteen_le_iterRealExp_three.trans (iterRealExp_zero_strictMono.monotone (by omega))
      have hsub : Real.exp (iterRealExp (m + 3) u) - Real.exp (iterRealExp (m + 3) 0) =
          Real.exp (iterRealExp (m + 3) 0) *
            (Real.exp (iterRealExp (m + 3) u - iterRealExp (m + 3) 0) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      rw [hsub]; have := Real.add_one_le_exp (iterRealExp (m + 3) u - iterRealExp (m + 3) 0)
      have hexp3 : (15 : ℝ) ≤ Real.exp (iterRealExp (m + 3) 0) :=
        h3.trans (by linarith [Real.add_one_le_exp (iterRealExp (m + 3) 0)])
      calc (15 : ℝ) ^ (m + 1) * u = 15 * ((15 : ℝ) ^ m * u) := by ring
        _ ≤ Real.exp (iterRealExp (m + 3) 0) *
              (Real.exp (iterRealExp (m + 3) u - iterRealExp (m + 3) 0) - 1) :=
            mul_le_mul hexp3 (by linarith) (by positivity) (Real.exp_pos _).le
  let m : ℕ := Nat.ceil (1 / u) + 1
  have hm_pow : (m : ℝ) ≤ (15 : ℝ) ^ m := by
    suffices ∀ n : ℕ, (n : ℝ) ≤ (15 : ℝ) ^ n from this m
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast; rw [pow_succ]; have := one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 15); nlinarith
  refine ⟨m + 3, by omega, ?_⟩
  have hu_mem : (u : ℂ) ∈ Metric.ball 0 (Real.exp (-(k : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    dsimp [u]; linarith [Real.exp_pos (-(k : ℝ) + 1)]
  have hbd : Bornology.IsBounded (iterExp (m + 3) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) :=
    ((isCompact_closedBall (0 : ℂ) (Real.exp (-(k : ℝ) + 1))).image
      (differentiable_iterExp (m + 3)).continuous).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  have h0_eq : iterExp (m + 3) (0 : ℂ) = ((iterRealExp (m + 3) 0 : ℝ) : ℂ) := by
    simpa using iterExp_ofReal (m + 3) 0
  have hdist := Metric.dist_le_diam_of_mem hbd
    ⟨(u : ℂ), hu_mem, iterExp_ofReal (m + 3) u⟩
    ⟨0, Metric.mem_ball_self (Real.exp_pos _), h0_eq⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (iterRealExp_mono (m + 3) hu_pos.le))] at hdist
  have h1_le : 1 ≤ (15 : ℝ) ^ m * u := by
    have hc : 1 / u ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil (1 / u)]
    have hmul := mul_le_mul_of_nonneg_right hc hu_pos.le; rw [div_mul_cancel₀ _ hu_pos.ne'] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hm_pow hu_pos.le)
  have hpi_le : Real.pi / 6 ≤ 1 := by linarith [Real.pi_lt_d2]
  linarith [hgrow m]

theorem leftExitTime_spec {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) :
    1 ≤ leftExitTime k ∧
    Real.pi / 6 ≤ Metric.diam
      (iterExp (leftExitTime k) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) ∧
    sInf {n : ℕ | 1 ≤ n ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n 0} + 1 ≤ leftExitTime k ∧
    5 ≤ leftExitTime k := by
  have hk_re : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast nat_ge_of_floor_le hN_M hM hk
  have hx : 100 < (k : ℝ) - 1 := by linarith
  have hmem := Nat.sInf_mem (exists_pi_div_six_le_diam_iterExp_ball k)
  change 1 ≤ leftExitTime k ∧
    Real.pi / 6 ≤ Metric.diam (iterExp (leftExitTime k) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1)))
    at hmem
  let n_prev := sInf {n : ℕ | 1 ≤ n ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n 0}
  have hgt_n : n_prev + 1 ≤ leftExitTime k := by
    by_contra hlt; push Not at hlt; have hm_le : leftExitTime k ≤ n_prev := by omega
    have hdiam : Metric.diam (iterExp (leftExitTime k) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) ≤
        1 / 8 := by
      refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      have hw₁' : w₁ ∈ Metric.ball 0 (Real.exp (-((k : ℝ) - 1))) := by
        simpa [sub_eq_add_neg, add_comm] using hw₁
      have hw₂' : w₂ ∈ Metric.ball 0 (Real.exp (-((k : ℝ) - 1))) := by
        simpa [sub_eq_add_neg, add_comm] using hw₂
      have hd1 := (iterExp_mem_ball_lrRad hx (leftExitTime k) hm_le w₁ hw₁').le.trans
        (lrRad_le_one_div_sixteen hx hm_le)
      have hd2 := (iterExp_mem_ball_lrRad hx (leftExitTime k) hm_le w₂ hw₂').le.trans
        (lrRad_le_one_div_sixteen hx hm_le)
      calc dist (iterExp (leftExitTime k) w₁) (iterExp (leftExitTime k) w₂)
          ≤ dist (iterExp (leftExitTime k) w₁) (iterExp (leftExitTime k) 0) +
            dist (iterExp (leftExitTime k) w₂) (iterExp (leftExitTime k) 0) :=
            dist_triangle_right _ _ _
        _ ≤ 1 / 16 + 1 / 16 := add_le_add hd1 hd2
        _ = 1 / 8 := by norm_num
    linarith [Real.two_le_pi]
  have hn4 : 4 ≤ n_prev := (nPrev_spec hx).1
  exact ⟨hmem.1, hmem.2, hgt_n, by omega⟩

lemma mapsTo_iterExp_ball_of_le_leftExitTime {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ))
    {m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ leftExitTime k) :
    Set.MapsTo (iterExp m)
      {z : ℂ | z.re < -(k : ℝ) + 1} (Metric.ball (iterExp (m - 1) 0) (Real.pi / 6)) := by
  intro z hz
  have hexp_mem : Complex.exp z ∈ Metric.ball 0 (Real.exp (-(k : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]; exact Real.exp_lt_exp.mpr hz
  rw [show m = (m - 1) + 1 by omega, iterExp_succ', Nat.add_sub_cancel]
  have hlt_t : m - 1 < leftExitTime k := by have := (leftExitTime_spec hN_M hM hk).1; omega
  rcases Nat.eq_zero_or_pos (m - 1) with h0 | hpos
  · rw [h0, iterExp_zero, iterExp_zero]
    have hk_re : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast nat_ge_of_floor_le hN_M hM hk
    have hexp_small : Real.exp (-(k : ℝ) + 1) < Real.pi / 6 := by
      have h1 := Real.exp_le_exp.mpr (show -(k : ℝ) + 1 ≤ -9999 by linarith)
      have h2 : Real.exp (-9999 : ℝ) ≤ 1 / 10000 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (9999 : ℝ)])
      linarith [Real.two_le_pi]
    exact Metric.ball_subset_ball hexp_small.le hexp_mem
  · have hnot : Metric.diam (iterExp (m - 1) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) <
        Real.pi / 6 := by
      by_contra hge; push Not at hge
      have hle := Nat.sInf_le (s := {n : ℕ | 1 ≤ n ∧ Real.pi / 6 ≤
        Metric.diam (iterExp n '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1)))}) ⟨hpos, hge⟩
      rw [← leftExitTime_def] at hle; omega
    have hbd : Bornology.IsBounded
        (iterExp (m - 1) '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) :=
      ((isCompact_closedBall (0 : ℂ) (Real.exp (-(k : ℝ) + 1))).image
        (differentiable_iterExp (m - 1)).continuous).isBounded.subset
        (Set.image_mono Metric.ball_subset_closedBall)
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem hbd (Set.mem_image_of_mem _ hexp_mem)
      (Set.mem_image_of_mem _ (Metric.mem_ball_self (Real.exp_pos _)))).trans_lt hnot

theorem mapsTo_iterExp_stripRect_left_ball {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmt : m ≤ leftExitTime k) :
    Set.MapsTo (iterExp m) (stripRect (-k) p) (Metric.ball (iterExp (m - 1) 0) (Real.pi / 6)) :=
  fun _ hz ↦ mapsTo_iterExp_ball_of_le_leftExitTime hN_M hM hk hm1 hmt (by simpa using hz.2.2)

theorem pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ) :
    Real.pi / 6 ≤ Metric.diam (iterExp (leftExitTime k + 1) '' stripRect (-k) p) := by
  let t := leftExitTime k
  let D_img := Metric.diam (iterExp (t + 1) '' stripRect (-k) p)
  have hspec := leftExitTime_spec hN_M hM hk
  have hsphere_sub : ∀ r : ℝ, Real.exp (-(k : ℝ)) ≤ r → r < Real.exp (-(k : ℝ) + 1) →
      Metric.sphere (0 : ℂ) r ⊆ Complex.exp '' stripRect (-k) p := by
    intro r hr_lo hr_hi w hw; rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw_ne : w ≠ 0 := by intro h0; subst h0; simp at hw; linarith [Real.exp_pos (-(k : ℝ))]
    obtain ⟨z, hz_strip, rfl⟩ := (exp_bijOn_strip p).surjOn hw_ne; rw [Complex.norm_exp] at hw
    refine ⟨z, ⟨hz_strip, ?_, ?_⟩, rfl⟩
    · simpa using Real.exp_le_exp.mp (by linarith : Real.exp (-(k : ℝ)) ≤ Real.exp z.re)
    · have hlt := Real.exp_lt_exp.mp (by linarith : Real.exp z.re < Real.exp (-(k : ℝ) + 1))
      push_cast; linarith
  have hdiam_le : Metric.diam (iterExp t '' Metric.ball 0 (Real.exp (-(k : ℝ) + 1))) ≤ D_img := by
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩; rw [Metric.mem_ball, dist_zero_right] at hw₁ hw₂
    let m12 := max ‖w₁‖ ‖w₂‖; let m0 := max m12 (Real.exp (-(k : ℝ)))
    let r : ℝ := (m0 + Real.exp (-(k : ℝ) + 1)) / 2
    have hlt_exp : m0 < Real.exp (-(k : ℝ) + 1) :=
      max_lt (max_lt hw₁ hw₂) (Real.exp_lt_exp.mpr (by linarith))
    have hr_lo : Real.exp (-(k : ℝ)) ≤ r :=
      (le_max_right m12 (Real.exp (-(k : ℝ)))).trans (by dsimp [r]; linarith)
    have hr_hi : r < Real.exp (-(k : ℝ) + 1) := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr_lo
    have hw₁_r : w₁ ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_left ‖w₁‖ ‖w₂‖).trans
        ((le_max_left m12 (Real.exp (-(k : ℝ)))).trans (by dsimp [r]; linarith))
    have hw₂_r : w₂ ∈ Metric.closedBall (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_right ‖w₁‖ ‖w₂‖).trans
        ((le_max_left m12 (Real.exp (-(k : ℝ)))).trans (by dsimp [r]; linarith))
    have hbd_img := isBounded_iterExp_image_stripRect (t + 1) (-k) p
    have hpair : ∀ u₁ ∈ Metric.sphere (0 : ℂ) r, ∀ u₂ ∈ Metric.sphere (0 : ℂ) r,
        ‖iterExp t u₁ - iterExp t u₂‖ ≤ D_img := by
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨z₁, hz₁, rfl⟩ := hsphere_sub r hr_lo hr_hi hu₁
      obtain ⟨z₂, hz₂, rfl⟩ := hsphere_sub r hr_lo hr_hi hu₂
      rw [← iterExp_succ', ← iterExp_succ', ← Complex.dist_eq]
      exact Metric.dist_le_diam_of_mem hbd_img ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    have hstep1 : ∀ u₂ ∈ Metric.sphere (0 : ℂ) r, ‖iterExp t w₁ - iterExp t u₂‖ ≤ D_img :=
      fun u₂ hu₂ ↦ Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        ((differentiable_iterExp t).sub_const (iterExp t u₂)).diffContOnCl
        (fun u₁ hu₁ ↦ hpair u₁ (Metric.frontier_ball_subset_sphere hu₁) u₂ hu₂)
        (by rw [closure_ball (0 : ℂ) hr_pos.ne']; exact hw₁_r)
    rw [Complex.dist_eq]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ((differentiable_iterExp t).const_sub (iterExp t w₁)).diffContOnCl
      (fun u₂ hu₂ ↦ hstep1 u₂ (Metric.frontier_ball_subset_sphere hu₂))
      (by rw [closure_ball (0 : ℂ) hr_pos.ne']; exact hw₂_r)
  exact hspec.2.1.trans hdiam_le

theorem leftExitRadius_gt_succ {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) :
    (k : ℝ) + 1 < leftExitRadius k := by
  have hspec := leftExitTime_spec hN_M hM hk
  have hk_re : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast nat_ge_of_floor_le hN_M hM hk
  let n_prev := sInf {n : ℕ | 1 ≤ n ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n 0}
  have hn_mem := Nat.sInf_mem (exists_le_iterRealExp (((k : ℝ) - 1) / 3))
  change 1 ≤ n_prev ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n_prev 0 at hn_mem
  have ht_prev : ((k : ℝ) - 1) / 3 ≤ iterRealExp (leftExitTime k - 1) 0 :=
    hn_mem.2.trans (iterRealExp_zero_strictMono.monotone (by have := hspec.2.2.1; omega))
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hpi_le : Real.pi / 6 < 2 / 3 := by linarith [Real.pi_lt_d2]
  have hsq_exp := sq_le_exp_of_one_le (by linarith : (1 : ℝ) ≤ ((k : ℝ) - 3) / 3)
  have hexp_eq : Real.exp (-(Real.pi / 6)) * iterRealExp (leftExitTime k) 0 =
      Real.exp (iterRealExp (leftExitTime k - 1) 0 - Real.pi / 6) := by
    have htk : leftExitTime k = (leftExitTime k - 1) + 1 := by have := hspec.1; omega
    conv_lhs => rw [htk]
    rw [iterRealExp_succ, ← Real.exp_add]; congr 1; ring
  rw [leftExitRadius_def, mul_assoc, hexp_eq]
  have hexp_ge : (((k : ℝ) - 3) / 3) ^ 2 ≤
      Real.exp (iterRealExp (leftExitTime k - 1) 0 - Real.pi / 6) :=
    hsq_exp.trans (Real.exp_le_exp.mpr (by linarith))
  nlinarith [Real.exp_pos (iterRealExp (leftExitTime k - 1) 0 - Real.pi / 6)]

theorem leftExitRadius_gt_self {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) :
    (k : ℝ) < leftExitRadius k := by
  linarith [leftExitRadius_gt_succ hN_M hM hk]

theorem mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane {M : ℝ} {N_M : ℕ}
    (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ) :
    Set.MapsTo (iterExp (leftExitTime k + 1)) (stripRect (-k) p)
      (closedRightHalfPlane (leftExitRadius k)) := by
  intro z hz
  have hspec := leftExitTime_spec hN_M hM hk
  have hball := mapsTo_iterExp_stripRect_left_ball hN_M hM hk p hspec.1 le_rfl hz
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_zero, iterExp_ofReal] at hball
  set w : ℂ := iterExp (leftExitTime k) z
  have hre_diff : iterRealExp (leftExitTime k - 1) 0 - w.re ≤ Real.pi / 6 := by
    have h1 : (((iterRealExp (leftExitTime k - 1) 0 : ℝ) : ℂ) - w).re =
        iterRealExp (leftExitTime k - 1) 0 - w.re := by simp
    rw [norm_sub_rev] at hball; exact h1 ▸ (Complex.re_le_norm _).trans hball.le
  have him_abs : |w.im| ≤ Real.pi / 6 := by
    have h1 : (w - ((iterRealExp (leftExitTime k - 1) 0 : ℝ) : ℂ)).im = w.im := by simp
    exact h1 ▸ (Complex.abs_im_le_norm _).trans hball.le
  have hcos : Real.sqrt 3 / 2 ≤ Real.cos w.im := by
    rw [← Real.cos_pi_div_six]
    rcases le_total 0 w.im with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) (abs_le.mp him_abs).2
    · rw [← Real.cos_neg (x := w.im)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith [Real.pi_pos])
        (by linarith [(abs_le.mp him_abs).1])
  have hexp_ge : Real.exp (-(Real.pi / 6)) * iterRealExp (leftExitTime k) 0 ≤ Real.exp w.re := by
    have htk : leftExitTime k = (leftExitTime k - 1) + 1 := by have := hspec.1; omega
    conv_lhs => rw [htk]
    rw [iterRealExp_succ, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hpos_iter : 0 ≤ Real.exp (-(Real.pi / 6)) * iterRealExp (leftExitTime k) 0 := by
    rw [show leftExitTime k = (leftExitTime k - 1) + 1 by have := hspec.1; omega]
    exact mul_nonneg (Real.exp_pos _).le (iterRealExp_zero_pos _).le
  rw [mem_closedRightHalfPlane_iff, iterExp_succ, Complex.exp_re, mul_comm,
    leftExitRadius_def, mul_assoc]
  exact mul_le_mul hcos hexp_ge hpos_iter ((by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2).trans hcos)

/-! ### Bounded Distortion (`\label{lem:distortion}` and `\label{cor:dist}`) -/

lemma norm_deriv_iterExp_succ_decomp (t : ℕ) (ht : 1 ≤ t) (z : ℂ) :
    ‖deriv (iterExp (t + 1)) z‖ =
      Real.exp (iterExp t z).re * ‖deriv (iterExp (t - 1)) (Complex.exp z)‖ * Real.exp z.re := by
  have h1 : deriv (iterExp (t + 1)) z = Complex.exp (iterExp t z) * deriv (iterExp t) z := by
    rw [deriv_iterExp_succ, iterExp_succ]
  have h2 : deriv (iterExp t) z = deriv (iterExp (t - 1)) (Complex.exp z) * Complex.exp z := by
    have hfn : iterExp t = iterExp (t - 1) ∘ Complex.exp := by
      ext w; rw [Function.comp_apply, ← iterExp_succ', Nat.sub_add_cancel ht]
    rw [hfn, ((differentiableAt_iterExp (t - 1) (Complex.exp z)).hasDerivAt.comp z
      (Complex.hasDerivAt_exp z)).deriv]
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]; ring

private lemma two_mul_prev_le_iterRealExp {n : ℕ} (hn : 4 ≤ n) :
    2 * iterRealExp (n - 1) 0 ≤ iterRealExp n 0 := by
  have hge15 : (15 : ℝ) ≤ iterRealExp (n - 1) 0 :=
    fifteen_le_iterRealExp_three.trans (iterRealExp_zero_strictMono.monotone (by omega))
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn_eq]; rw [iterRealExp_succ]
  have hlin := Real.add_one_le_exp (iterRealExp (n - 1) 0 - 1)
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdecomp : Real.exp (iterRealExp (n - 1) 0) =
      Real.exp (iterRealExp (n - 1) 0 - 1) * Real.exp 1 := by rw [← Real.exp_add, sub_add_cancel]
  rw [hdecomp]; nlinarith

lemma iterRealExp_sub_prev_ge {n : ℕ} (hn : 4 ≤ n) :
    (5000 : ℝ) ≤ iterRealExp n 0 - iterRealExp (n - 1) 0 := by
  have hge10000 : (10000 : ℝ) ≤ iterRealExp n 0 :=
    ten_thousand_le_iterRealExp_four.trans (iterRealExp_zero_strictMono.monotone hn)
  linarith [two_mul_prev_le_iterRealExp hn]

private lemma theta_factor_le_two {t : ℕ} (ht : 5 ≤ t) :
    let r := iterRealExp (t - 1) 0 - iterRealExp (t - 2) 0
    let θ := Real.pi / (6 * r)
    ((1 + θ) / (1 - θ)) ^ 4 ≤ 2 := by
  intro r θ
  have hr_ge : (5000 : ℝ) ≤ r := by
    have := iterRealExp_sub_prev_ge (n := t - 1) (by omega)
    simpa [r, show t - 1 - 1 = t - 2 by omega] using this
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ 1 / 1000 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [Real.pi_lt_d2]
  have hratio : (1 + θ) / (1 - θ) ≤ 1001 / 999 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpow := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hratio 4
  norm_num at hpow; linarith

private lemma leftIter_norm_deriv_le_mul_of_theta {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) {T : ℝ}
    (hT : let t := leftExitTime k
      let r := iterRealExp (t - 1) 0 - iterRealExp (t - 2) 0
      let θ := Real.pi / (6 * r)
      ((1 + θ) / (1 - θ)) ^ 4 ≤ T)
    {z₁ z₂ : ℂ} (hz₁ : z₁.re < -(k : ℝ) + 1) (hz₂ : z₂.re < -(k : ℝ) + 1) :
    ‖deriv (iterExp (leftExitTime k + 1)) z₁‖ ≤
      T * Real.exp (Real.pi / 3) * Real.exp (z₁.re - z₂.re) *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := by
  let t := leftExitTime k; have hspec := leftExitTime_spec hN_M hM hk
  rw [norm_deriv_iterExp_succ_decomp t hspec.1 z₁, norm_deriv_iterExp_succ_decomp t hspec.1 z₂]
  have hball1 := mapsTo_iterExp_ball_of_le_leftExitTime hN_M hM hk hspec.1 le_rfl hz₁
  have hball2 := mapsTo_iterExp_ball_of_le_leftExitTime hN_M hM hk hspec.1 le_rfl hz₂
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_zero, iterExp_ofReal] at hball1 hball2
  have hre_t1 : (iterExp t z₁).re ≤ iterRealExp (t - 1) 0 + Real.pi / 6 := by
    have := (Complex.re_le_norm (iterExp t z₁ - ((iterRealExp (t - 1) 0 : ℝ) : ℂ))).trans hball1.le
    simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
  have hre_t2 : iterRealExp (t - 1) 0 - Real.pi / 6 ≤ (iterExp t z₂).re := by
    rw [norm_sub_rev] at hball2
    have := (Complex.re_le_norm (((iterRealExp (t - 1) 0 : ℝ) : ℂ) - iterExp t z₂)).trans hball2.le
    simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
  have hexp_t :
      Real.exp (iterExp t z₁).re ≤ Real.exp (Real.pi / 3) * Real.exp (iterExp t z₂).re := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hmaps_mid : ∀ m ≤ t - 1, Set.MapsTo (iterExp m)
      (Complex.exp '' {z : ℂ | z.re < -(k : ℝ) + 1}) (Metric.ball (iterExp m 0) (Real.pi / 6)) := by
    rintro m hm _ ⟨w, hw, rfl⟩; rw [← iterExp_succ']
    have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    exact hsub ▸ mapsTo_iterExp_ball_of_le_leftExitTime hN_M hM hk (by omega) (by omega) hw
  have hdist_mid := (norm_deriv_iterExp_le_mul_of_mapsTo_ball (by omega : 1 ≤ t - 1) hmaps_mid
    ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩).2
  have hT' : ((1 + Real.pi / (6 * (iterRealExp (t - 1) 0 - iterRealExp (t - 2) 0))) /
      (1 - Real.pi / (6 * (iterRealExp (t - 1) 0 - iterRealExp (t - 2) 0)))) ^ 4 ≤ T := by
    simpa [t] using hT
  have hmid_le : ‖deriv (iterExp (t - 1)) (Complex.exp z₁)‖ ≤
      T * ‖deriv (iterExp (t - 1)) (Complex.exp z₂)‖ :=
    hdist_mid.trans (mul_le_mul_of_nonneg_right hT' (norm_nonneg _))
  have hexp_z : Real.exp z₁.re = Real.exp (z₁.re - z₂.re) * Real.exp z₂.re := by
    rw [← Real.exp_add, sub_add_cancel]
  calc Real.exp (iterExp t z₁).re * ‖deriv (iterExp (t - 1)) (Complex.exp z₁)‖ * Real.exp z₁.re
      ≤ (Real.exp (Real.pi / 3) * Real.exp (iterExp t z₂).re) *
        (T * ‖deriv (iterExp (t - 1)) (Complex.exp z₂)‖) * Real.exp z₁.re :=
        mul_le_mul_of_nonneg_right (mul_le_mul hexp_t hmid_le (norm_nonneg _) (by positivity))
          (Real.exp_pos _).le
    _ = T * Real.exp (Real.pi / 3) * Real.exp (z₁.re - z₂.re) *
        (Real.exp (iterExp t z₂).re * ‖deriv (iterExp (t - 1)) (Complex.exp z₂)‖ *
          Real.exp z₂.re) := by rw [hexp_z]; ring

private lemma leftIter_norm_deriv_le_mul_of_re_bounds {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ))
    {z₁ z₂ : ℂ} (hz₁ : z₁.re < -(k : ℝ) + 1) (hz₂ : z₂.re < -(k : ℝ) + 1) :
    ‖deriv (iterExp (leftExitTime k + 1)) z₁‖ ≤
      2 * Real.exp (Real.pi / 3) * Real.exp (z₁.re - z₂.re) *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ :=
  leftIter_norm_deriv_le_mul_of_theta hN_M hM hk
    (theta_factor_le_two (leftExitTime_spec hN_M hM hk).2.2.2) hz₁ hz₂

/-- **Lemma `\label{lem:distortion}`** (pairwise derivative ratio on $R = R_{-k}^p$). -/
theorem leftIter_norm_deriv_le_mul {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ stripRect (-k) p) (hz₂ : z₂ ∈ stripRect (-k) p) :
    ‖deriv (iterExp (leftExitTime k + 1)) z₁‖ ≤
      constD * ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := by
  have hz₁_hi : z₁.re < -(k : ℝ) + 1 := by simpa using hz₁.2.2
  have hz₂_hi : z₂.re < -(k : ℝ) + 1 := by simpa using hz₂.2.2
  have hz₂_lo : -(k : ℝ) ≤ z₂.re := by simpa using hz₂.2.1
  have h1 := leftIter_norm_deriv_le_mul_of_re_bounds hN_M hM hk hz₁_hi hz₂_hi
  have h2 : Real.exp (z₁.re - z₂.re) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hconst : 2 * Real.exp (Real.pi / 3) * Real.exp 1 = constD := by
    rw [constD_def, Real.exp_add]; ring
  calc ‖deriv (iterExp (leftExitTime k + 1)) z₁‖
      ≤ 2 * Real.exp (Real.pi / 3) * Real.exp (z₁.re - z₂.re) *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := h1
    _ ≤ 2 * Real.exp (Real.pi / 3) * Real.exp 1 *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
    _ = constD * ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := by rw [hconst]

private lemma leftIter_distortion_ratio_le_of_pair {k : ℕ} (p : ℤ) {D : ℝ} (hD : 0 < D)
    (hpair : ∀ z₁ ∈ stripRect (-k) p, ∀ z₂ ∈ stripRect (-k) p,
      ‖deriv (iterExp (leftExitTime k + 1)) z₁‖ ≤
        D * ‖deriv (iterExp (leftExitTime k + 1)) z₂‖) :
    let R := stripRect (-k) p
    let F := iterExp (leftExitTime k + 1)
    (⨆ z : R, ‖deriv F z‖) / (⨅ z : R, ‖deriv F z‖) ≤ D := by
  intro R F
  let z₀ : ℂ := (((-k : ℤ) : ℝ) + 1 / 2 : ℝ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ R := stripRect_center_mem (-k) p; have : Nonempty R := ⟨⟨z₀, hz₀⟩⟩
  have hsup_le : ∀ w ∈ R, (⨆ z : R, ‖deriv F z‖) ≤ D * ‖deriv F w‖ :=
    fun w hw ↦ ciSup_le fun ⟨z, hz⟩ ↦ hpair z hz w hw
  have hinf_pos : 0 < ⨅ z : R, ‖deriv F z‖ := by
    have hle : ‖deriv F z₀‖ / D ≤ ⨅ z : R, ‖deriv F z‖ :=
      le_ciInf fun ⟨z, hz⟩ ↦ by rw [div_le_iff₀ hD, mul_comm]; exact hpair z₀ hz₀ z hz
    have hd0 : 0 < ‖deriv F z₀‖ := by rw [norm_deriv_iterExp_eq_exp_sum]; exact Real.exp_pos _
    exact lt_of_lt_of_le (div_pos hd0 hD) hle
  have hle_inf : (⨆ z : R, ‖deriv F z‖) / D ≤ ⨅ z : R, ‖deriv F z‖ :=
    le_ciInf fun ⟨w, hw⟩ ↦ by rw [div_le_iff₀ hD, mul_comm]; exact hsup_le w hw
  rw [div_le_iff₀ hinf_pos, mul_comm]; exact (div_le_iff₀ hD).mp hle_inf

/-- **Lemma `\label{lem:distortion}`** (`sSup` / `sInf` ratio form). -/
theorem leftIter_distortion_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0)
    {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ) :
    let R := stripRect (-k) p
    let F := iterExp (leftExitTime k + 1)
    (⨆ z : R, ‖deriv F z‖) / (⨅ z : R, ‖deriv F z‖) ≤ constD :=
  leftIter_distortion_ratio_le_of_pair p constD_pos
    fun _ hz₁ _ hz₂ ↦ leftIter_norm_deriv_le_mul hN_M hM hk p hz₁ hz₂

/-- **Lemma `\label{lem:distortion}`** (asymptotic closeness $D(M) \to e^{\pi/3+1}$ as
$M \to \infty$): for every $\varepsilon > 0$, there exists $N_0 \ge 4$ such that for every
$N_M \ge N_0$ and $M = \exp^{[N_M]}(0)$, there exists $D$ satisfying
$e^{\pi/3+1} < D < e^{\pi/3+1} + \varepsilon$ and uniform distortion bound $\le D$ on
$R_{-k}^p$ for all $k \ge \lfloor M \rfloor$ and $p \in \mathbb{Z}$. -/
theorem leftIter_distortion_close {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ {N_M : ℕ}, N₀ ≤ N_M →
      let M : ℝ := iterRealExp N_M 0
      ∃ D : ℝ, Real.exp (Real.pi / 3 + 1) < D ∧ D < Real.exp (Real.pi / 3 + 1) + ε ∧
        ∀ {k : ℕ}, ⌊M⌋ ≤ (k : ℤ) → ∀ (p : ℤ),
          let R := stripRect (-k) p
          let F := iterExp (leftExitTime k + 1)
          (⨆ z : R, ‖deriv F z‖) / (⨅ z : R, ‖deriv F z‖) ≤ D := by
  let E : ℝ := Real.exp (Real.pi / 3 + 1)
  have hE_pos : 0 < E := Real.exp_pos _
  let T : ℝ := 1 + min 1 (ε / (2 * E))
  have hT_gt1 : 1 < T := by
    dsimp [T]; linarith [lt_min zero_lt_one (div_pos hε (by positivity : 0 < 2 * E))]
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hT_lt : T * E < E + ε := by
    have hm : T ≤ 1 + ε / (2 * E) := by dsimp [T]; linarith [min_le_right 1 (ε / (2 * E))]
    have h1 : T * E ≤ (1 + ε / (2 * E)) * E := mul_le_mul_of_nonneg_right hm hE_pos.le
    have h2 : (1 + ε / (2 * E)) * E = E + ε / 2 := by field_simp [hE_pos.ne']
    linarith
  let θ₀ : ℝ := min (1 / 4) ((T - 1) / 60)
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (by linarith)
  let N₀ : ℕ := max 4 (Nat.ceil (4 / θ₀ + 2))
  refine ⟨N₀, le_max_left _ _, fun {N_M} hNM ↦ ?_⟩
  intro M
  refine ⟨T * E, lt_mul_of_one_lt_left hE_pos hT_gt1, hT_lt, fun {k} hk p ↦ ?_⟩
  have hNM4 : 4 ≤ N_M := (le_max_left 4 _).trans hNM
  have hM_ge : 4 / θ₀ + 2 ≤ M := by
    have h1 : 4 / θ₀ + 2 ≤ (Nat.ceil (4 / θ₀ + 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / θ₀ + 2) : ℝ) ≤ (N_M : ℝ) := by
      exact_mod_cast (le_max_right 4 _).trans hNM
    have h3 : (N_M : ℝ) ≤ Real.exp (N_M : ℝ) := by linarith [Real.add_one_le_exp (N_M : ℝ)]
    have h4 : Real.exp (N_M : ℝ) < M := exp_lt_iterRealExp_of_four_le hNM4
    linarith
  let t : ℕ := leftExitTime k
  have hspec := leftExitTime_spec hNM4 rfl hk
  let n_prev := sInf {n : ℕ | 1 ≤ n ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n 0}
  have hn_mem := Nat.sInf_mem (exists_le_iterRealExp (((k : ℝ) - 1) / 3))
  change 1 ≤ n_prev ∧ ((k : ℝ) - 1) / 3 ≤ iterRealExp n_prev 0 at hn_mem
  have hmono : iterRealExp n_prev 0 ≤ iterRealExp (t - 1) 0 := by
    rcases eq_or_lt_of_le (by have := hspec.2.2.1; omega : n_prev ≤ t - 1) with heq | hlt
    · rw [heq]
    · exact (iterRealExp_zero_strictMono hlt).le
  have hk_ge_M1 : M - 1 ≤ (k : ℝ) := by
    have h1 : M < (⌊M⌋ : ℝ) + 1 := Int.lt_floor_add_one M
    have h2 : (⌊M⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ht1_ge : 4 / (3 * θ₀) ≤ iterRealExp (t - 1) 0 := by
    have hdiv : 4 / (3 * θ₀) = ((4 / θ₀ + 2) - 2) / 3 := by field_simp [hθ₀_pos.ne']; ring
    linarith [hn_mem.2, hmono, hk_ge_M1, hM_ge]
  have hr_two : 2 * iterRealExp (t - 2) 0 ≤ iterRealExp (t - 1) 0 := by
    simpa [show t - 1 - 1 = t - 2 by omega] using
      two_mul_prev_le_iterRealExp (by have := hspec.2.2.2; omega : 4 ≤ t - 1)
  let r : ℝ := iterRealExp (t - 1) 0 - iterRealExp (t - 2) 0
  let θ : ℝ := Real.pi / (6 * r)
  have hr_ge : 2 / (3 * θ₀) ≤ r := by
    dsimp [r]
    have hhalf : 2 / (3 * θ₀) = (4 / (3 * θ₀)) / 2 := by ring
    linarith [ht1_ge, hr_two, hhalf]
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ θ₀ := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity)]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h6r : 4 / θ₀ ≤ 6 * r := by
      have h1 : 4 / θ₀ = 6 * (2 / (3 * θ₀)) := by field_simp [hθ₀_pos.ne']; ring
      linarith
    calc Real.pi ≤ 4 := hpi4
      _ = θ₀ * (4 / θ₀) := by field_simp [hθ₀_pos.ne']
      _ ≤ θ₀ * (6 * r) := mul_le_mul_of_nonneg_left h6r hθ₀_pos.le
  have hθ_quarter : θ ≤ 1 / 4 := hθ_le.trans (min_le_left _ _)
  have hθ_factor : ((1 + θ) / (1 - θ)) ^ 4 ≤ T := by
    have h1 : (1 + θ) / (1 - θ) ≤ 1 + 4 * θ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : ((1 + θ) / (1 - θ)) ^ 4 ≤ (1 + 4 * θ) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 4
    have h3 : (1 + 4 * θ) ^ 4 ≤ 1 + 60 * θ := by
      set u : ℝ := 4 * θ
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by linarith
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have hu3 : u ^ 3 ≤ u := by nlinarith
      have hu4 : u ^ 4 ≤ u := by nlinarith
      nlinarith [show (1 + u) ^ 4 = 1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 by ring]
    have h4 : 60 * θ ≤ T - 1 := by
      have hle := hθ_le.trans (min_le_right (1 / 4) ((T - 1) / 60))
      linarith
    linarith
  refine leftIter_distortion_ratio_le_of_pair p (mul_pos hT_pos hE_pos) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hz₁_hi : z₁.re < -(k : ℝ) + 1 := by simpa using hz₁.2.2
  have hz₂_hi : z₂.re < -(k : ℝ) + 1 := by simpa using hz₂.2.2
  have hz₂_lo : -(k : ℝ) ≤ z₂.re := by simpa using hz₂.2.1
  have h1 := leftIter_norm_deriv_le_mul_of_theta hNM4 rfl hk hθ_factor hz₁_hi hz₂_hi
  have h2 : Real.exp (z₁.re - z₂.re) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hconst : T * Real.exp (Real.pi / 3) * Real.exp 1 = T * E := by
    dsimp [E]; rw [Real.exp_add]; ring
  calc ‖deriv (iterExp (leftExitTime k + 1)) z₁‖
      ≤ T * Real.exp (Real.pi / 3) * Real.exp (z₁.re - z₂.re) *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := h1
    _ ≤ T * Real.exp (Real.pi / 3) * Real.exp 1 *
        ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
    _ = T * E * ‖deriv (iterExp (leftExitTime k + 1)) z₂‖ := by rw [hconst]

/-- **Corollary `\label{cor:dist}`**. -/
theorem leftIter_inv_deriv_le_diam_ratio {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {k : ℕ} (hk : ⌊M⌋ ≤ (k : ℤ)) (p : ℤ) :
    let R := stripRect (-k) p
    let F := iterExp (leftExitTime k + 1)
    (⨅ z : R, ‖deriv F z‖)⁻¹ ≤ constD / (⨆ z : R, ‖deriv F z‖) ∧
      constD / (⨆ z : R, ‖deriv F z‖) ≤ constD * Metric.diam R / Metric.diam (F '' R) := by
  intro R F
  let z₀ : ℂ := (((-k : ℤ) : ℝ) + 1 / 2 : ℝ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ R := stripRect_center_mem (-k) p; have : Nonempty R := ⟨⟨z₀, hz₀⟩⟩
  have hb : BddAbove (Set.range fun z : R ↦ ‖deriv F z‖) :=
    ⟨constD * ‖deriv F z₀‖, by
      rintro _ ⟨⟨z, hz⟩, rfl⟩; exact leftIter_norm_deriv_le_mul hN_M hM hk p hz hz₀⟩
  have hsup_pos : 0 < ⨆ z : R, ‖deriv F z‖ := by
    have hd0 : 0 < ‖deriv F z₀‖ := by rw [norm_deriv_iterExp_eq_exp_sum]; exact Real.exp_pos _
    exact lt_of_lt_of_le hd0 (le_ciSup hb ⟨z₀, hz₀⟩)
  have hinf_pos : 0 < ⨅ z : R, ‖deriv F z‖ := by
    have hle : ‖deriv F z₀‖ / constD ≤ ⨅ z : R, ‖deriv F z‖ :=
      le_ciInf fun ⟨z, hz⟩ ↦ by
        rw [div_le_iff₀ constD_pos, mul_comm]; exact leftIter_norm_deriv_le_mul hN_M hM hk p hz₀ hz
    have hd0 : 0 < ‖deriv F z₀‖ := by rw [norm_deriv_iterExp_eq_exp_sum]; exact Real.exp_pos _
    exact lt_of_lt_of_le (div_pos hd0 constD_pos) hle
  refine ⟨?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff₀ hinf_pos hsup_pos]
    have h1 := (div_le_iff₀ hinf_pos).mp (leftIter_distortion_le hN_M hM hk p); linarith
  · have hR_conv : Convex ℝ R :=
      ((convex_halfSpace_gt Complex.imLm.isLinear _).inter
        (convex_halfSpace_le Complex.imLm.isLinear _)).inter
        ((convex_halfSpace_ge Complex.reLm.isLinear _).inter
        (convex_halfSpace_lt Complex.reLm.isLinear _))
    have hdiam_img : Metric.diam (F '' R) ≤ (⨆ z : R, ‖deriv F z‖) * Metric.diam R := by
      refine Metric.diam_le_of_forall_dist_le (mul_nonneg hsup_pos.le Metric.diam_nonneg) ?_
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩; rw [Complex.dist_eq]
      have hmv := hR_conv.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ differentiableAt_iterExp _ z) (fun z hz ↦ le_ciSup hb ⟨z, hz⟩) hz₂ hz₁
      have hdist_R : ‖z₁ - z₂‖ ≤ Metric.diam R := by
        rw [← Complex.dist_eq]
        exact Metric.dist_le_diam_of_mem (stripRect_isBounded (-k) p) hz₁ hz₂
      exact hmv.trans (mul_le_mul_of_nonneg_left hdist_R hsup_pos.le)
    have hdiam_pos : 0 < Metric.diam (F '' R) :=
      lt_of_lt_of_le (by positivity [Real.pi_pos])
        (pi_div_six_le_diam_iterExp_leftExitTime_succ_stripRect hN_M hM hk p)
    rw [div_le_div_iff₀ hsup_pos hdiam_pos, mul_assoc]
    have hcomm : (⨆ z : R, ‖deriv F z‖) * Metric.diam R = Metric.diam R * ⨆ z : R, ‖deriv F z‖ :=
      mul_comm _ _
    rw [hcomm] at hdiam_img; exact mul_le_mul_of_nonneg_left hdiam_img constD_pos.le

end Papers.arxiv_2608_16445
