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

public import Papers.arxiv_2608_16445.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Left-to-Right Orbit Contraction, Koebe Growth, and Bounded Distortion

This module formalizes the first two technical complex-analytic lemmas of Subsection 3.2
(`lines 312--378`) of `arXiv:2608.16445`:

* Quantitative lower and upper bounds on the real forward orbit
  $\{\exp^{[n]}(0)\}_{n \in \mathbb{N}}$ (`real_exp_one_lt_three`,
  `five_halves_le_iterRealExp_two`, `fifteen_le_iterRealExp_three`,
  `ten_thousand_le_iterRealExp_four`, `exp_lt_iterRealExp_of_four_le`, and
  `prod_iterRealExp_le_sq`).
* `\label{lem:from_left_to_right}` (`leftToRight_ball_inclusion`): any trajectory starting in
  $\tilde{H}_{-x}^{-}$ for $x > M \ge \exp^{[4]}(0)$ shadows the orbit of $0$ closely until step
  $n_x + 1$, landing inside $B(\exp^{[n_x]}(0), \pi / 6) \subseteq H_{x / 4}^{+}$.
* `koebe_growth_ball`: Koebe's Growth Theorem rescaled to any open disk $B(a, r) \subseteq
  \mathbb{C}$, proved from `Complex.norm_bounds_of_isSchlicht`.
* `\label{lem:distortion_v0}` (`norm_deriv_iterExp_ratio_le_of_mapsTo_ball`): bounded distortion of
  $\exp^{[n]}$ on any set $A$ whose forward iterates $0 \le m \le n$ stay inside
  $B(\exp^{[m]}(0), \pi / 6)$.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsection 3.2):

* `\label{lem:from_left_to_right}`: `leftToRight_ball_inclusion`.
* `\label{lem:distortion_v0}`: `norm_deriv_iterExp_ratio_le_of_mapsTo_ball` and
  `norm_deriv_iterExp_le_mul_of_mapsTo_ball`.
-/

@[expose] public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Quantitative Bounds on the Orbit of $0$ -/

lemma real_exp_one_lt_three : Real.exp 1 < 3 := by
  have hbnd := Complex.exp_bound' (x := (1 : ℂ)) (n := 4) (by norm_num)
  have hexp : Complex.exp (1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by simp
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℂ) ^ m / (m.factorial : ℂ)) = ((8 / 3 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
    norm_num
  have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    have hsumR : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  rw [hexp, hsum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h83)] at hbnd
  simp only [norm_one, one_pow, one_div] at hbnd
  norm_num at hbnd
  linarith

lemma five_halves_le_iterRealExp_two : (5 / 2 : ℝ) ≤ iterRealExp 2 0 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  have hsum : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 / 2 := by
    simp [Finset.sum_range_succ]
    norm_num
  rw [iterRealExp_succ, iterRealExp_succ, iterRealExp_zero, Real.exp_zero]
  linarith

lemma fifteen_le_iterRealExp_three : (15 : ℝ) ≤ iterRealExp 3 0 := by
  have he1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 6
    have hsumR : (163 / 60 : ℝ) = ∑ i ∈ Finset.range 6, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  have h2 : (163 / 60 : ℝ) ≤ iterRealExp 2 0 := by
    rw [iterRealExp_succ, iterRealExp_succ, iterRealExp_zero, Real.exp_zero]
    exact he1
  have hmono : Real.exp (163 / 60 : ℝ) ≤ Real.exp (iterRealExp 2 0) :=
    Real.exp_le_exp.mpr h2
  have hdecomp : Real.exp (163 / 60 : ℝ) = Real.exp 1 ^ 2 * Real.exp (43 / 60 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hrem : (2637127 / 1296000 : ℝ) ≤ Real.exp (43 / 60 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (43 / 60 : ℝ)) (by positivity) 4
    have hsumR : (∑ i ∈ Finset.range 4, (43 / 60 : ℝ) ^ i / (Nat.factorial i : ℝ)) =
        2637127 / 1296000 := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  have hsq : (163 / 60 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) he1 2
  have hprod : (15 : ℝ) ≤ Real.exp 1 ^ 2 * Real.exp (43 / 60 : ℝ) := by
    nlinarith [Real.exp_pos (43 / 60 : ℝ)]
  rw [iterRealExp_succ]
  linarith

lemma iterRealExp_three_le_twenty_seven : iterRealExp 3 0 ≤ 27 := by
  have h1 : iterRealExp 2 0 < 3 := by
    simpa [iterRealExp_succ, iterRealExp_zero, Real.exp_zero] using real_exp_one_lt_three
  have h2 : iterRealExp 3 0 < Real.exp 3 := by
    rw [iterRealExp_succ]
    exact Real.exp_strictMono h1
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 1 ^ 3 < 3 ^ 3 :=
    pow_lt_pow_left₀ real_exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
  linarith

lemma ten_thousand_le_iterRealExp_four : (10000 : ℝ) ≤ iterRealExp 4 0 := by
  have h1 : (10 : ℝ) ≤ iterRealExp 3 0 := by linarith [fifteen_le_iterRealExp_three]
  have h2 : Real.exp 10 ≤ iterRealExp 4 0 := by
    rw [iterRealExp_succ]
    exact Real.exp_le_exp.mpr h1
  have h3 : Real.exp 10 = Real.exp (5 / 2 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (5 / 2 : ℝ)) (by positivity) 5
    have hsum : (10 : ℝ) ≤ ∑ i ∈ Finset.range 5, (5 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  have h5 : (10 : ℝ) ^ 4 ≤ Real.exp (5 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h4 4
  linarith

lemma exp_lt_iterRealExp_of_four_le {n : ℕ} (hn : 4 ≤ n) : Real.exp n < iterRealExp n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add]
    have h1 : Real.exp (4 : ℕ) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 < 3 ^ 4 :=
      pow_lt_pow_left₀ real_exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    linarith [ten_thousand_le_iterRealExp_four]
  | succ m ih =>
    have hsucc : m + 1 + 4 = (m + 4) + 1 := by omega
    rw [hsucc, iterRealExp_succ]
    have hcast : ((m + 4 + 1 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hlin : ((m + 4 : ℕ) : ℝ) + 1 ≤ Real.exp ((m + 4 : ℕ) : ℝ) := by
      linarith [Real.add_one_le_exp ((m + 4 : ℕ) : ℝ)]
    exact (Real.exp_le_exp.mpr hlin).trans_lt (Real.exp_strictMono (ih (by omega)))

lemma sq_le_exp_of_one_le {t : ℝ} (ht : 1 ≤ t) : t ^ 2 ≤ Real.exp t := by
  set u : ℝ := t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have hexp_u := Real.sum_le_exp_of_nonneg hu 4
  have hsum : (∑ i ∈ Finset.range 4, u ^ i / (Nat.factorial i : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum] at hexp_u
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdecomp : Real.exp (u + 1) = Real.exp u * Real.exp 1 := by
    rw [← Real.exp_add]
  have hcu : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have ht_eq : t = u + 1 := by ring
  rw [ht_eq, hdecomp]
  nlinarith

lemma prod_iterRealExp_le_sq {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.range k, iterRealExp (j + 1) 0) ≤ (iterRealExp k 0) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp [iterRealExp_succ, iterRealExp_zero]
  | succ m ih =>
    have hsucc : m + 1 + 1 = (m + 1) + 1 := by omega
    rw [hsucc, Finset.prod_range_succ]
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have ht1 : 1 ≤ iterRealExp (m + 1) 0 := by
      rw [iterRealExp_succ]
      exact Real.one_le_exp (self_le_iterRealExp 0 m)
    have hsq := sq_le_exp_of_one_le ht1
    rw [← iterRealExp_succ] at hsq
    calc (∏ j ∈ Finset.range (m + 1), iterRealExp (j + 1) 0) * iterRealExp (m + 1 + 1) 0
        ≤ (iterRealExp (m + 1) 0) ^ 2 * iterRealExp (m + 1 + 1) 0 :=
          mul_le_mul_of_nonneg_right ih' (iterRealExp_zero_pos (m + 1)).le
      _ ≤ iterRealExp (m + 1 + 1) 0 * iterRealExp (m + 1 + 1) 0 :=
          mul_le_mul_of_nonneg_right hsq (iterRealExp_zero_pos (m + 1)).le
      _ = (iterRealExp (m + 1 + 1) 0) ^ 2 := (sq _).symm

/-! ### Left-to-Right Orbit Contraction -/

private noncomputable def leftToRightRadius (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((k : ℝ) * (Real.pi / 6) - x) * ∏ j ∈ Finset.range k, iterRealExp (j + 1) 0

private lemma leftToRightRadius_zero (x : ℝ) : leftToRightRadius 0 x = Real.exp (-x) := by
  simp [leftToRightRadius]

private lemma leftToRightRadius_succ (k : ℕ) (x : ℝ) :
    leftToRightRadius (k + 1) x =
      Real.exp (Real.pi / 6) * iterRealExp (k + 1) 0 * leftToRightRadius k x := by
  simp only [leftToRightRadius, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
  have hexp : Real.exp (((k : ℝ) + 1) * (Real.pi / 6) - x) =
      Real.exp (Real.pi / 6) * Real.exp ((k : ℝ) * (Real.pi / 6) - x) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  ring

private lemma leftToRightRadius_mono (x : ℝ) : Monotone (fun k ↦ leftToRightRadius k x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [leftToRightRadius_succ]
  have h1 : 1 ≤ Real.exp (Real.pi / 6) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ iterRealExp (k + 1) 0 := by
    rw [iterRealExp_succ]
    exact Real.one_le_exp (self_le_iterRealExp 0 k)
  have h12 : 1 ≤ Real.exp (Real.pi / 6) * iterRealExp (k + 1) 0 := by nlinarith
  have hpos : 0 ≤ leftToRightRadius k x := by
    dsimp [leftToRightRadius]
    exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun j _ ↦ (iterRealExp_zero_pos j).le)
  exact le_mul_of_one_le_left hpos h12

lemma norm_exp_sub_one_le_of_norm_le {h : ℂ} {r : ℝ} (hr : 0 ≤ r) (hh : ‖h‖ ≤ r) :
    ‖Complex.exp h - 1‖ ≤ Real.exp r * ‖h‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) r) := convex_closedBall 0 r
  have hdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) r, DifferentiableAt ℂ Complex.exp w :=
    fun _ _ ↦ Complex.differentiableAt_exp
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖deriv Complex.exp w‖ ≤ Real.exp r := by
    intro w hw
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (mem_closedBall_zero_iff.mp hw))
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_zero]
    exact hr
  have hm := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv h0
    (mem_closedBall_zero_iff.mpr hh)
  simpa using hm

private lemma iterExp_mem_ball_leftToRightRadius {x : ℝ} :
    ∀ k : ℕ, leftToRightRadius k x ≤ Real.pi / 6 →
      ∀ z ∈ openLeftHalfPlane (-x),
        iterExp (k + 1) z ∈ Metric.ball (iterExp k 0) (leftToRightRadius k x)
  | 0, _, z, hz => by
    rw [mem_openLeftHalfPlane_iff] at hz
    rw [Metric.mem_ball, iterExp_zero, dist_zero_right, iterExp_succ, iterExp_zero,
      Complex.norm_exp, leftToRightRadius_zero]
    exact Real.exp_lt_exp.mpr hz
  | k + 1, hk, z, hz => by
    have hk_le : leftToRightRadius k x ≤ Real.pi / 6 :=
      (leftToRightRadius_mono x (Nat.le_succ k)).trans hk
    have ih := iterExp_mem_ball_leftToRightRadius k hk_le z hz
    rw [Metric.mem_ball, dist_eq_norm] at ih ⊢
    set h : ℂ := iterExp (k + 1) z - iterExp k 0
    have hh_le : ‖h‖ ≤ Real.pi / 6 := ih.le.trans hk_le
    have hexp_h : ‖Complex.exp h - 1‖ ≤ Real.exp (Real.pi / 6) * ‖h‖ :=
      norm_exp_sub_one_le_of_norm_le (by positivity) hh_le
    have hdecomp : iterExp (k + 2) z - iterExp (k + 1) 0 =
        ((iterRealExp (k + 1) 0 : ℝ) : ℂ) * (Complex.exp h - 1) := by
      have h1 : iterExp (k + 2) z = Complex.exp (iterExp k 0 + h) := by
        rw [iterExp_succ (n := k + 1)]
        congr 1
        dsimp [h]
        ring
      have h2 : iterExp (k + 1) 0 = Complex.exp (iterExp k 0) := iterExp_succ k 0
      have h3 : iterExp (k + 1) (0 : ℂ) = ((iterRealExp (k + 1) 0 : ℝ) : ℂ) := by
        simpa using iterExp_ofReal (k + 1) 0
      rw [h1, h2, Complex.exp_add, ← h2, h3]
      ring
    rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (iterRealExp_zero_pos k).le]
    have hmul1 : iterRealExp (k + 1) 0 * ‖Complex.exp h - 1‖ ≤
        iterRealExp (k + 1) 0 * (Real.exp (Real.pi / 6) * ‖h‖) :=
      mul_le_mul_of_nonneg_left hexp_h (iterRealExp_zero_pos k).le
    have hmul2 : Real.exp (Real.pi / 6) * iterRealExp (k + 1) 0 * ‖h‖ <
        Real.exp (Real.pi / 6) * iterRealExp (k + 1) 0 * leftToRightRadius k x :=
      mul_lt_mul_of_pos_left ih (mul_pos (Real.exp_pos _) (iterRealExp_zero_pos k))
    rw [leftToRightRadius_succ]
    linarith

/-- **Lemma `\label{lem:from_left_to_right}`** (explicit quantitative version for any $x > 100$):
with $n_x := \min\{n \ge 1 : \exp^{[n]}(0) \ge x / 3\}$, we have
$\exp^{[n_x + 1]}(\tilde{H}_{-x}^{-}) \subseteq B(\exp^{[n_x]}(0), \pi / 6) \subseteq
H_{x / 4}^{+}$. -/
theorem leftToRight_ball_inclusion_of_gt_hundred {x : ℝ} (hx : 100 < x) :
    let n_x := sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}
    iterExp (n_x + 1) '' openLeftHalfPlane (-x) ⊆ Metric.ball (iterExp n_x 0) (Real.pi / 6) ∧
      Metric.ball (iterExp n_x 0) (Real.pi / 6) ⊆ closedRightHalfPlane (x / 4) := by
  intro n_x
  have hS_ne : {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}.Nonempty := by
    refine ⟨Nat.ceil (x / 3) + 4, by omega, ?_⟩
    have h4 : 4 ≤ Nat.ceil (x / 3) + 4 := by omega
    have h1 : x / 3 ≤ ((Nat.ceil (x / 3) + 4 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (x / 3)
      push_cast
      linarith
    have h2 : ((Nat.ceil (x / 3) + 4 : ℕ) : ℝ) ≤ Real.exp ((Nat.ceil (x / 3) + 4 : ℕ) : ℝ) := by
      linarith [Real.add_one_le_exp ((Nat.ceil (x / 3) + 4 : ℕ) : ℝ)]
    exact h1.trans (h2.trans (exp_lt_iterRealExp_of_four_le h4).le)
  have hn_mem := Nat.sInf_mem hS_ne
  change 1 ≤ n_x ∧ x / 3 ≤ iterRealExp n_x 0 at hn_mem
  have hn4 : 4 ≤ n_x := by
    by_contra hlt
    push Not at hlt
    have hn3 : n_x ≤ 3 := by omega
    have hmono : iterRealExp n_x 0 ≤ iterRealExp 3 0 := by
      rcases eq_or_lt_of_le hn3 with heq | hlt3
      · rw [heq]
      · exact (iterRealExp_zero_strictMono hlt3).le
    linarith [iterRealExp_three_le_twenty_seven]
  have hprev_lt : iterRealExp (n_x - 1) 0 < x / 3 := by
    by_contra hge
    push Not at hge
    have hmem' : n_x - 1 ∈ {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0} := ⟨by omega, hge⟩
    have hle := Nat.sInf_le hmem'
    omega
  have hsucc : n_x = (n_x - 1) + 1 := by omega
  have hval_lt : iterRealExp n_x 0 < Real.exp (x / 3) := by
    rw [hsucc, iterRealExp_succ]
    exact Real.exp_strictMono hprev_lt
  have hn_pos : 0 < iterRealExp n_x 0 := by
    rw [hsucc]
    exact iterRealExp_zero_pos (n_x - 1)
  have hn_lt : (n_x : ℝ) < x / 3 := by
    rw [← Real.exp_lt_exp]
    exact (exp_lt_iterRealExp_of_four_le hn4).trans hval_lt
  have hrad_le : leftToRightRadius n_x x ≤ Real.pi / 6 := by
    have hprod : (∏ j ∈ Finset.range n_x, iterRealExp (j + 1) 0) ≤ (iterRealExp n_x 0) ^ 2 :=
      prod_iterRealExp_le_sq hn_mem.1
    have hsq : (iterRealExp n_x 0) ^ 2 ≤ Real.exp (x / 3) ^ 2 :=
      pow_le_pow_left₀ hn_pos.le hval_lt.le 2
    have hpow : Real.exp (x / 3) ^ 2 = Real.exp (2 * x / 3) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hstep1 : leftToRightRadius n_x x ≤
        Real.exp ((n_x : ℝ) * (Real.pi / 6) - x) * Real.exp (2 * x / 3) := by
      dsimp [leftToRightRadius]
      exact mul_le_mul_of_nonneg_left (hprod.trans (hsq.trans_eq hpow)) (Real.exp_pos _).le
    rw [← Real.exp_add] at hstep1
    have hexp_arg : (n_x : ℝ) * (Real.pi / 6) - x + 2 * x / 3 ≤
        (x / 3) * (Real.pi / 6) - x / 3 := by
      have hmul : (n_x : ℝ) * (Real.pi / 6) ≤ (x / 3) * (Real.pi / 6) :=
        mul_le_mul_of_nonneg_right hn_lt.le (by positivity)
      linarith
    have hpi_le : Real.pi < 3.15 := Real.pi_lt_d2
    have harg_neg15 : (x / 3) * (Real.pi / 6) - x / 3 ≤ -15 := by nlinarith
    have hexp_15 : Real.exp (-15 : ℝ) ≤ Real.pi / 6 := by
      have hexp15 : (16 : ℝ) ≤ Real.exp 15 := by linarith [Real.add_one_le_exp (15 : ℝ)]
      have hinv : Real.exp (-15 : ℝ) ≤ 1 / 16 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp15
      linarith [Real.two_le_pi]
    exact hstep1.trans ((Real.exp_le_exp.mpr (hexp_arg.trans harg_neg15)).trans hexp_15)
  refine ⟨?_, ?_⟩
  · rintro w ⟨z, hz, rfl⟩
    exact Metric.ball_subset_ball hrad_le (iterExp_mem_ball_leftToRightRadius n_x hrad_le z hz)
  · intro w hw
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← Complex.ofReal_zero, iterExp_ofReal] at hw
    rw [mem_closedRightHalfPlane_iff]
    have hre : iterRealExp n_x 0 - w.re ≤ Real.pi / 6 := by
      have h1 : (((iterRealExp n_x 0 : ℝ) : ℂ) - w).re = iterRealExp n_x 0 - w.re := by simp
      have h2 := Complex.re_le_norm (((iterRealExp n_x 0 : ℝ) : ℂ) - w)
      linarith
    linarith [Real.pi_lt_d2]

/-- **Lemma `\label{lem:from_left_to_right}`**: for $M = \exp^{[N_M]}(0)$ with $N_M \ge 4$ and
every $x > M$, setting $n_x := \min\{n \ge 1 : \exp^{[n]}(0) \ge x / 3\}$, we have
$\exp^{[n_x + 1]}(\tilde{H}_{-x}^{-}) \subseteq B(\exp^{[n_x]}(0), \pi / 6) \subseteq
H_{x / 4}^{+}$. -/
theorem leftToRight_ball_inclusion {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {x : ℝ} (hx : M < x) :
    let n_x := sInf {n : ℕ | 1 ≤ n ∧ x / 3 ≤ iterRealExp n 0}
    iterExp (n_x + 1) '' openLeftHalfPlane (-x) ⊆ Metric.ball (iterExp n_x 0) (Real.pi / 6) ∧
      Metric.ball (iterExp n_x 0) (Real.pi / 6) ⊆ closedRightHalfPlane (x / 4) := by
  have hM4 : iterRealExp 4 0 ≤ iterRealExp N_M 0 := by
    rcases eq_or_lt_of_le hN_M with heq | hlt
    · rw [heq]
    · exact (iterRealExp_zero_strictMono hlt).le
  have hgt : 100 < x := by linarith [ten_thousand_le_iterRealExp_four]
  exact leftToRight_ball_inclusion_of_gt_hundred hgt

/-! ### Koebe Growth Theorem on Disks and Bounded Distortion -/

/-- **Koebe Growth Theorem** on any open disk $B(a, r)$ ($r > 0$): for any holomorphic injective
map $\varphi : B(a, r) \to \mathbb{C}$ and $z \in B(a, r)$, with $\theta = |z - a| / r$,
$$\frac{|z - a|}{(1 + \theta)^2} |\varphi'(a)| \le |\varphi(z) - \varphi(a)| \le
\frac{|z - a|}{(1 - \theta)^2} |\varphi'(a)|.$$ -/
theorem koebe_growth_ball {φ : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ φ (Metric.ball a r))
    (hinj : Set.InjOn φ (Metric.ball a r)) {z : ℂ} (hz : z ∈ Metric.ball a r) :
    let θ := ‖z - a‖ / r
    ‖z - a‖ / (1 + θ) ^ 2 * ‖deriv φ a‖ ≤ ‖φ z - φ a‖ ∧
      ‖φ z - φ a‖ ≤ ‖z - a‖ / (1 - θ) ^ 2 * ‖deriv φ a‖ := by
  intro θ
  have ha_ball : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hda_ne : deriv φ a ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff Metric.isOpen_ball hinj ha_ball
  let c : ℂ := (r : ℂ) * deriv φ a
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hda_ne
  let g : ℂ → ℂ := fun w ↦ (φ (a + (r : ℂ) * w) - φ a) / c
  have hmaps : Set.MapsTo (fun w : ℂ ↦ a + (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball a r) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact (mul_lt_iff_lt_one_right hr).mpr hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ a + (r : ℂ) * u) w :=
      (differentiableAt_id.const_mul (r : ℂ)).const_add a
    have h2 : DifferentiableAt ℂ φ (a + (r : ℂ) * w) :=
      (hdiff (a + (r : ℂ) * w) (hmaps hw)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmaps hw))
    exact (((h2.comp w h1).sub_const (φ a)).div_const c).differentiableWithinAt
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hsub : φ (a + (r : ℂ) * w₁) = φ (a + (r : ℂ) * w₂) := by
      have := congrArg (fun u ↦ u * c + φ a) heq
      simpa [g, div_mul_cancel₀ _ hc_ne] using this
    have hin := hinj (hmaps hw₁) (hmaps hw₂) hsub
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel hin)
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_deriv_zero : deriv g 0 = 1 := by
    have h1 : HasDerivAt (fun u : ℂ ↦ a + (r : ℂ) * u) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ) |>.const_add a
    have h2 : HasDerivAt φ (deriv φ a) (a + (r : ℂ) * (0 : ℂ)) := by
      have h2a := ((hdiff a ha_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds ha_ball)).hasDerivAt
      simpa using h2a
    have h3 : HasDerivAt g ((deriv φ a * (r : ℂ)) / c) 0 :=
      ((h2.comp (0 : ℂ) h1).sub_const (φ a)).div_const c
    rw [h3.deriv]
    dsimp [c]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hrC, hda_ne]
  have hsch : Complex.IsSchlicht g :=
    Complex.isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg_zero, hg_deriv_zero⟩
  let w : ℂ := (z - a) / (r : ℂ)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hw_norm : ‖w‖ = θ := by
    dsimp [w, θ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hk := Complex.norm_bounds_of_isSchlicht hsch hw_ball
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hgw : g w = (φ z - φ a) / c := by
    dsimp [g, w]
    have haz : a + (r : ℂ) * ((z - a) / (r : ℂ)) = z := by
      field_simp [hrC]
      ring
    rw [haz]
  rw [hw_norm, hgw, norm_div] at hk
  have hc_norm : ‖c‖ = r * ‖deriv φ a‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hθr : θ * (r * ‖deriv φ a‖) = ‖z - a‖ * ‖deriv φ a‖ := by
    dsimp [θ]
    field_simp [hr.ne']
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hk.1 hc_pos.le
    rw [div_mul_cancel₀ _ hc_pos.ne', hc_norm, div_mul_eq_mul_div, hθr, mul_div_right_comm] at hmul
    exact hmul
  · have hmul := mul_le_mul_of_nonneg_right hk.2 hc_pos.le
    rw [div_mul_cancel₀ _ hc_pos.ne', hc_norm, div_mul_eq_mul_div, hθr, mul_div_right_comm] at hmul
    exact hmul

/-- Constant zero itinerary $\mathbf{0} = (0, 0, \ldots)$. -/
def zeroItinerary : Itinerary :=
  fun _ ↦ 0

@[simp]
lemma zeroItinerary_apply (n : ℕ) : zeroItinerary n = 0 :=
  rfl

private lemma one_le_sub_iterRealExp (k : ℕ) :
    1 ≤ iterRealExp (k + 1) 0 - iterRealExp k 0 := by
  rw [iterRealExp_succ]
  linarith [Real.add_one_le_exp (iterRealExp k 0)]

/-- **Lemma `\label{lem:distortion_v0}`** (pairwise derivative ratio): for $n \ge 1$ and any set
$A \subseteq \mathbb{C}$ such that $\exp^{[m]}(A) \subseteq B(\exp^{[m]}(0), \pi / 6)$ for all
$m \le n$, with $r = \exp^{[n]}(0) - \exp^{[n-1]}(0)$ and $\theta = \frac{\pi}{6r}$, we have
$\theta < 1$ and for all $z_1, z_2 \in A$,
$$|(\exp^{[n]})'(z_1)| \le \frac{(1 + \theta)^4}{(1 - \theta)^4} |(\exp^{[n]})'(z_2)|.$$ -/
theorem norm_deriv_iterExp_le_mul_of_mapsTo_ball {n : ℕ} (hn : 1 ≤ n) {A : Set ℂ}
    (hmaps : ∀ m ≤ n, Set.MapsTo (iterExp m) A (Metric.ball (iterExp m 0) (Real.pi / 6)))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ A) (hz₂ : z₂ ∈ A) :
    let r : ℝ := iterRealExp n 0 - iterRealExp (n - 1) 0
    let θ : ℝ := Real.pi / (6 * r)
    θ < 1 ∧ ‖deriv (iterExp n) z₁‖ ≤ ((1 + θ) / (1 - θ)) ^ 4 * ‖deriv (iterExp n) z₂‖ := by
  intro r θ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hr_ge : (1 : ℝ) ≤ r := one_le_sub_iterRealExp k
  have hr_pos : 0 < r := by linarith
  have hθ_nonneg : 0 ≤ θ := div_nonneg (by positivity) (by linarith)
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by linarith)]
    linarith [Real.pi_lt_d2]
  have hsub_ball_slit : Metric.ball (iterExp (k + 1) 0) r ⊆ slitPlaneAt (iterRealExp k 0) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← Complex.ofReal_zero, iterExp_ofReal] at hw
    rw [mem_slitPlaneAt_iff]
    refine Or.inr ?_
    have hre : iterRealExp (k + 1) 0 - w.re ≤ ‖((iterRealExp (k + 1) 0 : ℝ) : ℂ) - w‖ := by
      have h1 : (((iterRealExp (k + 1) 0 : ℝ) : ℂ) - w).re = iterRealExp (k + 1) 0 - w.re := by
        simp only [Complex.sub_re, Complex.ofReal_re]
      exact h1 ▸ Complex.re_le_norm _
    have hre_lt : iterRealExp (k + 1) 0 - w.re < r := hre.trans_lt hw
    have hr_eq : r = iterRealExp (k + 1) 0 - iterRealExp k 0 := rfl
    linarith
  let φ : ℂ → ℂ := iterInvBranch zeroItinerary (k + 1)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (iterExp (k + 1) 0) r) :=
    (differentiableOn_iterInvBranch zeroItinerary k).mono hsub_ball_slit
  have hφ_inj : Set.InjOn φ (Metric.ball (iterExp (k + 1) 0) r) :=
    (injOn_iterInvBranch zeroItinerary k).mono hsub_ball_slit
  have hstrip : ∀ z ∈ A, ∀ j ≤ k, iterExp j z ∈ strip (zeroItinerary j) := by
    intro z hz j hj
    have hball := hmaps j (by omega) hz
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_zero, iterExp_ofReal] at hball
    rw [zeroItinerary_apply, mem_strip_iff]
    have him : |(iterExp j z).im| ≤ ‖iterExp j z - ((iterRealExp j 0 : ℝ) : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (iterExp j z - ((iterRealExp j 0 : ℝ) : ℂ))
    have him_lt : |(iterExp j z).im| < Real.pi / 6 := him.trans_lt hball
    push_cast
    rcases abs_lt.mp him_lt with ⟨h1, h2⟩
    constructor <;> linarith [Real.pi_pos]
  have hpi_lt_r : Real.pi / 6 < r := by
    linarith [Real.pi_lt_d2]
  have hw₁_ball : iterExp (k + 1) z₁ ∈ Metric.ball (iterExp (k + 1) 0) r :=
    Metric.ball_subset_ball hpi_lt_r.le (hmaps (k + 1) le_rfl hz₁)
  have hw₂_ball : iterExp (k + 1) z₂ ∈ Metric.ball (iterExp (k + 1) 0) r :=
    Metric.ball_subset_ball hpi_lt_r.le (hmaps (k + 1) le_rfl hz₂)
  have hφ_eq1 : φ (iterExp (k + 1) z₁) = z₁ :=
    iterInvBranch_iterExp zeroItinerary k (hstrip z₁ hz₁) (hsub_ball_slit hw₁_ball)
  have hφ_eq2 : φ (iterExp (k + 1) z₂) = z₂ :=
    iterInvBranch_iterExp zeroItinerary k (hstrip z₂ hz₂) (hsub_ball_slit hw₂_ball)
  have hderiv1 : deriv φ (iterExp (k + 1) z₁) = (deriv (iterExp (k + 1)) z₁)⁻¹ := by
    have hd := deriv_iterInvBranch_eq zeroItinerary k (hsub_ball_slit hw₁_ball)
    change deriv φ (iterExp (k + 1) z₁) = (deriv (iterExp (k + 1)) (φ (iterExp (k + 1) z₁)))⁻¹ at hd
    rwa [hφ_eq1] at hd
  have hderiv2 : deriv φ (iterExp (k + 1) z₂) = (deriv (iterExp (k + 1)) z₂)⁻¹ := by
    have hd := deriv_iterInvBranch_eq zeroItinerary k (hsub_ball_slit hw₂_ball)
    change deriv φ (iterExp (k + 1) z₂) = (deriv (iterExp (k + 1)) (φ (iterExp (k + 1) z₂)))⁻¹ at hd
    rwa [hφ_eq2] at hd
  have hk1 := koebe_distortion_ball hr_pos hφ_diff hφ_inj hw₁_ball
  have hk2 := koebe_distortion_ball hr_pos hφ_diff hφ_inj hw₂_ball
  set θ₁ : ℝ := ‖iterExp (k + 1) z₁ - iterExp (k + 1) 0‖ / r
  set θ₂ : ℝ := ‖iterExp (k + 1) z₂ - iterExp (k + 1) 0‖ / r
  have hθ_eq : Real.pi / 6 / r = θ := by
    dsimp [θ]
    ring_nf
  have hθ₁_nonneg : 0 ≤ θ₁ := by dsimp [θ₁]; positivity
  have hθ₂_nonneg : 0 ≤ θ₂ := by dsimp [θ₂]; positivity
  have hθ₁_le : θ₁ ≤ θ := by
    dsimp [θ₁]
    rw [← hθ_eq]
    have hm1 := Metric.mem_ball.mp (hmaps (k + 1) le_rfl hz₁)
    rw [dist_eq_norm] at hm1
    exact div_le_div_of_nonneg_right hm1.le hr_pos.le
  have hθ₂_le : θ₂ ≤ θ := by
    dsimp [θ₂]
    rw [← hθ_eq]
    have hm2 := Metric.mem_ball.mp (hmaps (k + 1) le_rfl hz₂)
    rw [dist_eq_norm] at hm2
    exact div_le_div_of_nonneg_right hm2.le hr_pos.le
  have hθ₁_lt : θ₁ < 1 := hθ₁_le.trans_lt hθ_lt
  have hθ₂_lt : θ₂ < 1 := hθ₂_le.trans_lt hθ_lt
  have hlow_mono : (1 - θ) / (1 + θ) ^ 3 ≤ (1 - θ₁) / (1 + θ₁) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff_num : 1 - θ ≤ 1 - θ₁ := by linarith
    have hpow_den : (1 + θ₁) ^ 3 ≤ (1 + θ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hb : 0 ≤ (1 + θ₁) ^ 3 := by positivity
    exact mul_le_mul hdiff_num hpow_den hb (by linarith)
  have hup_mono : (1 + θ₂) / (1 - θ₂) ^ 3 ≤ (1 + θ) / (1 - θ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsum_num : 1 + θ₂ ≤ 1 + θ := by linarith
    have hpow_den : (1 - θ) ^ 3 ≤ (1 - θ₂) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hb : 0 ≤ (1 - θ) ^ 3 := by positivity
    exact mul_le_mul hsum_num hpow_den hb (by linarith)
  have hc_pos : 0 < ‖deriv φ (iterExp (k + 1) 0)‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hφ_diff Metric.isOpen_ball hφ_inj
      (Metric.mem_ball_self hr_pos))
  have hlow1 : (1 - θ) / (1 + θ) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖ ≤
      ‖deriv φ (iterExp (k + 1) z₁)‖ :=
    (mul_le_mul_of_nonneg_right hlow_mono hc_pos.le).trans hk1.1
  have hup2 : ‖deriv φ (iterExp (k + 1) z₂)‖ ≤
      (1 + θ) / (1 - θ) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖ :=
    hk2.2.trans (mul_le_mul_of_nonneg_right hup_mono hc_pos.le)
  rw [hderiv1, norm_inv] at hlow1
  rw [hderiv2, norm_inv] at hup2
  have hlow1_pos : 0 < (1 - θ) / (1 + θ) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖ := by positivity
  have hd2_pos : 0 < ‖deriv (iterExp (k + 1)) z₂‖ := by
    have hlow2 : 0 < (1 - θ₂) / (1 + θ₂) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖ := by positivity
    have hinv2 : 0 < ‖deriv (iterExp (k + 1)) z₂‖⁻¹ := by
      have hk21 := hk2.1
      rw [hderiv2, norm_inv] at hk21
      exact lt_of_lt_of_le hlow2 hk21
    exact inv_pos.mp hinv2
  have hratio : ‖deriv (iterExp (k + 1)) z₂‖⁻¹ / ‖deriv (iterExp (k + 1)) z₁‖⁻¹ ≤
      ((1 + θ) / (1 - θ)) ^ 4 := by
    have hdiv := div_le_div₀ (by positivity) hup2 hlow1_pos hlow1
    have halg : ((1 + θ) / (1 - θ) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖) /
        ((1 - θ) / (1 + θ) ^ 3 * ‖deriv φ (iterExp (k + 1) 0)‖) = ((1 + θ) / (1 - θ)) ^ 4 := by
      have h1 : 1 - θ ≠ 0 := by linarith
      have h2 : 1 + θ ≠ 0 := by linarith
      have h3 : ‖deriv φ (iterExp (k + 1) 0)‖ ≠ 0 := hc_pos.ne'
      field_simp [h1, h2, h3]
    rwa [halg] at hdiv
  rw [inv_div_inv] at hratio
  exact ⟨hθ_lt, (div_le_iff₀ hd2_pos).mp hratio⟩

/-- **Lemma `\label{lem:distortion_v0}`** (`sSup` / `sInf` ratio form): under the hypotheses of
`norm_deriv_iterExp_le_mul_of_mapsTo_ball` on a nonempty set $A$,
$$\frac{\sup_{z \in A} |(\exp^{[n]})'(z)|}{\inf_{z \in A} |(\exp^{[n]})'(z)|} \le
\frac{(1 + \theta)^4}{(1 - \theta)^4}.$$ -/
theorem norm_deriv_iterExp_ratio_le_of_mapsTo_ball {n : ℕ} (hn : 1 ≤ n) {A : Set ℂ}
    (hA_ne : A.Nonempty)
    (hmaps : ∀ m ≤ n, Set.MapsTo (iterExp m) A (Metric.ball (iterExp m 0) (Real.pi / 6))) :
    let r : ℝ := iterRealExp n 0 - iterRealExp (n - 1) 0
    let θ : ℝ := Real.pi / (6 * r)
    (⨆ z : A, ‖deriv (iterExp n) z‖) / (⨅ z : A, ‖deriv (iterExp n) z‖) ≤
      ((1 + θ) / (1 - θ)) ^ 4 := by
  intro r θ
  obtain ⟨z₀, hz₀⟩ := hA_ne
  have : Nonempty A := ⟨⟨z₀, hz₀⟩⟩
  have hbase := norm_deriv_iterExp_le_mul_of_mapsTo_ball hn hmaps hz₀ hz₀
  have hθ_lt : θ < 1 := hbase.1
  have hr_pos : 0 < r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hr1 : (1 : ℝ) ≤ r := one_le_sub_iterRealExp m
    linarith
  have hθ_nonneg : 0 ≤ θ := div_nonneg (by positivity) (by linarith)
  set D : ℝ := ((1 + θ) / (1 - θ)) ^ 4
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hsup_le : ∀ w ∈ A, (⨆ z : A, ‖deriv (iterExp n) z‖) ≤ D * ‖deriv (iterExp n) w‖ := by
    intro w hw
    exact ciSup_le fun ⟨z, hz⟩ ↦ (norm_deriv_iterExp_le_mul_of_mapsTo_ball hn hmaps hz hw).2
  have hinf_pos : 0 < ⨅ z : A, ‖deriv (iterExp n) z‖ := by
    have hle : ‖deriv (iterExp n) z₀‖ / D ≤ ⨅ z : A, ‖deriv (iterExp n) z‖ := by
      refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
      rw [div_le_iff₀ hD_pos, mul_comm]
      exact (norm_deriv_iterExp_le_mul_of_mapsTo_ball hn hmaps hz₀ hz).2
    have hd0_pos : 0 < ‖deriv (iterExp n) z₀‖ := by
      rw [norm_deriv_iterExp_eq_exp_sum]
      exact Real.exp_pos _
    exact lt_of_lt_of_le (div_pos hd0_pos hD_pos) hle
  have hle_inf : (⨆ z : A, ‖deriv (iterExp n) z‖) / D ≤ ⨅ z : A, ‖deriv (iterExp n) z‖ := by
    refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
    rw [div_le_iff₀ hD_pos, mul_comm]
    exact hsup_le w hw
  have hsup_mul : (⨆ z : A, ‖deriv (iterExp n) z‖) ≤ (⨅ z : A, ‖deriv (iterExp n) z‖) * D :=
    (div_le_iff₀ hD_pos).mp hle_inf
  rw [div_le_iff₀ hinf_pos, mul_comm]
  exact hsup_mul

end Papers.arxiv_2608_16445
