module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_21404.OdometerFlow

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Level-`p` Step Observables and Single-Level Birkhoff Distribution

This module formalizes the level-`p` step function `odometerSlowStepFn` on
`M_p = [0, 2^{-p}) × [0, 2^p)` from Section 3 of Podvigin and Ryzhikov (`arXiv:2601.21404`),
its fiber integral and fiber `L^1`-norm identities, the uniform single-level Birkhoff average
bound `|A(f_n, t_n, q)| ≤ 2 a_n d_n` at `t_n = 2^{p_n - 2}`, and the exact positive-maximum,
negative-minimum, and zero-value regions together with their phase-space measures.
-/

public section

namespace Papers.arxiv_2601_21404

open MeasureTheory Set
open scoped Interval

/-! ### Level-`p` Step Function on `M_p = [0, 2^{-p}) × [0, 2^p)` -/

/-- The level-`p` step function `f_n` on `M_p = [0, 2^{-p}) × [0, 2^p)`, equal to `a` on
`[0, 2^{-p}) × [0, d · 2^{p-1})`, `-a` on `[0, 2^{-p}) × [2^{p-1}, 2^{p-1} + d · 2^{p-1})`,
and `0` elsewhere. -/
noncomputable def odometerSlowStepFn (p : ℕ) (d a : ℝ) (q : ℝ × ℝ) : ℝ :=
  let L := d * (2 : ℝ) ^ (p - 1)
  if q.1 ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) then
    if q.2 ∈ Set.Ico 0 L then a
    else if q.2 ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) then -a
    else 0
  else 0

theorem odometerSlowStepFn_def (p : ℕ) (d a : ℝ) (q : ℝ × ℝ) :
    odometerSlowStepFn p d a q =
      let L := d * (2 : ℝ) ^ (p - 1)
      if q.1 ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) then
        if q.2 ∈ Set.Ico 0 L then a
        else if q.2 ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) then -a
        else 0
      else 0 := by
  unfold odometerSlowStepFn; rfl

@[simp]
theorem odometerSlowStepFn_apply (p : ℕ) (d a x y : ℝ) :
    odometerSlowStepFn p d a (x, y) =
      let L := d * (2 : ℝ) ^ (p - 1)
      if x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) then
        if y ∈ Set.Ico 0 L then a
        else if y ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) then -a
        else 0
      else 0 := by
  unfold odometerSlowStepFn; rfl

private lemma odometerSlowStepFn_eq_zero_of_not_mem {p : ℕ} {d a x y : ℝ}
    (hx : x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
    (hn1 : y ∉ Set.Ico 0 (d * (2 : ℝ) ^ (p - 1)))
    (hn2 : y ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1))) :
    odometerSlowStepFn p d a (x, y) = 0 := by
  simp only [odometerSlowStepFn_apply, hx, hn1, hn2, ↓reduceIte]

private lemma two_pow_pred_identities {p : ℕ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ (p - 1) = 2 * (2 : ℝ) ^ (p - 2) ∧
      (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  have hp2 : p = (p - 2) + 2 := by omega
  constructor
  · rw [hp1, pow_succ']
  · rw [hp2, pow_add]; norm_num; ring

/-- Basic dyadic height and step-width inequalities for `p ≥ 2` and `0 < d < 1 / 2`. -/
theorem step_param_bounds {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let t := (2 : ℝ) ^ (p - 2)
    let L := d * (2 : ℝ) ^ (p - 1)
    0 < t ∧ 0 < L ∧ L < t ∧
      (2 : ℝ) ^ (p - 1) = 2 * t ∧
      (2 : ℝ) ^ p = 4 * t ∧
      (2 : ℝ) ^ (p - 1) + L < 3 * t ∧
      3 * t < (2 : ℝ) ^ p := by
  intro t L
  obtain ⟨h1, h2⟩ := two_pow_pred_identities hp
  have ht : 0 < t := pow_pos (by norm_num) _
  have hL_pos : 0 < L := mul_pos hd0 (pow_pos (by norm_num) _)
  have hL_lt : L < t := by
    dsimp [L]; rw [h1]; nlinarith
  exact ⟨ht, hL_pos, hL_lt, h1, h2, by linarith, by linarith⟩

theorem abs_odometerSlowStepFn_le (p : ℕ) (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (q : ℝ × ℝ) :
    |odometerSlowStepFn p d a q| ≤ a := by
  simp only [odometerSlowStepFn_def]
  split_ifs <;> simp only [abs_neg, abs_of_nonneg ha, abs_zero] <;> linarith

theorem odometerSlowStepFn_measurable (p : ℕ) (d a : ℝ) :
    Measurable (odometerSlowStepFn p d a) := by
  have heq : odometerSlowStepFn p d a = fun q : ℝ × ℝ ↦
      let L := d * (2 : ℝ) ^ (p - 1)
      if q.1 ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) then
        if q.2 ∈ Set.Ico 0 L then a
        else if q.2 ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) then -a
        else 0
      else 0 :=
    funext (odometerSlowStepFn_def p d a)
  rw [heq]
  have hx : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-(p : ℤ)))} :=
    measurable_fst measurableSet_Ico
  have hy1 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Ico (0 : ℝ) (d * (2 : ℝ) ^ (p - 1))} :=
    measurable_snd measurableSet_Ico
  have hy2 : MeasurableSet {q : ℝ × ℝ |
      q.2 ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1))} :=
    measurable_snd measurableSet_Ico
  exact Measurable.ite hx
    (Measurable.ite hy1 measurable_const (Measurable.ite hy2 measurable_const measurable_const))
    measurable_const

private lemma intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) (u v : ℝ) :
    IntervalIntegrable g volume u v := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc u v)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hint : IntegrableOn g (Set.uIoc u v) volume :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hC s)
  exact ⟨hint.mono_set Set.Ioc_subset_uIoc, hint.mono_set Set.Ioc_subset_uIoc'⟩

theorem odometerSlowStepFn_intervalIntegrable (p : ℕ) (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    IntervalIntegrable (fun y ↦ odometerSlowStepFn p d a (x, y)) volume 0 ((2 : ℝ) ^ p) :=
  intervalIntegrable_of_measurable_bounded
    ((odometerSlowStepFn_measurable p d a).comp (measurable_const.prodMk measurable_id))
    (fun y ↦ abs_odometerSlowStepFn_le p d ha (x, y)) 0 ((2 : ℝ) ^ p)

/-- Interval integrals over `u..v` (`u ≤ v`) depend only on values on the open interval
`Ioo u v`. -/
theorem integral_congr_Ioo {u v : ℝ} (huv : u ≤ v) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ y ∈ Set.Ioo u v, f₁ y = f₂ y) :
    ∫ y in u..v, f₁ y = ∫ y in u..v, f₂ y := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with y hyv hy_uIoc
  rw [Set.uIoc_of_le huv] at hy_uIoc
  exact h y ⟨hy_uIoc.1, lt_of_le_of_ne hy_uIoc.2 hyv⟩

private lemma odometerSlowStepFn_piece_integrals {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (a : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) :
    let L := d * (2 : ℝ) ^ (p - 1)
    (∫ y in (0 : ℝ)..L, odometerSlowStepFn p d a (x, y) = a * L) ∧
    (∫ y in L..((2 : ℝ) ^ (p - 1)), odometerSlowStepFn p d a (x, y) = 0) ∧
    (∫ y in ((2 : ℝ) ^ (p - 1))..((2 : ℝ) ^ (p - 1) + L),
      odometerSlowStepFn p d a (x, y) = -(a * L)) ∧
    (∫ y in ((2 : ℝ) ^ (p - 1) + L)..((2 : ℝ) ^ p),
      odometerSlowStepFn p d a (x, y) = 0) := by
  intro L
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, h3, h4⟩ := step_param_bounds hp hd0 hd1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_congr_Ioo hL_pos.le (f₂ := fun _ ↦ a) fun y hy ↦ by
      have hm1 : y ∈ Set.Ico 0 (d * (2 : ℝ) ^ (p - 1)) := ⟨hy.1.le, hy.2⟩
      simp only [odometerSlowStepFn_apply, hx, hm1, ↓reduceIte] ]
    dsimp [L]; simp [mul_comm]
  · rw [integral_congr_Ioo (by linarith) (f₂ := fun _ ↦ 0) fun y hy ↦ by
      have hn1 : y ∉ Set.Ico 0 L := fun h ↦ not_lt_of_ge hy.1.le h.2
      have hn2 : y ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun h ↦ not_lt_of_ge h.1 hy.2
      exact odometerSlowStepFn_eq_zero_of_not_mem hx hn1 hn2]
    exact intervalIntegral.integral_zero
  · rw [integral_congr_Ioo (by linarith) (f₂ := fun _ ↦ -a) fun y hy ↦ by
      have hn1 : y ∉ Set.Ico 0 (d * (2 : ℝ) ^ (p - 1)) :=
        fun h ↦ not_lt_of_ge (by linarith [hy.1]) h.2
      have hm2 : y ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1)) :=
        ⟨hy.1.le, hy.2⟩
      simp only [odometerSlowStepFn_apply, hx, hn1, hm2, ↓reduceIte] ]
    simp [mul_comm]
  · rw [integral_congr_Ioo (by linarith) (f₂ := fun _ ↦ 0) fun y hy ↦ by
      have hn1 : y ∉ Set.Ico 0 L := fun h ↦ not_lt_of_ge (by linarith [hy.1]) h.2
      have hn2 : y ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun h ↦ not_lt_of_ge hy.1.le h.2
      exact odometerSlowStepFn_eq_zero_of_not_mem hx hn1 hn2]
    exact intervalIntegral.integral_zero

theorem odometerSlowStepFn_integral_zero {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a)
    {x : ℝ} (hx : x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) :
    ∫ y in (0 : ℝ)..((2 : ℝ) ^ p), odometerSlowStepFn p d a (x, y) = 0 := by
  let L := d * (2 : ℝ) ^ (p - 1)
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun y ↦ odometerSlowStepFn p d a (x, y)) volume u v :=
    intervalIntegrable_of_measurable_bounded
      ((odometerSlowStepFn_measurable p d a).comp (measurable_const.prodMk measurable_id))
      (fun y ↦ abs_odometerSlowStepFn_le p d ha (x, y))
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hi 0 L).trans ((hi L ((2 : ℝ) ^ (p - 1))).trans
        (hi ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L))))
      (hi ((2 : ℝ) ^ (p - 1) + L) ((2 : ℝ) ^ p)),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hi 0 L).trans (hi L ((2 : ℝ) ^ (p - 1)))) (hi ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 L) (hi L ((2 : ℝ) ^ (p - 1)))]
  obtain ⟨p1, p2, p3, p4⟩ := odometerSlowStepFn_piece_integrals hp hd0 hd1 a hx
  rw [p1, p2, p3, p4]; ring

private lemma odometerSlowStepFn_fiber_abs_integral {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a)
    {x : ℝ} (hx : x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) :
    ∫ y in (0 : ℝ)..((2 : ℝ) ^ p), |odometerSlowStepFn p d a (x, y)| =
      2 * a * (d * (2 : ℝ) ^ (p - 1)) := by
  let L := d * (2 : ℝ) ^ (p - 1)
  obtain ⟨ht, _, hL_lt, h1, h2, _, _⟩ := step_param_bounds hp hd0 hd1
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun y ↦ odometerSlowStepFn p d a (x, y)) volume u v :=
    intervalIntegrable_of_measurable_bounded
      ((odometerSlowStepFn_measurable p d a).comp (measurable_const.prodMk measurable_id))
      (fun y ↦ abs_odometerSlowStepFn_le p d ha (x, y))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 ((2 : ℝ) ^ (p - 1))).abs (hi ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ p)).abs
  have hleft : ∫ y in (0 : ℝ)..((2 : ℝ) ^ (p - 1)), |odometerSlowStepFn p d a (x, y)| =
      ∫ y in (0 : ℝ)..((2 : ℝ) ^ (p - 1)), odometerSlowStepFn p d a (x, y) := by
    refine integral_congr_Ioo (pow_pos (by norm_num) _).le fun y hy ↦ abs_of_nonneg ?_
    simp only [odometerSlowStepFn_apply, hx, ↓reduceIte]
    split_ifs with h1' h2'
    · exact ha
    · exact absurd h2'.1 (not_le_of_gt hy.2)
    · exact le_rfl
  have hright : ∫ y in ((2 : ℝ) ^ (p - 1))..((2 : ℝ) ^ p), |odometerSlowStepFn p d a (x, y)| =
      -(∫ y in ((2 : ℝ) ^ (p - 1))..((2 : ℝ) ^ p), odometerSlowStepFn p d a (x, y)) := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr_Ioo (by linarith) fun y hy ↦ ?_
    have hn1 : y ∉ Set.Ico 0 (d * (2 : ℝ) ^ (p - 1)) :=
      fun hm ↦ not_lt_of_ge (by linarith [hy.1]) hm.2
    simp only [odometerSlowStepFn_apply, hx, hn1, ↓reduceIte]
    split_ifs <;> simp only [abs_neg, abs_of_nonneg ha, abs_zero, neg_neg, neg_zero]
  obtain ⟨p1, p2, p3, p4⟩ := odometerSlowStepFn_piece_integrals hp hd0 hd1 a hx
  rw [← hsplit, hleft, hright,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 L) (hi L ((2 : ℝ) ^ (p - 1))),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L)) (hi ((2 : ℝ) ^ (p - 1) + L) ((2 : ℝ) ^ p)),
    p1, p2, p3, p4]
  ring

theorem odometerSlowStepFn_fiberL1SupNorm {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a) :
    fiberL1SupNorm p (odometerSlowStepFn p d a) =
      2 * a * (d * (2 : ℝ) ^ (p - 1)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) :=
    ⟨le_rfl, zpow_pos (by norm_num) _⟩
  have himg : ((fun x : ℝ ↦ ∫ y in (0 : ℝ)..((2 : ℝ) ^ p),
      |odometerSlowStepFn p d a (x, y)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) = {2 * a * (d * (2 : ℝ) ^ (p - 1))} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ odometerSlowStepFn_fiber_abs_integral hp hd0 hd1 ha hx,
      fun h ↦ ⟨0, h0_mem, h ▸ odometerSlowStepFn_fiber_abs_integral hp hd0 hd1 ha h0_mem⟩⟩
  rw [fiberL1SupNorm_def, himg, csSup_singleton]

theorem odometerSlowStepFn_fiberL1SupNorm_eq {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a) :
    fiberL1SupNorm p (odometerSlowStepFn p d a) = a * d * (2 : ℝ) ^ p := by
  rw [odometerSlowStepFn_fiberL1SupNorm hp hd0 hd1 ha]
  obtain ⟨h1, h2⟩ := two_pow_pred_identities hp
  rw [h1, h2]; ring

/-! ### Exact Value Distribution of `A_n(q) = A(f_n, t_n, q)` at `t_n = 2^{p_n - 2}` -/

/-- Level-`p` flow trajectory before wrapping at `2^p`. -/
theorem orbit_step_formula_no_wrap {p : ℕ} {x_p y_p s : ℝ}
    (hx : x_p ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
    (hy : y_p ∈ Set.Ico 0 ((2 : ℝ) ^ p)) (hs : 0 ≤ s) (hno : y_p + s < (2 : ℝ) ^ p) :
    levelRectInv p (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = (x_p, y_p + s) := by
  have hL : 0 < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hfl : ⌊(y_p + s) / (2 : ℝ) ^ p⌋₊ = 0 := by
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [hy.1]) hL.le)]
    exact ⟨by simpa only [Nat.cast_zero] using div_nonneg (by linarith [hy.1]) hL.le,
      by simpa only [Nat.cast_zero, zero_add] using (div_lt_one hL).mpr hno⟩
  have hflow := odometerSpecialFlow_levelRectCoord p (x_n := x_p) (y_n := y_p) (s := s)
  dsimp only at hflow; rw [hfl] at hflow
  simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero] at hflow
  rw [hflow, levelRectInv_levelRectCoord ⟨hx, ⟨by linarith [hy.1], hno⟩⟩]

/-- Level-`p` flow trajectory after one wrap across `2^p`. -/
theorem orbit_step_formula_one_wrap {p : ℕ} {x_p y_p s : ℝ}
    (hx : x_p ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
    (hge : (2 : ℝ) ^ p ≤ y_p + s) (hlt : y_p + s < 2 * (2 : ℝ) ^ p) :
    levelRectInv p (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) =
      ((dyadicOdometer^[2 ^ p]) x_p, y_p + s - (2 : ℝ) ^ p) ∧
    (dyadicOdometer^[2 ^ p]) x_p ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) := by
  have hL : 0 < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hfl : ⌊(y_p + s) / (2 : ℝ) ^ p⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg (by linarith) hL.le)]
    refine ⟨by simpa only [Nat.cast_one] using (one_le_div hL).mpr hge, ?_⟩
    rw [Nat.cast_one, one_add_one_eq_two, div_lt_iff₀ hL]; linarith
  have hxm : (dyadicOdometer^[2 ^ p]) x_p ∈
      odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) :=
    (dyadicOdometer_iterate_two_pow_dyadicInterval p).mapsTo hx
  have hflow := odometerSpecialFlow_levelRectCoord p (x_n := x_p) (y_n := y_p) (s := s)
  dsimp only at hflow; rw [hfl] at hflow
  simp only [Function.iterate_one, Nat.cast_one, one_mul] at hflow
  rw [hflow, levelRectInv_levelRectCoord ⟨hxm, ⟨by linarith, by linarith⟩⟩]
  exact ⟨rfl, hxm⟩

/-- Interval integrability of
`s ↦ odometerSlowStepFn p d a (levelRectInv p (odometerSpecialFlow s q))`. -/
theorem odometerSlowStep_orbit_intervalIntegrable (p : ℕ) (d : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (q : ℝ × ℝ) (u v : ℝ) :
    IntervalIntegrable
      (fun s ↦ odometerSlowStepFn p d a (levelRectInv p (odometerSpecialFlow s q)))
      volume u v :=
  intervalIntegrable_of_measurable_bounded
    ((odometerSlowStepFn_measurable p d a).comp
      ((levelRectInv_measurable p).comp
        (odometerSpecialFlow_measurable.comp (measurable_id.prodMk measurable_const))))
    (fun _s ↦ abs_odometerSlowStepFn_le p d ha _) u v

theorem abs_odometerSlowStep_birkhoffAverage_le {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 < a)
    {q : ℝ × ℝ} (hq : q ∈ odometerPhaseFullDomain) :
    let t := (2 : ℝ) ^ (p - 2)
    let f_n := fun z ↦ odometerSlowStepFn p d a (levelRectInv p z)
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f_n t q| ≤ 2 * a * d := by
  intro t f_n
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, h3, h4⟩ := step_param_bounds hp hd0 hd1
  let L := d * (2 : ℝ) ^ (p - 1)
  have hrect_mem : levelRectInv p q ∈ odometerRectFullDomain p := by
    obtain ⟨z, hz, rfl⟩ := (levelRectCoord_bijOn p).surjOn hq
    rwa [levelRectInv_levelRectCoord hz]
  obtain ⟨hx, hy⟩ := hrect_mem
  have hq_eq : levelRectCoord p (levelRectInv p q) = q := levelRectCoord_levelRectInv hq
  set x_p := (levelRectInv p q).1
  set y_p := (levelRectInv p q).2
  have hfn_eq : ∀ s : ℝ, f_n (odometerSpecialFlow s q) =
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) := fun s ↦ by rw [hq_eq]
  let hint_fn :=
    odometerSlowStep_orbit_intervalIntegrable p d ha.le (levelRectCoord p (x_p, y_p))
  have horb_le : |∫ s in (0 : ℝ)..t,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))| ≤ a * L := by
    by_cases hwrap : y_p + t ≤ (2 : ℝ) ^ p
    · have hcongr : ∫ s in (0 : ℝ)..t,
          f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) =
          ∫ u in y_p..(y_p + t), odometerSlowStepFn p d a (x_p, u) := by
        have h1' : ∫ s in (0 : ℝ)..t,
            f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) =
            ∫ s in (0 : ℝ)..t, odometerSlowStepFn p d a (x_p, s + y_p) := by
          refine integral_congr_Ioo ht.le fun s hs ↦ ?_
          dsimp [f_n]
          rw [orbit_step_formula_no_wrap hx hy hs.1.le (by linarith [hs.2]), add_comm]
        rw [h1', intervalIntegral.integral_comp_add_right
          (fun u ↦ odometerSlowStepFn p d a (x_p, u)) y_p]
        simp [add_comm]
      rw [hcongr]
      have hint_u : ∀ u v : ℝ,
          IntervalIntegrable (fun w ↦ |odometerSlowStepFn p d a (x_p, w)|) volume u v :=
        fun u v ↦ (intervalIntegrable_of_measurable_bounded
          ((odometerSlowStepFn_measurable p d a).comp (measurable_const.prodMk measurable_id))
          (fun w ↦ abs_odometerSlowStepFn_le p d ha.le (x_p, w)) u v).abs
      by_cases hlow : y_p < L
      · let g₁ : ℝ → ℝ := fun u ↦ if u < L then a else 0
        have hi_g1 : ∀ u v : ℝ, IntervalIntegrable g₁ volume u v :=
          intervalIntegrable_of_measurable_bounded (C := a)
            (Measurable.ite measurableSet_Iio measurable_const measurable_const)
            (fun u ↦ by
              change |if u < L then a else 0| ≤ a
              split_ifs <;> simp only [abs_of_nonneg ha.le, abs_zero] <;> linarith)
        calc |∫ u in y_p..(y_p + t), odometerSlowStepFn p d a (x_p, u)|
            ≤ ∫ u in y_p..(y_p + t), |odometerSlowStepFn p d a (x_p, u)| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith : y_p ≤ y_p + t)
          _ ≤ ∫ u in y_p..(y_p + t), g₁ u := by
              refine intervalIntegral.integral_mono_on (by linarith : y_p ≤ y_p + t)
                (hint_u _ _) (hi_g1 _ _) fun u hu ↦ ?_
              have hn2 : u ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
                fun hm ↦ not_lt_of_ge hm.1 (by linarith [hu.2, hwrap])
              dsimp [g₁]; split_ifs with huL
              · exact abs_odometerSlowStepFn_le p d ha.le _
              · rw [odometerSlowStepFn_eq_zero_of_not_mem hx.2 (fun hm ↦ huL hm.2) hn2, abs_zero]
          _ = (∫ u in y_p..L, g₁ u) + (∫ u in L..(y_p + t), g₁ u) :=
              (intervalIntegral.integral_add_adjacent_intervals (hi_g1 y_p L)
                (hi_g1 L (y_p + t))).symm
          _ = a * (L - y_p) + 0 := by
              congr 1
              · rw [integral_congr_Ioo hlow.le (f₂ := fun _ ↦ a)
                  (fun u hu ↦ by change (if u < L then a else 0) = a; simp [hu.2])]; simp [mul_comm]
              · rw [integral_congr_Ioo (by dsimp [L, t]; linarith [hy.1, hL_lt])
                  (f₂ := fun _ ↦ 0)
                  (fun u hu ↦ by change (if u < L then a else 0) = 0; simp [not_lt_of_ge hu.1.le])]
                exact intervalIntegral.integral_zero
          _ ≤ a * L := by nlinarith [hy.1]
      · push Not at hlow
        by_cases hzero : y_p + t ≤ (2 : ℝ) ^ (p - 1) ∨ (2 : ℝ) ^ (p - 1) + L ≤ y_p
        · have h0 : ∫ u in y_p..(y_p + t), odometerSlowStepFn p d a (x_p, u) = 0 := by
            rw [integral_congr_Ioo (by linarith : y_p ≤ y_p + t) (f₂ := fun _ ↦ 0)
              (fun u hu ↦ by
                have hn1 : u ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith [hu.1]) hm.2
                have hn2 : u ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) := by
                  intro hm; rcases hzero with hle1 | hge2 <;> linarith [hu.1, hu.2, hm.1, hm.2]
                exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2)]
            exact intervalIntegral.integral_zero
          rw [h0, abs_zero]; exact mul_nonneg ha.le hL_pos.le
        · push Not at hzero
          rcases hzero with ⟨hyt1, hyt2⟩
          let b₁ := max y_p ((2 : ℝ) ^ (p - 1))
          let b₂ := min (y_p + t) ((2 : ℝ) ^ (p - 1) + L)
          let g₂ : ℝ → ℝ := fun u ↦
            if u ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) then a else 0
          have hi_ind : ∀ u v : ℝ, IntervalIntegrable g₂ volume u v :=
            intervalIntegrable_of_measurable_bounded (C := a)
              (Measurable.ite measurableSet_Ico measurable_const measurable_const)
              (fun u ↦ by
                change |if u ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L)
                  then a else 0| ≤ a
                split_ifs <;> simp only [abs_of_nonneg ha.le, abs_zero] <;> linarith)
          have hb1_le_b2 : b₁ ≤ b₂ :=
            le_min (max_le (by linarith) hyt1.le) (max_le hyt2.le (by linarith))
          calc |∫ u in y_p..(y_p + t), odometerSlowStepFn p d a (x_p, u)|
              ≤ ∫ u in y_p..(y_p + t), |odometerSlowStepFn p d a (x_p, u)| :=
                intervalIntegral.abs_integral_le_integral_abs (by linarith : y_p ≤ y_p + t)
            _ ≤ ∫ u in y_p..(y_p + t), g₂ u := by
                refine intervalIntegral.integral_mono_on (by linarith : y_p ≤ y_p + t)
                  (hint_u _ _) (hi_ind _ _) fun u hu ↦ ?_
                have hn1 : u ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith [hu.1]) hm.2
                dsimp [g₂]; split_ifs with hm2
                · exact abs_odometerSlowStepFn_le p d ha.le _
                · rw [odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hm2, abs_zero]
            _ = (∫ u in y_p..b₁, g₂ u) + (∫ u in b₁..b₂, g₂ u) +
                (∫ u in b₂..(y_p + t), g₂ u) := by
                rw [intervalIntegral.integral_add_adjacent_intervals (hi_ind y_p b₁) (hi_ind b₁ b₂),
                  intervalIntegral.integral_add_adjacent_intervals
                    ((hi_ind y_p b₁).trans (hi_ind b₁ b₂)) (hi_ind b₂ (y_p + t))]
            _ ≤ 0 + a * (b₂ - b₁) + 0 := by
                gcongr
                · by_cases hyb : (2 : ℝ) ^ (p - 1) ≤ y_p
                  · dsimp [b₁]; rw [max_eq_left hyb]
                    exact le_of_eq (intervalIntegral.integral_same (μ := volume))
                  · push Not at hyb
                    dsimp [b₁]; rw [max_eq_right hyb.le, integral_congr_Ioo hyb.le (f₂ := fun _ ↦ 0)
                      (fun u hu ↦ by
                        have hn : u ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
                          fun hm ↦ not_lt_of_ge hm.1 hu.2
                        change (if u ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L)
                          then a else 0) = 0
                        simp [hn])]
                    exact le_of_eq (intervalIntegral.integral_zero (μ := volume))
                · calc ∫ u in b₁..b₂, g₂ u
                      ≤ ∫ _ in b₁..b₂, a :=
                        intervalIntegral.integral_mono_on hb1_le_b2 (hi_ind b₁ b₂)
                          intervalIntegrable_const
                          (fun u _ ↦ by dsimp [g₂]; split_ifs <;> linarith)
                    _ = a * (b₂ - b₁) := by simp [mul_comm]
                · by_cases hyb : y_p + t ≤ (2 : ℝ) ^ (p - 1) + L
                  · dsimp [b₂]; rw [min_eq_left hyb]
                    exact le_of_eq (intervalIntegral.integral_same (μ := volume))
                  · push Not at hyb
                    dsimp [b₂]; rw [min_eq_right hyb.le, integral_congr_Ioo hyb.le (f₂ := fun _ ↦ 0)
                      (fun u hu ↦ by
                        have hn : u ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
                          fun hm ↦ not_lt_of_ge hu.1.le hm.2
                        change (if u ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L)
                          then a else 0) = 0
                        simp [hn])]
                    exact le_of_eq (intervalIntegral.integral_zero (μ := volume))
            _ ≤ a * L := by
                have hb_diff : b₂ - b₁ ≤ L := by
                  have : (2 : ℝ) ^ (p - 1) ≤ b₁ := le_max_right _ _
                  have : b₂ ≤ (2 : ℝ) ^ (p - 1) + L := min_le_right _ _
                  linarith
                nlinarith
    · push Not at hwrap
      let s₁ := (2 : ℝ) ^ p - y_p
      have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith [hy.2]
      have hs₁_lt : s₁ < t := by dsimp [s₁]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 s₁) (hint_fn s₁ t)]
      have hpart1 : ∫ s in (0 : ℝ)..s₁,
          f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
        rw [integral_congr_Ioo hs₁_pos.le (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
        · simp
        · dsimp [f_n]
          rw [orbit_step_formula_no_wrap hx hy hs.1.le (by dsimp [s₁] at hs; linarith [hs.2])]
          have hy_big : (2 : ℝ) ^ (p - 1) + L < y_p + s := by dsimp [s₁] at hs; linarith [hs.1]
          have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith) hm.2
          have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
            fun hm ↦ not_lt_of_ge hy_big.le hm.2
          exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
      have hpart2 : |∫ s in s₁..t,
          f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))| ≤ a * L := by
        let s₂ := min t (s₁ + L)
        have hs₁_le_s₂ : s₁ ≤ s₂ := le_min hs₁_lt.le (by linarith)
        have hs₂_le_t : s₂ ≤ t := min_le_left _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn s₁ s₂) (hint_fn s₂ t)]
        have h2b : ∫ s in s₂..t,
            f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
          rw [integral_congr_Ioo hs₂_le_t (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
          · simp
          · have hge : (2 : ℝ) ^ p ≤ y_p + s := by dsimp [s₁, s₂] at hs; linarith [hs.1]
            have hlt : y_p + s < 2 * (2 : ℝ) ^ p := by linarith [hy.2, hs.2]
            obtain ⟨horb, hxm⟩ := orbit_step_formula_one_wrap hx hge hlt
            dsimp [f_n]; rw [horb]
            have hu_gt : L ≤ y_p + s - (2 : ℝ) ^ p := by
              by_cases hmin : s₁ + L ≤ t
              · have : s₁ + L ≤ s₂ := le_min hmin le_rfl
                dsimp [s₁] at this; linarith [hs.1]
              · push Not at hmin
                exfalso
                have hs2_eq : s₂ = t := min_eq_left hmin.le
                have hs1' := hs.1; rw [hs2_eq] at hs1'
                exact absurd hs1' (not_lt_of_ge hs.2.le)
            have hu_lt : y_p + s - (2 : ℝ) ^ p < (2 : ℝ) ^ (p - 1) := by linarith [hy.2, hs.2]
            have hn1 : y_p + s - (2 : ℝ) ^ p ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge hu_gt hm.2
            have hn2 : y_p + s - (2 : ℝ) ^ p ∉
                Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
              fun hm ↦ not_lt_of_ge hm.1 hu_lt
            exact odometerSlowStepFn_eq_zero_of_not_mem hxm.2 hn1 hn2
        rw [h2b, add_zero]
        calc |∫ s in s₁..s₂, f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))|
            ≤ ∫ s in s₁..s₂, |f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))| :=
              intervalIntegral.abs_integral_le_integral_abs hs₁_le_s₂
          _ ≤ ∫ _ in s₁..s₂, a :=
              intervalIntegral.integral_mono_on hs₁_le_s₂ (hint_fn s₁ s₂).abs
                intervalIntegrable_const
                (fun s _ ↦ abs_odometerSlowStepFn_le p d ha.le _)
          _ = a * (s₂ - s₁) := by simp [mul_comm]
          _ ≤ a * L := by
              have : s₂ ≤ s₁ + L := min_le_right _ _
              nlinarith
      rw [hpart1, zero_add]; exact hpart2
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  simp_rw [hfn_eq]
  calc |∫ s in (0 : ℝ)..t, f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))| / t
      ≤ (a * L) / t := div_le_div_of_nonneg_right horb_le ht.le
    _ = 2 * a * d := by
        dsimp [L, t]; rw [h1]; field_simp

theorem odometerSlowStep_birkhoffAverage_eq_pos_max {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 < a)
    {q : ℝ × ℝ}
    (hq : q ∈ levelRectCoord p '' (odometerRectFullDomain p ∩
      (Set.univ ×ˢ Set.Ico ((2 : ℝ) ^ p - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1)))
        ((2 : ℝ) ^ p)))) :
    let t := (2 : ℝ) ^ (p - 2)
    let f_n := fun z ↦ odometerSlowStepFn p d a (levelRectInv p z)
    MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f_n t q = 2 * a * d := by
  intro t f_n
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, h3, h4⟩ := step_param_bounds hp hd0 hd1
  let L := d * (2 : ℝ) ^ (p - 1)
  rcases hq with ⟨⟨x_p, y_p⟩, ⟨hrect, _, hy_ico⟩, rfl⟩
  rcases hrect with ⟨hx, hy⟩
  let s₁ := (2 : ℝ) ^ p - y_p
  let s₂ := s₁ + L
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith [hy_ico.2]
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₂]; linarith
  have hs₂_le_t : s₂ ≤ t := by dsimp [s₂, s₁, L, t]; linarith [hy_ico.1]
  let hint_fn :=
    odometerSlowStep_orbit_intervalIntegrable p d ha.le (levelRectCoord p (x_p, y_p))
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, ← intervalIntegral.integral_add_adjacent_intervals
      ((hint_fn 0 s₁).trans (hint_fn s₁ s₂)) (hint_fn s₂ t),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 s₁) (hint_fn s₁ s₂)]
  have p1 : ∫ s in (0 : ℝ)..s₁,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
    rw [integral_congr_Ioo hs₁_pos.le (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
    · simp
    · dsimp [f_n]
      rw [orbit_step_formula_no_wrap hx hy hs.1.le (by dsimp [s₁] at hs; linarith [hs.2])]
      have hy_big : (2 : ℝ) ^ (p - 1) + L < y_p + s := by
        dsimp [s₁, L, t] at hs ⊢; linarith [hs.1, hy_ico.1]
      have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith) hm.2
      have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun hm ↦ not_lt_of_ge hy_big.le hm.2
      exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
  have p2 : ∫ s in s₁..s₂,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = a * L := by
    rw [integral_congr_Ioo hs₁_lt_s₂.le (f₂ := fun _ ↦ a) fun s hs ↦ ?_]
    · simp [s₂, mul_comm]
    · have hge : (2 : ℝ) ^ p ≤ y_p + s := by dsimp [s₁] at hs; linarith [hs.1]
      have hlt : y_p + s < 2 * (2 : ℝ) ^ p := by
        dsimp [s₂, s₁, L] at hs; linarith [hs.2, hy_ico.2]
      obtain ⟨horb, hxm⟩ := orbit_step_formula_one_wrap hx hge hlt
      dsimp [f_n]; rw [horb]
      have hm1 : y_p + s - (2 : ℝ) ^ p ∈ Set.Ico 0 L := by
        dsimp [s₂, s₁, L] at hs ⊢; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [odometerSlowStepFn_apply, hxm.2, ↓reduceIte]
      split_ifs with h1'
      · rfl
      · exact absurd hm1 h1'
  have p3 : ∫ s in s₂..t,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
    rw [integral_congr_Ioo hs₂_le_t (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
    · simp
    · have hge : (2 : ℝ) ^ p ≤ y_p + s := by dsimp [s₂, s₁] at hs; linarith [hs.1]
      have hlt : y_p + s < 2 * (2 : ℝ) ^ p := by linarith [hy_ico.2, hs.2]
      obtain ⟨horb, hxm⟩ := orbit_step_formula_one_wrap hx hge hlt
      dsimp [f_n]; rw [horb]
      have hu_ge : L < y_p + s - (2 : ℝ) ^ p := by dsimp [s₂, s₁] at hs; linarith [hs.1]
      have hu_lt : y_p + s - (2 : ℝ) ^ p < (2 : ℝ) ^ (p - 1) := by linarith [hy_ico.2, hs.2]
      have hn1 : y_p + s - (2 : ℝ) ^ p ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge hu_ge.le hm.2
      have hn2 : y_p + s - (2 : ℝ) ^ p ∉
          Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun hm ↦ not_lt_of_ge hm.1 hu_lt
      exact odometerSlowStepFn_eq_zero_of_not_mem hxm.2 hn1 hn2
  rw [p1, p2, p3]
  dsimp [L, t]; rw [h1]; field_simp; ring

theorem odometerSlowStep_birkhoffAverage_eq_neg_min {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 < a)
    {q : ℝ × ℝ}
    (hq : q ∈ levelRectCoord p '' (odometerRectFullDomain p ∩
      (Set.univ ×ˢ Set.Ico ((2 : ℝ) ^ (p - 1) - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1)))
        ((2 : ℝ) ^ (p - 1))))) :
    let t := (2 : ℝ) ^ (p - 2)
    let f_n := fun z ↦ odometerSlowStepFn p d a (levelRectInv p z)
    MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f_n t q = -(2 * a * d) := by
  intro t f_n
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, h3, h4⟩ := step_param_bounds hp hd0 hd1
  let L := d * (2 : ℝ) ^ (p - 1)
  rcases hq with ⟨⟨x_p, y_p⟩, ⟨hrect, _, hy_ico⟩, rfl⟩
  rcases hrect with ⟨hx, hy⟩
  dsimp only at hx hy hy_ico
  let s₁ := (2 : ℝ) ^ (p - 1) - y_p
  let s₂ := s₁ + L
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith [hy_ico.2]
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₂]; linarith
  have hs₂_le_t : s₂ ≤ t := by dsimp [s₂, s₁, L, t]; linarith [hy_ico.1]
  let hint_fn :=
    odometerSlowStep_orbit_intervalIntegrable p d ha.le (levelRectCoord p (x_p, y_p))
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, ← intervalIntegral.integral_add_adjacent_intervals
      ((hint_fn 0 s₁).trans (hint_fn s₁ s₂)) (hint_fn s₂ t),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 s₁) (hint_fn s₁ s₂)]
  have p1 : ∫ s in (0 : ℝ)..s₁,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
    rw [integral_congr_Ioo hs₁_pos.le (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
    · simp
    · dsimp [f_n]
      rw [orbit_step_formula_no_wrap hx hy hs.1.le (by dsimp [s₁] at hs; linarith [hs.2])]
      have hy_gt : L < y_p + s := by dsimp [s₁, L, t] at hs ⊢; linarith [hs.1, hy_ico.1]
      have hy_lt : y_p + s < (2 : ℝ) ^ (p - 1) := by dsimp [s₁] at hs; linarith [hs.2]
      have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge hy_gt.le hm.2
      have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun hm ↦ not_lt_of_ge hm.1 hy_lt
      exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
  have p2 : ∫ s in s₁..s₂,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = -(a * L) := by
    rw [integral_congr_Ioo hs₁_lt_s₂.le (f₂ := fun _ ↦ -a) fun s hs ↦ ?_]
    · simp [s₂, mul_comm]
    · dsimp [f_n]
      rw [orbit_step_formula_no_wrap hx hy (by linarith [hs.1])
        (by dsimp [s₂, s₁, L] at hs; linarith [hs.2])]
      have hm2 : y_p + s ∈ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) := by
        dsimp [s₂, s₁, L] at hs ⊢; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith [hm2.1]) hm.2
      simp only [odometerSlowStepFn_apply, hx.2, ↓reduceIte]
      split_ifs with h1'
      · exact absurd h1' hn1
      · rfl
  have p3 : ∫ s in s₂..t,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
    rw [integral_congr_Ioo hs₂_le_t (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
    · simp
    · dsimp [f_n]
      rw [orbit_step_formula_no_wrap hx hy (by linarith [hs.1]) (by linarith [hy_ico.2, hs.2])]
      have hy_gt : (2 : ℝ) ^ (p - 1) + L < y_p + s := by dsimp [s₂, s₁] at hs; linarith [hs.1]
      have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith) hm.2
      have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
        fun hm ↦ not_lt_of_ge hy_gt.le hm.2
      exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
  rw [p1, p2, p3]
  dsimp [L, t]; rw [h1]; field_simp; ring

theorem odometerSlowStep_birkhoffAverage_eq_zero {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (a : ℝ)
    {q : ℝ × ℝ}
    (hq : q ∈ levelRectCoord p '' (odometerRectFullDomain p ∩
      (Set.univ ×ˢ (Set.Icc (d * (2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 2)) ∪
        Set.Icc ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1)) (3 * (2 : ℝ) ^ (p - 2)))))) :
    let t := (2 : ℝ) ^ (p - 2)
    let f_n := fun z ↦ odometerSlowStepFn p d a (levelRectInv p z)
    MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f_n t q = 0 := by
  intro t f_n
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, h3, h4⟩ := step_param_bounds hp hd0 hd1
  let L := d * (2 : ℝ) ^ (p - 1)
  rcases hq with ⟨⟨x_p, y_p⟩, ⟨hrect, _, hy_mem⟩, rfl⟩
  rcases hrect with ⟨hx, hy⟩
  dsimp only at hx hy hy_mem
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def, smul_eq_mul]
  have hint0 : ∫ s in (0 : ℝ)..t,
      f_n (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) = 0 := by
    rw [integral_congr_Ioo ht.le (f₂ := fun _ ↦ 0) fun s hs ↦ ?_]
    · simp
    · dsimp [f_n]
      rcases hy_mem with hy1 | hy2
      · rw [orbit_step_formula_no_wrap hx hy hs.1.le (by linarith [hy1.2, hs.2])]
        have hn1 : y_p + s ∉ Set.Ico 0 L :=
          fun hm ↦ not_lt_of_ge (by linarith [hy1.1, hs.1]) hm.2
        have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
          fun hm ↦ not_lt_of_ge hm.1 (by linarith [hy1.2, hs.2])
        exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
      · rw [orbit_step_formula_no_wrap hx hy hs.1.le (by linarith [hy2.2, hs.2])]
        have hy_gt : (2 : ℝ) ^ (p - 1) + L < y_p + s := by linarith [hy2.1, hs.1]
        have hn1 : y_p + s ∉ Set.Ico 0 L := fun hm ↦ not_lt_of_ge (by linarith) hm.2
        have hn2 : y_p + s ∉ Set.Ico ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1) + L) :=
          fun hm ↦ not_lt_of_ge hy_gt.le hm.2
        exact odometerSlowStepFn_eq_zero_of_not_mem hx.2 hn1 hn2
  rw [hint0, mul_zero]

/-! ### Exact Phase-Space Measures of the Value-Distribution Regions -/

private lemma odometerRectFullDomain_compl_measure_zero (p : ℕ) :
    ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))).prod
      (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ p)))) ((odometerRectFullDomain p)ᶜ) = 0 := by
  let μ_x := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
  let μ_y := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ p))
  have hsub : (odometerRectFullDomain p)ᶜ ⊆
      ((odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))ᶜ ×ˢ Set.univ) ∪
      (Set.univ ×ˢ (Set.Ico 0 ((2 : ℝ) ^ p))ᶜ) := by
    rintro ⟨x, y⟩ hnot
    by_cases hx_in : x ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))
    · right; exact ⟨Set.mem_univ x, fun hy_in ↦ hnot ⟨hx_in, hy_in⟩⟩
    · left; exact ⟨hx_in, Set.mem_univ y⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_apply_symm
      (((measurableSet_odometerFullDomain.inter measurableSet_Ico).compl).prod MeasurableSet.univ)]
    have h0 : ∀ y : ℝ, μ_x ((fun x : ℝ ↦ (x, y)) ⁻¹'
        ((odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))ᶜ ×ˢ Set.univ)) = 0 := by
      intro y
      have hpre : ((fun x : ℝ ↦ (x, y)) ⁻¹'
          ((odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))ᶜ ×ˢ Set.univ)) =
          (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))ᶜ := by
        ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      rw [hpre]; dsimp [μ_x]
      rw [Measure.restrict_apply
        (measurableSet_odometerFullDomain.inter measurableSet_Ico).compl]
      have hsub2 : (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))ᶜ ∩
          Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) ⊆ dyadicRationals := by
        intro x ⟨hx_c, hx_ico⟩
        by_contra hx_not
        exact hx_c ⟨⟨⟨hx_ico.1, lt_of_lt_of_le hx_ico.2
          (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩, hx_not⟩, hx_ico⟩
      exact measure_mono_null hsub2 volume_dyadicRationals
    rw [lintegral_congr h0, lintegral_zero]
  · rw [Measure.prod_apply (MeasurableSet.univ.prod measurableSet_Ico.compl)]
    have h0' : ∀ x : ℝ, μ_y (Prod.mk x ⁻¹'
        (Set.univ ×ˢ (Set.Ico 0 ((2 : ℝ) ^ p))ᶜ)) = 0 := by
      intro x
      have hpre : Prod.mk x ⁻¹'
          (Set.univ ×ˢ (Set.Ico 0 ((2 : ℝ) ^ p))ᶜ) = (Set.Ico 0 ((2 : ℝ) ^ p))ᶜ := by
        ext y; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      rw [hpre]; dsimp [μ_y]
      rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
    rw [lintegral_congr h0', lintegral_zero]

/-- Measurability and phase-space measure of a vertical strip image under `levelRectCoord p`. -/
theorem measure_levelRectCoord_image_strip (p : ℕ) {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Set.Ico 0 ((2 : ℝ) ^ p)) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let U := odometerRectFullDomain p ∩ (Set.univ ×ˢ B)
    MeasurableSet (levelRectCoord p '' U) ∧
      μ_M (levelRectCoord p '' U) = ENNReal.ofReal ((2 : ℝ) ^ (-(p : ℤ))) * volume B := by
  intro μ_M U
  have hU_meas : MeasurableSet U :=
    ((measurableSet_odometerFullDomain.inter measurableSet_Ico).prod measurableSet_Ico).inter
      (MeasurableSet.univ.prod hB_meas)
  have himg_eq : levelRectCoord p '' U = levelRectInv p ⁻¹' U ∩ odometerPhaseFullDomain := by
    ext q
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, (levelRectCoord_bijOn p).mapsTo hz.1⟩
      rwa [levelRectInv_levelRectCoord hz.1]
    · rintro ⟨hinv, hph⟩
      exact ⟨levelRectInv p q, hinv, levelRectCoord_levelRectInv hph⟩
  have himg_meas : MeasurableSet (levelRectCoord p '' U) := by
    rw [himg_eq]
    exact (levelRectInv_measurable p hU_meas).inter
      (measurableSet_odometerFullDomain.prod measurableSet_Ico)
  refine ⟨himg_meas, ?_⟩
  let μ_x := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
  let μ_y := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ p))
  have hmp := levelRectCoord_measurePreserving p
  have hpre_eq : levelRectCoord p ⁻¹' (levelRectCoord p '' U) ∩ odometerRectFullDomain p = U := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    refine ⟨?_, fun hz ↦ ⟨⟨z, hz, rfl⟩, hz.1⟩⟩
    rintro ⟨⟨w, hw, hweq⟩, hz_full⟩
    have := (levelRectCoord_bijOn p).injOn hw.1 hz_full hweq
    rwa [← this]
  have hnull_compl : (μ_x.prod μ_y) ((odometerRectFullDomain p)ᶜ) = 0 :=
    odometerRectFullDomain_compl_measure_zero p
  have h1 : μ_M (levelRectCoord p '' U) =
      (μ_x.prod μ_y) (levelRectCoord p ⁻¹' (levelRectCoord p '' U)) :=
    (hmp.measure_preimage himg_meas.nullMeasurableSet).symm
  have h2 : (μ_x.prod μ_y) (levelRectCoord p ⁻¹' (levelRectCoord p '' U)) = (μ_x.prod μ_y) U := by
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    have hsub : {z | (z ∈ levelRectCoord p ⁻¹' (levelRectCoord p '' U)) ↔ (z ∈ U)}ᶜ ⊆
        (odometerRectFullDomain p)ᶜ := by
      intro z hz hz_full
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hz
      exact hz ⟨fun hpre ↦ (hpre_eq ▸ ⟨hpre, hz_full⟩ : z ∈ U), fun hU ↦ ⟨z, hU, rfl⟩⟩
    exact measure_mono_null hsub hnull_compl
  have hU_prod : U = (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) ×ˢ B := by
    ext ⟨x, y⟩; simp only [U, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and]
    exact ⟨fun ⟨⟨hx, _⟩, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hB_sub hy⟩, hy⟩⟩
  rw [h1, h2, hU_prod, Measure.prod_prod]
  have hx_val : μ_x (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(p : ℤ))) := by
    have hfull : μ_x (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) =
        μ_x (Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) := by
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      have hsub : {x | (x ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ)))) ↔
          (x ∈ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))}ᶜ ⊆ dyadicRationals := by
        intro x hx; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff] at hx
        by_contra hnot
        refine hx ⟨fun h ↦ h.2, fun hico ↦ ⟨⟨⟨hico.1, lt_of_lt_of_le hico.2
          (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩, hnot⟩, hico⟩⟩
      refine measure_mono_null hsub ?_
      dsimp [μ_x]; rw [Measure.restrict_apply measurableSet_dyadicRationals]
      exact measure_mono_null Set.inter_subset_left volume_dyadicRationals
    rw [hfull]; dsimp [μ_x]
    rw [Measure.restrict_apply measurableSet_Ico, Set.inter_self, Real.volume_Ico, sub_zero]
  rw [hx_val, Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub]

theorem odometerSlowStep_integral_eq_zero {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    ∫ q, odometerSlowStepFn p d a (levelRectInv p q) ∂μ_M = 0 := by
  intro μ_M
  let μ_x := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
  let μ_y := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ p))
  let fn := fun q ↦ odometerSlowStepFn p d a (levelRectInv p q)
  have hfn_meas : Measurable fn :=
    (odometerSlowStepFn_measurable p d a).comp (levelRectInv_measurable p)
  have hpull : (fun z : ℝ × ℝ ↦ fn (levelRectCoord p z)) =ᵐ[μ_x.prod μ_y]
      odometerSlowStepFn p d a := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null
      (fun z hz ↦ show z ∈ (odometerRectFullDomain p)ᶜ from
        fun hmem ↦ hz (by dsimp only [fn]; rw [levelRectInv_levelRectCoord hmem]))
      (odometerRectFullDomain_compl_measure_zero p)
  have : IsFiniteMeasure μ_x := ⟨by
    dsimp [μ_x]; rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_y := ⟨by
    dsimp [μ_y]; rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hint_step : Integrable (odometerSlowStepFn p d a) (μ_x.prod μ_y) :=
    Integrable.of_bound (odometerSlowStepFn_measurable p d a).aestronglyMeasurable a
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_odometerSlowStepFn_le p d ha z)
  have hmp := levelRectCoord_measurePreserving p
  have hid : ∫ q, fn q ∂μ_M = ∫ z, fn (levelRectCoord p z) ∂(μ_x.prod μ_y) := by
    dsimp only [μ_M]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hfn_meas.aestronglyMeasurable)]
  rw [hid, integral_congr_ae hpull, integral_prod _ hint_step]
  refine integral_eq_zero_of_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  dsimp [μ_y]
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (pow_pos (by norm_num) p).le]
  exact odometerSlowStepFn_integral_zero hp hd0 hd1 ha hx

private lemma two_pow_neg_mul (p : ℕ) : (2 : ℝ) ^ (-(p : ℤ)) * (2 : ℝ) ^ p = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

theorem odometerSlowStep_posMaxRegion_measure {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let B := Set.Ico ((2 : ℝ) ^ p - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1))) ((2 : ℝ) ^ p)
    μ_M (levelRectCoord p '' (odometerRectFullDomain p ∩ (Set.univ ×ˢ B))) =
      ENNReal.ofReal (1 / 4 - d / 2) := by
  intro μ_M B
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, _, _⟩ := step_param_bounds hp hd0 hd1
  have hB_sub : B ⊆ Set.Ico 0 ((2 : ℝ) ^ p) := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  rw [(measure_levelRectCoord_image_strip p measurableSet_Ico hB_sub).2, Real.volume_Ico,
    ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
  congr 1
  have hlen : (2 : ℝ) ^ p - ((2 : ℝ) ^ p - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1))) =
      (1 / 4 - d / 2) * (2 : ℝ) ^ p := by rw [h1, h2]; ring
  rw [hlen, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(p : ℤ))), mul_assoc, two_pow_neg_mul, mul_one]

theorem odometerSlowStep_negMinRegion_measure {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let B := Set.Ico ((2 : ℝ) ^ (p - 1) - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1)))
      ((2 : ℝ) ^ (p - 1))
    μ_M (levelRectCoord p '' (odometerRectFullDomain p ∩ (Set.univ ×ˢ B))) =
      ENNReal.ofReal (1 / 4 - d / 2) := by
  intro μ_M B
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, _, _⟩ := step_param_bounds hp hd0 hd1
  have hB_sub : B ⊆ Set.Ico 0 ((2 : ℝ) ^ p) := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [(measure_levelRectCoord_image_strip p measurableSet_Ico hB_sub).2, Real.volume_Ico,
    ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
  congr 1
  have hlen : (2 : ℝ) ^ (p - 1) -
      ((2 : ℝ) ^ (p - 1) - ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1))) =
      (1 / 4 - d / 2) * (2 : ℝ) ^ p := by rw [h1, h2]; ring
  rw [hlen, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(p : ℤ))), mul_assoc, two_pow_neg_mul, mul_one]

theorem odometerSlowStep_zeroRegion_measure {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let B := Set.Icc (d * (2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 2)) ∪
      Set.Icc ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1)) (3 * (2 : ℝ) ^ (p - 2))
    μ_M (levelRectCoord p '' (odometerRectFullDomain p ∩ (Set.univ ×ˢ B))) =
      ENNReal.ofReal (1 / 2 - d) := by
  intro μ_M B
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, _, _⟩ := step_param_bounds hp hd0 hd1
  have hB_sub : B ⊆ Set.Ico 0 ((2 : ℝ) ^ p) := by
    rintro y (hy1 | hy2)
    · exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
    · exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
  have hdisj : Disjoint (Set.Icc (d * (2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 2)))
      (Set.Icc ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1)) (3 * (2 : ℝ) ^ (p - 2))) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1]
  rw [(measure_levelRectCoord_image_strip p (measurableSet_Icc.union measurableSet_Icc) hB_sub).2,
    measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
  congr 1
  have hlen : ((2 : ℝ) ^ (p - 2) - d * (2 : ℝ) ^ (p - 1)) +
      (3 * (2 : ℝ) ^ (p - 2) - ((2 : ℝ) ^ (p - 1) + d * (2 : ℝ) ^ (p - 1))) =
      (1 / 2 - d) * (2 : ℝ) ^ p := by rw [h1, h2]; ring
  rw [hlen, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(p : ℤ))), mul_assoc, two_pow_neg_mul, mul_one]

end Papers.arxiv_2601_21404
