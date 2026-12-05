module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03229.Contraction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gauss–Kuzmin Theorem and Convergence Rate for Continued $A_2$-Fractions

Formalization of the Main Theorem (Eq. (14) / `mr`), the asymptotic remark, Corollary 15,
and the Abstract limit $\lim_{n \to \infty} \lambda(E_n(x)) = \frac{1}{2} \ln^{-1}(10/9)
\ln \frac{5(x+1)}{3(x+2)}$ of Pratsiovytyi, Makarchuk, and Ratushniak (`arXiv:2606.03229v1`).

## Main declarations

- `a2LowerRate`, `a2UpperRate`: the error sequences $r_n$ and $d_n$ in Eq. (14).
- `a2DistFunc_sub_limit_bounds`: **Main Theorem (Eq. (14) / `mr`)**,
  $-\ln\frac{10}{9} |r_{\lfloor\sqrt{n}\rfloor}| \le f_n(x) - f(x) \le
  \ln\frac{10}{9} |d_{\lfloor\sqrt{n}\rfloor}|$ for all $n \ge 2$ and $x \in I$.
- `remark_constants_bounds`: quantitative bounds $\left(\frac{9+\sqrt{17}}{8}\right)^{-1} < 0.66$,
  $1 - \frac{15}{4}\ln\frac{10}{9} < 0.66$, and $\ln\frac{10}{9} \in [2/19, 1/9]$.
- `exists_a2DistFunc_exponential_rate`: **Corollary 15**,
  $|f_n(x) - f(x)| \le 10.9197 \cdot 0.66^{\sqrt{n}}$ for all $n \ge M$ and $x \in I$.
- `tendsto_a2DistFunc_limit`, `tendsto_a2SublevelSet_measure`: **Abstract Theorem**,
  $\lim_{n \to \infty} \lambda(E_n(x)) = \frac{1}{2} f(x)$ for all $x \in I$.
-/

@[expose] public section

namespace Papers.arxiv_2606_03229

open MeasureTheory Set Filter

/-! ### Error sequences $r_n, d_n$ and Main Theorem (Eq. (14) / `mr`) -/

/-- Lower rate sequence $r_n$ in Main Theorem Eq. (14) (lines 600–602 of `PMR_2026.tex`). -/
noncomputable def a2LowerRate (n : ℕ) : ℝ :=
  -(Real.log (10 / 9))⁻¹ +
    ((60 / 7 : ℝ) -
      ((15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma n) /
        ((15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma n)) *
      (1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma n) ^ (n - 1) +
    ((15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma n) /
      ((15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma n)

/-- Upper rate sequence $d_n$ in Main Theorem Eq. (14) (lines 605–607 of `PMR_2026.tex`). -/
noncomputable def a2UpperRate (n : ℕ) : ℝ :=
  -(Real.log (10 / 9))⁻¹ +
    ((21 / 2 : ℝ) -
      ((99 / 4 : ℝ) * a2Gamma n + (15 / 4 : ℝ)) /
        ((15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma n)) *
      (1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma n) ^ (n - 1) +
    ((99 / 4 : ℝ) * a2Gamma n + (15 / 4 : ℝ)) /
      ((15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma n)

private lemma affine_iterate_formula {a b x0 : ℝ} (ha : a ≠ 1) (r : ℕ) :
    ((fun t ↦ a * t + b)^[r]) x0 =
      (x0 - b / (1 - a)) * a ^ r + b / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    field_simp [h1a]
    ring

private lemma log_ten_ninths_pos : 0 < Real.log (10 / 9) := by
  linarith [log_ten_ninths_bounds.1]

private lemma a2LowerStep_eq_affine (t : ℕ) (x : ℝ) :
    a2LowerStep t x =
      (1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t) * x +
        ((15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma t) := by
  rw [a2LowerStep_def]; ring

private lemma a2UpperStep_eq_affine (t : ℕ) (x : ℝ) :
    a2UpperStep t x =
      (1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t) * x +
        ((99 / 4 : ℝ) * a2Gamma t + (15 / 4 : ℝ)) := by
  rw [a2UpperStep_def]; ring

private lemma a2Gamma_le_three (t : ℕ) (ht : 3 ≤ t) : a2Gamma t ≤ 16 / 133 := by
  have hanti : a2Gamma t ≤ a2Gamma 3 := a2Gamma_anti ht
  have h3 : a2Gamma 3 ≤ 16 / 133 := by
    rw [a2Gamma_eq_minDen (by decide)]
    simp only [Nat.reduceSubDiff, a2MinDen_three, a2MinDen_two]
    norm_num
  linarith

private lemma a2LowerStep_iterate_pos {t : ℕ} (ht : 2 ≤ t) {r : ℕ} (hr : r < t - 1) :
    0 < ((a2LowerStep t)^[r]) (60 / 7 : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · have hr0 : r = 0 := by omega
    subst hr0
    norm_num
  · have hgam_le : a2Gamma t ≤ 16 / 133 := a2Gamma_le_three t (Nat.succ_le_of_lt ht3)
    have hgam_pos := a2Gamma_pos t
    have hlog := log_ten_ninths_bounds
    set a : ℝ := 1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t
    set b : ℝ := (15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma t
    have ha_pos : 0 < a := by dsimp [a]; linarith [hlog.2]
    have hb_pos : 0 < b := by dsimp [b]; linarith
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Function.iterate_succ_apply', a2LowerStep_eq_affine]
      change 0 < a * ((a2LowerStep t)^[r]) (60 / 7 : ℝ) + b
      have ihr := ih (by omega)
      nlinarith

private lemma a2UpperStep_iterate_pos {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    0 < ((a2UpperStep t)^[r]) (21 / 2 : ℝ) := by
  have hgam_le : a2Gamma t ≤ 4 / 21 :=
    (a2Gamma_anti ht).trans (by rw [a2Gamma_two])
  have hgam_pos := a2Gamma_pos t
  have hlog := log_ten_ninths_bounds
  set a : ℝ := 1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t
  set b : ℝ := (99 / 4 : ℝ) * a2Gamma t + (15 / 4 : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; linarith [hlog.2]
  have hb_pos : 0 < b := by dsimp [b]; linarith
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Function.iterate_succ_apply', a2UpperStep_eq_affine]
    change 0 < a * ((a2UpperStep t)^[r]) (21 / 2 : ℝ) + b
    nlinarith

private lemma derivWithin_a2DistFunc_sq_bounds {t : ℕ} (ht : 2 ≤ t) {x : ℝ}
    (hx : x ∈ a2UnitInterval) :
    ((Real.log (10 / 9))⁻¹ + a2LowerRate t) / ((x + 1) * (x + 2)) ≤
      derivWithin (a2DistFunc (t ^ 2)) a2UnitInterval x ∧
    derivWithin (a2DistFunc (t ^ 2)) a2UnitInterval x ≤
      ((Real.log (10 / 9))⁻¹ + a2UpperRate t) / ((x + 1) * (x + 2)) := by
  have hiter : ∀ r : ℕ, r ≤ t - 1 → ∀ y ∈ a2UnitInterval,
      ((a2LowerStep t)^[r]) (60 / 7 : ℝ) / ((y + 1) * (y + 2)) ≤
        derivWithin (a2DistFunc ((r + 1) * t)) a2UnitInterval y ∧
      derivWithin (a2DistFunc ((r + 1) * t)) a2UnitInterval y ≤
        ((a2UpperStep t)^[r]) (21 / 2 : ℝ) / ((y + 1) * (y + 2)) := by
    intro r hr
    induction r with
    | zero =>
      intro y hy
      simpa using derivWithin_a2DistFunc_bounds ht hy
    | succ r ihr =>
      intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (r + 1 + 1) * t = (r + 1) * t + t by ring]
      exact derivWithin_a2DistFunc_contraction (by nlinarith)
        (a2LowerStep_iterate_pos ht (by omega)) (a2UpperStep_iterate_pos ht r)
        (ihr (by omega)) t hy
  have hgam_le : a2Gamma t ≤ 4 / 21 :=
    (a2Gamma_anti ht).trans (by rw [a2Gamma_two])
  have hgam_pos := a2Gamma_pos t
  have hlog := log_ten_ninths_bounds
  have ha1_ne : 1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t ≠ 1 := by
    linarith [hlog.1]
  have ha2_ne : 1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t ≠ 1 := by
    linarith [hlog.1]
  have h_low_eq : ((a2LowerStep t)^[t - 1]) (60 / 7 : ℝ) =
      (Real.log (10 / 9))⁻¹ + a2LowerRate t := by
    have hfun : a2LowerStep t = fun s ↦
        (1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t) * s +
          ((15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma t) := by
      ext s; exact a2LowerStep_eq_affine t s
    rw [hfun, affine_iterate_formula ha1_ne (t - 1)]
    have h1a : 1 - (1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t) =
        (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t := by ring
    rw [h1a]
    unfold a2LowerRate
    ring
  have h_up_eq : ((a2UpperStep t)^[t - 1]) (21 / 2 : ℝ) =
      (Real.log (10 / 9))⁻¹ + a2UpperRate t := by
    have hfun : a2UpperStep t = fun s ↦
        (1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t) * s +
          ((99 / 4 : ℝ) * a2Gamma t + (15 / 4 : ℝ)) := by
      ext s; exact a2UpperStep_eq_affine t s
    rw [hfun, affine_iterate_formula ha2_ne (t - 1)]
    have h1a : 1 - (1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t) =
        (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t := by ring
    rw [h1a]
    unfold a2UpperRate
    ring
  have htsq : (t - 1 + 1) * t = t ^ 2 := by
    rw [Nat.sub_add_cancel (by omega), sq]
  have hres := hiter (t - 1) le_rfl x hx
  rw [htsq, h_low_eq, h_up_eq] at hres
  exact hres

private lemma a2LowerRate_one : a2LowerRate 1 = 60 / 7 - (Real.log (10 / 9))⁻¹ := by
  unfold a2LowerRate; simp; ring

private lemma a2UpperRate_one : a2UpperRate 1 = 21 / 2 - (Real.log (10 / 9))⁻¹ := by
  unfold a2UpperRate; simp; ring

/-- **Main Theorem (Eq. (14) / `mr`)** (lines 592–668 of `PMR_2026.tex`):
For every $n \ge 2$ and every $x \in I = [1/2, 1]$,
$$-\ln\frac{10}{9}\,|r_{\lfloor\sqrt{n}\rfloor}| \le
f_n(x) - \ln^{-1}\left(\frac{10}{9}\right)\ln\frac{5(x+1)}{3(x+2)} \le
\ln\frac{10}{9}\,|d_{\lfloor\sqrt{n}\rfloor}|.$$
(As documented in `README.md#formalization-notes`, at $n = 1$ the inequality fails because Lemma 9 /
`lema3`
requires $n \ge 2$.) -/
theorem a2DistFunc_sub_limit_bounds {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    -Real.log (10 / 9) * |a2LowerRate (Nat.sqrt n)| ≤
      a2DistFunc n x - a2LimitFunc x ∧
    a2DistFunc n x - a2LimitFunc x ≤
      Real.log (10 / 9) * |a2UpperRate (Nat.sqrt n)| := by
  set t : ℕ := Nat.sqrt n
  have ht1 : 1 ≤ t := Nat.le_sqrt.mpr (by omega)
  have h_deriv_n : ∀ y ∈ a2UnitInterval,
      ((Real.log (10 / 9))⁻¹ + a2LowerRate t) / ((y + 1) * (y + 2)) ≤
        derivWithin (a2DistFunc n) a2UnitInterval y ∧
      derivWithin (a2DistFunc n) a2UnitInterval y ≤
        ((Real.log (10 / 9))⁻¹ + a2UpperRate t) / ((y + 1) * (y + 2)) := by
    rcases eq_or_lt_of_le ht1 with hteq1 | ht2
    · rw [← hteq1, a2LowerRate_one, a2UpperRate_one]
      intro y hy
      simpa [add_sub_cancel] using derivWithin_a2DistFunc_bounds hn hy
    · have hsq_le : t ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsq_le
      rw [hd]
      have h_ind : ∀ r : ℕ, ∀ y ∈ a2UnitInterval,
          ((Real.log (10 / 9))⁻¹ + a2LowerRate t) / ((y + 1) * (y + 2)) ≤
            derivWithin (a2DistFunc (t ^ 2 + r)) a2UnitInterval y ∧
          derivWithin (a2DistFunc (t ^ 2 + r)) a2UnitInterval y ≤
            ((Real.log (10 / 9))⁻¹ + a2UpperRate t) / ((y + 1) * (y + 2)) := by
        intro r
        induction r with
        | zero =>
          intro y hy
          simpa using derivWithin_a2DistFunc_sq_bounds ht2 hy
        | succ r ihr =>
          intro y hy
          rw [← Nat.add_assoc]
          have hcomm : ∀ z ∈ a2UnitInterval,
              ((Real.log (10 / 9))⁻¹ + a2LowerRate t) / ((1 + z) * (2 + z)) ≤
                derivWithin (a2DistFunc (t ^ 2 + r)) a2UnitInterval z ∧
              derivWithin (a2DistFunc (t ^ 2 + r)) a2UnitInterval z ≤
                ((Real.log (10 / 9))⁻¹ + a2UpperRate t) / ((1 + z) * (2 + z)) := by
            intro z hz; simpa [add_comm] using ihr z hz
          have res := derivWithin_a2DistFunc_invariant_bounds hcomm hy
          simpa [add_comm] using res
      exact h_ind d
  have hle : (1 / 2 : ℝ) ≤ x := hx.1
  have hint_fn : IntervalIntegrable (derivWithin (a2DistFunc n) a2UnitInterval) volume (1 / 2) x :=
    ((continuousOn_derivWithin_a2DistFunc n).mono
      (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hle
  have hint_ker : IntervalIntegrable (fun z : ℝ ↦ 1 / ((z + 1) * (z + 2))) volume (1 / 2) x := by
    refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
    rw [Set.uIcc_of_le hle] at hz
    have hz1 : z + 1 ≠ 0 := by linarith [hz.1]
    have hz2 : z + 2 ≠ 0 := by linarith [hz.1]
    exact (continuousAt_const.div
      ((continuousAt_id.add continuousAt_const).mul (continuousAt_id.add continuousAt_const))
      (mul_ne_zero hz1 hz2)).continuousWithinAt
  set cL : ℝ := (Real.log (10 / 9))⁻¹ + a2LowerRate t
  set cU : ℝ := (Real.log (10 / 9))⁻¹ + a2UpperRate t
  have hlo_int : ∫ z in (1 / 2 : ℝ)..x, cL * (1 / ((z + 1) * (z + 2))) ≤
      ∫ z in (1 / 2 : ℝ)..x, derivWithin (a2DistFunc n) a2UnitInterval z := by
    refine intervalIntegral.integral_mono_on hle (hint_ker.const_mul cL) hint_fn
      fun z hz ↦ ?_
    have h := (h_deriv_n z ⟨hz.1, hz.2.trans hx.2⟩).1
    have heq : cL * (1 / ((z + 1) * (z + 2))) = cL / ((z + 1) * (z + 2)) := by ring
    linarith
  have hhi_int : ∫ z in (1 / 2 : ℝ)..x, derivWithin (a2DistFunc n) a2UnitInterval z ≤
      ∫ z in (1 / 2 : ℝ)..x, cU * (1 / ((z + 1) * (z + 2))) := by
    refine intervalIntegral.integral_mono_on hle hint_fn (hint_ker.const_mul cU)
      fun z hz ↦ ?_
    have h := (h_deriv_n z ⟨hz.1, hz.2.trans hx.2⟩).2
    have heq : cU * (1 / ((z + 1) * (z + 2))) = cU / ((z + 1) * (z + 2)) := by ring
    linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_add_one_mul_add_two hx,
    integral_derivWithin_a2DistFunc n hx] at hlo_int hhi_int
  have h_id : cL * (Real.log (10 / 9) * a2LimitFunc x) =
      a2LimitFunc x + Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x := by
    dsimp [cL]
    calc
      ((Real.log (10 / 9))⁻¹ + a2LowerRate t) * (Real.log (10 / 9) * a2LimitFunc x) =
          ((Real.log (10 / 9))⁻¹ * Real.log (10 / 9)) * a2LimitFunc x +
            Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x := by ring
      _ = a2LimitFunc x + Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x := by
        rw [inv_mul_cancel₀ log_ten_ninths_pos.ne', one_mul]
  have h_idU : cU * (Real.log (10 / 9) * a2LimitFunc x) =
      a2LimitFunc x + Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x := by
    dsimp [cU]
    calc
      ((Real.log (10 / 9))⁻¹ + a2UpperRate t) * (Real.log (10 / 9) * a2LimitFunc x) =
          ((Real.log (10 / 9))⁻¹ * Real.log (10 / 9)) * a2LimitFunc x +
            Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x := by ring
      _ = a2LimitFunc x + Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x := by
        rw [inv_mul_cancel₀ log_ten_ninths_pos.ne', one_mul]
  obtain ⟨hf_ge0, hf_le1⟩ := a2LimitFunc_mem_Icc hx
  have hlog_pos := log_ten_ninths_pos
  refine ⟨?_, ?_⟩
  · have h1 : Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x ≤
        a2DistFunc n x - a2LimitFunc x := by linarith
    have h2 : -Real.log (10 / 9) * |a2LowerRate t| ≤
        Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x := by
      have habs : -|a2LowerRate t| ≤ a2LowerRate t := neg_abs_le _
      have habs_nn : 0 ≤ Real.log (10 / 9) * |a2LowerRate t| :=
        mul_nonneg hlog_pos.le (abs_nonneg _)
      calc
        -Real.log (10 / 9) * |a2LowerRate t| = -(Real.log (10 / 9) * |a2LowerRate t|) := by ring
        _ ≤ -(Real.log (10 / 9) * |a2LowerRate t|) * a2LimitFunc x := by nlinarith
        _ = Real.log (10 / 9) * (-|a2LowerRate t|) * a2LimitFunc x := by ring
        _ ≤ Real.log (10 / 9) * a2LowerRate t * a2LimitFunc x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hlog_pos.le) hf_ge0
    linarith
  · have h1 : a2DistFunc n x - a2LimitFunc x ≤
        Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x := by linarith
    have h2 : Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x ≤
        Real.log (10 / 9) * |a2UpperRate t| := by
      have habs : a2UpperRate t ≤ |a2UpperRate t| := le_abs_self _
      have habs_nn : 0 ≤ Real.log (10 / 9) * |a2UpperRate t| :=
        mul_nonneg hlog_pos.le (abs_nonneg _)
      calc
        Real.log (10 / 9) * a2UpperRate t * a2LimitFunc x ≤
            Real.log (10 / 9) * |a2UpperRate t| * a2LimitFunc x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hlog_pos.le) hf_ge0
        _ ≤ Real.log (10 / 9) * |a2UpperRate t| := by nlinarith
    linarith

/-! ### Quantitative Exponential Rate (Remark & Corollary 15) and Abstract Limit Theorem -/

/-- Quantitative numerical bounds from the Remark (lines 670–672 of `PMR_2026.tex`):
$\left(\frac{9 + \sqrt{17}}{8}\right)^{-1} < 0.66$,
$1 - \frac{15}{4} \ln \frac{10}{9} < 0.66$, and
$\ln \frac{10}{9} \in \left[\frac{2}{19}, \frac{1}{9}\right]$. -/
theorem remark_constants_bounds :
    ((9 + Real.sqrt 17) / 8)⁻¹ < 66 / 100 ∧
    1 - (15 / 4 : ℝ) * Real.log (10 / 9) < 66 / 100 ∧
    (2 / 19 : ℝ) ≤ Real.log (10 / 9) ∧ Real.log (10 / 9) ≤ 1 / 9 := by
  obtain ⟨hs_lo, _⟩ := sqrt17_bounds
  obtain ⟨hl_lo, hl_hi⟩ := log_ten_ninths_bounds
  refine ⟨?_, ?_, hl_lo, hl_hi⟩
  · rw [← one_div, div_lt_iff₀ (by linarith)]
    linarith
  · linarith

private lemma a2Gamma_le_six (t : ℕ) (ht : 6 ≤ t) : a2Gamma t ≤ 1 / 37 := by
  have hanti : a2Gamma t ≤ a2Gamma 6 := a2Gamma_anti ht
  have h6 : a2Gamma 6 ≤ 1 / 37 := by
    rw [a2Gamma_eq_minDen (by decide)]
    simp only [Nat.reduceSubDiff, a2MinDen_six, a2MinDen_five]
    norm_num
  linarith

private lemma a2Gamma_le_rho_pow {t : ℕ} (ht : 20 ≤ t) :
    a2Gamma t ≤ (10 / 19 : ℝ) * ((9 + Real.sqrt 17) / 8)⁻¹ ^ t := by
  rw [a2Gamma_def]
  obtain ⟨hs_lo, hs_hi⟩ := sqrt17_bounds
  set r1 : ℝ := (1 + Real.sqrt 17) / 4
  set r2 : ℝ := (1 - Real.sqrt 17) / 4
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
  have hr1_gt1 : 1 < r1 := by dsimp [r1]; linarith
  have hr2_abs : |r2| < 4 / 5 := by
    dsimp [r2]; rw [abs_lt]; constructor <;> linarith
  have hr1_sq_inv : (r1 ^ 2)⁻¹ = ((9 + Real.sqrt 17) / 8)⁻¹ := by
    congr 1; dsimp [r1]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hr2_pow : |r2 ^ t| ≤ (4 / 5 : ℝ) ^ 20 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg r2) hr2_abs.le t).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
  have hf1 : (2278 / 1000 : ℝ) * r1 ^ t ≤
      ((5 + Real.sqrt 17) / 4) * r1 ^ t - ((5 - Real.sqrt 17) / 4) * r2 ^ t := by
    have hc1 : (22807 / 10000 : ℝ) ≤ (5 + Real.sqrt 17) / 4 := by linarith
    have hc2_nn : 0 ≤ (5 - Real.sqrt 17) / 4 := by linarith
    have hc2_hi : (5 - Real.sqrt 17) / 4 ≤ 22 / 100 := by linarith
    have h2 : ((5 - Real.sqrt 17) / 4) * r2 ^ t ≤ (22 / 100 : ℝ) * ((4 / 5 : ℝ) ^ 20 * r1 ^ t) := by
      calc
        ((5 - Real.sqrt 17) / 4) * r2 ^ t ≤ ((5 - Real.sqrt 17) / 4) * |r2 ^ t| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hc2_nn
        _ ≤ (22 / 100 : ℝ) * (4 / 5 : ℝ) ^ 20 :=
          mul_le_mul hc2_hi hr2_pow (abs_nonneg _) (by norm_num)
        _ ≤ (22 / 100 : ℝ) * ((4 / 5 : ℝ) ^ 20 * r1 ^ t) := by
          have : (4 / 5 : ℝ) ^ 20 ≤ (4 / 5 : ℝ) ^ 20 * r1 ^ t :=
            le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr1_gt1.le)
          linarith
    have h1 : (22807 / 10000 : ℝ) * r1 ^ t ≤ ((5 + Real.sqrt 17) / 4) * r1 ^ t :=
      mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr1_pos.le t)
    have hnum : (22 / 100 : ℝ) * (4 / 5 : ℝ) ^ 20 ≤ 26 / 10000 := by norm_num
    have h2' : ((5 - Real.sqrt 17) / 4) * r2 ^ t ≤ (26 / 10000 : ℝ) * r1 ^ t := by
      nlinarith [pow_pos hr1_pos t]
    linarith [pow_nonneg hr1_pos.le t]
  have hf2 : (355 / 100 : ℝ) * r1 ^ t ≤
      ((3 + Real.sqrt 17) / 2) * r1 ^ t - ((3 - Real.sqrt 17) / 2) * r2 ^ t := by
    have hc1 : (35615 / 10000 : ℝ) ≤ (3 + Real.sqrt 17) / 2 := by linarith
    have hc2_nn : 0 ≤ (Real.sqrt 17 - 3) / 2 := by linarith
    have hc2_hi : (Real.sqrt 17 - 3) / 2 ≤ 57 / 100 := by linarith
    have h2 : ((3 - Real.sqrt 17) / 2) * r2 ^ t ≤
        (57 / 100 : ℝ) * ((4 / 5 : ℝ) ^ 20 * r1 ^ t) := by
      have heq : ((3 - Real.sqrt 17) / 2) * r2 ^ t = ((Real.sqrt 17 - 3) / 2) * (-r2 ^ t) := by ring
      rw [heq]
      calc
        ((Real.sqrt 17 - 3) / 2) * (-r2 ^ t) ≤ ((Real.sqrt 17 - 3) / 2) * |r2 ^ t| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hc2_nn
        _ ≤ (57 / 100 : ℝ) * (4 / 5 : ℝ) ^ 20 :=
          mul_le_mul hc2_hi hr2_pow (abs_nonneg _) (by norm_num)
        _ ≤ (57 / 100 : ℝ) * ((4 / 5 : ℝ) ^ 20 * r1 ^ t) := by
          have : (4 / 5 : ℝ) ^ 20 ≤ (4 / 5 : ℝ) ^ 20 * r1 ^ t :=
            le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr1_gt1.le)
          linarith
    have h1 : (35615 / 10000 : ℝ) * r1 ^ t ≤ ((3 + Real.sqrt 17) / 2) * r1 ^ t :=
      mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr1_pos.le t)
    have hnum : (57 / 100 : ℝ) * (4 / 5 : ℝ) ^ 20 ≤ 7 / 1000 := by norm_num
    have h2' : ((3 - Real.sqrt 17) / 2) * r2 ^ t ≤ (7 / 1000 : ℝ) * r1 ^ t := by
      nlinarith [pow_pos hr1_pos t]
    linarith [pow_nonneg hr1_pos.le t]
  have hr1t_pos : 0 < r1 ^ t := pow_pos hr1_pos t
  have hprod : (19 / 10 : ℝ) * (r1 ^ 2) ^ t ≤
      (4 / 17 : ℝ) *
        (((5 + Real.sqrt 17) / 4) * r1 ^ t - ((5 - Real.sqrt 17) / 4) * r2 ^ t) *
        (((3 + Real.sqrt 17) / 2) * r1 ^ t - ((3 - Real.sqrt 17) / 2) * r2 ^ t) := by
    have hpow2 : (r1 ^ 2) ^ t = r1 ^ t * r1 ^ t := by rw [← pow_mul, two_mul, pow_add]
    rw [hpow2, mul_assoc (4 / 17 : ℝ)]
    have h1_nn : (0 : ℝ) ≤ (2278 / 1000 : ℝ) * r1 ^ t := mul_nonneg (by norm_num) hr1t_pos.le
    have h2_nn : (0 : ℝ) ≤ (355 / 100 : ℝ) * r1 ^ t := mul_nonneg (by norm_num) hr1t_pos.le
    have hmul : (2278 / 1000 : ℝ) * r1 ^ t * ((355 / 100 : ℝ) * r1 ^ t) ≤
        (((5 + Real.sqrt 17) / 4) * r1 ^ t - ((5 - Real.sqrt 17) / 4) * r2 ^ t) *
          (((3 + Real.sqrt 17) / 2) * r1 ^ t - ((3 - Real.sqrt 17) / 2) * r2 ^ t) :=
      mul_le_mul hf1 hf2 h2_nn (h1_nn.trans hf1)
    have hmul' : (808690 / 100000 : ℝ) * (r1 ^ t * r1 ^ t) ≤
        (((5 + Real.sqrt 17) / 4) * r1 ^ t - ((5 - Real.sqrt 17) / 4) * r2 ^ t) *
          (((3 + Real.sqrt 17) / 2) * r1 ^ t - ((3 - Real.sqrt 17) / 2) * r2 ^ t) := by
      linarith
    linarith [mul_pos hr1t_pos hr1t_pos]
  calc
    1 / ((4 / 17 : ℝ) *
        (((5 + Real.sqrt 17) / 4) * r1 ^ t - ((5 - Real.sqrt 17) / 4) * r2 ^ t) *
        (((3 + Real.sqrt 17) / 2) * r1 ^ t - ((3 - Real.sqrt 17) / 2) * r2 ^ t)) ≤
      1 / ((19 / 10 : ℝ) * (r1 ^ 2) ^ t) := one_div_le_one_div_of_le (by positivity) hprod
    _ = (10 / 19 : ℝ) * ((r1 ^ 2)⁻¹) ^ t := by rw [inv_pow]; ring
    _ = (10 / 19 : ℝ) * ((9 + Real.sqrt 17) / 8)⁻¹ ^ t := by rw [hr1_sq_inv]

/-- **Corollary 15** (lines 677–682 of `PMR_2026.tex`):
There exists $M \in \mathbb{N}$ such that for every $n \ge M$ and every $x \in I = [1/2, 1]$,
$$\left|f_n(x) - \ln^{-1}\left(\frac{10}{9}\right)\ln\frac{5(x+1)}{3(x+2)}\right| \le
10.9197 \cdot 0.66^{\sqrt{n}}.$$ -/
theorem exists_a2DistFunc_exponential_rate :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ x ∈ a2UnitInterval,
      |a2DistFunc n x - a2LimitFunc x| ≤
        (109197 / 10000 : ℝ) * (66 / 100 : ℝ) ^ Real.sqrt n := by
  refine ⟨62500, fun n hn x hx ↦ ?_⟩
  set t : ℕ := Nat.sqrt n
  have ht250 : 250 ≤ t := Nat.le_sqrt.mpr hn
  have ht20 : 20 ≤ t := by omega
  have ht6 : 6 ≤ t := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hlo, hhi⟩ := a2DistFunc_sub_limit_bounds hn2 hx
  obtain ⟨hrho_lt, _, hlog_lo, hlog_hi⟩ := remark_constants_bounds
  have hrho_pos : 0 < ((9 + Real.sqrt 17) / 8)⁻¹ := by
    have := sqrt17_bounds.1; positivity
  have hgam_le := a2Gamma_le_six t ht6
  have hgam_pos := a2Gamma_pos t
  have hgam_pow : a2Gamma t ≤ (10 / 19 : ℝ) * (66 / 100 : ℝ) ^ t :=
    (a2Gamma_le_rho_pow ht20).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrho_pos.le hrho_lt.le t) (by norm_num))
  have ha_pow : ∀ a : ℝ, 0 ≤ a → a ≤ 652 / 1000 →
      a ^ (t - 1) ≤ (1 / 10 : ℝ) * (66 / 100 : ℝ) ^ t := by
    intro a ha0 ha_hi
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht250
    rw [hs]
    have hsub : 250 + s - 1 = 249 + s := by omega
    rw [hsub]
    have h1 : a ^ (249 + s) ≤ (652 / 1000 : ℝ) ^ (249 + s) :=
      pow_le_pow_left₀ ha0 ha_hi (249 + s)
    have h2 : (652 / 1000 : ℝ) ^ (249 + s) =
        (652 / 1000 : ℝ) ^ 249 * (652 / 1000 : ℝ) ^ s := pow_add _ 249 s
    have h3 : (66 / 100 : ℝ) ^ (250 + s) =
        (66 / 100 : ℝ) ^ 250 * (66 / 100 : ℝ) ^ s := pow_add _ 250 s
    have hs_le : (652 / 1000 : ℝ) ^ s ≤ (66 / 100 : ℝ) ^ s :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have hnum : (652 / 1000 : ℝ) ^ 249 ≤ (1 / 10 : ℝ) * (66 / 100 : ℝ) ^ 250 := by norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 652 / 1000) s]
  have hinv_le : (Real.log (10 / 9))⁻¹ ≤ 19 / 2 := by
    rw [← one_div, div_le_iff₀ log_ten_ninths_pos]; linarith
  have hr_abs : |a2LowerRate t| ≤ 64 * (66 / 100 : ℝ) ^ t := by
    unfold a2LowerRate
    set D : ℝ := (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t
    set N : ℝ := (15 / 4 : ℝ) - (99 / 4 : ℝ) * a2Gamma t
    set a : ℝ := 1 - (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t
    have hD_ge : (3 / 8 : ℝ) ≤ D := by dsimp [D]; linarith
    have hD_pos : 0 < D := by linarith
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have ha_le : a ≤ 652 / 1000 := by dsimp [a]; linarith
    have hss : |N / D - (Real.log (10 / 9))⁻¹| ≤ 110 * a2Gamma t := by
      have heq : N / D - (Real.log (10 / 9))⁻¹ =
          -((99 / 4 : ℝ) + (384 / 225 : ℝ) * (Real.log (10 / 9))⁻¹) * a2Gamma t / D := by
        rw [← one_div, div_sub_div _ _ hD_pos.ne' log_ten_ninths_pos.ne',
          div_eq_div_iff (mul_ne_zero hD_pos.ne' log_ten_ninths_pos.ne') hD_pos.ne']
        dsimp [N, D]
        have hcan : Real.log (10 / 9) * (Real.log (10 / 9))⁻¹ = 1 :=
          mul_inv_cancel₀ log_ten_ninths_pos.ne'
        linear_combination
          (32 / 5 * a2Gamma t * Real.log (10 / 9) + 16384 / 5625 * a2Gamma t ^ 2) * hcan
      rw [heq, abs_div, abs_of_pos hD_pos, abs_mul, abs_neg,
        abs_of_pos (by positivity), abs_of_pos hgam_pos, div_le_iff₀ hD_pos]
      nlinarith
    have htr : |(60 / 7 : ℝ) - N / D| * a ^ (t - 1) ≤ 1 * (66 / 100 : ℝ) ^ t := by
      have hND_ge : (0 : ℝ) ≤ N / D := div_nonneg (by dsimp [N]; linarith) hD_pos.le
      have hND_le : N / D ≤ 10 := by rw [div_le_iff₀ hD_pos]; dsimp [N]; linarith
      have habs_coeff : |(60 / 7 : ℝ) - N / D| ≤ 10 := by rw [abs_le]; constructor <;> linarith
      calc
        |(60 / 7 : ℝ) - N / D| * a ^ (t - 1) ≤
            10 * ((1 / 10 : ℝ) * (66 / 100 : ℝ) ^ t) :=
          mul_le_mul habs_coeff (ha_pow a ha_nn ha_le) (pow_nonneg ha_nn _) (by norm_num)
        _ ≤ 1 * (66 / 100 : ℝ) ^ t := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 66 / 100) t]
    calc
      |-(Real.log (10 / 9))⁻¹ + ((60 / 7 : ℝ) - N / D) * a ^ (t - 1) + N / D| =
          |(N / D - (Real.log (10 / 9))⁻¹) + ((60 / 7 : ℝ) - N / D) * a ^ (t - 1)| := by ring_nf
      _ ≤ |N / D - (Real.log (10 / 9))⁻¹| + |((60 / 7 : ℝ) - N / D) * a ^ (t - 1)| := abs_add_le _ _
      _ = |N / D - (Real.log (10 / 9))⁻¹| + |(60 / 7 : ℝ) - N / D| * a ^ (t - 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg ha_nn _)]
      _ ≤ 110 * ((10 / 19 : ℝ) * (66 / 100 : ℝ) ^ t) + 1 * (66 / 100 : ℝ) ^ t := by linarith
      _ ≤ 64 * (66 / 100 : ℝ) ^ t := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 66 / 100) t]
  have hd_abs : |a2UpperRate t| ≤ 64 * (66 / 100 : ℝ) ^ t := by
    unfold a2UpperRate
    set D : ℝ := (15 / 4 : ℝ) * Real.log (10 / 9) - (384 / 225 : ℝ) * a2Gamma t
    set N : ℝ := (99 / 4 : ℝ) * a2Gamma t + (15 / 4 : ℝ)
    set a : ℝ := 1 - (15 / 4 : ℝ) * Real.log (10 / 9) + (384 / 225 : ℝ) * a2Gamma t
    have hD_ge : (348 / 1000 : ℝ) ≤ D := by dsimp [D]; linarith
    have hD_pos : 0 < D := by linarith
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have ha_le : a ≤ 652 / 1000 := by dsimp [a]; linarith
    have hss : |N / D - (Real.log (10 / 9))⁻¹| ≤ 118 * a2Gamma t := by
      have heq : N / D - (Real.log (10 / 9))⁻¹ =
          ((99 / 4 : ℝ) + (384 / 225 : ℝ) * (Real.log (10 / 9))⁻¹) * a2Gamma t / D := by
        rw [← one_div, div_sub_div _ _ hD_pos.ne' log_ten_ninths_pos.ne',
          div_eq_div_iff (mul_ne_zero hD_pos.ne' log_ten_ninths_pos.ne') hD_pos.ne']
        dsimp [N, D]
        have hcan : Real.log (10 / 9) * (Real.log (10 / 9))⁻¹ = 1 :=
          mul_inv_cancel₀ log_ten_ninths_pos.ne'
        linear_combination
          (-32 / 5 * a2Gamma t * Real.log (10 / 9) + 16384 / 5625 * a2Gamma t ^ 2) * hcan
      rw [heq, abs_div, abs_of_pos hD_pos, abs_mul,
        abs_of_pos (by positivity), abs_of_pos hgam_pos, div_le_iff₀ hD_pos]
      nlinarith
    have htr : |(21 / 2 : ℝ) - N / D| * a ^ (t - 1) ≤ (14 / 10 : ℝ) * (66 / 100 : ℝ) ^ t := by
      have hND_ge : (0 : ℝ) ≤ N / D := div_nonneg (by dsimp [N]; linarith) hD_pos.le
      have hND_le : N / D ≤ 14 := by rw [div_le_iff₀ hD_pos]; dsimp [N]; linarith
      have habs_coeff : |(21 / 2 : ℝ) - N / D| ≤ 14 := by rw [abs_le]; constructor <;> linarith
      calc
        |(21 / 2 : ℝ) - N / D| * a ^ (t - 1) ≤
            14 * ((1 / 10 : ℝ) * (66 / 100 : ℝ) ^ t) :=
          mul_le_mul habs_coeff (ha_pow a ha_nn ha_le) (pow_nonneg ha_nn _) (by norm_num)
        _ ≤ (14 / 10 : ℝ) * (66 / 100 : ℝ) ^ t := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 66 / 100) t]
    calc
      |-(Real.log (10 / 9))⁻¹ + ((21 / 2 : ℝ) - N / D) * a ^ (t - 1) + N / D| =
          |(N / D - (Real.log (10 / 9))⁻¹) + ((21 / 2 : ℝ) - N / D) * a ^ (t - 1)| := by ring_nf
      _ ≤ |N / D - (Real.log (10 / 9))⁻¹| + |((21 / 2 : ℝ) - N / D) * a ^ (t - 1)| := abs_add_le _ _
      _ = |N / D - (Real.log (10 / 9))⁻¹| + |(21 / 2 : ℝ) - N / D| * a ^ (t - 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg ha_nn _)]
      _ ≤ 118 * ((10 / 19 : ℝ) * (66 / 100 : ℝ) ^ t) + (14 / 10 : ℝ) * (66 / 100 : ℝ) ^ t := by
        linarith
      _ ≤ 64 * (66 / 100 : ℝ) ^ t := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 66 / 100) t]
  have hsqrt_le : Real.sqrt n ≤ (t : ℝ) + 1 := by
    have hlt : n < (t + 1) * (t + 1) := Nat.lt_succ_sqrt n
    have hltR : (n : ℝ) < ((t + 1 : ℕ) : ℝ) ^ 2 := by
      have : n < (t + 1) ^ 2 := by simpa [sq] using hlt
      exact_mod_cast this
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    push_cast at hltR
    exact hltR.le
  have hrpow : (66 / 100 : ℝ) ^ t ≤ (50 / 33 : ℝ) * (66 / 100 : ℝ) ^ Real.sqrt n := by
    have h1 : (66 / 100 : ℝ) ^ ((t : ℝ) + 1) ≤ (66 / 100 : ℝ) ^ Real.sqrt n :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsqrt_le
    have h2 : (66 / 100 : ℝ) ^ ((t : ℝ) + 1) = (66 / 100 : ℝ) ^ t * (66 / 100 : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
    linarith
  have habs_diff : |a2DistFunc n x - a2LimitFunc x| ≤
      Real.log (10 / 9) * (64 * (66 / 100 : ℝ) ^ t) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : Real.log (10 / 9) * |a2LowerRate t| ≤ Real.log (10 / 9) * (64 * (66 / 100 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hr_abs log_ten_ninths_pos.le
      linarith
    · have : Real.log (10 / 9) * |a2UpperRate t| ≤ Real.log (10 / 9) * (64 * (66 / 100 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hd_abs log_ten_ninths_pos.le
      linarith
  calc
    |a2DistFunc n x - a2LimitFunc x| ≤ (1 / 9 : ℝ) * (64 * (66 / 100 : ℝ) ^ t) := by
      have : Real.log (10 / 9) * (64 * (66 / 100 : ℝ) ^ t) ≤
          (1 / 9 : ℝ) * (64 * (66 / 100 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_right hlog_hi (by positivity)
      linarith
    _ ≤ (1 / 9 : ℝ) * (64 * ((50 / 33 : ℝ) * (66 / 100 : ℝ) ^ Real.sqrt n)) := by linarith
    _ ≤ (109197 / 10000 : ℝ) * (66 / 100 : ℝ) ^ Real.sqrt n := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 66 / 100) (Real.sqrt n)]

/-- **Abstract Theorem (uniform convergence of $f_n$)** (line 135 of `PMR_2026.tex`):
For every $x \in I = [1/2, 1]$,
$\lim_{n \to \infty} f_n(x) = \ln^{-1}\left(\frac{10}{9}\right)\ln\frac{5(x+1)}{3(x+2)}$. -/
theorem tendsto_a2DistFunc_limit {x : ℝ} (hx : x ∈ a2UnitInterval) :
    Tendsto (fun n ↦ a2DistFunc n x) atTop (nhds (a2LimitFunc x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_a2DistFunc_exponential_rate
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by norm_num : (0 : ℝ) < 109197 / 10000))
    (by norm_num : (66 / 100 : ℝ) < 1)
  refine ⟨max M (K ^ 2), fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hM n ((le_max_left M (K ^ 2)).trans hn) x hx
  have hK_le : (K : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg n)]
    have : (K ^ 2 : ℕ) ≤ n := (le_max_right M (K ^ 2)).trans hn
    exact_mod_cast this
  have h2 : (66 / 100 : ℝ) ^ Real.sqrt n ≤ (66 / 100 : ℝ) ^ K := by
    calc
      (66 / 100 : ℝ) ^ Real.sqrt n ≤ (66 / 100 : ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hK_le
      _ = (66 / 100 : ℝ) ^ K := Real.rpow_natCast _ K
  have h3 : (109197 / 10000 : ℝ) * (66 / 100 : ℝ) ^ K < ε := by
    rwa [lt_div_iff₀' (by norm_num : (0 : ℝ) < 109197 / 10000)] at hK
  linarith

/-- **Abstract Theorem (Gauss–Kuzmin limit for $A_2$-fractions)** (line 135 of `PMR_2026.tex`):
For every $x \in I = [1/2, 1]$,
$$\lim_{n \to \infty} \lambda(E_n(x)) =
\frac{1}{2}\ln^{-1}\left(\frac{10}{9}\right)\ln\frac{5(x+1)}{3(x+2)} = \frac{1}{2} f(x),$$
stated both for the closed sublevel set $E_n(x) = \{u \in I : T^n(u) \le x\}$ (`a2SublevelSet`)
and for the strict sublevel set $\{u \in I : T^n(u) < x\}$ (`a2StrictSublevelSet`). -/
theorem tendsto_a2SublevelSet_measure {x : ℝ} (hx : x ∈ a2UnitInterval) :
    Tendsto (fun n ↦ volume.real (a2SublevelSet n x)) atTop
      (nhds ((1 / 2 : ℝ) * a2LimitFunc x)) ∧
    Tendsto (fun n ↦ volume.real (a2StrictSublevelSet n x)) atTop
      (nhds ((1 / 2 : ℝ) * a2LimitFunc x)) := by
  have hhalf : Tendsto (fun n ↦ (1 / 2 : ℝ) * a2DistFunc n x) atTop
      (nhds ((1 / 2 : ℝ) * a2LimitFunc x)) :=
    (tendsto_a2DistFunc_limit hx).const_mul (1 / 2 : ℝ)
  have h1 : (fun n ↦ volume.real (a2SublevelSet n x)) =
      fun n ↦ (1 / 2 : ℝ) * a2DistFunc n x := by
    ext n; rw [a2DistFunc_eq_sublevel n hx]; ring
  have h2 : (fun n ↦ volume.real (a2StrictSublevelSet n x)) =
      fun n ↦ (1 / 2 : ℝ) * a2DistFunc n x := by
    ext n
    have hstrict_eq : a2StrictSublevelSet n x = a2ShiftPreimage n (Ico (1 / 2) x) := by
      ext u
      rw [a2StrictSublevelSet_iff, a2ShiftPreimage_iff, mem_Ico]
      exact ⟨fun ⟨hu, hlt⟩ ↦ ⟨hu, (iterate_a2Shift_mem_a2UnitInterval n hu).1, hlt⟩,
        fun ⟨hu, _, hlt⟩ ↦ ⟨hu, hlt⟩⟩
    rw [hstrict_eq, volume_real_a2ShiftPreimage_Ico_eq_Icc n hx.1,
      ← a2SublevelSet_eq_a2ShiftPreimage n hx, a2DistFunc_eq_sublevel n hx]
    ring
  rw [h1, h2]
  exact ⟨hhalf, hhalf⟩

end Papers.arxiv_2606_03229
