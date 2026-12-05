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

public import Papers.arxiv_2606_03229.Derivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylinder Diameter Bounds and Envelope Contraction (Lemma 13 / `lema7`)

Formalization of $\gamma_n$ (Eq. (11) / `maz`), the stationary distribution function
$f(x) = \ln^{-1}(10/9) \ln \frac{5(x+1)}{3(x+2)}$, integral bounds on density envelopes
(Eq. (12) / `eqit`), and Lemma 13 (`lema7`) of Pratsiovytyi, Makarchuk, and Ratushniak
(`arXiv:2606.03229v1`).

## Main declarations

- `a2Gamma`: the cylinder-diameter bound $\gamma_n$ (Eq. (11) / `maz`), proved equal to
  $\frac{1}{(q_{n,\min} + q_{n-1,\min})(2 q_{n,\min} + q_{n-1,\min})}$.
- `a2LowerStep`, `a2UpperStep`: the affine envelope updates $g_k(t)$ and $w_k(t)$
  (Eqs. (9)–(10)).
- `a2LimitFunc`: the stationary distribution function
  $f(x) = \ln^{-1}(10/9) \ln \frac{5(x+1)}{3(x+2)}$.
- `envelope_constants_bounds`: $C_1 \le \ln^{-1}(10/9) \le C_2$ (Eq. (12) / `eqit`).
- `derivWithin_a2DistFunc_contraction`: **Lemma 13 (`lema7`)**, contracting the density
  envelope $\frac{C_1}{(x+1)(x+2)} \le f_m'(x) \le \frac{C_2}{(x+1)(x+2)}$ ($m \ge 2$)
  to $\frac{g_k(C_1)}{(x+1)(x+2)} \le f_{m+k}'(x) \le \frac{w_k(C_2)}{(x+1)(x+2)}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_03229

open MeasureTheory Set Filter

/-! ### Cylinder-diameter upper bound $\gamma_n$ (Eq. (11) / `maz`) -/

/-- The upper bound $\gamma_n$ on the length of any rank-$n$ $A_2$-cylinder
(Eq. (11) / `maz`, lines 472–475 of `PMR_2026.tex`). -/
noncomputable def a2Gamma (n : ℕ) : ℝ :=
  1 / ((4 / 17 : ℝ) *
    (((5 + Real.sqrt 17) / 4) * ((1 + Real.sqrt 17) / 4) ^ n -
      ((5 - Real.sqrt 17) / 4) * ((1 - Real.sqrt 17) / 4) ^ n) *
    (((3 + Real.sqrt 17) / 2) * ((1 + Real.sqrt 17) / 4) ^ n -
      ((3 - Real.sqrt 17) / 2) * ((1 - Real.sqrt 17) / 4) ^ n))

/-- Definitional unfolding of `a2Gamma`. -/
theorem a2Gamma_def (n : ℕ) :
    a2Gamma n =
      1 / ((4 / 17 : ℝ) *
        (((5 + Real.sqrt 17) / 4) * ((1 + Real.sqrt 17) / 4) ^ n -
          ((5 - Real.sqrt 17) / 4) * ((1 - Real.sqrt 17) / 4) ^ n) *
        (((3 + Real.sqrt 17) / 2) * ((1 + Real.sqrt 17) / 4) ^ n -
          ((3 - Real.sqrt 17) / 2) * ((1 - Real.sqrt 17) / 4) ^ n)) := rfl

private lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt17_bounds : (4123 / 1000 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 4124 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4123 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4124 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- For every $n \ge 1$,
$\gamma_n = \frac{1}{(q_{n,\min} + q_{n-1,\min})(2 q_{n,\min} + q_{n-1,\min})}$. -/
theorem a2Gamma_eq_minDen {n : ℕ} (hn : 1 ≤ n) :
    a2Gamma n =
      1 / ((a2MinDen n + a2MinDen (n - 1)) * (2 * a2MinDen n + a2MinDen (n - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, a2Gamma, a2MinDen_eq_binet]
  congr 1
  set r1 : ℝ := (1 + Real.sqrt 17) / 4
  set r2 : ℝ := (1 - Real.sqrt 17) / 4
  have hf1 : ((5 + Real.sqrt 17) / 4) * r1 ^ (k + 1) - ((5 - Real.sqrt 17) / 4) * r2 ^ (k + 1) =
      (r1 ^ (k + 2) - r2 ^ (k + 2)) + (r1 ^ (k + 1) - r2 ^ (k + 1)) := by
    have h1 : (5 + Real.sqrt 17) / 4 = r1 + 1 := by dsimp [r1]; ring
    have h2 : (5 - Real.sqrt 17) / 4 = r2 + 1 := by dsimp [r2]; ring
    rw [h1, h2]; ring
  have hf2 : ((3 + Real.sqrt 17) / 2) * r1 ^ (k + 1) - ((3 - Real.sqrt 17) / 2) * r2 ^ (k + 1) =
      2 * (r1 ^ (k + 2) - r2 ^ (k + 2)) + (r1 ^ (k + 1) - r2 ^ (k + 1)) := by
    have h1 : (3 + Real.sqrt 17) / 2 = 2 * r1 + 1 := by dsimp [r1]; ring
    have h2 : (3 - Real.sqrt 17) / 2 = 2 * r2 + 1 := by dsimp [r2]; ring
    rw [h1, h2]; ring
  rw [hf1, hf2]
  set A : ℝ := (r1 ^ (k + 2) - r2 ^ (k + 2)) + (r1 ^ (k + 1) - r2 ^ (k + 1))
  set B : ℝ := 2 * (r1 ^ (k + 2) - r2 ^ (k + 2)) + (r1 ^ (k + 1) - r2 ^ (k + 1))
  calc
    (4 / 17 : ℝ) * A * B = (2 * Real.sqrt 17 / 17) ^ 2 * (A * B) := by
      have hs : Real.sqrt 17 ^ 2 = 17 := sqrt17_sq
      calc
        (4 / 17 : ℝ) * A * B = (4 * 17 / 289) * (A * B) := by ring
        _ = (4 * Real.sqrt 17 ^ 2 / 289) * (A * B) := by rw [hs]
        _ = (2 * Real.sqrt 17 / 17) ^ 2 * (A * B) := by ring
    _ = ((2 * Real.sqrt 17 / 17) * A) * ((2 * Real.sqrt 17 / 17) * B) := by ring
    _ = _ := by dsimp [A, B]; ring

@[simp]
theorem a2Gamma_zero : a2Gamma 0 = 1 / 2 := by
  unfold a2Gamma
  have h1 : (4 / 17 : ℝ) *
      (((5 + Real.sqrt 17) / 4) * ((1 + Real.sqrt 17) / 4) ^ 0 -
        ((5 - Real.sqrt 17) / 4) * ((1 - Real.sqrt 17) / 4) ^ 0) *
      (((3 + Real.sqrt 17) / 2) * ((1 + Real.sqrt 17) / 4) ^ 0 -
        ((3 - Real.sqrt 17) / 2) * ((1 - Real.sqrt 17) / 4) ^ 0) = 2 := by
    calc _ = (2 / 17 : ℝ) * Real.sqrt 17 ^ 2 := by ring
      _ = 2 := by rw [sqrt17_sq]; norm_num
  rw [h1]

@[simp]
theorem a2Gamma_one : a2Gamma 1 = 1 / 3 := by
  rw [a2Gamma_eq_minDen le_rfl]
  simp only [Nat.sub_self, a2MinDen_one, a2MinDen_zero]
  norm_num

@[simp]
theorem a2Gamma_two : a2Gamma 2 = 4 / 21 := by
  rw [a2Gamma_eq_minDen (by decide)]
  simp only [Nat.reduceSubDiff, a2MinDen_two, a2MinDen_one]
  norm_num

theorem a2Gamma_pos (n : ℕ) : 0 < a2Gamma n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [a2Gamma_eq_minDen hn]
    have h1 := a2MinDen_pos n
    have h2 := a2MinDen_pos (n - 1)
    positivity

private lemma a2Gamma_step (k : ℕ) : a2Gamma (k + 1) ≤ a2Gamma k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [a2Gamma_zero, a2Gamma_one]; norm_num
  · rw [a2Gamma_eq_minDen (by omega), a2Gamma_eq_minDen hk]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, a2MinDen_add_two]
    set a : ℝ := a2MinDen (r + 1)
    set b : ℝ := a2MinDen r
    have ha : 0 < a := a2MinDen_pos (r + 1)
    have hb : 0 < b := a2MinDen_pos r
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hdiff : ((1 / 2 * a + b + a) * (2 * (1 / 2 * a + b) + a)) -
        ((a + b) * (2 * a + b)) = (a + b) ^ 2 := by ring
    nlinarith [sq_nonneg (a + b)]

theorem a2Gamma_anti {m n : ℕ} (h : m ≤ n) : a2Gamma n ≤ a2Gamma m := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact (a2Gamma_step k).trans ih

/-- Uniform diameter bound $\lambda(\Delta_{\alpha_1 \dots \alpha_n}^{A_2}) \le \gamma_n$
(line 526 of `PMR_2026.tex`). -/
theorem volume_real_a2Cylinder_le_a2Gamma {n : ℕ} (u : Fin n → Bool) :
    volume.real (a2Cylinder u) ≤ a2Gamma n := by
  rw [volume_real_a2Cylinder]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hw : a2Word u = [] := List.eq_nil_of_length_eq_zero (a2Word_length u)
    rw [hw, a2Gamma_zero, a2Den_nil, a2PrevDen_nil]
    norm_num
  · rw [a2Gamma_eq_minDen hn]
    have hq1 : a2MinDen n ≤ a2Den (a2Word u) := by
      simpa [a2Word_length] using a2MinDen_le_a2Den (fun a ha ↦ isA2Digit_mem_a2Word u ha)
    have hq2 : a2MinDen (n - 1) ≤ a2PrevDen (a2Word u) := by
      have hlen : 1 ≤ (a2Word u).length := by rw [a2Word_length]; exact hn
      simpa [a2Word_length] using a2MinDen_le_a2PrevDen hlen (fun a ha ↦ isA2Digit_mem_a2Word u ha)
    have hm1 := a2MinDen_pos n
    have hm2 := a2MinDen_pos (n - 1)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma sum_volume_real_a2Cylinder (k : ℕ) :
    ∑ u : Fin k → Bool, volume.real (a2Cylinder u) = 1 / 2 := by
  have h1 : ∀ u : Fin k → Bool,
      volume.real (a2Cylinder u) =
        (1 / 2 : ℝ) * (1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
          (a2Den (a2Word u) + a2PrevDen (a2Word u)))) := by
    intro u
    rw [volume_real_a2Cylinder]
    have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
    have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
    have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
    have hd1 : (a2PrevDen (a2Word u) + a2Den (a2Word u)) *
        (a2PrevDen (a2Word u) + 2 * a2Den (a2Word u)) ≠ 0 := by positivity
    have hd2 : (a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + a2PrevDen (a2Word u)) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  simp_rw [h1, ← Finset.mul_sum, sum_a2Cylinder_weight_eq_one, mul_one]

/-! ### Stationary distribution function $f(x)$, integral identities, and Lemma 13 (`lema7`) -/

/-- Lower affine envelope update $g_k(t)$ (Eq. (9), line 467 of `PMR_2026.tex`). -/
noncomputable def a2LowerStep (k : ℕ) (t : ℝ) : ℝ :=
  t + (15 / 4 : ℝ) * (1 - t * Real.log (10 / 9)) -
    ((99 / 4 : ℝ) + (384 / 225 : ℝ) * t) * a2Gamma k

/-- Definitional unfolding of `a2LowerStep`. -/
theorem a2LowerStep_def (k : ℕ) (t : ℝ) :
    a2LowerStep k t =
      t + (15 / 4 : ℝ) * (1 - t * Real.log (10 / 9)) -
        ((99 / 4 : ℝ) + (384 / 225 : ℝ) * t) * a2Gamma k := rfl

/-- Upper affine envelope update $w_k(t)$ (Eq. (10), line 469 of `PMR_2026.tex`). -/
noncomputable def a2UpperStep (k : ℕ) (t : ℝ) : ℝ :=
  t - (15 / 4 : ℝ) * (t * Real.log (10 / 9) - 1) +
    ((99 / 4 : ℝ) + (384 / 225 : ℝ) * t) * a2Gamma k

/-- Definitional unfolding of `a2UpperStep`. -/
theorem a2UpperStep_def (k : ℕ) (t : ℝ) :
    a2UpperStep k t =
      t - (15 / 4 : ℝ) * (t * Real.log (10 / 9) - 1) +
        ((99 / 4 : ℝ) + (384 / 225 : ℝ) * t) * a2Gamma k := rfl

lemma log_ten_ninths_bounds :
    (2 / 19 : ℝ) ≤ Real.log (10 / 9) ∧ Real.log (10 / 9) ≤ 1 / 9 := by
  refine ⟨?_, ?_⟩
  · have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9)
    norm_num at h; exact h
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
    norm_num at h; exact h

private lemma log_ten_ninths_pos : 0 < Real.log (10 / 9) := by
  linarith [log_ten_ninths_bounds.1]

/-- Stationary distribution function $f(x) = \ln^{-1}(10/9) \ln \frac{5(x+1)}{3(x+2)}$
(line 660 of `PMR_2026.tex`). -/
noncomputable def a2LimitFunc (x : ℝ) : ℝ :=
  (Real.log (10 / 9))⁻¹ * Real.log (5 * (x + 1) / (3 * (x + 2)))

@[simp]
theorem a2LimitFunc_inv_two : a2LimitFunc 2⁻¹ = 0 := by
  unfold a2LimitFunc
  have h1 : 5 * ((2⁻¹ : ℝ) + 1) / (3 * ((2⁻¹ : ℝ) + 2)) = 1 := by norm_num
  rw [h1, Real.log_one, mul_zero]

theorem a2LimitFunc_half : a2LimitFunc (1 / 2) = 0 := by
  rw [one_div]; exact a2LimitFunc_inv_two

@[simp]
theorem a2LimitFunc_one : a2LimitFunc 1 = 1 := by
  unfold a2LimitFunc
  have h1 : 5 * ((1 : ℝ) + 1) / (3 * ((1 : ℝ) + 2)) = 10 / 9 := by norm_num
  rw [h1, inv_mul_cancel₀ log_ten_ninths_pos.ne']

private lemma hasDerivAt_a2LimitFunc {x : ℝ} (hx : 0 < x) :
    HasDerivAt a2LimitFunc ((Real.log (10 / 9))⁻¹ / ((x + 1) * (x + 2))) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hx2 : x + 2 ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ ↦ 5 * (t + 1)) 5 x := by
    simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).const_mul (5 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 3 * (t + 2)) 3 x := by
    simpa using ((hasDerivAt_id x).add_const (2 : ℝ)).const_mul (3 : ℝ)
  have hquot := (hnum.div hden (mul_ne_zero (by norm_num) hx2)).log
    (div_ne_zero (mul_ne_zero (by norm_num) hx1) (mul_ne_zero (by norm_num) hx2))
  have hmul := hquot.const_mul (Real.log (10 / 9))⁻¹
  convert hmul using 1
  · ext t; unfold a2LimitFunc; simp
  · dsimp only [Pi.div_apply]
    field_simp [hx1, hx2, log_ten_ninths_pos.ne']
    ring

private lemma hasDerivAt_log_ratio {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (5 * (t + 1) / (3 * (t + 2))))
      (1 / ((x + 1) * (x + 2))) x := by
  have h := (hasDerivAt_a2LimitFunc hx).const_mul (Real.log (10 / 9))
  convert h using 1
  · ext t; unfold a2LimitFunc; rw [mul_inv_cancel_left₀ log_ten_ninths_pos.ne']
  · rw [mul_div_assoc', mul_inv_cancel₀ log_ten_ninths_pos.ne']

/-- Monotonicity and $[0, 1]$ range of $f(x)$ on $I = [1/2, 1]$ (line 667 of `PMR_2026.tex`). -/
theorem a2LimitFunc_mem_Icc {x : ℝ} (hx : x ∈ a2UnitInterval) :
    0 ≤ a2LimitFunc x ∧ a2LimitFunc x ≤ 1 := by
  have hmono : MonotoneOn a2LimitFunc (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_a2LimitFunc ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        exact (hasDerivAt_a2LimitFunc ht0).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hasDerivAt_a2LimitFunc ht0).deriv]
        have hinv := inv_nonneg.mpr log_ten_ninths_pos.le
        positivity)
  have hx_pos : 0 < x := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rw [← a2LimitFunc_half]; exact hmono (by norm_num) hx_pos hx.1
  · rw [← a2LimitFunc_one]; exact hmono hx_pos (by norm_num) hx.2

/-- Integral of the stationary kernel over $[1/2, \tau]$ for $\tau \in [1/2, 1]$:
$\int_{1/2}^{\tau} \frac{dz}{(z + 1)(z + 2)} = \ln\frac{5(\tau + 1)}{3(\tau + 2)} =
\ln(10/9) \cdot f(\tau)$ (line 662 of `PMR_2026.tex`). -/
theorem integral_inv_add_one_mul_add_two {τ : ℝ} (hτ : τ ∈ a2UnitInterval) :
    ∫ z in (1 / 2 : ℝ)..τ, 1 / ((z + 1) * (z + 2)) =
      Real.log (10 / 9) * a2LimitFunc τ := by
  have hle : (1 / 2 : ℝ) ≤ τ := hτ.1
  have hint : IntervalIntegrable (fun z : ℝ ↦ 1 / ((z + 1) * (z + 2))) volume (1 / 2) τ := by
    refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
    rw [Set.uIcc_of_le hle] at hz
    have hz1 : z + 1 ≠ 0 := by linarith [hz.1]
    have hz2 : z + 2 ≠ 0 := by linarith [hz.1]
    exact (continuousAt_const.div
      ((continuousAt_id.add continuousAt_const).mul (continuousAt_id.add continuousAt_const))
      (mul_ne_zero hz1 hz2)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ hasDerivAt_log_ratio (by rw [Set.uIcc_of_le hle] at hz; linarith [hz.1])) hint]
  have hhalf : Real.log (5 * ((1 / 2 : ℝ) + 1) / (3 * ((1 / 2 : ℝ) + 2))) = 0 := by
    have h1 : 5 * ((1 / 2 : ℝ) + 1) / (3 * ((1 / 2 : ℝ) + 2)) = 1 := by norm_num
    rw [h1, Real.log_one]
  rw [hhalf, sub_zero]
  unfold a2LimitFunc
  rw [mul_inv_cancel_left₀ log_ten_ninths_pos.ne']

/-- Total integral of the stationary kernel over $I = [1/2, 1]$ equals $\ln(10/9)$. -/
private theorem integral_inv_add_one_mul_add_two_unit :
    ∫ z in (1 / 2 : ℝ)..(1 : ℝ), 1 / ((z + 1) * (z + 2)) = Real.log (10 / 9) := by
  rw [integral_inv_add_one_mul_add_two ⟨by norm_num, le_rfl⟩, a2LimitFunc_one, mul_one]

/-- Continuity of $x \mapsto f_n'(x)$ on $I = [1/2, 1]$. -/
lemma continuousOn_derivWithin_a2DistFunc (n : ℕ) :
    ContinuousOn (derivWithin (a2DistFunc n) a2UnitInterval) a2UnitInterval := by
  have hcont : ContinuousOn (fun t : ℝ ↦
      ∑ u : Fin n → Bool, 2 / (a2Den (a2Word u) + t * a2PrevDen (a2Word u)) ^ 2)
      a2UnitInterval := by
    intro t ht
    have hterm : ∀ u : Fin n → Bool,
        ContinuousAt (fun r : ℝ ↦ 2 / (a2Den (a2Word u) + r * a2PrevDen (a2Word u)) ^ 2) t := by
      intro u
      have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
      have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
      have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
      have hqt : 0 < a2Den (a2Word u) + t * a2PrevDen (a2Word u) := by
        linarith [mul_nonneg (by linarith [ht.1] : 0 ≤ t) hqp]
      exact continuousAt_const.div
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
        (sq_pos_of_pos hqt).ne'
    have hsum : ∀ s : Finset (Fin n → Bool),
        ContinuousAt
          (fun r : ℝ ↦ ∑ u ∈ s, 2 / (a2Den (a2Word u) + r * a2PrevDen (a2Word u)) ^ 2) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        have h_eq : (fun r : ℝ ↦
            ∑ u ∈ insert a s, 2 / (a2Den (a2Word u) + r * a2PrevDen (a2Word u)) ^ 2) =
            fun r : ℝ ↦ 2 / (a2Den (a2Word a) + r * a2PrevDen (a2Word a)) ^ 2 +
              ∑ u ∈ s, 2 / (a2Den (a2Word u) + r * a2PrevDen (a2Word u)) ^ 2 := by
          ext r; exact Finset.sum_insert ha
        rw [h_eq]
        exact (hterm a).add ih
    exact (hsum Finset.univ).continuousWithinAt
  exact hcont.congr fun t ht ↦ derivWithin_a2DistFunc_eq_sum n ht

/-- Integral of $f_n'(z)$ over $[1/2, \tau]$ equals $f_n(\tau)$ for $\tau \in [1/2, 1]$. -/
theorem integral_derivWithin_a2DistFunc (n : ℕ) {τ : ℝ} (hτ : τ ∈ a2UnitInterval) :
    ∫ z in (1 / 2 : ℝ)..τ, derivWithin (a2DistFunc n) a2UnitInterval z = a2DistFunc n τ := by
  have hle : (1 / 2 : ℝ) ≤ τ := hτ.1
  have hint : IntervalIntegrable (derivWithin (a2DistFunc n) a2UnitInterval) volume (1 / 2) τ :=
    ((continuousOn_derivWithin_a2DistFunc n).mono
      (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hle
  have hderiv : ∀ z ∈ uIcc (1 / 2) τ,
      HasDerivAt (a2DistSmooth n) (derivWithin (a2DistFunc n) a2UnitInterval z) z := by
    intro z hz
    rw [Set.uIcc_of_le hle] at hz
    have hzI : z ∈ a2UnitInterval := ⟨hz.1, hz.2.trans hτ.2⟩
    have hd := (hasDerivAt_a2DistSmooth n (x := z) (by linarith [hz.1])).differentiableAt.hasDerivAt
    have heq : deriv (a2DistSmooth n) z = derivWithin (a2DistFunc n) a2UnitInterval z := by
      rw [deriv_a2DistSmooth n (by linarith [hz.1]), derivWithin_a2DistFunc_eq_sum n hzI]
    rwa [heq] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : a2DistSmooth n τ = a2DistFunc n τ := (eqOn_a2DistFunc_a2DistSmooth n hτ).symm
  have h2 : a2DistSmooth n (1 / 2) = a2DistFunc n (1 / 2) :=
    (eqOn_a2DistFunc_a2DistSmooth n ⟨le_rfl, by norm_num⟩).symm
  rw [h1, h2, a2DistFunc_half, sub_zero]

/-- Bounds $C_1 \le \ln^{-1}(10/9) \le C_2$ (Eq. (12) / `eqit`, line 484 of `PMR_2026.tex`). -/
theorem envelope_constants_bounds {C₁ C₂ : ℝ} {m : ℕ}
    (hm : ∀ x ∈ a2UnitInterval,
      C₁ / ((x + 1) * (x + 2)) ≤ derivWithin (a2DistFunc m) a2UnitInterval x ∧
        derivWithin (a2DistFunc m) a2UnitInterval x ≤ C₂ / ((x + 1) * (x + 2))) :
    C₁ ≤ (Real.log (10 / 9))⁻¹ ∧ (Real.log (10 / 9))⁻¹ ≤ C₂ := by
  have hint_fn : IntervalIntegrable (derivWithin (a2DistFunc m) a2UnitInterval) volume (1 / 2) 1 :=
    (continuousOn_derivWithin_a2DistFunc m).intervalIntegrable_of_Icc (by norm_num)
  have hint_ker : IntervalIntegrable (fun z : ℝ ↦ 1 / ((z + 1) * (z + 2))) volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz
    have hz1 : z + 1 ≠ 0 := by linarith [hz.1]
    have hz2 : z + 2 ≠ 0 := by linarith [hz.1]
    exact (continuousAt_const.div
      ((continuousAt_id.add continuousAt_const).mul (continuousAt_id.add continuousAt_const))
      (mul_ne_zero hz1 hz2)).continuousWithinAt
  have hlo : ∫ z in (1 / 2 : ℝ)..(1 : ℝ), C₁ * (1 / ((z + 1) * (z + 2))) ≤
      ∫ z in (1 / 2 : ℝ)..(1 : ℝ), derivWithin (a2DistFunc m) a2UnitInterval z := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_ker.const_mul C₁) hint_fn
      fun z hz ↦ ?_
    have h := (hm z hz).1
    have heq : C₁ * (1 / ((z + 1) * (z + 2))) = C₁ / ((z + 1) * (z + 2)) := by ring
    linarith
  have hhi : ∫ z in (1 / 2 : ℝ)..(1 : ℝ), derivWithin (a2DistFunc m) a2UnitInterval z ≤
      ∫ z in (1 / 2 : ℝ)..(1 : ℝ), C₂ * (1 / ((z + 1) * (z + 2))) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_fn (hint_ker.const_mul C₂)
      fun z hz ↦ ?_
    have h := (hm z hz).2
    have heq : C₂ * (1 / ((z + 1) * (z + 2))) = C₂ / ((z + 1) * (z + 2)) := by ring
    linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_add_one_mul_add_two_unit,
    integral_derivWithin_a2DistFunc m ⟨by norm_num, le_rfl⟩, a2DistFunc_one] at hlo hhi
  refine ⟨?_, ?_⟩
  · rw [← one_div, le_div_iff₀ log_ten_ninths_pos]
    exact hlo
  · rw [← one_div, div_le_iff₀ log_ten_ninths_pos]
    exact hhi

private lemma mobius_mem_a2Cylinder {k : ℕ} (u : Fin k → Bool) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    (a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
      (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ∈ a2Cylinder u := by
  rw [a2Cylinder_eq_symmIcc, symmIcc_def, Set.mem_Icc]
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have h1_eq : finContFract (a2Word u ++ [1]) =
      (a2Num (a2Word u) + a2PrevNum (a2Word u)) /
        (a2Den (a2Word u) + a2PrevDen (a2Word u)) := by
    rw [finContFract_append_singleton hw (by norm_num)]
    ring
  have h2_eq : finContFract (a2Word u ++ [2]) =
      (a2Num (a2Word u) + (1 / 2 : ℝ) * a2PrevNum (a2Word u)) /
        (a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) := by
    have hlist : a2Word u ++ [2] = a2Word u ++ [(1 / 2 : ℝ)⁻¹] := by norm_num
    rw [hlist, finContFract_append_inv hw (by norm_num)]
  rw [h1_eq, h2_eq]
  set p : ℝ := a2Num (a2Word u)
  set pp : ℝ := a2PrevNum (a2Word u)
  set q : ℝ := a2Den (a2Word u)
  set qp : ℝ := a2PrevDen (a2Word u)
  have hq : 0 < q := a2Den_pos hw
  have hqp : 0 ≤ qp := a2PrevDen_nonneg hw
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hd_half : 0 < q + (1 / 2 : ℝ) * qp := by linarith
  have hd_one : 0 < q + qp := by linarith
  have hd_x : 0 < q + x * qp := by nlinarith
  have hcass : p * qp - q * pp = (-1 : ℝ) ^ (k + 1) := by
    have h := a2Num_mul_a2PrevDen_sub (a2Word u)
    rw [a2Word_length] at h; exact h
  have hdiff1 : (p + pp) / (q + qp) - (p + x * pp) / (q + x * qp) =
      (x - 1) * (-1 : ℝ) ^ (k + 1) / ((q + qp) * (q + x * qp)) := by
    rw [div_sub_div _ _ hd_one.ne' hd_x.ne', div_eq_div_iff (mul_ne_zero hd_one.ne' hd_x.ne')
      (mul_ne_zero hd_one.ne' hd_x.ne')]
    calc ((p + pp) * (q + x * qp) - (q + qp) * (p + x * pp)) * ((q + qp) * (q + x * qp))
        = (x - 1) * (p * qp - q * pp) * ((q + qp) * (q + x * qp)) := by ring
      _ = (x - 1) * (-1 : ℝ) ^ (k + 1) * ((q + qp) * (q + x * qp)) := by rw [hcass]
  have hdiff2 : (p + (1 / 2 : ℝ) * pp) / (q + (1 / 2 : ℝ) * qp) - (p + x * pp) / (q + x * qp) =
      (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) / ((q + (1 / 2 : ℝ) * qp) * (q + x * qp)) := by
    rw [div_sub_div _ _ hd_half.ne' hd_x.ne', div_eq_div_iff (mul_ne_zero hd_half.ne' hd_x.ne')
      (mul_ne_zero hd_half.ne' hd_x.ne')]
    calc ((p + 1 / 2 * pp) * (q + x * qp) - (q + 1 / 2 * qp) * (p + x * pp)) *
          ((q + 1 / 2 * qp) * (q + x * qp))
        = (x - 1 / 2) * (p * qp - q * pp) * ((q + 1 / 2 * qp) * (q + x * qp)) := by ring
      _ = (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) * ((q + 1 / 2 * qp) * (q + x * qp)) := by rw [hcass]
  rcases Nat.even_or_odd (k + 1) with hev | hodd
  · have hpow : (-1 : ℝ) ^ (k + 1) = 1 := hev.neg_one_pow
    have h1 : (p + pp) / (q + qp) ≤ (p + x * pp) / (q + x * qp) := by
      have hnum : (x - 1) * (-1 : ℝ) ^ (k + 1) ≤ 0 := by rw [hpow]; linarith [hx.2]
      have hdiv : (x - 1) * (-1 : ℝ) ^ (k + 1) / ((q + qp) * (q + x * qp)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hd_one hd_x).le
      linarith
    have h2 : (p + x * pp) / (q + x * qp) ≤
        (p + (1 / 2 : ℝ) * pp) / (q + (1 / 2 : ℝ) * qp) := by
      have hnum : 0 ≤ (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) := by rw [hpow]; linarith [hx.1]
      have hdiv : 0 ≤ (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) / ((q + (1 / 2 : ℝ) * qp) * (q + x * qp)) :=
        div_nonneg hnum (mul_pos hd_half hd_x).le
      linarith
    exact ⟨min_le_of_left_le h1, le_max_of_le_right h2⟩
  · have hpow : (-1 : ℝ) ^ (k + 1) = -1 := hodd.neg_one_pow
    have h1 : (p + (1 / 2 : ℝ) * pp) / (q + (1 / 2 : ℝ) * qp) ≤
        (p + x * pp) / (q + x * qp) := by
      have hnum : (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) ≤ 0 := by rw [hpow]; linarith [hx.1]
      have hdiv : (x - 1 / 2) * (-1 : ℝ) ^ (k + 1) / ((q + (1 / 2 : ℝ) * qp) * (q + x * qp)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hd_half hd_x).le
      linarith
    have h2 : (p + x * pp) / (q + x * qp) ≤ (p + pp) / (q + qp) := by
      have hnum : 0 ≤ (x - 1) * (-1 : ℝ) ^ (k + 1) := by rw [hpow]; linarith [hx.2]
      have hdiv : 0 ≤ (x - 1) * (-1 : ℝ) ^ (k + 1) / ((q + qp) * (q + x * qp)) :=
        div_nonneg hnum (mul_pos hd_one hd_x).le
      linarith
    exact ⟨min_le_of_right_le h1, le_max_of_le_left h2⟩

private lemma volume_real_a2Cylinder_le_inv_sq {k : ℕ} (u : Fin k → Bool)
    {x : ℝ} (hx : x ∈ a2UnitInterval) :
    volume.real (a2Cylinder u) ≤
      1 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 := by
  rw [volume_real_a2Cylinder]
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hden1 : 0 < (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 := by positivity
  refine one_div_le_one_div_of_le hden1 ?_
  have hx_le : a2Den (a2Word u) + x * a2PrevDen (a2Word u) ≤
      a2Den (a2Word u) + a2PrevDen (a2Word u) := by nlinarith [hx.2]
  have hsq : (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2 ≤
      (a2Den (a2Word u) + a2PrevDen (a2Word u)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hx_le 2
  nlinarith

private lemma kernel_deriv_bound {z : ℝ} (hz : z ∈ a2UnitInterval) :
    ‖1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2‖ ≤ 64 / 225 := by
  have hz1 : 0 < z + 1 := by linarith [hz.1]
  have hz2 : 0 < z + 2 := by linarith [hz.1]
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
  · set t : ℝ := z - 1 / 2
    have ht : 0 ≤ t := sub_nonneg.mpr hz.1
    have hpoly : 0 ≤ 64 * t ^ 4 + 512 * t ^ 3 + 1504 * t ^ 2 + 1470 * t := by positivity
    have hident : 64 * (z + 1) ^ 2 * (z + 2) ^ 2 - 225 * ((z + 2) ^ 2 - (z + 1) ^ 2) =
        64 * t ^ 4 + 512 * t ^ 3 + 1504 * t ^ 2 + 1470 * t := by
      dsimp [t]; ring
    have hd : (z + 1) ^ 2 * (z + 2) ^ 2 ≠ 0 := by positivity
    rw [div_sub_div _ _ (sq_pos_of_pos hz1).ne' (sq_pos_of_pos hz2).ne',
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hz1) (by nlinarith))

private noncomputable def a2CylLo (w : List ℝ) : ℝ :=
  min ((a2Num w + a2PrevNum w) / (a2Den w + a2PrevDen w))
    ((a2Num w + (1 / 2 : ℝ) * a2PrevNum w) / (a2Den w + (1 / 2 : ℝ) * a2PrevDen w))

private noncomputable def a2CylHi (w : List ℝ) : ℝ :=
  max ((a2Num w + a2PrevNum w) / (a2Den w + a2PrevDen w))
    ((a2Num w + (1 / 2 : ℝ) * a2PrevNum w) / (a2Den w + (1 / 2 : ℝ) * a2PrevDen w))

private lemma a2Cylinder_eq_Icc_lo_hi {k : ℕ} (u : Fin k → Bool) :
    a2Cylinder u = Icc (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) := by
  rw [a2Cylinder_eq_symmIcc, symmIcc_def]
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have h1_eq : finContFract (a2Word u ++ [1]) =
      (a2Num (a2Word u) + a2PrevNum (a2Word u)) /
        (a2Den (a2Word u) + a2PrevDen (a2Word u)) := by
    rw [finContFract_append_singleton hw (by norm_num)]
    ring
  have h2_eq : finContFract (a2Word u ++ [2]) =
      (a2Num (a2Word u) + (1 / 2 : ℝ) * a2PrevNum (a2Word u)) /
        (a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) := by
    have hlist : a2Word u ++ [2] = a2Word u ++ [(1 / 2 : ℝ)⁻¹] := by norm_num
    rw [hlist, finContFract_append_inv hw (by norm_num)]
  rw [h1_eq, h2_eq]
  rfl

private lemma a2CylHi_sub_a2CylLo {k : ℕ} (u : Fin k → Bool) :
    a2CylHi (a2Word u) - a2CylLo (a2Word u) = volume.real (a2Cylinder u) := by
  rw [a2Cylinder_eq_Icc_lo_hi, Real.volume_real_Icc]
  exact (max_eq_left (sub_nonneg.mpr (min_le_max
    (a := (a2Num (a2Word u) + a2PrevNum (a2Word u)) / (a2Den (a2Word u) + a2PrevDen (a2Word u)))
    (b := (a2Num (a2Word u) + (1 / 2 : ℝ) * a2PrevNum (a2Word u)) /
      (a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)))))).symm

private lemma a2Cyl_subset_a2UnitInterval {k : ℕ} (u : Fin k → Bool) :
    a2Cylinder u ⊆ a2UnitInterval := by
  rintro x ⟨α, _, rfl⟩
  exact ⟨one_half_le_infA2Value α, infA2Value_le_one α⟩

private lemma a2Cyl_split {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) :
    ∃ m : ℝ, a2CylLo w ≤ m ∧ m ≤ a2CylHi w ∧
      ((a2CylLo (w ++ [1 / 2]) = a2CylLo w ∧ a2CylHi (w ++ [1 / 2]) = m ∧
        a2CylLo (w ++ [1]) = m ∧ a2CylHi (w ++ [1]) = a2CylHi w) ∨
       (a2CylLo (w ++ [1 / 2]) = m ∧ a2CylHi (w ++ [1 / 2]) = a2CylHi w ∧
        a2CylLo (w ++ [1]) = a2CylLo w ∧ a2CylHi (w ++ [1]) = m)) := by
  set p : ℝ := a2Num w
  set pp : ℝ := a2PrevNum w
  set q : ℝ := a2Den w
  set qp : ℝ := a2PrevDen w
  have hq : 0 < q := a2Den_pos hw
  have hqp : 0 ≤ qp := a2PrevDen_nonneg hw
  have hcass : p * qp - q * pp = (-1 : ℝ) ^ (w.length + 1) := a2Num_mul_a2PrevDen_sub w
  set e1 : ℝ := (p + pp) / (q + qp)
  set e2 : ℝ := (p + (1 / 2 : ℝ) * pp) / (q + (1 / 2 : ℝ) * qp)
  set m : ℝ := (p + (2 / 3 : ℝ) * pp) / (q + (2 / 3 : ℝ) * qp)
  have hd1 : 0 < q + qp := by linarith
  have hd2 : 0 < q + (1 / 2 : ℝ) * qp := by linarith
  have hdm : 0 < q + (2 / 3 : ℝ) * qp := by linarith
  have hhalf_e1 : (a2Num (w ++ [1 / 2]) + a2PrevNum (w ++ [1 / 2])) /
      (a2Den (w ++ [1 / 2]) + a2PrevDen (w ++ [1 / 2])) = m := by
    simp only [a2Num_append_singleton, a2PrevNum_append_singleton,
      a2Den_append_singleton, a2PrevDen_append_singleton]
    dsimp [m, p, pp, q, qp]
    have h1 : (1 / 2 : ℝ) * a2Den w + a2PrevDen w + a2Den w ≠ 0 := by linarith
    field_simp [h1, hdm.ne']; ring
  have hhalf_e2 : (a2Num (w ++ [1 / 2]) + (1 / 2 : ℝ) * a2PrevNum (w ++ [1 / 2])) /
      (a2Den (w ++ [1 / 2]) + (1 / 2 : ℝ) * a2PrevDen (w ++ [1 / 2])) = e1 := by
    simp only [a2Num_append_singleton, a2PrevNum_append_singleton,
      a2Den_append_singleton, a2PrevDen_append_singleton]
    dsimp [e1, p, pp, q, qp]
    have hnum : a2Num w * (1 / 2) + a2PrevNum w + 1 / 2 * a2Num w = a2Num w + a2PrevNum w := by
      ring
    have hden : a2Den w * (1 / 2) + a2PrevDen w + 1 / 2 * a2Den w = a2Den w + a2PrevDen w := by
      ring
    rw [hnum, hden]
  have hone_e1 : (a2Num (w ++ [1]) + a2PrevNum (w ++ [1])) /
      (a2Den (w ++ [1]) + a2PrevDen (w ++ [1])) = e2 := by
    simp only [a2Num_append_singleton, a2PrevNum_append_singleton,
      a2Den_append_singleton, a2PrevDen_append_singleton]
    dsimp [e2, p, pp, q, qp]
    have h1 : 1 * a2Den w + a2PrevDen w + a2Den w ≠ 0 := by linarith
    field_simp [h1, hd2.ne']; ring
  have hone_e2 : (a2Num (w ++ [1]) + (1 / 2 : ℝ) * a2PrevNum (w ++ [1])) /
      (a2Den (w ++ [1]) + (1 / 2 : ℝ) * a2PrevDen (w ++ [1])) = m := by
    simp only [a2Num_append_singleton, a2PrevNum_append_singleton,
      a2Den_append_singleton, a2PrevDen_append_singleton]
    dsimp [m, p, pp, q, qp]
    have h1 : 1 * a2Den w + a2PrevDen w + (1 / 2 : ℝ) * a2Den w ≠ 0 := by linarith
    field_simp [h1, hdm.ne']; ring
  have hd_em : m - e1 =
      (1 / 3 : ℝ) * (-1 : ℝ) ^ (w.length + 1) / ((q + (2 / 3 : ℝ) * qp) * (q + qp)) := by
    dsimp [m, e1]
    rw [div_sub_div _ _ hdm.ne' hd1.ne', div_eq_div_iff (mul_ne_zero hdm.ne' hd1.ne')
      (mul_ne_zero hdm.ne' hd1.ne')]
    calc ((p + 2 / 3 * pp) * (q + qp) - (q + 2 / 3 * qp) * (p + pp)) *
          ((q + 2 / 3 * qp) * (q + qp))
        = (1 / 3 : ℝ) * (p * qp - q * pp) * ((q + 2 / 3 * qp) * (q + qp)) := by ring
      _ = (1 / 3 : ℝ) * (-1 : ℝ) ^ (w.length + 1) * ((q + 2 / 3 * qp) * (q + qp)) := by rw [hcass]
  have hd_me2 : e2 - m =
      (1 / 6 : ℝ) * (-1 : ℝ) ^ (w.length + 1) /
        ((q + (1 / 2 : ℝ) * qp) * (q + (2 / 3 : ℝ) * qp)) := by
    dsimp [e2, m]
    rw [div_sub_div _ _ hd2.ne' hdm.ne', div_eq_div_iff (mul_ne_zero hd2.ne' hdm.ne')
      (mul_ne_zero hd2.ne' hdm.ne')]
    calc ((p + 1 / 2 * pp) * (q + 2 / 3 * qp) - (q + 1 / 2 * qp) * (p + 2 / 3 * pp)) *
          ((q + 1 / 2 * qp) * (q + 2 / 3 * qp))
        = (1 / 6 : ℝ) * (p * qp - q * pp) * ((q + 1 / 2 * qp) * (q + 2 / 3 * qp)) := by ring
      _ = (1 / 6 : ℝ) * (-1 : ℝ) ^ (w.length + 1) * ((q + 1 / 2 * qp) * (q + 2 / 3 * qp)) := by
          rw [hcass]
  refine ⟨m, ?_, ?_, ?_⟩
  all_goals rcases Nat.even_or_odd (w.length + 1) with hev | hodd
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = 1 := hev.neg_one_pow
    have h1 : e1 ≤ m := by
      have : 0 ≤ m - e1 := by rw [hd_em, hpow]; positivity
      linarith
    have h2 : m ≤ e2 := by
      have : 0 ≤ e2 - m := by rw [hd_me2, hpow]; positivity
      linarith
    change min e1 e2 ≤ m; rw [min_eq_left (h1.trans h2)]; exact h1
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = -1 := hodd.neg_one_pow
    have h1 : m ≤ e1 := by
      have : m - e1 ≤ 0 := by
        rw [hd_em, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hdm hd1).le
      linarith
    have h2 : e2 ≤ m := by
      have : e2 - m ≤ 0 := by
        rw [hd_me2, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hd2 hdm).le
      linarith
    change min e1 e2 ≤ m; rw [min_eq_right (h2.trans h1)]; exact h2
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = 1 := hev.neg_one_pow
    have h1 : e1 ≤ m := by
      have : 0 ≤ m - e1 := by rw [hd_em, hpow]; positivity
      linarith
    have h2 : m ≤ e2 := by
      have : 0 ≤ e2 - m := by rw [hd_me2, hpow]; positivity
      linarith
    change m ≤ max e1 e2; rw [max_eq_right (h1.trans h2)]; exact h2
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = -1 := hodd.neg_one_pow
    have h1 : m ≤ e1 := by
      have : m - e1 ≤ 0 := by
        rw [hd_em, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hdm hd1).le
      linarith
    have h2 : e2 ≤ m := by
      have : e2 - m ≤ 0 := by
        rw [hd_me2, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hd2 hdm).le
      linarith
    change m ≤ max e1 e2; rw [max_eq_left (h2.trans h1)]; exact h1
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = 1 := hev.neg_one_pow
    have h1 : e1 ≤ m := by
      have : 0 ≤ m - e1 := by rw [hd_em, hpow]; positivity
      linarith
    have h2 : m ≤ e2 := by
      have : 0 ≤ e2 - m := by rw [hd_me2, hpow]; positivity
      linarith
    left
    dsimp [a2CylLo, a2CylHi]
    rw [hhalf_e1, hhalf_e2, hone_e1, hone_e2]
    change min m e1 = min e1 e2 ∧ max m e1 = m ∧ min e2 m = m ∧ max e2 m = max e1 e2
    rw [min_eq_right h1, min_eq_left (h1.trans h2), max_eq_left h1, min_eq_right h2,
      max_eq_left h2, max_eq_right (h1.trans h2)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hpow : (-1 : ℝ) ^ (w.length + 1) = -1 := hodd.neg_one_pow
    have h1 : m ≤ e1 := by
      have : m - e1 ≤ 0 := by
        rw [hd_em, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hdm hd1).le
      linarith
    have h2 : e2 ≤ m := by
      have : e2 - m ≤ 0 := by
        rw [hd_me2, hpow]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hd2 hdm).le
      linarith
    right
    dsimp [a2CylLo, a2CylHi]
    rw [hhalf_e1, hhalf_e2, hone_e1, hone_e2]
    change min m e1 = m ∧ max m e1 = max e1 e2 ∧ min e2 m = min e1 e2 ∧ max e2 m = m
    rw [min_eq_left h1, max_eq_right h1, max_eq_left (h2.trans h1), min_eq_left h2,
      min_eq_right (h2.trans h1), max_eq_right h2]
    exact ⟨rfl, rfl, rfl, rfl⟩

private lemma integral_sum_a2Cylinder {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : ContinuousOn g a2UnitInterval) :
    ∫ z in (1 / 2 : ℝ)..(1 : ℝ), g z =
      ∑ u : Fin k → Bool,
        ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), g z := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction r with
  | zero =>
    symm
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
    have hw_true : a2Word ((Equiv.funUnique (Fin 1) Bool).symm true) = [1] := by
      rw [a2Word_one]; exact congrArg (fun b ↦ [a2Digit b]) rfl
    have hw_false : a2Word ((Equiv.funUnique (Fin 1) Bool).symm false) = [1 / 2] := by
      rw [a2Word_one]; exact congrArg (fun b ↦ [a2Digit b]) rfl
    rw [hw_true, hw_false]
    have hlo0 : a2CylLo [1 / 2] = 2 / 3 := by
      unfold a2CylLo
      simp only [a2Num_cons, a2Den_nil, a2PrevNum_singleton, a2Den_singleton, a2PrevDen_singleton]
      norm_num
    have hhi0 : a2CylHi [1 / 2] = 1 := by
      unfold a2CylHi
      simp only [a2Num_cons, a2Den_nil, a2PrevNum_singleton, a2Den_singleton, a2PrevDen_singleton]
      norm_num
    have hlo1 : a2CylLo [1] = 1 / 2 := by
      unfold a2CylLo
      simp only [a2Num_cons, a2Den_nil, a2PrevNum_singleton, a2Den_singleton, a2PrevDen_singleton]
      norm_num
    have hhi1 : a2CylHi [1] = 2 / 3 := by
      unfold a2CylHi
      simp only [a2Num_cons, a2Den_nil, a2PrevNum_singleton, a2Den_singleton, a2PrevDen_singleton]
      norm_num
    rw [hlo0, hhi0, hlo1, hhi1]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num))
      ((hg.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num))
  | succ r ih =>
    rw [ih (by omega), ← (Fin.snocEquiv (fun _ : Fin (r + 2) ↦ Bool)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro v _
    have hword : ∀ b : Bool, a2Word (Fin.snoc v b) = a2Word v ++ [a2Digit b] := by
      intro b; rw [a2Word_succ_append]; simp [Fin.init_snoc]
    rw [hword true, hword false, a2Digit_true, a2Digit_false]
    have hsub : Icc (a2CylLo (a2Word v)) (a2CylHi (a2Word v)) ⊆ a2UnitInterval := by
      rw [← a2Cylinder_eq_Icc_lo_hi]
      exact a2Cyl_subset_a2UnitInterval v
    obtain ⟨m, hm1, hm2, hcases⟩ := a2Cyl_split (fun a ha ↦ pos_mem_a2Word v ha)
    have hlo_ge : (1 / 2 : ℝ) ≤ a2CylLo (a2Word v) := (hsub ⟨le_rfl, hm1.trans hm2⟩).1
    have hhi_le : a2CylHi (a2Word v) ≤ 1 := (hsub ⟨hm1.trans hm2, le_rfl⟩).2
    have hi1 : IntervalIntegrable g volume (a2CylLo (a2Word v)) m :=
      (hg.mono (Icc_subset_Icc hlo_ge (hm2.trans hhi_le))).intervalIntegrable_of_Icc hm1
    have hi2 : IntervalIntegrable g volume m (a2CylHi (a2Word v)) :=
      (hg.mono (Icc_subset_Icc (hlo_ge.trans hm1) hhi_le)).intervalIntegrable_of_Icc hm2
    rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · rw [ha, hb, hc, hd, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    · rw [ha, hb, hc, hd]
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

/-- **Lemma 13 (`lema7`)** (lines 461–591 of `PMR_2026.tex`):
If for positive constants $C_1, C_2 > 0$ and $m \ge 2$ one has
$\frac{C_1}{(x+1)(x+2)} \le f_m'(x) \le \frac{C_2}{(x+1)(x+2)}$ for all $x \in I$,
then for every $k \in \mathbb{N}$ and all $x \in I$,
$\frac{g_k(C_1)}{(x+1)(x+2)} \le f_{m+k}'(x) \le \frac{w_k(C_2)}{(x+1)(x+2)}$. -/
theorem derivWithin_a2DistFunc_contraction {C₁ C₂ : ℝ} {m : ℕ} (hm2 : 2 ≤ m)
    (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hm : ∀ x ∈ a2UnitInterval,
      C₁ / ((x + 1) * (x + 2)) ≤ derivWithin (a2DistFunc m) a2UnitInterval x ∧
        derivWithin (a2DistFunc m) a2UnitInterval x ≤ C₂ / ((x + 1) * (x + 2)))
    (k : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2LowerStep k C₁ / ((x + 1) * (x + 2)) ≤
      derivWithin (a2DistFunc (m + k)) a2UnitInterval x ∧
    derivWithin (a2DistFunc (m + k)) a2UnitInterval x ≤
      a2UpperStep k C₂ / ((x + 1) * (x + 2)) := by
  have hk_iter : ∀ r : ℕ, ∀ y ∈ a2UnitInterval,
      C₁ / ((y + 1) * (y + 2)) ≤ derivWithin (a2DistFunc (m + r)) a2UnitInterval y ∧
        derivWithin (a2DistFunc (m + r)) a2UnitInterval y ≤ C₂ / ((y + 1) * (y + 2)) := by
    intro r
    induction r with
    | zero => simpa using hm
    | succ r ihr =>
      intro y hy
      rw [← Nat.add_assoc]
      have hcomm : ∀ z ∈ a2UnitInterval,
          C₁ / ((1 + z) * (2 + z)) ≤ derivWithin (a2DistFunc (m + r)) a2UnitInterval z ∧
            derivWithin (a2DistFunc (m + r)) a2UnitInterval z ≤ C₂ / ((1 + z) * (2 + z)) := by
        intro z hz; simpa [add_comm] using ihr z hz
      have res := derivWithin_a2DistFunc_invariant_bounds hcomm hy
      simpa [add_comm] using res
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨hlo, hhi⟩ := hm x hx
    have hg0 : a2LowerStep 0 C₁ ≤ C₁ := by
      unfold a2LowerStep; rw [a2Gamma_zero]; have hlog := log_ten_ninths_pos; nlinarith
    have hw0 : C₂ ≤ a2UpperStep 0 C₂ := by
      unfold a2UpperStep; rw [a2Gamma_zero]; have hlog := log_ten_ninths_bounds.2; nlinarith
    have hden : 0 < (x + 1) * (x + 2) := by nlinarith [hx.1]
    exact ⟨(div_le_div_of_nonneg_right hg0 hden.le).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right hw0 hden.le)⟩
  · have h15_4 : (15 / 4 : ℝ) ≤ (x + 1) * (x + 2) := by nlinarith [hx.1]
    have hden_pos : 0 < (x + 1) * (x + 2) := by linarith
    -- Lower bound via `φ_n(y) = f_n'(y) - C₁ / ((y + 1)(y + 2))`
    have h_lower : a2LowerStep k C₁ / ((x + 1) * (x + 2)) ≤
        derivWithin (a2DistFunc (m + k)) a2UnitInterval x := by
      set A : ℝ := (1 - C₁ * Real.log (10 / 9)) -
        ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁) * a2Gamma k
      by_cases hA : 0 ≤ A
      · set φ : ℕ → ℝ → ℝ := fun n y ↦
          derivWithin (a2DistFunc n) a2UnitInterval y - C₁ / ((y + 1) * (y + 2))
        have hφ_rec : ∀ n : ℕ, ∀ y ∈ a2UnitInterval,
            φ (n + 1) y = φ n (1 / (1 / 2 + y)) * (1 / (1 / 2 + y) ^ 2) +
              φ n (1 / (1 + y)) * (1 / (1 + y) ^ 2) := by
          intro n y hy
          dsimp [φ]
          rw [derivWithin_a2DistFunc_succ n hy, stationary_kernel_transfer C₁ y hy]
          ring
        have hφ_iter : φ (m + k) x =
            ∑ u : Fin k → Bool,
              φ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                (1 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2) := by
          rw [Nat.add_comm]
          exact transfer_operator_iterate hφ_rec k m hx
        have hφ_nonneg : ∀ z ∈ a2UnitInterval, 0 ≤ φ m z := fun z hz ↦ sub_nonneg.mpr (hm z hz).1
        have hφ_cyl_ge : ∑ u : Fin k → Bool,
            φ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
              volume.real (a2Cylinder u) ≤ φ (m + k) x := by
          rw [hφ_iter]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hu_mem : (a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ∈ a2UnitInterval :=
            a2Cyl_subset_a2UnitInterval u (mobius_mem_a2Cylinder u hx)
          exact mul_le_mul_of_nonneg_left (volume_real_a2Cylinder_le_inv_sq u hx)
            (hφ_nonneg _ hu_mem)
        have hφ_deriv : ∀ z ∈ a2UnitInterval,
            HasDerivWithinAt (φ m)
              (derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z -
                C₁ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)) a2UnitInterval z := by
          intro z hz
          have hz0 : 0 < z := by have := hz.1; linarith
          have hd1 : HasDerivWithinAt (derivWithin (a2DistFunc m) a2UnitInterval)
              (derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z)
              a2UnitInterval z := by
            refine DifferentiableWithinAt.hasDerivWithinAt ?_
            have heqOn : EqOn (derivWithin (a2DistFunc m) a2UnitInterval) (deriv (a2DistSmooth m))
                a2UnitInterval := fun t ht ↦ by
              rw [derivWithin_a2DistFunc_eq_sum m ht, deriv_a2DistSmooth m (by linarith [ht.1])]
            have hdiff := (hasDerivAt_deriv_a2DistSmooth m hz0).differentiableAt
            exact hdiff.differentiableWithinAt.congr heqOn (heqOn hz)
          have hz1 : z + 1 ≠ 0 := by linarith
          have hz2 : z + 2 ≠ 0 := by linarith
          have hd2 : HasDerivAt (fun t : ℝ ↦ C₁ / ((t + 1) * (t + 2)))
              (C₁ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)) z := by
            have hd_a : HasDerivAt (fun t : ℝ ↦ t + 1) 1 z := by
              simpa using (hasDerivAt_id z).add_const (1 : ℝ)
            have hd_b : HasDerivAt (fun t : ℝ ↦ t + 2) 1 z := by
              simpa using (hasDerivAt_id z).add_const (2 : ℝ)
            have hden : HasDerivAt (fun t : ℝ ↦ (t + 1) * (t + 2)) ((z + 2) + (z + 1)) z :=
              (hd_a.mul hd_b).congr_deriv (by ring)
            have hq := (hasDerivAt_const z C₁).div hden (mul_ne_zero hz1 hz2)
            convert hq using 1
            field_simp [hz1, hz2]; ring
          exact hd1.sub hd2.hasDerivWithinAt
        have hφ_lip : ∀ z ∈ a2UnitInterval,
            ‖derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z -
              C₁ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)‖ ≤
              (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁ := by
          intro z hz
          calc
            ‖derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z -
                C₁ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)‖ ≤
              ‖derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z‖ +
                ‖C₁ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)‖ := norm_sub_le _ _
            _ ≤ 33 / 8 + C₁ * (64 / 225) := by
              rw [norm_mul, Real.norm_of_nonneg hC1.le]
              exact add_le_add (abs_secondDerivWithin_a2DistFunc_le hm2 hz)
                (mul_le_mul_of_nonneg_left (kernel_deriv_bound hz) hC1.le)
            _ = (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁ := by ring
        have hφ_cont : ContinuousOn (φ m) a2UnitInterval := by
          refine (continuousOn_derivWithin_a2DistFunc m).sub fun t ht ↦ ?_
          have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
          have ht2 : t + 2 ≠ 0 := by linarith [ht.1]
          exact (continuousAt_const.div
            ((continuousAt_id.add continuousAt_const).mul
              (continuousAt_id.add continuousAt_const))
            (mul_ne_zero ht1 ht2)).continuousWithinAt
        have h_int_φ : ∫ z in (1 / 2 : ℝ)..(1 : ℝ), φ m z = 1 - C₁ * Real.log (10 / 9) := by
          have hi1 :
              IntervalIntegrable (derivWithin (a2DistFunc m) a2UnitInterval) volume (1 / 2) 1 :=
            (continuousOn_derivWithin_a2DistFunc m).intervalIntegrable_of_Icc (by norm_num)
          have hi2 :
              IntervalIntegrable (fun z : ℝ ↦ C₁ / ((z + 1) * (z + 2))) volume (1 / 2) 1 := by
            refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
            rw [Set.uIcc_of_le (by norm_num)] at hz
            have hz1 : z + 1 ≠ 0 := by linarith [hz.1]
            have hz2 : z + 2 ≠ 0 := by linarith [hz.1]
            exact (continuousAt_const.div
              ((continuousAt_id.add continuousAt_const).mul
                (continuousAt_id.add continuousAt_const))
              (mul_ne_zero hz1 hz2)).continuousWithinAt
          rw [intervalIntegral.integral_sub hi1 hi2,
            integral_derivWithin_a2DistFunc m ⟨by norm_num, le_rfl⟩, a2DistFunc_one]
          have hmul : (fun z : ℝ ↦ C₁ / ((z + 1) * (z + 2))) =
              fun z : ℝ ↦ C₁ * (1 / ((z + 1) * (z + 2))) := by ext z; ring
          rw [hmul, intervalIntegral.integral_const_mul, integral_inv_add_one_mul_add_two_unit]
        have h_mvt_sum : (∫ z in (1 / 2 : ℝ)..(1 : ℝ), φ m z) -
            ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁) * a2Gamma k ≤
            ∑ u : Fin k → Bool,
              φ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                volume.real (a2Cylinder u) := by
          rw [integral_sum_a2Cylinder hk hφ_cont]
          set L : ℝ := (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁
          have hL : 0 ≤ L := by dsimp [L]; positivity
          have h_term : ∀ u ∈ (Finset.univ : Finset (Fin k → Bool)),
              (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m z) -
                L * a2Gamma k * volume.real (a2Cylinder u) ≤
              φ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                volume.real (a2Cylinder u) := by
            intro u _
            set ux : ℝ := (a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u))
            have hsub : Icc (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) ⊆ a2UnitInterval := by
              rw [← a2Cylinder_eq_Icc_lo_hi]; exact a2Cyl_subset_a2UnitInterval u
            have hux_cyl : ux ∈ Icc (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) := by
              rw [← a2Cylinder_eq_Icc_lo_hi]; exact mobius_mem_a2Cylinder u hx
            have hle_lohi : a2CylLo (a2Word u) ≤ a2CylHi (a2Word u) := hux_cyl.1.trans hux_cyl.2
            have hconst : ∫ _ in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m ux =
                φ m ux * volume.real (a2Cylinder u) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, a2CylHi_sub_a2CylLo]
            have hdiff_int : ‖∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)),
                (φ m z - φ m ux)‖ ≤ L * volume.real (a2Cylinder u) ^ 2 := by
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
                (C := L * volume.real (a2Cylinder u))
                (a := a2CylLo (a2Word u)) (b := a2CylHi (a2Word u)) (f := fun z ↦ φ m z - φ m ux)
                (fun z hz ↦ by
                  rw [Set.uIoc_of_le hle_lohi] at hz
                  have hzI : z ∈ a2UnitInterval := hsub ⟨hz.1.le, hz.2⟩
                  have huxI : ux ∈ a2UnitInterval := hsub hux_cyl
                  calc
                    ‖φ m z - φ m ux‖ ≤ L * ‖z - ux‖ :=
                      (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
                        hφ_deriv hφ_lip huxI hzI
                    _ ≤ L * (a2CylHi (a2Word u) - a2CylLo (a2Word u)) := by
                      refine mul_le_mul_of_nonneg_left ?_ hL
                      rw [Real.norm_eq_abs, abs_le]
                      exact ⟨by linarith [hz.1, hux_cyl.2], by linarith [hz.2, hux_cyl.1]⟩
                    _ = L * volume.real (a2Cylinder u) := by rw [a2CylHi_sub_a2CylLo])
              calc
                ‖∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (φ m z - φ m ux)‖ ≤
                    L * volume.real (a2Cylinder u) *
                      |a2CylHi (a2Word u) - a2CylLo (a2Word u)| := h1
                _ = L * volume.real (a2Cylinder u) ^ 2 := by
                  rw [abs_of_nonneg (sub_nonneg.mpr hle_lohi), a2CylHi_sub_a2CylLo]; ring
            have hint_z :
                IntervalIntegrable (φ m) volume (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) :=
              (hφ_cont.mono hsub).intervalIntegrable_of_Icc hle_lohi
            have hint_c : IntervalIntegrable (fun _ : ℝ ↦ φ m ux) volume
                (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) := intervalIntegrable_const
            have hsub_int : (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m z) -
                φ m ux * volume.real (a2Cylinder u) =
                ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (φ m z - φ m ux) := by
              rw [← hconst, intervalIntegral.integral_sub hint_z hint_c]
            have habs : (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (φ m z - φ m ux)) ≤
                L * volume.real (a2Cylinder u) ^ 2 :=
              (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hdiff_int)
            have hgam : L * volume.real (a2Cylinder u) ^ 2 ≤
                L * a2Gamma k * volume.real (a2Cylinder u) := by
              have hvol_nn : 0 ≤ volume.real (a2Cylinder u) := ENNReal.toReal_nonneg
              calc
                L * volume.real (a2Cylinder u) ^ 2 =
                    L * volume.real (a2Cylinder u) * volume.real (a2Cylinder u) := by ring
                _ ≤ L * a2Gamma k * volume.real (a2Cylinder u) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (volume_real_a2Cylinder_le_a2Gamma u) hL) hvol_nn
            linarith
          calc
            (∑ u : Fin k → Bool, ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m z) -
                L * a2Gamma k ≤
              (∑ u : Fin k → Bool, ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m z) -
                L * a2Gamma k * (∑ u : Fin k → Bool, volume.real (a2Cylinder u)) := by
              rw [sum_volume_real_a2Cylinder]
              have : 0 ≤ L * a2Gamma k := mul_nonneg hL (a2Gamma_pos k).le
              linarith
            _ = ∑ u : Fin k → Bool,
                ((∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), φ m z) -
                  L * a2Gamma k * volume.real (a2Cylinder u)) := by
              rw [Finset.mul_sum, Finset.sum_sub_distrib]
            _ ≤ _ := Finset.sum_le_sum h_term
        have hφ_mk : A ≤ φ (m + k) x := by
          have : A = (∫ z in (1 / 2 : ℝ)..(1 : ℝ), φ m z) -
              ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₁) * a2Gamma k := by rw [h_int_φ]
          linarith [h_mvt_sum, hφ_cyl_ge]
        have hA_scale : (15 / 4 : ℝ) * A / ((x + 1) * (x + 2)) ≤ A := by
          rw [div_le_iff₀ hden_pos]; nlinarith
        have hg_le : a2LowerStep k C₁ ≤ C₁ + (15 / 4 : ℝ) * A := by
          unfold a2LowerStep; dsimp [A]
          have hgam_pos := a2Gamma_pos k
          nlinarith
        have hg_div : a2LowerStep k C₁ / ((x + 1) * (x + 2)) ≤
            C₁ / ((x + 1) * (x + 2)) + (15 / 4 : ℝ) * A / ((x + 1) * (x + 2)) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hg_le hden_pos.le
        dsimp [φ] at hφ_mk
        linarith
      · push Not at hA
        have hg_le : a2LowerStep k C₁ ≤ C₁ + (15 / 4 : ℝ) * A := by
          unfold a2LowerStep; dsimp [A]
          have hgam_pos := a2Gamma_pos k
          nlinarith
        have hg_lt : a2LowerStep k C₁ ≤ C₁ := by linarith
        exact (div_le_div_of_nonneg_right hg_lt hden_pos.le).trans (hk_iter k x hx).1
    -- Upper bound via `ψ_n(y) = C₂ / ((y + 1)(y + 2)) - f_n'(y)`
    have h_upper : derivWithin (a2DistFunc (m + k)) a2UnitInterval x ≤
        a2UpperStep k C₂ / ((x + 1) * (x + 2)) := by
      set B : ℝ := (C₂ * Real.log (10 / 9) - 1) -
        ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂) * a2Gamma k
      by_cases hB : 0 ≤ B
      · set ψ : ℕ → ℝ → ℝ := fun n y ↦
          C₂ / ((y + 1) * (y + 2)) - derivWithin (a2DistFunc n) a2UnitInterval y
        have hψ_rec : ∀ n : ℕ, ∀ y ∈ a2UnitInterval,
            ψ (n + 1) y = ψ n (1 / (1 / 2 + y)) * (1 / (1 / 2 + y) ^ 2) +
              ψ n (1 / (1 + y)) * (1 / (1 + y) ^ 2) := by
          intro n y hy
          dsimp [ψ]
          rw [derivWithin_a2DistFunc_succ n hy, stationary_kernel_transfer C₂ y hy]
          ring
        have hψ_iter : ψ (m + k) x =
            ∑ u : Fin k → Bool,
              ψ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                (1 / (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ^ 2) := by
          rw [Nat.add_comm]
          exact transfer_operator_iterate hψ_rec k m hx
        have hψ_nonneg : ∀ z ∈ a2UnitInterval, 0 ≤ ψ m z := fun z hz ↦ sub_nonneg.mpr (hm z hz).2
        have hψ_cyl_ge : ∑ u : Fin k → Bool,
            ψ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
              volume.real (a2Cylinder u) ≤ ψ (m + k) x := by
          rw [hψ_iter]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hu_mem : (a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u)) ∈ a2UnitInterval :=
            a2Cyl_subset_a2UnitInterval u (mobius_mem_a2Cylinder u hx)
          exact mul_le_mul_of_nonneg_left (volume_real_a2Cylinder_le_inv_sq u hx)
            (hψ_nonneg _ hu_mem)
        have hψ_deriv : ∀ z ∈ a2UnitInterval,
            HasDerivWithinAt (ψ m)
              (C₂ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2) -
                derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z)
              a2UnitInterval z := by
          intro z hz
          have hz0 : 0 < z := by have := hz.1; linarith
          have hd1 : HasDerivWithinAt (derivWithin (a2DistFunc m) a2UnitInterval)
              (derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z)
              a2UnitInterval z := by
            refine DifferentiableWithinAt.hasDerivWithinAt ?_
            have heqOn : EqOn (derivWithin (a2DistFunc m) a2UnitInterval) (deriv (a2DistSmooth m))
                a2UnitInterval := fun t ht ↦ by
              rw [derivWithin_a2DistFunc_eq_sum m ht, deriv_a2DistSmooth m (by linarith [ht.1])]
            have hdiff := (hasDerivAt_deriv_a2DistSmooth m hz0).differentiableAt
            exact hdiff.differentiableWithinAt.congr heqOn (heqOn hz)
          have hz1 : z + 1 ≠ 0 := by linarith
          have hz2 : z + 2 ≠ 0 := by linarith
          have hd2 : HasDerivAt (fun t : ℝ ↦ C₂ / ((t + 1) * (t + 2)))
              (C₂ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)) z := by
            have hd_a : HasDerivAt (fun t : ℝ ↦ t + 1) 1 z := by
              simpa using (hasDerivAt_id z).add_const (1 : ℝ)
            have hd_b : HasDerivAt (fun t : ℝ ↦ t + 2) 1 z := by
              simpa using (hasDerivAt_id z).add_const (2 : ℝ)
            have hden : HasDerivAt (fun t : ℝ ↦ (t + 1) * (t + 2)) ((z + 2) + (z + 1)) z :=
              (hd_a.mul hd_b).congr_deriv (by ring)
            have hq := (hasDerivAt_const z C₂).div hden (mul_ne_zero hz1 hz2)
            convert hq using 1
            field_simp [hz1, hz2]; ring
          exact hd2.hasDerivWithinAt.sub hd1
        have hψ_lip : ∀ z ∈ a2UnitInterval,
            ‖C₂ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2) -
              derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z‖ ≤
              (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂ := by
          intro z hz
          calc
            ‖C₂ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2) -
                derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z‖ ≤
              ‖C₂ * (1 / (z + 2) ^ 2 - 1 / (z + 1) ^ 2)‖ +
                ‖derivWithin (derivWithin (a2DistFunc m) a2UnitInterval) a2UnitInterval z‖ :=
              norm_sub_le _ _
            _ ≤ C₂ * (64 / 225) + 33 / 8 := by
              rw [norm_mul, Real.norm_of_nonneg hC2.le]
              exact add_le_add (mul_le_mul_of_nonneg_left (kernel_deriv_bound hz) hC2.le)
                (abs_secondDerivWithin_a2DistFunc_le hm2 hz)
            _ = (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂ := by ring
        have hψ_cont : ContinuousOn (ψ m) a2UnitInterval := by
          refine ContinuousOn.sub (fun t ht ↦ ?_) (continuousOn_derivWithin_a2DistFunc m)
          have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
          have ht2 : t + 2 ≠ 0 := by linarith [ht.1]
          exact (continuousAt_const.div
            ((continuousAt_id.add continuousAt_const).mul
              (continuousAt_id.add continuousAt_const))
            (mul_ne_zero ht1 ht2)).continuousWithinAt
        have h_int_ψ : ∫ z in (1 / 2 : ℝ)..(1 : ℝ), ψ m z = C₂ * Real.log (10 / 9) - 1 := by
          have hi1 :
              IntervalIntegrable (fun z : ℝ ↦ C₂ / ((z + 1) * (z + 2))) volume (1 / 2) 1 := by
            refine ContinuousOn.intervalIntegrable fun z hz ↦ ?_
            rw [Set.uIcc_of_le (by norm_num)] at hz
            have hz1 : z + 1 ≠ 0 := by linarith [hz.1]
            have hz2 : z + 2 ≠ 0 := by linarith [hz.1]
            exact (continuousAt_const.div
              ((continuousAt_id.add continuousAt_const).mul
                (continuousAt_id.add continuousAt_const))
              (mul_ne_zero hz1 hz2)).continuousWithinAt
          have hi2 :
              IntervalIntegrable (derivWithin (a2DistFunc m) a2UnitInterval) volume (1 / 2) 1 :=
            (continuousOn_derivWithin_a2DistFunc m).intervalIntegrable_of_Icc (by norm_num)
          rw [intervalIntegral.integral_sub hi1 hi2,
            integral_derivWithin_a2DistFunc m ⟨by norm_num, le_rfl⟩, a2DistFunc_one]
          have hmul : (fun z : ℝ ↦ C₂ / ((z + 1) * (z + 2))) =
              fun z : ℝ ↦ C₂ * (1 / ((z + 1) * (z + 2))) := by ext z; ring
          rw [hmul, intervalIntegral.integral_const_mul, integral_inv_add_one_mul_add_two_unit]
        have h_mvt_sum : (∫ z in (1 / 2 : ℝ)..(1 : ℝ), ψ m z) -
            ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂) * a2Gamma k ≤
            ∑ u : Fin k → Bool,
              ψ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                volume.real (a2Cylinder u) := by
          rw [integral_sum_a2Cylinder hk hψ_cont]
          set L : ℝ := (33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂
          have hL : 0 ≤ L := by dsimp [L]; positivity
          have h_term : ∀ u ∈ (Finset.univ : Finset (Fin k → Bool)),
              (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m z) -
                L * a2Gamma k * volume.real (a2Cylinder u) ≤
              ψ m ((a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
                (a2Den (a2Word u) + x * a2PrevDen (a2Word u))) *
                volume.real (a2Cylinder u) := by
            intro u _
            set ux : ℝ := (a2Num (a2Word u) + x * a2PrevNum (a2Word u)) /
              (a2Den (a2Word u) + x * a2PrevDen (a2Word u))
            have hsub : Icc (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) ⊆ a2UnitInterval := by
              rw [← a2Cylinder_eq_Icc_lo_hi]; exact a2Cyl_subset_a2UnitInterval u
            have hux_cyl : ux ∈ Icc (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) := by
              rw [← a2Cylinder_eq_Icc_lo_hi]; exact mobius_mem_a2Cylinder u hx
            have hle_lohi : a2CylLo (a2Word u) ≤ a2CylHi (a2Word u) := hux_cyl.1.trans hux_cyl.2
            have hconst : ∫ _ in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m ux =
                ψ m ux * volume.real (a2Cylinder u) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, a2CylHi_sub_a2CylLo]
            have hdiff_int : ‖∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)),
                (ψ m z - ψ m ux)‖ ≤ L * volume.real (a2Cylinder u) ^ 2 := by
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
                (C := L * volume.real (a2Cylinder u))
                (a := a2CylLo (a2Word u)) (b := a2CylHi (a2Word u)) (f := fun z ↦ ψ m z - ψ m ux)
                (fun z hz ↦ by
                  rw [Set.uIoc_of_le hle_lohi] at hz
                  have hzI : z ∈ a2UnitInterval := hsub ⟨hz.1.le, hz.2⟩
                  have huxI : ux ∈ a2UnitInterval := hsub hux_cyl
                  calc
                    ‖ψ m z - ψ m ux‖ ≤ L * ‖z - ux‖ :=
                      (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
                        hψ_deriv hψ_lip huxI hzI
                    _ ≤ L * (a2CylHi (a2Word u) - a2CylLo (a2Word u)) := by
                      refine mul_le_mul_of_nonneg_left ?_ hL
                      rw [Real.norm_eq_abs, abs_le]
                      exact ⟨by linarith [hz.1, hux_cyl.2], by linarith [hz.2, hux_cyl.1]⟩
                    _ = L * volume.real (a2Cylinder u) := by rw [a2CylHi_sub_a2CylLo])
              calc
                ‖∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (ψ m z - ψ m ux)‖ ≤
                    L * volume.real (a2Cylinder u) *
                      |a2CylHi (a2Word u) - a2CylLo (a2Word u)| := h1
                _ = L * volume.real (a2Cylinder u) ^ 2 := by
                  rw [abs_of_nonneg (sub_nonneg.mpr hle_lohi), a2CylHi_sub_a2CylLo]; ring
            have hint_z :
                IntervalIntegrable (ψ m) volume (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) :=
              (hψ_cont.mono hsub).intervalIntegrable_of_Icc hle_lohi
            have hint_c : IntervalIntegrable (fun _ : ℝ ↦ ψ m ux) volume
                (a2CylLo (a2Word u)) (a2CylHi (a2Word u)) := intervalIntegrable_const
            have hsub_int : (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m z) -
                ψ m ux * volume.real (a2Cylinder u) =
                ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (ψ m z - ψ m ux) := by
              rw [← hconst, intervalIntegral.integral_sub hint_z hint_c]
            have habs : (∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), (ψ m z - ψ m ux)) ≤
                L * volume.real (a2Cylinder u) ^ 2 :=
              (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hdiff_int)
            have hgam : L * volume.real (a2Cylinder u) ^ 2 ≤
                L * a2Gamma k * volume.real (a2Cylinder u) := by
              have hvol_nn : 0 ≤ volume.real (a2Cylinder u) := ENNReal.toReal_nonneg
              calc
                L * volume.real (a2Cylinder u) ^ 2 =
                    L * volume.real (a2Cylinder u) * volume.real (a2Cylinder u) := by ring
                _ ≤ L * a2Gamma k * volume.real (a2Cylinder u) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (volume_real_a2Cylinder_le_a2Gamma u) hL) hvol_nn
            linarith
          calc
            (∑ u : Fin k → Bool, ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m z) -
                L * a2Gamma k ≤
              (∑ u : Fin k → Bool, ∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m z) -
                L * a2Gamma k * (∑ u : Fin k → Bool, volume.real (a2Cylinder u)) := by
              rw [sum_volume_real_a2Cylinder]
              have : 0 ≤ L * a2Gamma k := mul_nonneg hL (a2Gamma_pos k).le
              linarith
            _ = ∑ u : Fin k → Bool,
                ((∫ z in (a2CylLo (a2Word u))..(a2CylHi (a2Word u)), ψ m z) -
                  L * a2Gamma k * volume.real (a2Cylinder u)) := by
              rw [Finset.mul_sum, Finset.sum_sub_distrib]
            _ ≤ _ := Finset.sum_le_sum h_term
        have hψ_mk : B ≤ ψ (m + k) x := by
          have : B = (∫ z in (1 / 2 : ℝ)..(1 : ℝ), ψ m z) -
              ((33 / 8 : ℝ) + (64 / 225 : ℝ) * C₂) * a2Gamma k := by rw [h_int_ψ]
          linarith [h_mvt_sum, hψ_cyl_ge]
        have hB_scale : (15 / 4 : ℝ) * B / ((x + 1) * (x + 2)) ≤ B := by
          rw [div_le_iff₀ hden_pos]; nlinarith
        have hw_ge : C₂ - (15 / 4 : ℝ) * B ≤ a2UpperStep k C₂ := by
          unfold a2UpperStep; dsimp [B]
          have hgam_pos := a2Gamma_pos k
          nlinarith
        have hw_div : C₂ / ((x + 1) * (x + 2)) - (15 / 4 : ℝ) * B / ((x + 1) * (x + 2)) ≤
            a2UpperStep k C₂ / ((x + 1) * (x + 2)) := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right hw_ge hden_pos.le
        dsimp [ψ] at hψ_mk
        linarith
      · push Not at hB
        have hw_ge : C₂ - (15 / 4 : ℝ) * B ≤ a2UpperStep k C₂ := by
          unfold a2UpperStep; dsimp [B]
          have hgam_pos := a2Gamma_pos k
          nlinarith
        have hw_gt : C₂ ≤ a2UpperStep k C₂ := by linarith
        exact (hk_iter k x hx).2.trans (div_le_div_of_nonneg_right hw_gt hden_pos.le)
    exact ⟨h_lower, h_upper⟩

end Papers.arxiv_2606_03229
