module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Basic
public import Papers.arxiv_2609_26058.Defs

import Papers.arxiv_2609_26058.ModulusBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Farey Asymptotic Estimate

Formalization of the uniform Farey asymptotic estimate (`thm:farey-asymptotic`,
`eq:uniform-farey-asymptotic`, `eq:sine-defect`, `eq:farey-derivative`) from *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* `fareyLeadingTerm`: the asymptotic leading term
  $\frac{2\pi^2 t(1 - t)}{qs}\left(\frac{t}{s} + \frac{1 - t}{mq}\right)$ for $1 - K_N(\theta)$.
* `fareyIntervalProp`: the interval proportion $t = s(qy - p) = (y - p/q) / (r/s - p/q)$.
* `sine_defect_formula` (`eq:sine-defect`): factorization of the sine excess
  $H(1) - \sin(A + B) = 4\sin(A/2)\sin(B/2)\sin((A + B)/2)$.
* `farey_derivative_at_one` (`eq:farey-derivative`): evaluation of $H'(1)$ in terms of $t$,
  $\sin A / A$, and $\sin B / B$.
* `uniform_farey_asymptotic` (`thm:farey-asymptotic`, `eq:uniform-farey-asymptotic`): uniform
  relative error bound $O(N^{-2})$ valid for all $N \ge 4$, all consecutive Farey pairs in
  $F_N^+$, and all $t \in (0, 1)$ arbitrarily close to $0$ or $1$.
* `tendsto_farey_asymptotic_irrational`: asymptotic equivalence for fixed irrational
  $x \in (0, 1/2)$ as $N \to \infty$.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped Topology

namespace Papers.arxiv_2609_26058

/-! ### Leading Term and Interval Proportion -/

/-- The asymptotic leading term
$\frac{2\pi^2 t(1 - t)}{qs}\left(\frac{t}{s} + \frac{1 - t}{mq}\right)$ for $1 - K_N(\theta)$
on an oriented Farey interval $(p/q, r/s)$ with $m = \lfloor N/q \rfloor$. -/
noncomputable def fareyLeadingTerm (q s m : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s)) * (t / s + (1 - t) / ((m : ℝ) * q))

/-- Definitional unfolding of `fareyLeadingTerm`. -/
theorem fareyLeadingTerm_def (q s m : ℕ) (t : ℝ) :
    fareyLeadingTerm q s m t =
      (2 * Real.pi ^ 2 * t * (1 - t) / ((q : ℝ) * s)) * (t / s + (1 - t) / ((m : ℝ) * q)) := by
  rfl

/-- Positivity of `fareyLeadingTerm q s m t` when `0 < q`, `0 < s`, `0 < m`, and `t ∈ (0, 1)`. -/
theorem fareyLeadingTerm_pos {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < fareyLeadingTerm q s m t := by
  rw [fareyLeadingTerm_def]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

/-- The interval proportion $t = s(qy - p) = (y - p/q) / (r/s - p/q)$ measuring the position of
`y` within an oriented Farey interval `(p/q, r/s)`. -/
def fareyIntervalProp (p _r : ℤ) (q s : ℕ) (y : ℝ) : ℝ :=
  (s : ℝ) * ((q : ℝ) * y - (p : ℝ))

/-- Definitional unfolding of `fareyIntervalProp`. -/
theorem fareyIntervalProp_def (p r : ℤ) (q s : ℕ) (y : ℝ) :
    fareyIntervalProp p r q s y = (s : ℝ) * ((q : ℝ) * y - (p : ℝ)) := by
  rfl

/-- Equivalence between `fareyIntervalProp p r q s y` and the ratio
`(y - p/q) / (r/s - p/q)` when `r * q - p * s = 1`. -/
theorem fareyIntervalProp_eq_div {p r : ℤ} {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hdet : r * (q : ℤ) - p * (s : ℤ) = 1) (y : ℝ) :
    fareyIntervalProp p r q s y = (y - (p : ℝ) / q) / ((r : ℝ) / s - (p : ℝ) / q) := by
  rw [fareyIntervalProp_def]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdetR : (r : ℝ) * q - (p : ℝ) * s = 1 := by exact_mod_cast hdet
  have hgap : (r : ℝ) / s - (p : ℝ) / q = 1 / ((q : ℝ) * s) := by
    field_simp
    linarith
  rw [hgap]
  field_simp

/-- The asymptotic leading term for $1 - K_N(2\pi x)$ evaluated on the consecutive Farey interval
of $F_N^+$ containing $x$. -/
noncomputable def irrationalFareyLeadingTerm (x : ℝ) (N : ℕ) : ℝ :=
  let f := fareyLeftEndpoint N x
  let g := Rat.fareySucc N f
  let d := orientFareyPair f g x
  fareyLeadingTerm d.2.1 d.2.2.2.1 (arcM N d.2.1)
    (fareyIntervalProp d.1 d.2.2.1 d.2.1 d.2.2.2.1 d.2.2.2.2)

/-- Definitional unfolding of `irrationalFareyLeadingTerm`. -/
theorem irrationalFareyLeadingTerm_def (x : ℝ) (N : ℕ) :
    irrationalFareyLeadingTerm x N =
      let f := fareyLeftEndpoint N x
      let g := Rat.fareySucc N f
      let d := orientFareyPair f g x
      fareyLeadingTerm d.2.1 d.2.2.2.1 (arcM N d.2.1)
        (fareyIntervalProp d.1 d.2.2.1 d.2.1 d.2.2.2.1 d.2.2.2.2) := by
  rfl

/-! ### Sine Defect and Derivative at One -/

/-- Half-angle factorization of the sine defect (`eq:sine-defect`):
$H(1) - \sin(A + B) = 4\sin(A/2)\sin(B/2)\sin((A + B)/2)$. -/
theorem sine_defect_formula (q s m : ℕ) (A B : ℝ) :
    radialEqLHS q s m A B 1 - Real.sin (A + B) =
      4 * Real.sin (A / 2) * Real.sin (B / 2) * Real.sin ((A + B) / 2) := by
  rw [radialEqLHS_one, sin_add_sin_sub_sin_add]

private noncomputable def radialEqDeriv (q s m : ℕ) (A B u : ℝ) : ℝ :=
  ((s : ℝ) / m) * u ^ ((s : ℝ) / m - 1) * Real.sin A + (q : ℝ) * u ^ (q - 1) * Real.sin B

private lemma hasDerivAt_radialEqLHS (q s m : ℕ) (A B : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (radialEqLHS q s m A B) (radialEqDeriv q s m A B u) u := by
  have hfun : radialEqLHS q s m A B =
      fun x ↦ x ^ ((s : ℝ) / m) * Real.sin A + x ^ q * Real.sin B :=
    funext (radialEqLHS_def q s m A B)
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ ((s : ℝ) / m) * Real.sin A)
      (((s : ℝ) / m) * u ^ ((s : ℝ) / m - 1) * Real.sin A) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).mul_const (Real.sin A)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ q * Real.sin B)
      ((q : ℝ) * u ^ (q - 1) * Real.sin B) u :=
    (hasDerivAt_pow q u).mul_const (Real.sin B)
  exact h1.add h2

/-- Evaluation of the derivative $H'(1)$ in terms of $t$, $\sin A / A$, and $\sin B / B$
(`eq:farey-derivative`). -/
theorem farey_derivative_at_one {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {t A B : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hA : A = 2 * Real.pi * t / s) (hB : B = 2 * Real.pi * (1 - t) / ((m : ℝ) * q)) :
    deriv (radialEqLHS q s m A B) 1 = ((s : ℝ) / m) * Real.sin A + (q : ℝ) * Real.sin B ∧
      deriv (radialEqLHS q s m A B) 1 =
        (2 * Real.pi / m) * (t * (Real.sin A / A) + (1 - t) * (Real.sin B / B)) := by
  have hderiv : deriv (radialEqLHS q s m A B) 1 =
      ((s : ℝ) / m) * Real.sin A + (q : ℝ) * Real.sin B := by
    rw [(hasDerivAt_radialEqLHS q s m A B zero_lt_one).deriv, radialEqDeriv]
    simp
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA_ne : A ≠ 0 := by rw [hA]; positivity
  have hB_ne : B ≠ 0 := by rw [hB]; positivity
  have h1 : ((s : ℝ) / m) * Real.sin A = (2 * Real.pi / m) * (t * (Real.sin A / A)) := by
    rw [hA]
    field_simp
  have h2 : (q : ℝ) * Real.sin B = (2 * Real.pi / m) * ((1 - t) * (Real.sin B / B)) := by
    rw [hB]
    field_simp
  rw [h1, h2]
  ring

/-! ### Elementary Trigonometric and Power Inequalities -/

private lemma one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub
        ((continuous_pow 2).div_const 2))).continuousOn
    · intro x _
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
        ring
      exact ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub hsq)).differentiableAt
        |>.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
        ring
      have hd : HasDerivAt (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (-Real.sin x - (0 - x)) x :=
        (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub hsq)
      rw [hd.deriv]
      linarith [Real.sin_le hx0]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

private lemma sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.sub
        ((continuous_pow 3).div_const 6))).continuousOn
    · intro x _
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const (6 : ℝ) using 1
        ring
      exact ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub h3)).differentiableAt
        |>.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const (6 : ℝ) using 1
        ring
      have hd : HasDerivAt (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x :=
        (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub h3)
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos hx0]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

private lemma one_sub_sq_div_six_le_sin_div {u : ℝ} (hu : 0 < u) :
    1 - u ^ 2 / 6 ≤ Real.sin u / u := by
  rw [le_div_iff₀ hu]
  nlinarith [sub_cube_div_six_le_sin hu.le]

private lemma sin_div_le_one {u : ℝ} (hu : 0 < u) : Real.sin u / u ≤ 1 := by
  rw [div_le_one hu]
  exact Real.sin_le hu.le

private lemma one_sub_mul_div_le_rpow {u α : ℝ} (hu0 : 0 < u) (hα : 0 ≤ α) :
    1 - α * (1 - u) / u ≤ u ^ α := by
  rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log u) α]
  have hlog : -((1 - u) / u) ≤ Real.log u := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at hinv
    have hsub : u⁻¹ - 1 = (1 - u) / u := by field_simp
    linarith
  have hmul : -(α * ((1 - u) / u)) ≤ α * Real.log u := by
    have := mul_le_mul_of_nonneg_left hlog hα
    linarith
  have hexp := Real.add_one_le_exp (α * Real.log u)
  have heq : α * (1 - u) / u = α * ((1 - u) / u) := by ring
  linarith

private lemma cos_half_sum_le_candidateRoot {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    (hms : m ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    Real.cos ((A + B) / 2) ≤ candidateRoot q s m A B := by
  have hcos_pos : 0 < Real.cos ((A + B) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le1 : Real.cos ((A + B) / 2) ≤ 1 := Real.cos_le_one _
  rw [le_candidateRoot_iff hq hs hm hA hB hAB hcos_pos.le, radialEqLHS_def]
  have hsm_ge1 : (1 : ℝ) ≤ (s : ℝ) / m := by
    rw [one_le_div (Nat.cast_pos.mpr hm)]
    exact_mod_cast hms
  have hrpow_le : Real.cos ((A + B) / 2) ^ ((s : ℝ) / m) ≤ Real.cos ((A + B) / 2) := by
    calc Real.cos ((A + B) / 2) ^ ((s : ℝ) / m)
        ≤ Real.cos ((A + B) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hcos_pos hcos_le1 hsm_ge1
      _ = Real.cos ((A + B) / 2) := Real.rpow_one _
  have hpow_le : Real.cos ((A + B) / 2) ^ q ≤ Real.cos ((A + B) / 2) := by
    calc Real.cos ((A + B) / 2) ^ q
        ≤ Real.cos ((A + B) / 2) ^ 1 := pow_le_pow_of_le_one hcos_pos.le hcos_le1 hq
      _ = Real.cos ((A + B) / 2) := pow_one _
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsum : Real.sin A + Real.sin B =
      2 * Real.sin ((A + B) / 2) * Real.cos ((A - B) / 2) := Real.sin_add_sin A B
  have hdouble : Real.sin (A + B) = 2 * Real.sin ((A + B) / 2) * Real.cos ((A + B) / 2) := by
    simpa [mul_div_cancel₀] using Real.sin_two_mul ((A + B) / 2)
  have hs_half : 0 < Real.sin ((A + B) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hbound : Real.cos ((A + B) / 2) * (Real.sin A + Real.sin B) ≤ Real.sin (A + B) := by
    rw [hsum, hdouble]
    have hdiff : Real.cos ((A - B) / 2) ≤ 1 := Real.cos_le_one _
    nlinarith [mul_pos hcos_pos hs_half]
  nlinarith

/-! ### Arithmetic and Ratio Bounds on Farey Parameters -/

private lemma farey_param_bounds {N q s : ℕ} (hq : 0 < q) (hqs : q < s) (hsN : s ≤ N)
    (hadd : N < q + s) :
    let m := arcM N q
    0 < m ∧ m ≤ s ∧ N < 2 * s ∧ N < 2 * m * q ∧ m * q ≤ N ∧ (s : ℝ) / m < 2 * q := by
  dsimp only
  set m := arcM N q
  have hm_eq : m = N / q := arcM_def N q
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact Nat.div_pos (hqs.le.trans hsN) hq
  have hmq_le : m * q ≤ N := by
    rw [hm_eq]
    exact Nat.div_mul_le_self N q
  have hN_lt_m1q : N < (m + 1) * q := by
    rw [hm_eq, add_mul, one_mul, mul_comm (N / q) q]
    have hdiv := Nat.div_add_mod N q
    have hmod := Nat.mod_lt N hq
    omega
  have hN_lt_2mq : N < 2 * m * q := by
    have h1 : (m + 1) * q ≤ 2 * m * q := by
      have : m + 1 ≤ 2 * m := by omega
      exact Nat.mul_le_mul_right q this
    exact lt_of_lt_of_le hN_lt_m1q h1
  have hN_lt_2s : N < 2 * s := by omega
  have hms : m ≤ s := by
    by_cases hq1 : q = 1
    · have hmN : m = N := by rw [hm_eq, hq1, Nat.div_one]
      omega
    · have h2q : 2 ≤ q := by omega
      have h2m_le : 2 * m ≤ m * q := by
        rw [mul_comm 2 m]
        exact Nat.mul_le_mul_left m h2q
      omega
  have hsm_lt : (s : ℝ) / m < 2 * q := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hmR]
    have hs_lt : s < 2 * q * m := by
      have : 2 * q * m = 2 * m * q := by ring
      omega
    exact_mod_cast hs_lt
  exact ⟨hm_pos, hms, hN_lt_2s, hN_lt_2mq, hmq_le, hsm_lt⟩

private lemma sine_defect_ratio_bounds {N : ℕ} (hN : 0 < N) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB_le : A + B ≤ 2 * Real.pi / 3) (hAB_lt_N : A + B < 4 * Real.pi / N) :
    let D := Real.sin A + Real.sin B - Real.sin (A + B)
    let D₀ := A * B * (A + B) / 2
    0 < D / D₀ ∧ D / D₀ ≤ 1 ∧ 1 - 20 / (N : ℝ) ^ 2 ≤ D / D₀ := by
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hAB_lt_pi : A + B < Real.pi := lt_of_le_of_lt hAB_le (by linarith)
  have hA2_pos : 0 < A / 2 := by linarith
  have hB2_pos : 0 < B / 2 := by linarith
  have hAB2_pos : 0 < (A + B) / 2 := by linarith
  have hD₀_pos : 0 < A * B * (A + B) / 2 := by positivity
  have hs1 : 0 < Real.sin (A / 2) := Real.sin_pos_of_pos_of_lt_pi hA2_pos (by linarith)
  have hs2 : 0 < Real.sin (B / 2) := Real.sin_pos_of_pos_of_lt_pi hB2_pos (by linarith)
  have hs3 : 0 < Real.sin ((A + B) / 2) := Real.sin_pos_of_pos_of_lt_pi hAB2_pos (by linarith)
  have hratio : (Real.sin A + Real.sin B - Real.sin (A + B)) / (A * B * (A + B) / 2) =
      (Real.sin (A / 2) / (A / 2)) * (Real.sin (B / 2) / (B / 2)) *
      (Real.sin ((A + B) / 2) / ((A + B) / 2)) := by
    rw [sin_add_sin_sub_sin_add]
    field_simp
    ring
  rw [hratio]
  have hp1 : 0 < Real.sin (A / 2) / (A / 2) := div_pos hs1 hA2_pos
  have hp2 : 0 < Real.sin (B / 2) / (B / 2) := div_pos hs2 hB2_pos
  have hp3 : 0 < Real.sin ((A + B) / 2) / ((A + B) / 2) := div_pos hs3 hAB2_pos
  have hle1 : Real.sin (A / 2) / (A / 2) ≤ 1 := sin_div_le_one hA2_pos
  have hle2 : Real.sin (B / 2) / (B / 2) ≤ 1 := sin_div_le_one hB2_pos
  have hle3 : Real.sin ((A + B) / 2) / ((A + B) / 2) ≤ 1 := sin_div_le_one hAB2_pos
  have hprod_le1 : (Real.sin (A / 2) / (A / 2)) * (Real.sin (B / 2) / (B / 2)) *
      (Real.sin ((A + B) / 2) / ((A + B) / 2)) ≤ 1 := by
    have h12 : (Real.sin (A / 2) / (A / 2)) * (Real.sin (B / 2) / (B / 2)) ≤ 1 := by nlinarith
    nlinarith
  refine ⟨by positivity, hprod_le1, ?_⟩
  set a := (A / 2) ^ 2 / 6
  set b := (B / 2) ^ 2 / 6
  set c := ((A + B) / 2) ^ 2 / 6
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    have h1 : (A + B) / 2 ≤ Real.pi / 3 := by linarith
    have h2 : ((A + B) / 2) ^ 2 ≤ (Real.pi / 3) ^ 2 := by nlinarith
    dsimp only [c]; nlinarith
  have ha1 : a ≤ 1 := le_trans (by dsimp only [a, c]; nlinarith) hc1
  have hb1 : b ≤ 1 := le_trans (by dsimp only [b, c]; nlinarith) hc1
  have h1 := one_sub_sq_div_six_le_sin_div hA2_pos
  have h2 := one_sub_sq_div_six_le_sin_div hB2_pos
  have h3 := one_sub_sq_div_six_le_sin_div hAB2_pos
  have hprod_ge : (1 - a) * (1 - b) * (1 - c) ≤
      (Real.sin (A / 2) / (A / 2)) * (Real.sin (B / 2) / (B / 2)) *
      (Real.sin ((A + B) / 2) / ((A + B) / 2)) := by
    have h12 : (1 - a) * (1 - b) ≤
        (Real.sin (A / 2) / (A / 2)) * (Real.sin (B / 2) / (B / 2)) :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    exact mul_le_mul h12 h3 (by linarith) (by nlinarith)
  have hlin : 1 - (a + b + c) ≤ (1 - a) * (1 - b) * (1 - c) := by
    have hid : (1 - a) * (1 - b) * (1 - c) - (1 - (a + b + c)) =
        a * b * (1 - c) + c * (a + b) := by ring
    have ht1 : 0 ≤ a * b * (1 - c) := mul_nonneg (mul_nonneg ha0 hb0) (sub_nonneg.mpr hc1)
    have ht2 : 0 ≤ c * (a + b) := mul_nonneg hc0 (add_nonneg ha0 hb0)
    linarith
  have habc_le : a + b + c ≤ 20 / (N : ℝ) ^ 2 := by
    have hhalf_lt : (A + B) / 2 < 2 * Real.pi / N := by
      have : (4 * Real.pi / N) / 2 = 2 * Real.pi / N := by ring
      linarith
    have hsq : ((A + B) / 2) ^ 2 ≤ (2 * Real.pi / N) ^ 2 := by
      have hpos2 : 0 ≤ (A + B) / 2 := by linarith only [hA, hB]
      nlinarith only [hpos2, hhalf_lt]
    have hc_le : c ≤ 2 * Real.pi ^ 2 / (3 * (N : ℝ) ^ 2) := by
      dsimp only [c]
      have hdiv6 : ((A + B) / 2) ^ 2 / 6 ≤ (2 * Real.pi / N) ^ 2 / 6 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      have heq : (2 * Real.pi / N) ^ 2 / 6 = 2 * Real.pi ^ 2 / (3 * (N : ℝ) ^ 2) := by ring
      linarith only [hdiv6, heq]
    have ha_le_c : a ≤ c := by
      dsimp only [a, c]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith only [hA, hB]) (by linarith only [hA, hB])) (by norm_num)
    have hb_le_c : b ≤ c := by
      dsimp only [b, c]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith only [hA, hB]) (by linarith only [hA, hB])) (by norm_num)
    have h20 : 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 ≤ 20 / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hpi_sq_lt]) (by positivity)
    linarith only [ha_le_c, hb_le_c, hc_le, h20,
      show 3 * (2 * Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) = 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 by ring]
  linarith only [hprod_ge, hlin, habc_le]

private lemma deriv_at_one_ratio_bounds {N : ℕ} (hN : 0 < N) {t A B : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hA : 0 < A) (hB : 0 < B)
    (hAB_le : A + B ≤ 2 * Real.pi / 3) (hAB_lt_N : A + B < 4 * Real.pi / N) :
    let r := t * (Real.sin A / A) + (1 - t) * (Real.sin B / B)
    (1 / 4 : ℝ) ≤ r ∧ r ≤ 1 ∧ 1 - 27 / (N : ℝ) ^ 2 ≤ r := by
  dsimp only
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsA_le : Real.sin A / A ≤ 1 := sin_div_le_one hA
  have hsB_le : Real.sin B / B ≤ 1 := sin_div_le_one hB
  have hsA_ge : 1 - A ^ 2 / 6 ≤ Real.sin A / A := one_sub_sq_div_six_le_sin_div hA
  have hsB_ge : 1 - B ^ 2 / 6 ≤ Real.sin B / B := one_sub_sq_div_six_le_sin_div hB
  have hA_sq_const : A ^ 2 / 6 ≤ 3 / 4 := by
    have h1 : A ≤ 2 * Real.pi / 3 := by linarith
    have h2 : A ^ 2 ≤ (2 * Real.pi / 3) ^ 2 := by nlinarith
    nlinarith
  have hB_sq_const : B ^ 2 / 6 ≤ 3 / 4 := by
    have h1 : B ≤ 2 * Real.pi / 3 := by linarith
    have h2 : B ^ 2 ≤ (2 * Real.pi / 3) ^ 2 := by nlinarith
    nlinarith
  have hbound_N : ∀ u : ℝ, 0 < u → u < 4 * Real.pi / N → u ^ 2 / 6 ≤ 27 / (N : ℝ) ^ 2 := by
    intro u hu0 huN
    have h1 : u ^ 2 ≤ (4 * Real.pi / N) ^ 2 := by nlinarith
    have h2 : (4 * Real.pi / N) ^ 2 / 6 = 8 * Real.pi ^ 2 / (3 * (N : ℝ) ^ 2) := by ring
    have h3 : 8 * Real.pi ^ 2 / (3 * (N : ℝ) ^ 2) ≤ 27 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hN_pos]
    linarith
  have hA_sq_N : A ^ 2 / 6 ≤ 27 / (N : ℝ) ^ 2 := hbound_N A hA (by linarith)
  have hB_sq_N : B ^ 2 / 6 ≤ 27 / (N : ℝ) ^ 2 := hbound_N B hB (by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma mvt_ratio_large_N {N q s m : ℕ} (hN80 : 80 ≤ N) (hq : 0 < q) (hs : 0 < s)
    (hm : 0 < m) (hms : m ≤ s) (hsN : s ≤ N) (hmq_le : m * q ≤ N) (hsm_lt_2q : (s : ℝ) / m < 2 * q)
    {A B K ξ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB_lt_pi : A + B < Real.pi)
    (hAB_lt_N : A + B < 4 * Real.pi / N)
    (hK_ge_half : (1 / 2 : ℝ) ≤ K) (hK_lt1 : K < 1) (h1K_lt : 1 - K < 2 * Real.pi ^ 2 / (N : ℝ) ^ 2)
    (hξ_mem : ξ ∈ Set.Ioo K 1)
    (hD_mvt : Real.sin A + Real.sin B - Real.sin (A + B) = (1 - K) * radialEqDeriv q s m A B ξ)
    (hrD_le1 : (Real.sin A + Real.sin B - Real.sin (A + B)) / (A * B * (A + B) / 2) ≤ 1)
    (hrH1_ge_quarter : (1 / 4 : ℝ) ≤ radialEqDeriv q s m A B 1 / (2 * Real.pi / m)) :
    let rHξ := radialEqDeriv q s m A B ξ / radialEqDeriv q s m A B 1
    (1 / 2 : ℝ) ≤ rHξ ∧ 1 - 1280 / (N : ℝ) ^ 2 ≤ rHξ := by
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNR80 : (80 : ℝ) ≤ N := by exact_mod_cast hN80
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1K_pos : 0 < 1 - K := sub_pos.mpr hK_lt1
  have hξ_pos : 0 < ξ := lt_trans (by linarith) hξ_mem.1
  have hξ_ge_half : (1 / 2 : ℝ) ≤ ξ := le_trans hK_ge_half hξ_mem.1.le
  have hsm_sub_nonneg : 0 ≤ (s : ℝ) / m - 1 := by
    rw [sub_nonneg, one_le_div hmR]; exact_mod_cast hms
  have hsA_pos : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB_pos : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  set H1 := radialEqDeriv q s m A B 1
  set Hξ := radialEqDeriv q s m A B ξ
  have hH1_split : H1 = ((s : ℝ) / m) * Real.sin A + (q : ℝ) * Real.sin B := by
    dsimp only [H1, radialEqDeriv]; simp
  have hH1_pos : 0 < H1 := by
    rw [hH1_split]; positivity
  have hlower : ∀ c : ℝ, c ≤ ξ ^ ((s : ℝ) / m - 1) → c ≤ ξ ^ (q - 1) → c ≤ Hξ / H1 := by
    intro c hc1 hc2
    rw [le_div_iff₀ hH1_pos]
    dsimp only [Hξ, radialEqDeriv]
    rw [hH1_split]
    have hsm_pos : 0 < (s : ℝ) / m := by positivity
    nlinarith [mul_pos hsm_pos hsA_pos, mul_pos hqR hsB_pos]
  have hratio_xi : (1 - ξ) / ξ ≤ 2 * (1 - K) := by
    rw [div_le_iff₀ hξ_pos]
    nlinarith [hξ_ge_half, hξ_mem.1]
  -- Pass 1: H'(ξ) / H'(1) ≥ 1 / 2
  have h1K_lt20 : 1 - K < 20 / (N : ℝ) ^ 2 :=
    lt_trans h1K_lt (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hpow1 : ∀ α : ℝ, 0 ≤ α → α ≤ (N : ℝ) → (1 / 2 : ℝ) ≤ ξ ^ α := by
    intro α hα0 hαN
    have h1 := one_sub_mul_div_le_rpow hξ_pos hα0
    have h2 : α * ((1 - ξ) / ξ) ≤ 40 / (N : ℝ) := by
      calc α * ((1 - ξ) / ξ)
          ≤ (N : ℝ) * (2 * (1 - K)) :=
            mul_le_mul hαN hratio_xi (div_nonneg (sub_nonneg.mpr hξ_mem.2.le) hξ_pos.le) hN_pos.le
        _ ≤ (N : ℝ) * (2 * (20 / (N : ℝ) ^ 2)) := by
            nlinarith only [hN_pos, h1K_lt20]
        _ = 40 / (N : ℝ) := by field_simp; ring
    have h3 : 40 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith only [hNR80]
    have h4 : α * (1 - ξ) / ξ = α * ((1 - ξ) / ξ) := by ring
    linarith only [h1, h2, h3, h4]
  have hsm_le_N : (s : ℝ) / m - 1 ≤ N := by
    have h1 : (s : ℝ) / m ≤ s := div_le_self hsR.le (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    have h2 : (s : ℝ) ≤ N := by exact_mod_cast hsN
    linarith
  have hq_le_N : ((q - 1 : ℕ) : ℝ) ≤ N := by
    have hqN : q - 1 ≤ N := by
      have : q ≤ m * q := Nat.le_mul_of_pos_left q hm
      omega
    exact_mod_cast hqN
  have hrHξ_half : (1 / 2 : ℝ) ≤ Hξ / H1 := by
    refine hlower (1 / 2) (hpow1 _ hsm_sub_nonneg hsm_le_N) ?_
    rw [← Real.rpow_natCast]
    exact hpow1 _ (Nat.cast_nonneg _) hq_le_N
  -- Improved 1 - K bound: q * (1 - K) ≤ 320 / N^2
  have hD_le : Real.sin A + Real.sin B - Real.sin (A + B) ≤ 8 * Real.pi ^ 3 / (N : ℝ) ^ 3 := by
    have hD₀_pos : 0 < A * B * (A + B) / 2 := by positivity
    have hD_le_D₀ : Real.sin A + Real.sin B - Real.sin (A + B) ≤ A * B * (A + B) / 2 :=
      (div_le_one hD₀_pos).mp hrD_le1
    have hAB_prod : A * B ≤ ((A + B) / 2) ^ 2 := by nlinarith only [sq_nonneg (A - B)]
    have h1 : A * B * (A + B) / 2 ≤ ((A + B) / 2) ^ 2 * (A + B) / 2 := by
      nlinarith only [hAB_prod, hA, hB]
    have hAB_pos : 0 < A + B := by linarith only [hA, hB]
    have hsq : ((A + B) / 2) ^ 2 < ((4 * Real.pi / N) / 2) ^ 2 := by
      nlinarith only [hAB_pos, hAB_lt_N]
    have h2 : ((A + B) / 2) ^ 2 * (A + B) / 2 <
        ((4 * Real.pi / N) / 2) ^ 2 * (4 * Real.pi / N) / 2 := by
      nlinarith only [hsq, hAB_pos, hAB_lt_N, hpi_pos, hN_pos]
    have h3 : ((4 * Real.pi / N) / 2) ^ 2 * (4 * Real.pi / N) / 2 =
        8 * Real.pi ^ 3 / (N : ℝ) ^ 3 := by ring
    linarith only [hD_le_D₀, h1, h2, h3]
  have hHξ_ge : Real.pi / (4 * (m : ℝ)) ≤ Hξ := by
    have hH1₀_pos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have hH1_ge : Real.pi / (2 * (m : ℝ)) ≤ H1 := by
      have h1 := (le_div_iff₀ hH1₀_pos).mp hrH1_ge_quarter
      have : (1 / 4 : ℝ) * (2 * Real.pi / m) = Real.pi / (2 * m) := by ring
      linarith
    have h2 := (le_div_iff₀ hH1_pos).mp hrHξ_half
    have : (1 / 2 : ℝ) * (Real.pi / (2 * m)) = Real.pi / (4 * m) := by ring
    nlinarith
  have hq_1K : (q : ℝ) * (1 - K) ≤ 320 / (N : ℝ) ^ 2 := by
    have hmul : (1 - K) * (Real.pi / (4 * (m : ℝ))) ≤ 8 * Real.pi ^ 3 / (N : ℝ) ^ 3 := by
      calc (1 - K) * (Real.pi / (4 * (m : ℝ)))
          ≤ (1 - K) * Hξ := mul_le_mul_of_nonneg_left hHξ_ge h1K_pos.le
        _ = Real.sin A + Real.sin B - Real.sin (A + B) := hD_mvt.symm
        _ ≤ 8 * Real.pi ^ 3 / (N : ℝ) ^ 3 := hD_le
    have h1K_impr : 1 - K ≤ 32 * Real.pi ^ 2 * (m : ℝ) / (N : ℝ) ^ 3 := by
      rw [← le_div_iff₀ (show 0 < Real.pi / (4 * (m : ℝ)) by positivity)] at hmul
      have hsimp : (8 * Real.pi ^ 3 / (N : ℝ) ^ 3) / (Real.pi / (4 * (m : ℝ))) =
          32 * Real.pi ^ 2 * (m : ℝ) / (N : ℝ) ^ 3 := by
        field_simp [hpi_pos.ne', hN_pos.ne', hmR.ne']; ring
      linarith
    have hmqR : (m : ℝ) * q ≤ N := by exact_mod_cast hmq_le
    calc (q : ℝ) * (1 - K)
        ≤ (q : ℝ) * (32 * Real.pi ^ 2 * (m : ℝ) / (N : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left h1K_impr hqR.le
      _ = 32 * Real.pi ^ 2 * ((m : ℝ) * q) / (N : ℝ) ^ 3 := by ring
      _ ≤ 32 * Real.pi ^ 2 * (N : ℝ) / (N : ℝ) ^ 3 := by gcongr
      _ = 32 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
      _ ≤ 320 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Pass 2: H'(ξ) / H'(1) ≥ 1 - 1280 / N^2
  have hpow2 : ∀ α : ℝ, 0 ≤ α → α ≤ 2 * (q : ℝ) → 1 - 1280 / (N : ℝ) ^ 2 ≤ ξ ^ α := by
    intro α hα0 hαq
    have h1 := one_sub_mul_div_le_rpow hξ_pos hα0
    have h2 : α * ((1 - ξ) / ξ) ≤ 4 * ((q : ℝ) * (1 - K)) := by
      calc α * ((1 - ξ) / ξ)
          ≤ (2 * (q : ℝ)) * (2 * (1 - K)) :=
            mul_le_mul hαq hratio_xi
              (div_nonneg (sub_nonneg.mpr hξ_mem.2.le) hξ_pos.le) (by positivity)
        _ = 4 * ((q : ℝ) * (1 - K)) := by ring
    have h3 : α * (1 - ξ) / ξ = α * ((1 - ξ) / ξ) := by ring
    linarith only [h1, h2, h3, hq_1K,
      show 4 * (320 / (N : ℝ) ^ 2) = 1280 / (N : ℝ) ^ 2 by ring]
  refine ⟨hrHξ_half, hlower (1 - 1280 / (N : ℝ) ^ 2) (hpow2 _ hsm_sub_nonneg (by linarith)) ?_⟩
  rw [← Real.rpow_natCast ξ (q - 1)]
  have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    have : q - 1 ≤ 2 * q := by omega
    exact_mod_cast this
  exact hpow2 _ (Nat.cast_nonneg _) hq1_le

/-! ### Core Asymptotic Estimate for a Single Oriented Farey Interval -/

private lemma uniform_farey_asymptotic_core {N q s m : ℕ} (hN4 : 4 ≤ N)
    (hq : 0 < q) (hqs : q < s) (hsN : s ≤ N) (hadd : N < q + s) (hm_eq : m = arcM N q)
    {t A B : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hA : A = 2 * Real.pi * t / s) (hB : B = 2 * Real.pi * (1 - t) / ((m : ℝ) * q))
    (hAB_le : A + B ≤ 2 * Real.pi / 3) :
    let K := candidateRoot q s m A B
    let L := fareyLeadingTerm q s m t
    |((1 - K) / L) - 1| ≤ max 10456 (4 * (2 : ℝ) ^ 80 * 80 ^ 2) / (N : ℝ) ^ 2 := by
  dsimp only
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hpb := farey_param_bounds hq hqs hsN hadd
  rw [← hm_eq] at hpb
  rcases hpb with ⟨hm_pos, hms, hN_lt_2s, hN_lt_2mq, hmq_le, hsm_lt_2q⟩
  have hs_pos : 0 < s := lt_trans hq hqs
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hA_pos : 0 < A := by rw [hA]; positivity
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hAB_lt_pi : A + B < Real.pi := lt_of_le_of_lt hAB_le (by linarith)
  have hAB_lt_N : A + B < 4 * Real.pi / N := by
    have hs_gt : (N : ℝ) / 2 < s := by
      have : (N : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hN_lt_2s
      linarith
    have hmq_gt : (N : ℝ) / 2 < (m : ℝ) * q := by
      have : (N : ℝ) < 2 * (m : ℝ) * (q : ℝ) := by exact_mod_cast hN_lt_2mq
      linarith
    have h1 := div_lt_div_of_pos_left ht0 (by positivity) hs_gt
    have h2 := div_lt_div_of_pos_left h1t (by positivity) hmq_gt
    rw [hA, hB, show 2 * Real.pi * t / s + 2 * Real.pi * (1 - t) / ((m : ℝ) * q) =
      2 * Real.pi * (t / s + (1 - t) / ((m : ℝ) * q)) by ring]
    have hsum : t / ((N : ℝ) / 2) + (1 - t) / ((N : ℝ) / 2) = 2 / (N : ℝ) := by field_simp; ring
    have : 2 * Real.pi * (t / s + (1 - t) / ((m : ℝ) * q)) < 2 * Real.pi * (2 / (N : ℝ)) := by
      nlinarith
    linarith [show 2 * Real.pi * (2 / (N : ℝ)) = 4 * Real.pi / N by ring]
  -- Root bounds: 1/2 ≤ K < 1 and 1 - K < 2 * π^2 / N^2
  set K := candidateRoot q s m A B
  have hK_mem := candidateRoot_mem_Ioo hq hs_pos hm_pos hA_pos hB_pos hAB_lt_pi
  have hK_eq := radialEqLHS_candidateRoot hq hs_pos hm_pos hA_pos hB_pos hAB_lt_pi
  have hK_ge_cos : Real.cos ((A + B) / 2) ≤ K :=
    cos_half_sum_le_candidateRoot hq hs_pos hm_pos hms hA_pos hB_pos hAB_lt_pi
  have hK_ge_half : (1 / 2 : ℝ) ≤ K := by
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos ((A + B) / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_pi_div_three] at hcos_ge
    exact hcos_ge.trans hK_ge_cos
  have h1K_pos : 0 < 1 - K := sub_pos.mpr hK_mem.2
  have h1K_lt : 1 - K < 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
    have hcos_lb := one_sub_sq_div_two_le_cos (show 0 ≤ (A + B) / 2 by linarith)
    have hhalf : (A + B) / 2 < 2 * Real.pi / N := by
      have : (4 * Real.pi / N) / 2 = 2 * Real.pi / N := by ring
      linarith
    have hsq : ((A + B) / 2) ^ 2 < (2 * Real.pi / N) ^ 2 := by
      have hpos2 : 0 < (A + B) / 2 := by linarith only [hA_pos, hB_pos]
      nlinarith only [hpos2, hhalf]
    have heq2 : (2 * Real.pi / N) ^ 2 / 2 = 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
    linarith only [hcos_lb, hK_ge_cos, hsq, heq2]
  -- Sine defect and H'(1) ratio bounds
  set D := Real.sin A + Real.sin B - Real.sin (A + B)
  set D₀ := A * B * (A + B) / 2
  set rD := D / D₀
  obtain ⟨_, hrD_le1, hrD_ge⟩ := sine_defect_ratio_bounds hN_pos hA_pos hB_pos hAB_le hAB_lt_N
  set H1 := radialEqDeriv q s m A B 1
  set H1₀ := 2 * Real.pi / m
  set rH1 := H1 / H1₀
  have hH1₀_pos : 0 < H1₀ := by dsimp only [H1₀]; positivity
  have hrH1_eq : rH1 = t * (Real.sin A / A) + (1 - t) * (Real.sin B / B) := by
    have h1 := (hasDerivAt_radialEqLHS q s m A B zero_lt_one).deriv
    have h2 := (farey_derivative_at_one hq hs_pos hm_pos ht0 ht1 hA hB).2
    dsimp only [rH1, H1, H1₀]
    rw [← h1, h2, mul_div_cancel_left₀ _ hH1₀_pos.ne']
  obtain ⟨hrH1_quarter, hrH1_le1, hrH1_ge_N⟩ :=
    deriv_at_one_ratio_bounds hN_pos ht0 ht1 hA_pos hB_pos hAB_le hAB_lt_N
  rw [← hrH1_eq] at hrH1_quarter hrH1_le1 hrH1_ge_N
  have hH1_pos : 0 < H1 := by
    have := (le_div_iff₀ hH1₀_pos).mp hrH1_quarter
    linarith only [this, hH1₀_pos]
  -- Mean Value Theorem on [K, 1]
  have hcont : ContinuousOn (radialEqLHS q s m A B) (Set.Icc K 1) :=
    (continuousOn_radialEqLHS hq hs_pos hm_pos A B).mono fun x hx ↦ le_trans hK_mem.1.le hx.1
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (radialEqLHS q s m A B)
    (radialEqDeriv q s m A B) hK_mem.2 hcont
    (fun x hx ↦ hasDerivAt_radialEqLHS q s m A B (lt_trans hK_mem.1 hx.1))
  set Hξ := radialEqDeriv q s m A B ξ
  set rHξ := Hξ / H1
  have hD_mvt : D = (1 - K) * Hξ := by
    have hdiff : radialEqLHS q s m A B 1 - radialEqLHS q s m A B K = D := by
      rw [radialEqLHS_one, hK_eq]
    change Hξ = (radialEqLHS q s m A B 1 - radialEqLHS q s m A B K) / (1 - K) at hξ_eq
    rw [hdiff] at hξ_eq
    have h1K_ne : (1 - K) ≠ 0 := h1K_pos.ne'
    calc D = (1 - K) * (D / (1 - K)) := (mul_div_cancel₀ D h1K_ne).symm
      _ = (1 - K) * Hξ := by rw [← hξ_eq]
  have hξ_pos : 0 < ξ := lt_trans hK_mem.1 hξ_mem.1
  have hξ_ge_half : (1 / 2 : ℝ) ≤ ξ := le_trans hK_ge_half hξ_mem.1.le
  have hsm_sub_nonneg : 0 ≤ (s : ℝ) / m - 1 := by
    rw [sub_nonneg, one_le_div hmR]; exact_mod_cast hms
  have hsA_pos : 0 < Real.sin A :=
    Real.sin_pos_of_pos_of_lt_pi hA_pos (by linarith only [hAB_lt_pi, hB_pos])
  have hsB_pos : 0 < Real.sin B :=
    Real.sin_pos_of_pos_of_lt_pi hB_pos (by linarith only [hAB_lt_pi, hA_pos])
  have hH1_split : H1 = ((s : ℝ) / m) * Real.sin A + (q : ℝ) * Real.sin B := by
    dsimp only [H1, radialEqDeriv]; simp
  have hrHξ_le1 : rHξ ≤ 1 := by
    rw [div_le_one hH1_pos]
    dsimp only [Hξ, radialEqDeriv]
    rw [hH1_split]
    have h1 : ξ ^ ((s : ℝ) / m - 1) ≤ 1 :=
      Real.rpow_le_one hξ_pos.le hξ_mem.2.le hsm_sub_nonneg
    have h2 : ξ ^ (q - 1) ≤ 1 := pow_le_one₀ hξ_pos.le hξ_mem.2.le
    have hsm_pos : 0 < (s : ℝ) / m := by positivity
    nlinarith only [h1, h2, mul_pos hsm_pos hsA_pos, mul_pos hqR hsB_pos]
  -- Exact identity (1 - K) / L = rD / (rH1 * rHξ)
  set L := fareyLeadingTerm q s m t
  have hL_pos : 0 < L := fareyLeadingTerm_pos hq hs_pos hm_pos ht0 ht1
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hHξ_pos : 0 < Hξ := by
    dsimp only [Hξ, radialEqDeriv]
    have h1 : 0 < ξ ^ ((s : ℝ) / m - 1) := Real.rpow_pos_of_pos hξ_pos _
    have h2 : 0 < ξ ^ (q - 1) := pow_pos hξ_pos _
    positivity
  have hratio_eq : (1 - K) / L = rD / (rH1 * rHξ) := by
    have hL_eq : L = D₀ / H1₀ := by
      dsimp only [L, D₀, H1₀]
      rw [fareyLeadingTerm_def, hA, hB]
      field_simp
    rw [hL_eq]
    dsimp only [rD, rH1, rHξ]
    rw [hD_mvt]
    field_simp [hD₀_pos.ne', hH1₀_pos.ne', hH1_pos.ne', hHξ_pos.ne']
  by_cases hN80 : 80 ≤ N
  · obtain ⟨hrHξ_half, hrHξ_ge_N⟩ := mvt_ratio_large_N hN80 hq hs_pos hm_pos hms hsN hmq_le
      hsm_lt_2q hA_pos hB_pos hAB_lt_pi hAB_lt_N hK_ge_half hK_mem.2 h1K_lt hξ_mem hD_mvt
      hrD_le1 hrH1_quarter
    have hNR80 : (80 : ℝ) ≤ N := by exact_mod_cast hN80
    have hprod_lb : 1 - 1307 / (N : ℝ) ^ 2 ≤ rH1 * rHξ := by
      have h1280 : 0 ≤ 1 - 1280 / (N : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hNR80]
      have h27 : 0 ≤ 1 - 27 / (N : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith only [hNR80]
      have hm := mul_le_mul hrH1_ge_N hrHξ_ge_N h1280 (by linarith only [hrH1_quarter])
      have hexp : (1 - 27 / (N : ℝ) ^ 2) * (1 - 1280 / (N : ℝ) ^ 2) =
          1 - 1307 / (N : ℝ) ^ 2 + (27 / (N : ℝ) ^ 2) * (1280 / (N : ℝ) ^ 2) := by ring
      have hrem : 0 ≤ (27 / (N : ℝ) ^ 2) * (1280 / (N : ℝ) ^ 2) := by positivity
      linarith only [hm, hexp, hrem]
    have hprod_ub : rH1 * rHξ ≤ 1 := by
      calc rH1 * rHξ
          ≤ 1 * 1 := mul_le_mul hrH1_le1 hrHξ_le1 (by linarith only [hrHξ_half]) zero_le_one
        _ = 1 := one_mul 1
    have hprod_ge : (1 / 8 : ℝ) ≤ rH1 * rHξ := by nlinarith only [hrH1_quarter, hrHξ_half]
    have hnum_abs : |rD - rH1 * rHξ| ≤ 1307 / (N : ℝ) ^ 2 := by
      rw [abs_le]
      have h20_1307 : 20 / (N : ℝ) ^ 2 ≤ 1307 / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      change 1 - 20 / (N : ℝ) ^ 2 ≤ rD at hrD_ge
      change rD ≤ 1 at hrD_le1
      exact ⟨by linarith only [hrD_ge, hprod_ub, h20_1307],
        by linarith only [hrD_le1, hprod_lb]⟩
    have hprod_pos : 0 < rH1 * rHξ := by linarith only [hprod_ge]
    have hrH1_ne : rH1 ≠ 0 := by linarith only [hrH1_quarter]
    have hrHξ_ne : rHξ ≠ 0 := by linarith only [hrHξ_half]
    have hsub_eq : (1 - K) / L - 1 = (rD - rH1 * rHξ) / (rH1 * rHξ) := by
      rw [hratio_eq]
      field_simp [hrH1_ne, hrHξ_ne]
    rw [hsub_eq, abs_div, abs_of_pos hprod_pos]
    calc |rD - rH1 * rHξ| / (rH1 * rHξ)
        ≤ (1307 / (N : ℝ) ^ 2) / (1 / 8) :=
          div_le_div₀ (by positivity) hnum_abs (by norm_num) hprod_ge
      _ = 10456 / (N : ℝ) ^ 2 := by ring
      _ ≤ max 10456 (4 * (2 : ℝ) ^ 80 * 80 ^ 2) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hN_lt80 : N < 80 := lt_of_not_ge hN80
    have hNR_le80 : (N : ℝ) ≤ 80 := by exact_mod_cast hN_lt80.le
    have hsm_le80 : (s : ℝ) / m - 1 ≤ 80 := by
      have h1 : (s : ℝ) / m ≤ s := div_le_self hsR.le (by exact_mod_cast hm_pos : (1 : ℝ) ≤ m)
      have h2 : (s : ℝ) ≤ N := by exact_mod_cast hsN
      linarith only [h1, h2, hNR_le80]
    have hq_le80 : q - 1 ≤ 80 := by omega
    have hrHξ_ge_pow : (1 / 2 : ℝ) ^ (80 : ℕ) ≤ rHξ := by
      rw [le_div_iff₀ hH1_pos]
      dsimp only [Hξ, radialEqDeriv]
      rw [hH1_split]
      have h1 : (1 / 2 : ℝ) ^ (80 : ℕ) ≤ ξ ^ ((s : ℝ) / m - 1) := by
        calc (1 / 2 : ℝ) ^ (80 : ℕ)
            = (1 / 2 : ℝ) ^ (80 : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (1 / 2 : ℝ) ^ ((s : ℝ) / m - 1) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsm_le80
          _ ≤ ξ ^ ((s : ℝ) / m - 1) :=
              Real.rpow_le_rpow (by norm_num) hξ_ge_half hsm_sub_nonneg
      have h2 : (1 / 2 : ℝ) ^ (80 : ℕ) ≤ ξ ^ (q - 1) := by
        calc (1 / 2 : ℝ) ^ (80 : ℕ)
            ≤ (1 / 2 : ℝ) ^ (q - 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_le80
          _ ≤ ξ ^ (q - 1) := pow_le_pow_left₀ (by norm_num) hξ_ge_half (q - 1)
      have hsm_pos : 0 < (s : ℝ) / m := by positivity
      nlinarith only [h1, h2, mul_pos hsm_pos hsA_pos, mul_pos hqR hsB_pos]
    have hprod_ge : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (80 : ℕ) ≤ rH1 * rHξ :=
      mul_le_mul hrH1_quarter hrHξ_ge_pow (by positivity) (by linarith only [hrH1_quarter])
    have hratio_pos : 0 < (1 - K) / L := div_pos h1K_pos hL_pos
    have hratio_le : (1 - K) / L ≤ 4 * (2 : ℝ) ^ (80 : ℕ) := by
      rw [hratio_eq]
      calc rD / (rH1 * rHξ)
          ≤ 1 / ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (80 : ℕ)) :=
            div_le_div₀ zero_le_one hrD_le1 (by positivity) hprod_ge
        _ = 4 * (2 : ℝ) ^ (80 : ℕ) := by rw [one_div_pow]; field_simp
    have hC_ge1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (80 : ℕ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (80 : ℕ) := one_le_pow₀ (by norm_num)
      linarith only [h1]
    have habs_le : |(1 - K) / L - 1| ≤ 4 * (2 : ℝ) ^ (80 : ℕ) := by
      rw [abs_le]; exact ⟨by linarith only [hratio_pos, hC_ge1], by linarith only [hratio_le]⟩
    have hscale : (1 : ℝ) ≤ 80 ^ 2 / (N : ℝ) ^ 2 := by
      rw [one_le_div (by positivity)]; nlinarith only [hNR_le80, hNR_pos]
    calc |(1 - K) / L - 1|
        ≤ (4 * (2 : ℝ) ^ (80 : ℕ)) * 1 := by linarith only [habs_le]
      _ ≤ (4 * (2 : ℝ) ^ (80 : ℕ)) * (80 ^ 2 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (4 * (2 : ℝ) ^ (80 : ℕ) * 80 ^ 2) / (N : ℝ) ^ 2 := by ring
      _ ≤ max 10456 (4 * (2 : ℝ) ^ 80 * 80 ^ 2) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Uniform Asymptotic Theorem and Irrational Limit -/

/-- Uniform asymptotic estimate (`thm:farey-asymptotic`, `eq:uniform-farey-asymptotic`):
there is an absolute constant `C > 0` such that for every order `N ≥ 4`, every consecutive pair
`f < g` in `F_N^+`, and every `θ` with `f < θ / (2π) < g`, the relative error between
`1 - K_N(θ)` and the leading term `fareyLeadingTerm q s m t` is at most `C / N ^ 2`, uniformly
even as `t` approaches `0` or `1`. -/
theorem uniform_farey_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 4 ≤ N →
      ∀ (f g : ℚ), IsConsecutiveFareyPos N f g →
      ∀ (θ : ℝ), (f : ℝ) < θ / (2 * Real.pi) → θ / (2 * Real.pi) < (g : ℝ) →
        let d := orientFareyPair f g (θ / (2 * Real.pi))
        let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
        let m := arcM N q
        let t := fareyIntervalProp p r q s y
        let L := fareyLeadingTerm q s m t
        |((1 - candidateModulus N θ) / L) - 1| ≤ C / (N : ℝ) ^ 2 := by
  refine ⟨max 10456 (4 * (2 : ℝ) ^ 80 * 80 ^ 2),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10456) (le_max_left _ _), ?_⟩
  intro N hN f g hcons θ hf hg
  dsimp only
  have hspec := orientFareyPair_spec (by omega) hcons hf hg
  have hbud := angle_budget (by omega) hcons hf hg
  have hbud4 := angle_budget_four_le hN hcons hf hg
  have hmod := candidateModulus_eq_of_between (by omega) hcons hf hg
  dsimp only at hspec hbud hbud4 hmod
  rcases hspec with ⟨hq, hqs, hsN, hadd, _, hdet, _, _, _, _, _, _, _, _⟩
  rcases hbud with ⟨ht_mem, hA_eq, hB_eq, _, _, _, _, _⟩
  rcases hbud4 with ⟨_, _, hAB_le⟩
  have hs_pos : 0 < (orientFareyPair f g (θ / (2 * Real.pi))).2.2.2.1 := lt_trans hq hqs
  have ht_eq := fareyIntervalProp_eq_div hq hs_pos hdet
    (orientFareyPair f g (θ / (2 * Real.pi))).2.2.2.2
  rw [← ht_eq] at ht_mem hA_eq hB_eq
  rw [hmod]
  exact uniform_farey_asymptotic_core hN hq hqs hsN hadd rfl ht_mem.1 ht_mem.2 hA_eq hB_eq hAB_le

/-- Asymptotic equivalence along successive Farey intervals for a fixed irrational angle
$x \in (0, 1/2)$ (second part of `thm:farey-asymptotic`): the ratio of $1 - K_N(2\pi x)$ to
`irrationalFareyLeadingTerm x N` tends to $1$ as $N \to \infty$, without any lower bound on
$t_N$ or $1 - t_N$. -/
theorem tendsto_farey_asymptotic_irrational {x : ℝ} (hx : Irrational x)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 - candidateModulus N (2 * Real.pi * x)) / irrationalFareyLeadingTerm x N)
      Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC_pos, hbound⟩ := uniform_farey_asymptotic
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt (C / ε))
  refine ⟨max 4 N₀, fun N hN ↦ ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left 4 N₀) hN
  have hN_ge : N₀ ≤ N := le_trans (le_max_right 4 N₀) hN
  have hx_not : ∀ r ∈ fareyPos N, (r : ℝ) ≠ x := fun r _ hrx ↦ hx ⟨r, hrx⟩
  have hcons := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0.le hx1.le hx_not
  dsimp only at hcons
  have hx_div : 2 * Real.pi * x / (2 * Real.pi) = x := by
    field_simp [Real.two_pi_pos.ne']
  have hb := hbound N hN4 (fareyLeftEndpoint N x) (Rat.fareySucc N (fareyLeftEndpoint N x))
    hcons.1 (2 * Real.pi * x) (by rw [hx_div]; exact hcons.2.1) (by rw [hx_div]; exact hcons.2.2)
  dsimp only at hb
  rw [hx_div] at hb
  rw [Real.dist_eq, irrationalFareyLeadingTerm_def]
  dsimp only
  have hN_gt_sqrt : Real.sqrt (C / ε) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hN_ge)
  have hN_sq_gt : C / ε < (N : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (C / ε) := Real.sqrt_nonneg _
    have hsq := mul_self_lt_mul_self h0 hN_gt_sqrt
    rw [Real.mul_self_sqrt (div_pos hC_pos hε).le, ← sq] at hsq
    exact hsq
  have hC_lt : C / (N : ℝ) ^ 2 < ε := by
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at hN_sq_gt
    linarith
  exact lt_of_le_of_lt hb hC_lt

end Papers.arxiv_2609_26058
