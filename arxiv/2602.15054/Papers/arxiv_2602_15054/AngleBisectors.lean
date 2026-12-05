module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Vassilev, "A note on an inequality
   involving the sides and medians in a triangle", arXiv:2602.15054 (v2),
   https://arxiv.org/abs/2602.15054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15054.Defs

/-!
# Altitude and Internal Angle Bisector Inequalities

This module formalizes Section 4 of Peter Vassilev, *A note on an inequality involving the sides
and medians in a triangle* (`arXiv:2602.15054v2`), establishing the analogues of `\eqref{INEQ}`
and `\eqref{INEQS}` for altitudes and internal angle bisectors, together with Steiner–Lehmus
monotonicity and Lemma 5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_15054.altitude_side_sqrt_ineq`: analogue of `\eqref{INEQ}` for altitudes,
  $(\sqrt{bc} - a) h_a + (\sqrt{ac} - b) h_b + (\sqrt{ab} - c) h_c \ge 0$.
* `Papers.arxiv_2602_15054.side_ratio_sum_ge_side_sum`: side-ratio inequality
  $\frac{ab}{c} + \frac{ac}{b} + \frac{bc}{a} \ge a + b + c$.
* `Papers.arxiv_2602_15054.altitude_side_sq_ineq`: analogue of `\eqref{INEQS}` for altitudes,
  $(bc - a^2) h_a + (ac - b^2) h_b + (ab - c^2) h_c \ge 0$.
* `Papers.arxiv_2602_15054.angleBisectorLength_anti_mono`: Steiner–Lehmus monotonicity
  $l_2 \le l_1 \le l_0$ whenever $a_0 \le a_1 \le a_2$.
* `Papers.arxiv_2602_15054.middle_side_mul_angleBisector_ge_max`: Lemma 5,
  $a_1 l_1 \ge \max(a_0 l_0, a_2 l_2)$ whenever $a_0 \le a_1 \le a_2$.
* `Papers.arxiv_2602_15054.angleBisector_aux_lower_bound_printed_false` and
  `Papers.arxiv_2602_15054.exists_counterexample_angleBisector_aux_lower_bound`: refutation and
  $(1, 2, 2)$ Euclidean triangle witness showing that the printed intermediate display in
  `mediansinequalityv2.tex`, Section 4, lines 336–337, does not hold as printed.
* `Papers.arxiv_2602_15054.angleBisector_aux_lower_bound_repaired`: sharp repaired two-sided
  algebraic bound for `mediansinequalityv2.tex`, Section 4, lines 336–337.
* `Papers.arxiv_2602_15054.sqrt_c_mul_lc_le_sqrt_a_mul_la`: auxiliary inequality
  $\sqrt{c} l_c \le \sqrt{a} l_a$ whenever $a \le b \le c$.
* `Papers.arxiv_2602_15054.angleBisector_side_sqrt_ineq`: analogue of `\eqref{INEQ}` for
  internal angle bisectors,
  $(\sqrt{bc} - a) l_a + (\sqrt{ac} - b) l_b + (\sqrt{ab} - c) l_c \ge 0$.
* `Papers.arxiv_2602_15054.angleBisector_ratio_lower_bound`: lower bound
  $\frac{l_0}{l_1} \ge \frac{a_2 + a_1 - a_0}{a_2}$ whenever $a_0 \le a_1 \le a_2$.
* `Papers.arxiv_2602_15054.angleBisector_side_sq_ineq`: analogue of `\eqref{INEQS}` for
  internal angle bisectors,
  $(bc - a^2) l_a + (ac - b^2) l_b + (ab - c^2) l_c \ge 0$.

## Source correspondence

* Section 4, lines 256–260 (`\eqref{INEQ}` for altitudes): `altitude_side_sqrt_ineq`.
* Section 4, lines 261–272 (side-ratio inequality): `side_ratio_sum_ge_side_sum`.
* Section 4, lines 260–263 (`\eqref{INEQS}` for altitudes): `altitude_side_sq_ineq`.
* Section 4, lines 276–307 (unlabelled Lemma 5): `middle_side_mul_angleBisector_ge_max`.
* Section 4, line 328 (auxiliary inequality $\sqrt{c} l_c \le \sqrt{a} l_a$):
  `sqrt_c_mul_lc_le_sqrt_a_mul_la`.
* Section 4, lines 336–337 (Case-2 intermediate display and sign repair):
  `angleBisector_aux_lower_bound_printed_false`,
  `exists_counterexample_angleBisector_aux_lower_bound`,
  `angleBisector_aux_lower_bound_repaired`.
* Section 4, lines 309–343 (`\eqref{INEQ}` for internal angle bisectors):
  `angleBisector_side_sqrt_ineq`.
* Section 4, lines 345–386 (`\eqref{INEQS}` for internal angle bisectors and line 378 ratio
  bound): `angleBisector_ratio_lower_bound`, `angleBisector_side_sq_ineq`.

## Formalization notes

* `mediansinequalityv2.tex`, Section 4, lines 336–337 (`arXiv:2602.15054v2`): in Case 2
  ($c l_c > a l_a$, $a \le b \le c$), the printed intermediate display states
  $(b+c-a)/(b+c)^2 - (a+b-c)/(a+b)^2 \ge (c-a)(1/((a+b)(b+c)) + 1/(a+b)^2)$, which has a $+$
  instead of a $-$ on the $1/((a+b)(b+c))$ term and fails strictly whenever $a < c$
  (`angleBisector_aux_lower_bound_printed_false`,
  `exists_counterexample_angleBisector_aux_lower_bound`, where the $(1, 2, 2)$ triangle witness
  also satisfies $a l_a < c l_c$). With the minus sign, the expression
  $(c-a)(1/(a+b)^2 - 1/((a+b)(b+c)))$ simplifies to $(c-a)^2 / ((a+b)^2(b+c)) \ge 0$ and is
  bounded above by $(b+c-a)/(b+c)^2 - (a+b-c)/(a+b)^2$
  (`angleBisector_aux_lower_bound_repaired`), leaving the proof of `\eqref{INEQ}` for internal
  angle bisectors (`angleBisector_side_sqrt_ineq`) intact.
-/

public section

namespace Papers.arxiv_2602_15054

open EuclideanGeometry Affine

/-! ### Private AM-GM and permutation helpers -/

private lemma three_mul_le_cube_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have h1 : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  have h2 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  linarith

private lemma three_le_add_of_mul_eq_one {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hprod : u * v * w = 1) : 3 ≤ u + v + w := by
  set x := u ^ ((1 : ℝ) / 3)
  set y := v ^ ((1 : ℝ) / 3)
  set z := w ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hu _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hv _
  have hz0 : 0 ≤ z := Real.rpow_nonneg hw _
  have hx3 : x ^ 3 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hy3 : y ^ 3 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have hz3 : z ^ 3 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num
  have hxyz3 : (x * y * z) ^ 3 = 1 ^ 3 := by
    calc
      (x * y * z) ^ 3 = x ^ 3 * y ^ 3 * z ^ 3 := by ring
      _ = u * v * w := by rw [hx3, hy3, hz3]
      _ = 1 ^ 3 := by rw [hprod]; norm_num
  have hxyz : x * y * z = 1 :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective hxyz3
  have hamgm := three_mul_le_cube_add hx0 hy0 hz0
  linarith

private lemma symm3_reindex_sum (g : Fin 3 → ℝ) (e : Fin 3 ≃ Fin 3) :
    g (e.symm 0) + g (e.symm 1) + g (e.symm 2) = g 0 + g 1 + g 2 := by
  have hsum : ∑ i : Fin 3, g (e.symm i) = ∑ i : Fin 3, g i :=
    Equiv.sum_comp e.symm g
  simpa [Fin.sum_univ_three, add_assoc] using hsum

private lemma symm3_reindex_quad_sum (e : Fin 3 ≃ Fin 3) (f g h : Fin 3 → ℝ)
    (term : ℝ → ℝ → ℝ → ℝ → ℝ) (hterm : ∀ x y z w, term x y z w = term y x z w) :
    term (f (e.symm 1)) (f (e.symm 2)) (g (e.symm 0)) (h (e.symm 0)) +
    term (f (e.symm 0)) (f (e.symm 2)) (g (e.symm 1)) (h (e.symm 1)) +
    term (f (e.symm 0)) (f (e.symm 1)) (g (e.symm 2)) (h (e.symm 2)) =
      term (f 1) (f 2) (g 0) (h 0) +
      term (f 0) (f 2) (g 1) (h 1) +
      term (f 0) (f 1) (g 2) (h 2) := by
  have h01 : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have h12 : e.symm 1 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  have h02 : e.symm 0 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  generalize ha0 : e.symm 0 = a0
  generalize ha1 : e.symm 1 = a1
  generalize ha2 : e.symm 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp_all only [ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, not_true_eq_false]
  · rw [hterm (f 1) (f 0)]
  · rw [hterm (f 1) (f 0)]; ring
  · rw [hterm (f 1) (f 0)]; ring
  · rw [hterm (f 1) (f 0)]; ring
  · rw [hterm (f 1) (f 0)]; ring
  · rw [hterm (f 1) (f 0)]; ring

/-! ### Private real-algebraic helpers for internal angle bisectors -/

private lemma bisector_mul_sq_ge_left_real {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ b ^ 2 * (a * c * (b + a + c) * (a + c - b) / (a + c) ^ 2) -
      a ^ 2 * (b * c * (a + b + c) * (b + c - a) / (b + c) ^ 2) := by
  have hid :
      b ^ 2 * (a * c * (b + a + c) * (a + c - b) / (a + c) ^ 2) -
        a ^ 2 * (b * c * (a + b + c) * (b + c - a) / (b + c) ^ 2) =
        a * b * c * (a + b + c) ^ 2 * (b - a) *
          (a * (b - a) + (c - b) * (c + b)) / ((a + c) ^ 2 * (b + c) ^ 2) := by
    field_simp [(add_pos ha hc).ne', (add_pos hb hc).ne']
    ring
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
  rw [hid]
  positivity

private lemma bisector_mul_sq_ge_right_real {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ b ^ 2 * (a * c * (b + a + c) * (a + c - b) / (a + c) ^ 2) -
      c ^ 2 * (a * b * (c + a + b) * (a + b - c) / (a + b) ^ 2) := by
  have hid :
      b ^ 2 * (a * c * (b + a + c) * (a + c - b) / (a + c) ^ 2) -
        c ^ 2 * (a * b * (c + a + b) * (a + b - c) / (a + b) ^ 2) =
        a * b * c * (a + b + c) ^ 2 * (c - b) *
          ((b - a) * (b + a) + c * (c - b)) / ((a + c) ^ 2 * (a + b) ^ 2) := by
    field_simp [(add_pos ha hc).ne', (add_pos ha hb).ne']
    ring
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
  rw [hid]
  positivity

private lemma angleBisector_aux_lower_bound_printed_false_real {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    (b + c - a) / (b + c) ^ 2 - (a + b - c) / (a + b) ^ 2 <
      (c - a) * (1 / ((a + b) * (b + c)) + 1 / (a + b) ^ 2) := by
  have hdiff :
      (b + c - a) / (b + c) ^ 2 - (a + b - c) / (a + b) ^ 2 -
        (c - a) * (1 / ((a + b) * (b + c)) + 1 / (a + b) ^ 2) =
        (c - a) * (-(a * (c - a) + 2 * b ^ 2 + 2 * b * c)) /
          ((a + b) ^ 2 * (b + c) ^ 2) := by
    field_simp [(add_pos ha hb).ne', (add_pos hb hc).ne']
    ring
  have hca : 0 < c - a := sub_pos.mpr hac
  have h1 : a ^ 2 ≤ b ^ 2 := by
    simpa only [sq] using mul_le_mul hab hab ha.le hb.le
  have h2 : a ^ 2 ≤ b * c := by
    simpa only [sq] using mul_le_mul hab (hab.trans hbc) ha.le hb.le
  have hpos_inner : 0 < a * (c - a) + 2 * b ^ 2 + 2 * b * c := by
    linarith [h1, h2, mul_pos ha hca, sq_pos_of_pos ha]
  have hnum_neg : (c - a) * (-(a * (c - a) + 2 * b ^ 2 + 2 * b * c)) < 0 :=
    mul_neg_of_pos_of_neg hca (neg_lt_zero.mpr hpos_inner)
  have hden_pos : 0 < (a + b) ^ 2 * (b + c) ^ 2 := by positivity
  have hlt :
      (b + c - a) / (b + c) ^ 2 - (a + b - c) / (a + b) ^ 2 -
        (c - a) * (1 / ((a + b) * (b + c)) + 1 / (a + b) ^ 2) < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  linarith

private lemma angleBisector_aux_lower_bound_repaired_real {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ (c - a) * (1 / (a + b) ^ 2 - 1 / ((a + b) * (b + c))) ∧
      (c - a) * (1 / (a + b) ^ 2 - 1 / ((a + b) * (b + c))) ≤
        (b + c - a) / (b + c) ^ 2 - (a + b - c) / (a + b) ^ 2 := by
  have hab0 : a + b ≠ 0 := (add_pos ha hb).ne'
  have hbc0 : b + c ≠ 0 := (add_pos hb hc).ne'
  have hca : 0 ≤ c - a := sub_nonneg.mpr (hab.trans hbc)
  refine ⟨?_, ?_⟩
  · have hid1 :
        (c - a) * (1 / (a + b) ^ 2 - 1 / ((a + b) * (b + c))) =
          (c - a) ^ 2 / ((a + b) ^ 2 * (b + c)) := by
      field_simp [hab0, hbc0]
      ring
    rw [hid1]
    positivity
  · have hid2 :
        ((b + c - a) / (b + c) ^ 2 - (a + b - c) / (a + b) ^ 2) -
          (c - a) * (1 / (a + b) ^ 2 - 1 / ((a + b) * (b + c))) =
          a * (c - a) * (a + 2 * b + c) / ((a + b) ^ 2 * (b + c) ^ 2) := by
      field_simp [hab0, hbc0]
      ring
    have hnonneg : 0 ≤ a * (c - a) * (a + 2 * b + c) / ((a + b) ^ 2 * (b + c) ^ 2) := by
      positivity
    linarith

private lemma angleBisector_ratio_lower_bound_real {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≤ b) (hbc : b ≤ c)
    (htri0 : 0 < b + c - a) (htri1 : 0 < a + c - b) :
    (c + b - a) / c ≤
      (Real.sqrt (b * c * (a + b + c) * (b + c - a)) / (b + c)) /
        (Real.sqrt (a * c * (b + a + c) * (a + c - b)) / (a + c)) := by
  have hrad0 :
      Real.sqrt (b * c * (a + b + c) * (b + c - a)) =
        Real.sqrt b * Real.sqrt (c * (a + b + c)) * Real.sqrt (b + c - a) := by
    rw [← Real.sqrt_mul hb.le, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hrad1 :
      Real.sqrt (a * c * (b + a + c) * (a + c - b)) =
        Real.sqrt a * Real.sqrt (c * (a + b + c)) * Real.sqrt (a + c - b) := by
    rw [← Real.sqrt_mul ha.le, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hratio_eq :
      (Real.sqrt (b * c * (a + b + c) * (b + c - a)) / (b + c)) /
          (Real.sqrt (a * c * (b + a + c) * (a + c - b)) / (a + c)) =
        (Real.sqrt (b + c - a) / Real.sqrt (a + c - b)) *
          (Real.sqrt b / Real.sqrt a * ((a + c) / (b + c))) := by
    rw [hrad0, hrad1]
    have hcommon : Real.sqrt (c * (a + b + c)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsqacb : Real.sqrt (a + c - b) ≠ 0 := (Real.sqrt_pos.mpr htri1).ne'
    field_simp [hcommon, hsqa, hsqacb, (add_pos hb hc).ne', (add_pos ha hc).ne']
  have hfactor : 1 ≤ Real.sqrt b / Real.sqrt a * ((a + c) / (b + c)) := by
    have hsq_diff :
        (Real.sqrt b / Real.sqrt a * ((a + c) / (b + c))) ^ 2 - 1 ^ 2 =
          (b - a) * (c ^ 2 - a * b) / (a * (b + c) ^ 2) := by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]
      field_simp [ha.ne', (add_pos hb hc).ne']
      ring
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hcab : 0 ≤ c ^ 2 - a * b := by nlinarith
    have hnonneg : 0 ≤ (Real.sqrt b / Real.sqrt a * ((a + c) / (b + c))) ^ 2 - 1 ^ 2 := by
      rw [hsq_diff]
      positivity
    exact (sq_le_sq₀ zero_le_one (by positivity)).mp (by linarith)
  have hstep1 :
      Real.sqrt (b + c - a) / Real.sqrt (a + c - b) ≤
        (Real.sqrt (b * c * (a + b + c) * (b + c - a)) / (b + c)) /
          (Real.sqrt (a * c * (b + a + c) * (a + c - b)) / (a + c)) := by
    rw [hratio_eq]
    have hpos : 0 ≤ Real.sqrt (b + c - a) / Real.sqrt (a + c - b) := by positivity
    nlinarith
  have hstep2 :
      Real.sqrt (b + c - a) / Real.sqrt (a + c - b) =
        (c + b - a) / Real.sqrt (c ^ 2 - (b - a) ^ 2) := by
    have hnum : Real.sqrt (b + c - a) * Real.sqrt (b + c - a) = c + b - a := by
      rw [Real.mul_self_sqrt htri0.le]
      ring
    have hden :
        Real.sqrt (a + c - b) * Real.sqrt (b + c - a) = Real.sqrt (c ^ 2 - (b - a) ^ 2) := by
      rw [← Real.sqrt_mul htri1.le]
      congr 1
      ring
    rw [← hnum, ← hden]
    have hpos : Real.sqrt (b + c - a) ≠ 0 := (Real.sqrt_pos.mpr htri0).ne'
    field_simp [hpos]
  have hden_pos : 0 < Real.sqrt (c ^ 2 - (b - a) ^ 2) := by
    have hprod_eq : c ^ 2 - (b - a) ^ 2 = (a + c - b) * (b + c - a) := by ring
    rw [hprod_eq]
    exact Real.sqrt_pos.mpr (mul_pos htri1 htri0)
  have hden_le : Real.sqrt (c ^ 2 - (b - a) ^ 2) ≤ c := by
    have hsub_le : c ^ 2 - (b - a) ^ 2 ≤ c ^ 2 := by linarith [sq_nonneg (b - a)]
    calc
      Real.sqrt (c ^ 2 - (b - a) ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsub_le
      _ = c := Real.sqrt_sq hc.le
  have hstep3 : (c + b - a) / c ≤ (c + b - a) / Real.sqrt (c ^ 2 - (b - a) ^ 2) :=
    div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  linarith

section EuclideanTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Section 4A: Altitude inequalities and side-ratio inequality -/

private lemma height_eq_two_mul_volume_div (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.height i = 2 * T.volume / sideLength T i := by
  have h := sideLength_mul_height_eq_two_mul_volume T i
  field_simp [(sideLength_pos T i).ne'] at h ⊢
  linarith

/-- Analogue of `\eqref{INEQ}` for the altitudes of a Euclidean triangle:
$(\sqrt{bc} - a) h_a + (\sqrt{ac} - b) h_b + (\sqrt{ab} - c) h_c \ge 0$
(`mediansinequalityv2.tex`, Section 4, lines 256–260). -/
theorem altitude_side_sqrt_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * T.height 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * T.height 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * T.height 2 := by
  set a := sideLength T 0
  set b := sideLength T 1
  set c := sideLength T 2
  set S := T.volume
  have ha : 0 < a := sideLength_pos T 0
  have hb : 0 < b := sideLength_pos T 1
  have hc : 0 < c := sideLength_pos T 2
  have hS : 0 < S := triangle_volume_pos T
  set u := Real.sqrt (b * c) / a
  set v := Real.sqrt (a * c) / b
  set w := Real.sqrt (a * b) / c
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hw : 0 ≤ w := by positivity
  have hprod : u * v * w = 1 := by
    dsimp [u, v, w]
    have hsq_num :
        (Real.sqrt (b * c) * Real.sqrt (a * c) * Real.sqrt (a * b)) ^ 2 = (a * b * c) ^ 2 := by
      calc
        (Real.sqrt (b * c) * Real.sqrt (a * c) * Real.sqrt (a * b)) ^ 2
          = Real.sqrt (b * c) ^ 2 * Real.sqrt (a * c) ^ 2 * Real.sqrt (a * b) ^ 2 := by ring
        _ = (b * c) * (a * c) * (a * b) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity)]
        _ = (a * b * c) ^ 2 := by ring
    have hnum : Real.sqrt (b * c) * Real.sqrt (a * c) * Real.sqrt (a * b) = a * b * c :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_num
    calc
      Real.sqrt (b * c) / a * (Real.sqrt (a * c) / b) * (Real.sqrt (a * b) / c)
        = (Real.sqrt (b * c) * Real.sqrt (a * c) * Real.sqrt (a * b)) / (a * b * c) := by ring
      _ = (a * b * c) / (a * b * c) := by rw [hnum]
      _ = 1 := div_self (by positivity)
  have hamgm : 3 ≤ u + v + w := three_le_add_of_mul_eq_one hu hv hw hprod
  have hid :
      (Real.sqrt (b * c) - a) * T.height 0 +
      (Real.sqrt (a * c) - b) * T.height 1 +
      (Real.sqrt (a * b) - c) * T.height 2 = 2 * S * (u + v + w - 3) := by
    have hh0 : T.height 0 = 2 * S / a := height_eq_two_mul_volume_div T 0
    have hh1 : T.height 1 = 2 * S / b := height_eq_two_mul_volume_div T 1
    have hh2 : T.height 2 = 2 * S / c := height_eq_two_mul_volume_div T 2
    rw [hh0, hh1, hh2]
    dsimp [u, v, w]
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  rw [hid]
  nlinarith

private lemma side_ratio_sum_ge_side_sum_ordered {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c) :
    a + b + c ≤ a * b / c + a * c / b + b * c / a := by
  have hid :
      (a * b / c + a * c / b + b * c / a) - (a + b + c) =
        (b / a - 1) * c + (a * c / b ^ 2 - 1) * b + (b / c - 1) * a := by
    field_simp [ha.ne', hb.ne', hc.ne']
    ring
  have h1 : 0 ≤ b / a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  have h2 : b / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hc).mpr hbc)
  have ht1 : (b / a - 1) * b ≤ (b / a - 1) * c := mul_le_mul_of_nonneg_left hbc h1
  have ht2 : (b / c - 1) * b ≤ (b / c - 1) * a := mul_le_mul_of_nonpos_left hab h2
  have hprod : (b / a) * (a * c / b ^ 2) * (b / c) = 1 := by
    field_simp [ha.ne', hb.ne', hc.ne']
  have hamgm : 3 ≤ b / a + a * c / b ^ 2 + b / c :=
    three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) hprod
  have hmid :
      b * (b / a + a * c / b ^ 2 + b / c - 3) ≤
        (b / a - 1) * c + (a * c / b ^ 2 - 1) * b + (b / c - 1) * a := by
    linarith
  have hnonneg : 0 ≤ b * (b / a + a * c / b ^ 2 + b / c - 3) := by nlinarith
  linarith

/-- Side-ratio inequality $\frac{ab}{c} + \frac{ac}{b} + \frac{bc}{a} \ge a + b + c$ for a
Euclidean triangle (`mediansinequalityv2.tex`, Section 4, lines 261–272). -/
theorem side_ratio_sum_ge_side_sum (T : Affine.Triangle ℝ P) :
    sideLength T 0 + sideLength T 1 + sideLength T 2 ≤
      sideLength T 0 * sideLength T 1 / sideLength T 2 +
      sideLength T 0 * sideLength T 2 / sideLength T 1 +
      sideLength T 1 * sideLength T 2 / sideLength T 0 := by
  obtain ⟨e, h01, h12⟩ := exists_reindex_sideLength_mono T
  set T' := T.reindex e
  have hord := side_ratio_sum_ge_side_sum_ordered
    (sideLength_pos T' 0) (sideLength_pos T' 1) (sideLength_pos T' 2) h01 h12
  have hlhs :
      sideLength T' 0 + sideLength T' 1 + sideLength T' 2 =
        sideLength T 0 + sideLength T 1 + sideLength T 2 := by
    simp only [T', sideLength_reindex]
    exact symm3_reindex_sum (sideLength T) e
  have hrhs :
      sideLength T' 1 * sideLength T' 2 / sideLength T' 0 +
      sideLength T' 0 * sideLength T' 2 / sideLength T' 1 +
      sideLength T' 0 * sideLength T' 1 / sideLength T' 2 =
        sideLength T 1 * sideLength T 2 / sideLength T 0 +
        sideLength T 0 * sideLength T 2 / sideLength T 1 +
        sideLength T 0 * sideLength T 1 / sideLength T 2 := by
    simp only [T', sideLength_reindex]
    rw [symm3_reindex_quad_sum e (sideLength T) (sideLength T) (sideLength T)
      (fun x y z _ ↦ x * y / z) (fun x y z w ↦ by ring)]
  linarith

/-- Analogue of `\eqref{INEQS}` for the altitudes of a Euclidean triangle:
$(bc - a^2) h_a + (ac - b^2) h_b + (ab - c^2) h_c \ge 0$ (`mediansinequalityv2.tex`, Section 4,
lines 260–263). -/
theorem altitude_side_sq_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * T.height 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * T.height 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * T.height 2 := by
  have ha : sideLength T 0 ≠ 0 := sideLength_ne_zero T 0
  have hb : sideLength T 1 ≠ 0 := sideLength_ne_zero T 1
  have hc : sideLength T 2 ≠ 0 := sideLength_ne_zero T 2
  have hS : 0 < T.volume := triangle_volume_pos T
  have hid :
      (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * T.height 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * T.height 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * T.height 2 =
        2 * T.volume *
          ((sideLength T 0 * sideLength T 1 / sideLength T 2 +
            sideLength T 0 * sideLength T 2 / sideLength T 1 +
            sideLength T 1 * sideLength T 2 / sideLength T 0) -
          (sideLength T 0 + sideLength T 1 + sideLength T 2)) := by
    rw [height_eq_two_mul_volume_div T 0, height_eq_two_mul_volume_div T 1,
      height_eq_two_mul_volume_div T 2]
    field_simp [ha, hb, hc]
    ring
  rw [hid]
  have hratio := side_ratio_sum_ge_side_sum T
  nlinarith

/-! ### Section 4B: Steiner–Lehmus monotonicity, Lemma 5, and internal angle bisectors -/

private lemma angleBisectorLength_le_of_sideLength_le (T : Affine.Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hle : sideLength T i ≤ sideLength T j) :
    angleBisectorLength T j ≤ angleBisectorLength T i := by
  set a := sideLength T i
  set b := sideLength T j
  set c := sideLength T k
  have ha : 0 < a := sideLength_pos T i
  have hb : 0 < b := sideLength_pos T j
  have hc : 0 < c := sideLength_pos T k
  have hsq_i := angleBisectorLength_sq T hij hjk hik
  have hsq_j := angleBisectorLength_sq T hij.symm hik hjk
  have hdiff :
      angleBisectorLength T i ^ 2 - angleBisectorLength T j ^ 2 =
        c * (a + b + c) * (b - a) *
          (c ^ 3 + c ^ 2 * (a + b) + 3 * a * b * c + a * b * (a + b)) /
          ((b + c) ^ 2 * (a + c) ^ 2) := by
    rw [hsq_i, hsq_j]
    have hbc2 : (sideLength T j + sideLength T k) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos hb hc).ne'
    have hac2 : (sideLength T i + sideLength T k) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos ha hc).ne'
    rw [div_sub_div _ _ hbc2 hac2,
      div_eq_div_iff (mul_ne_zero hbc2 hac2) (mul_ne_zero hbc2 hac2)]
    dsimp [a, b, c]
    ring
  have hba : 0 ≤ b - a := sub_nonneg.mpr hle
  have hnonneg : 0 ≤ angleBisectorLength T i ^ 2 - angleBisectorLength T j ^ 2 := by
    rw [hdiff]
    positivity
  exact (sq_le_sq₀ (angleBisectorLength_nonneg T j) (angleBisectorLength_nonneg T i)).mp
    (by linarith)

/-- Monotonicity of internal angle bisectors (Steiner–Lehmus): if $a_0 \le a_1 \le a_2$, then
$l_2 \le l_1 \le l_0$ (`mediansinequalityv2.tex`, Section 4, lines 315, 353, 363). -/
theorem angleBisectorLength_anti_mono (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    angleBisectorLength T 2 ≤ angleBisectorLength T 1 ∧
      angleBisectorLength T 1 ≤ angleBisectorLength T 0 :=
  ⟨angleBisectorLength_le_of_sideLength_le T (i := 1) (j := 2) (k := 0)
     (by decide) (by decide) (by decide) h12,
   angleBisectorLength_le_of_sideLength_le T (i := 0) (j := 1) (k := 2)
     (by decide) (by decide) (by decide) h01⟩

/-- Lemma 5 (`mediansinequalityv2.tex`, lines 276–307): if $a_0 \le a_1 \le a_2$, then
$a_1 l_1 \ge \max(a_0 l_0, a_2 l_2)$. -/
theorem middle_side_mul_angleBisector_ge_max (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    max (sideLength T 0 * angleBisectorLength T 0)
      (sideLength T 2 * angleBisectorLength T 2) ≤
      sideLength T 1 * angleBisectorLength T 1 := by
  have hsq0 := angleBisectorLength_sq T (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hsq1 := angleBisectorLength_sq T (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide)
  have hsq2 := angleBisectorLength_sq T (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have hle_a : sideLength T 0 * angleBisectorLength T 0 ≤
      sideLength T 1 * angleBisectorLength T 1 := by
    have hdiff := bisector_mul_sq_ge_left_real
      (sideLength_pos T 0) (sideLength_pos T 1) (sideLength_pos T 2) h01 h12
    rw [← hsq1, ← hsq0, ← mul_pow, ← mul_pow] at hdiff
    exact (sq_le_sq₀ (mul_nonneg (sideLength_nonneg T 0) (angleBisectorLength_nonneg T 0))
      (mul_nonneg (sideLength_nonneg T 1) (angleBisectorLength_nonneg T 1))).mp (by linarith)
  have hle_c : sideLength T 2 * angleBisectorLength T 2 ≤
      sideLength T 1 * angleBisectorLength T 1 := by
    have hdiff := bisector_mul_sq_ge_right_real
      (sideLength_pos T 0) (sideLength_pos T 1) (sideLength_pos T 2) h01 h12
    rw [← hsq1, ← hsq2, ← mul_pow, ← mul_pow] at hdiff
    exact (sq_le_sq₀ (mul_nonneg (sideLength_nonneg T 2) (angleBisectorLength_nonneg T 2))
      (mul_nonneg (sideLength_nonneg T 1) (angleBisectorLength_nonneg T 1))).mp (by linarith)
  exact max_le hle_a hle_c

/-- Refutation of the printed Case-2 intermediate display in `mediansinequalityv2.tex`,
Section 4, lines 336–337: for any triangle with $a \le b \le c$ and $a < c$, the printed display
$(b+c-a)/(b+c)^2 - (a+b-c)/(a+b)^2 \ge (c-a)(1/((a+b)(b+c)) + 1/(a+b)^2)$ fails strictly. -/
theorem angleBisector_aux_lower_bound_printed_false (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2)
    (h02 : sideLength T 0 < sideLength T 2) :
    (sideLength T 1 + sideLength T 2 - sideLength T 0) /
        (sideLength T 1 + sideLength T 2) ^ 2 -
      (sideLength T 0 + sideLength T 1 - sideLength T 2) /
        (sideLength T 0 + sideLength T 1) ^ 2 <
      (sideLength T 2 - sideLength T 0) *
        (1 / ((sideLength T 0 + sideLength T 1) * (sideLength T 1 + sideLength T 2)) +
          1 / (sideLength T 0 + sideLength T 1) ^ 2) :=
  angleBisector_aux_lower_bound_printed_false_real
    (sideLength_pos T 0) (sideLength_pos T 1) (sideLength_pos T 2) h01 h12 h02

/-- Sharp sign-repaired Case-2 intermediate bound for `mediansinequalityv2.tex`, Section 4,
lines 336–337: replacing $+$ by $-$ on the $1/((a+b)(b+c))$ term yields the valid two-sided
bound $0 \le (c-a)(1/(a+b)^2 - 1/((a+b)(b+c))) \le (b+c-a)/(b+c)^2 - (a+b-c)/(a+b)^2$ for
$a \le b \le c$. -/
theorem angleBisector_aux_lower_bound_repaired (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    0 ≤ (sideLength T 2 - sideLength T 0) *
        (1 / (sideLength T 0 + sideLength T 1) ^ 2 -
          1 / ((sideLength T 0 + sideLength T 1) * (sideLength T 1 + sideLength T 2))) ∧
      (sideLength T 2 - sideLength T 0) *
        (1 / (sideLength T 0 + sideLength T 1) ^ 2 -
          1 / ((sideLength T 0 + sideLength T 1) * (sideLength T 1 + sideLength T 2))) ≤
        (sideLength T 1 + sideLength T 2 - sideLength T 0) /
            (sideLength T 1 + sideLength T 2) ^ 2 -
          (sideLength T 0 + sideLength T 1 - sideLength T 2) /
            (sideLength T 0 + sideLength T 1) ^ 2 :=
  angleBisector_aux_lower_bound_repaired_real
    (sideLength_pos T 0) (sideLength_pos T 1) (sideLength_pos T 2) h01 h12

/-- Auxiliary monotonicity inequality $\sqrt{c} l_c \le \sqrt{a} l_a$ whenever $a \le b \le c$
(`mediansinequalityv2.tex`, Section 4, line 328). -/
theorem sqrt_c_mul_lc_le_sqrt_a_mul_la (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    Real.sqrt (sideLength T 2) * angleBisectorLength T 2 ≤
      Real.sqrt (sideLength T 0) * angleBisectorLength T 0 := by
  obtain ⟨ha, hb, hc⟩ :
      0 < sideLength T 0 ∧ 0 < sideLength T 1 ∧ 0 < sideLength T 2 :=
    ⟨sideLength_pos T 0, sideLength_pos T 1, sideLength_pos T 2⟩
  set a := sideLength T 0
  set b := sideLength T 1
  set c := sideLength T 2
  have hsq0 := angleBisectorLength_sq T (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hsq2 := angleBisectorLength_sq T (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have hac : a ≤ c := h01.trans h12
  have hdiff :
      (Real.sqrt a * angleBisectorLength T 0) ^ 2 -
      (Real.sqrt c * angleBisectorLength T 2) ^ 2 =
        a * b * c * (a + b + c) * (c - a) * (a ^ 2 + a * b + b * c + c ^ 2) /
          ((a + b) ^ 2 * (b + c) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le, hsq0, hsq2]
    have hbc2 : (sideLength T 1 + sideLength T 2) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos hb hc).ne'
    have hab2 : (sideLength T 0 + sideLength T 1) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos ha hb).ne'
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hbc2 hab2,
      div_eq_div_iff (mul_ne_zero hbc2 hab2) (mul_ne_zero hab2 hbc2)]
    dsimp [a, b, c]
    ring
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hnonneg :
      0 ≤ (Real.sqrt a * angleBisectorLength T 0) ^ 2 -
        (Real.sqrt c * angleBisectorLength T 2) ^ 2 := by
    rw [hdiff]
    positivity
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (angleBisectorLength_nonneg T 2))
    (mul_nonneg (Real.sqrt_nonneg _) (angleBisectorLength_nonneg T 0))).mp (by linarith)

private lemma angleBisector_side_sqrt_ineq_ordered (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) *
          angleBisectorLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) *
          angleBisectorLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) *
          angleBisectorLength T 2 := by
  set a := sideLength T 0
  set b := sideLength T 1
  set c := sideLength T 2
  set la := angleBisectorLength T 0
  set lb := angleBisectorLength T 1
  set lc := angleBisectorLength T 2
  set A := a * la
  set B := b * lb
  set C := c * lc
  have ha : 0 < a := sideLength_pos T 0
  have hb : 0 < b := sideLength_pos T 1
  have hc : 0 < c := sideLength_pos T 2
  have hla : 0 < la := angleBisectorLength_pos T 0
  have hlb : 0 < lb := angleBisectorLength_pos T 1
  have hlc : 0 < lc := angleBisectorLength_pos T 2
  have hA : 0 < A := mul_pos ha hla
  have hC : 0 < C := mul_pos hc hlc
  obtain ⟨hlcb, hlba⟩ := angleBisectorLength_anti_mono T h01 h12
  have hmax := middle_side_mul_angleBisector_ge_max T h01 h12
  have hAB : A ≤ B := (le_max_left _ _).trans hmax
  have hCB : C ≤ B := (le_max_right _ _).trans hmax
  have hc1 : 0 ≤ Real.sqrt (c / b) * (la / lb) - 1 := by
    have h1 : 1 ≤ Real.sqrt (c / b) := Real.one_le_sqrt.mpr ((one_le_div hb).mpr h12)
    have h2 : 1 ≤ la / lb := (one_le_div hlb).mpr hlba
    nlinarith
  rcases le_total C A with hCA | hAC
  · -- Case 1: A ≥ C
    have hc3 : Real.sqrt (a * b) / c - 1 ≤ 0 := by
      have hab_c : Real.sqrt (a * b) ≤ c := by
        rw [← Real.sqrt_sq hc.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      exact sub_nonpos.mpr ((div_le_one hc).mpr hab_c)
    have hrew :
        (Real.sqrt (b * c) - a) * la + (Real.sqrt (a * c) - b) * lb +
        (Real.sqrt (a * b) - c) * lc =
          (Real.sqrt (c / b) * (la / lb) - 1) * B +
          (Real.sqrt (c / a) * (lb / la) - 1) * A +
          (Real.sqrt (a * b) / c - 1) * C := by
      rw [Real.sqrt_div hc.le, Real.sqrt_div hc.le, Real.sqrt_mul hb.le,
        Real.sqrt_mul ha.le]
      dsimp [A, B, C]
      field_simp [ha.ne', hb.ne', hc.ne', hla.ne', hlb.ne',
        (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
      ring_nf
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      ring
    have ht1 : (Real.sqrt (c / b) * (la / lb) - 1) * A ≤
        (Real.sqrt (c / b) * (la / lb) - 1) * B := mul_le_mul_of_nonneg_left hAB hc1
    have ht3 : (Real.sqrt (a * b) / c - 1) * A ≤
        (Real.sqrt (a * b) / c - 1) * C := mul_le_mul_of_nonpos_left hCA hc3
    have hprod :
        (Real.sqrt (c / b) * (la / lb)) * (Real.sqrt (c / a) * (lb / la)) *
        (Real.sqrt (a * b) / c) = 1 := by
      rw [Real.sqrt_div hc.le, Real.sqrt_div hc.le, Real.sqrt_mul ha.le]
      field_simp [ha.ne', hb.ne', hc.ne', hla.ne', hlb.ne',
        (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
      ring_nf
      rw [Real.sq_sqrt hc.le]
    have hamgm := three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) hprod
    rw [hrew]
    nlinarith
  · -- Case 2: C > A
    have hblc : Real.sqrt b * lc ≤ Real.sqrt a * la := by
      have h1 : Real.sqrt b * lc ≤ Real.sqrt c * lc :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h12) hlc.le
      exact h1.trans (sqrt_c_mul_lc_le_sqrt_a_mul_la T h01 h12)
    have hc3 : Real.sqrt (b / a) * (lc / la) - 1 ≤ 0 := by
      rw [Real.sqrt_div hb.le]
      have hdiv : Real.sqrt b / Real.sqrt a * (lc / la) ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (mul_pos (Real.sqrt_pos.mpr ha) hla)]
        exact hblc
      linarith
    have hrew :
        (Real.sqrt (b * c) - a) * la + (Real.sqrt (a * c) - b) * lb +
        (Real.sqrt (a * b) - c) * lc =
          (Real.sqrt (c / b) * (la / lb) - 1) * B +
          (Real.sqrt (a / c) * (lb / lc) - 1) * C +
          (Real.sqrt (b / a) * (lc / la) - 1) * A := by
      rw [Real.sqrt_div hc.le, Real.sqrt_div ha.le, Real.sqrt_div hb.le,
        Real.sqrt_mul hb.le, Real.sqrt_mul ha.le, Real.sqrt_mul ha.le]
      dsimp [A, B, C]
      field_simp [ha.ne', hb.ne', hc.ne', hla.ne', hlb.ne', hlc.ne',
        (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hc).ne']
      ring_nf
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
      ring
    have ht1 : (Real.sqrt (c / b) * (la / lb) - 1) * C ≤
        (Real.sqrt (c / b) * (la / lb) - 1) * B := mul_le_mul_of_nonneg_left hCB hc1
    have ht3 : (Real.sqrt (b / a) * (lc / la) - 1) * C ≤
        (Real.sqrt (b / a) * (lc / la) - 1) * A := mul_le_mul_of_nonpos_left hAC hc3
    have hprod :
        (Real.sqrt (c / b) * (la / lb)) * (Real.sqrt (a / c) * (lb / lc)) *
        (Real.sqrt (b / a) * (lc / la)) = 1 := by
      rw [Real.sqrt_div hc.le, Real.sqrt_div ha.le, Real.sqrt_div hb.le]
      field_simp [ha.ne', hb.ne', hc.ne', hla.ne', hlb.ne', hlc.ne',
        (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hc).ne']
    have hamgm := three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) hprod
    rw [hrew]
    nlinarith

/-- Analogue of `\eqref{INEQ}` for the internal angle bisectors of a Euclidean triangle:
$(\sqrt{bc} - a) l_a + (\sqrt{ac} - b) l_b + (\sqrt{ab} - c) l_c \ge 0$
(`mediansinequalityv2.tex`, Section 4, lines 309–343). -/
theorem angleBisector_side_sqrt_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) *
          angleBisectorLength T 0 +
        (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) *
          angleBisectorLength T 1 +
        (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) *
          angleBisectorLength T 2 := by
  obtain ⟨e, h01, h12⟩ := exists_reindex_sideLength_mono T
  set T' := T.reindex e
  have hord := angleBisector_side_sqrt_ineq_ordered T' h01 h12
  have hinv := symm3_reindex_quad_sum e (sideLength T) (sideLength T) (angleBisectorLength T)
    (fun x y z w ↦ (Real.sqrt (x * y) - z) * w)
    (fun x y z w ↦ by rw [mul_comm x y])
  simp only [T', sideLength_reindex, angleBisectorLength_reindex] at hord
  linarith

/-- Lower bound on the ratio of internal angle bisectors (`mediansinequalityv2.tex`, Section 4,
line 378): if $a_0 \le a_1 \le a_2$, then $(a_2 + a_1 - a_0) / a_2 \le l_0 / l_1$. -/
theorem angleBisector_ratio_lower_bound (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    (sideLength T 2 + sideLength T 1 - sideLength T 0) / sideLength T 2 ≤
      angleBisectorLength T 0 / angleBisectorLength T 1 := by
  rw [angleBisectorLength_eq_sqrt T (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide),
    angleBisectorLength_eq_sqrt T (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)]
  exact angleBisector_ratio_lower_bound_real
    (sideLength_pos T 0) (sideLength_pos T 1) (sideLength_pos T 2) h01 h12
    (sub_pos.mpr (sideLength_lt_add T (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)))
    (sub_pos.mpr (sideLength_lt_add T (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide)))

private lemma angleBisector_side_sq_ineq_ordered (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    0 ≤ (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * angleBisectorLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * angleBisectorLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * angleBisectorLength T 2 := by
  set a := sideLength T 0
  set b := sideLength T 1
  set c := sideLength T 2
  set la := angleBisectorLength T 0
  set lb := angleBisectorLength T 1
  set lc := angleBisectorLength T 2
  set A := a * la
  set B := b * lb
  set C := c * lc
  have ha : 0 < a := sideLength_pos T 0
  have hb : 0 < b := sideLength_pos T 1
  have hc : 0 < c := sideLength_pos T 2
  have hla : 0 < la := angleBisectorLength_pos T 0
  have hlb : 0 < lb := angleBisectorLength_pos T 1
  have hlc : 0 < lc := angleBisectorLength_pos T 2
  have hA : 0 < A := mul_pos ha hla
  have hB : 0 < B := mul_pos hb hlb
  have hC : 0 < C := mul_pos hc hlc
  obtain ⟨hlcb, hlba⟩ := angleBisectorLength_anti_mono T h01 h12
  have hmax := middle_side_mul_angleBisector_ge_max T h01 h12
  have hAB : A ≤ B := (le_max_left _ _).trans hmax
  have hCB : C ≤ B := (le_max_right _ _).trans hmax
  have hlalb : 1 ≤ la / lb := (one_le_div hlb).mpr hlba
  have hc1 : 0 ≤ c * (la / lb) - b := by nlinarith
  rcases le_total C A with hCA | hAC
  · -- Case 1: A ≥ C
    have hc3 : a * b / c - c ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ hc).mpr (by nlinarith))
    have hrew1 :
        (b * c - a ^ 2) * la + (a * c - b ^ 2) * lb + (a * b - c ^ 2) * lc =
          (c * (la / lb) - b) * B + (c * (lb / la) - a) * A + (a * b / c - c) * C := by
      dsimp [A, B, C]
      field_simp [hc.ne', hla.ne', hlb.ne']
      ring
    have ht1 : (c * (la / lb) - b) * A ≤ (c * (la / lb) - b) * B :=
      mul_le_mul_of_nonneg_left hAB hc1
    have ht3 : (a * b / c - c) * A ≤ (a * b / c - c) * C :=
      mul_le_mul_of_nonpos_left hCA hc3
    have hrew2 :
        (c * (la / lb) - b) * A + (c * (lb / la) - a) * A + (a * b / c - c) * A =
          ((la / lb - 1) * c + (c / b * (lb / la) - 1) * b + (b / c - 1) * a) * A := by
      field_simp [hb.ne', hc.ne']
      ring
    have h1 : 0 ≤ la / lb - 1 := sub_nonneg.mpr hlalb
    have h2 : b / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hc).mpr h12)
    have hs1 : (la / lb - 1) * b ≤ (la / lb - 1) * c := mul_le_mul_of_nonneg_left h12 h1
    have hs2 : (b / c - 1) * b ≤ (b / c - 1) * a := mul_le_mul_of_nonpos_left h01 h2
    have hprod : (la / lb) * (c / b * (lb / la)) * (b / c) = 1 := by
      field_simp [hb.ne', hc.ne', hla.ne', hlb.ne']
    have hamgm := three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) hprod
    have hinner :
        0 ≤ (la / lb - 1) * c + (c / b * (lb / la) - 1) * b + (b / c - 1) * a := by
      linarith [hs1, hs2, show 0 ≤ (la / lb + c / b * (lb / la) + b / c - 3) * b by nlinarith]
    have hprod_nonneg :
        0 ≤ ((la / lb - 1) * c + (c / b * (lb / la) - 1) * b + (b / c - 1) * a) * A :=
      mul_nonneg hinner hA.le
    rw [hrew1]
    linarith [ht1, ht3, hrew2, hprod_nonneg]
  · -- Case 2: C > A
    rcases le_total (b * lc) (a * la) with hblc | hblc
    · -- Case 2a: b * lc ≤ a * la
      have hc3 : b * (lc / la) - a ≤ 0 := by
        have hdiv : b * (lc / la) ≤ a := by
          rw [mul_div_assoc', div_le_iff₀ hla]
          exact hblc
        linarith
      have hrew1 :
          (b * c - a ^ 2) * la + (a * c - b ^ 2) * lb + (a * b - c ^ 2) * lc =
            (c * (la / lb) - b) * B + (a * (lb / lc) - c) * C + (b * (lc / la) - a) * A := by
        dsimp [A, B, C]
        field_simp [hla.ne', hlb.ne', hlc.ne']
        ring
      have ht1 : (c * (la / lb) - b) * C ≤ (c * (la / lb) - b) * B :=
        mul_le_mul_of_nonneg_left hCB hc1
      have ht3 : (b * (lc / la) - a) * C ≤ (b * (lc / la) - a) * A :=
        mul_le_mul_of_nonpos_left hAC hc3
      have hrew2 :
          (c * (la / lb) - b) * C + (a * (lb / lc) - c) * C + (b * (lc / la) - a) * C =
            ((la / lb - 1) * c + (a / b * (lb / lc) - 1) * b +
              (b / a * (lc / la) - 1) * a) * C := by
        field_simp [ha.ne', hb.ne']
        ring
      have h1 : 0 ≤ la / lb - 1 := sub_nonneg.mpr hlalb
      have h2 : b / a * (lc / la) - 1 ≤ 0 := by
        have hdiv : b / a * (lc / la) ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (mul_pos ha hla)]
          exact hblc
        linarith
      have hs1 : (la / lb - 1) * b ≤ (la / lb - 1) * c := mul_le_mul_of_nonneg_left h12 h1
      have hs2 : (b / a * (lc / la) - 1) * b ≤ (b / a * (lc / la) - 1) * a :=
        mul_le_mul_of_nonpos_left h01 h2
      have hprod : (la / lb) * (a / b * (lb / lc)) * (b / a * (lc / la)) = 1 := by
        field_simp [ha.ne', hb.ne', hla.ne', hlb.ne', hlc.ne']
      have hamgm :=
        three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) hprod
      have hinner :
          0 ≤ (la / lb - 1) * c + (a / b * (lb / lc) - 1) * b +
            (b / a * (lc / la) - 1) * a := by
        linarith [hs1, hs2,
          show 0 ≤ (la / lb + a / b * (lb / lc) + b / a * (lc / la) - 3) * b by nlinarith]
      have hprod_nonneg :
          0 ≤ ((la / lb - 1) * c + (a / b * (lb / lc) - 1) * b +
            (b / a * (lc / la) - 1) * a) * C :=
        mul_nonneg hinner hC.le
      rw [hrew1]
      linarith [ht1, ht3, hrew2, hprod_nonneg]
    · -- Case 2b: b * lc > a * la
      have hratio := angleBisector_ratio_lower_bound T h01 h12
      have hCB_div : C / B ≤ 1 := (div_le_one hB).mpr hCB
      have hcb_diff : 0 ≤ a * (c - b) / (b * c) := by
        have : 0 ≤ c - b := sub_nonneg.mpr h12
        positivity
      have hdiv_ineq : C / B + b / c ≤ la / lb + a / b := by
        have hident : (c + b - a) / c + a / b = 1 + b / c + a * (c - b) / (b * c) := by
          field_simp [hb.ne', hc.ne']
          ring
        linarith
      have hmain : c ^ 2 * lc + b ^ 2 * lb ≤ b * c * la + a * c * lb := by
        have hmul : (C / B + b / c) * (b * c * lb) ≤ (la / lb + a / b) * (b * c * lb) :=
          mul_le_mul_of_nonneg_right hdiv_ineq (by positivity)
        have hlhs_eq : (C / B + b / c) * (b * c * lb) = c ^ 2 * lc + b ^ 2 * lb := by
          dsimp [B, C]
          field_simp [hb.ne', hc.ne', hlb.ne']
        have hrhs_eq : (la / lb + a / b) * (b * c * lb) = b * c * la + a * c * lb := by
          field_simp [hb.ne', hlb.ne']
        linarith
      have hpart2 : 0 ≤ a * b * lc - a ^ 2 * la := by
        have hdiff_eq : a * b * lc - a ^ 2 * la = a * (b * lc - a * la) := by ring
        rw [hdiff_eq]
        exact mul_nonneg ha.le (by linarith)
      linarith

/-- Analogue of `\eqref{INEQS}` for the internal angle bisectors of a Euclidean triangle:
$(bc - a^2) l_a + (ac - b^2) l_b + (ab - c^2) l_c \ge 0$ (`mediansinequalityv2.tex`, Section 4,
lines 345–386). -/
theorem angleBisector_side_sq_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * angleBisectorLength T 0 +
        (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * angleBisectorLength T 1 +
        (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * angleBisectorLength T 2 := by
  obtain ⟨e, h01, h12⟩ := exists_reindex_sideLength_mono T
  set T' := T.reindex e
  have hord := angleBisector_side_sq_ineq_ordered T' h01 h12
  have hinv := symm3_reindex_quad_sum e (sideLength T) (sideLength T) (angleBisectorLength T)
    (fun x y z w ↦ (x * y - z ^ 2) * w)
    (fun x y z w ↦ by rw [mul_comm x y])
  simp only [T', sideLength_reindex, angleBisectorLength_reindex] at hord
  linarith

end EuclideanTorsor

/-- Concrete Euclidean triangle witness (side lengths $(1, 2, 2)$) lying in Case 2
($a_0 l_0 < a_2 l_2$) and showing that the printed Case-2 intermediate display in
`mediansinequalityv2.tex`, Section 4, lines 336–337 fails
(`angleBisector_aux_lower_bound_printed_false`). -/
theorem exists_counterexample_angleBisector_aux_lower_bound :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      sideLength T 0 ≤ sideLength T 1 ∧
      sideLength T 1 ≤ sideLength T 2 ∧
      sideLength T 0 < sideLength T 2 ∧
      sideLength T 0 * angleBisectorLength T 0 < sideLength T 2 * angleBisectorLength T 2 ∧
      (sideLength T 1 + sideLength T 2 - sideLength T 0) /
          (sideLength T 1 + sideLength T 2) ^ 2 -
        (sideLength T 0 + sideLength T 1 - sideLength T 2) /
          (sideLength T 0 + sideLength T 1) ^ 2 <
        (sideLength T 2 - sideLength T 0) *
          (1 / ((sideLength T 0 + sideLength T 1) * (sideLength T 1 + sideLength T 2)) +
            1 / (sideLength T 0 + sideLength T 1) ^ 2) := by
  obtain ⟨T, h0, h1, h2⟩ := exists_triangle_of_side_lengths
    (a := 1) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h01 : sideLength T 0 ≤ sideLength T 1 := by linarith
  have h12 : sideLength T 1 ≤ sideLength T 2 := by linarith
  have h02 : sideLength T 0 < sideLength T 2 := by linarith
  have hsq0 : (sideLength T 0 * angleBisectorLength T 0) ^ 2 = 15 / 4 := by
    rw [mul_pow, angleBisectorLength_sq T (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide), h0, h1, h2]
    norm_num
  have hsq2 : (sideLength T 2 * angleBisectorLength T 2) ^ 2 = 40 / 9 := by
    rw [mul_pow, angleBisectorLength_sq T (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide), h0, h1, h2]
    norm_num
  have hCA : sideLength T 0 * angleBisectorLength T 0 <
      sideLength T 2 * angleBisectorLength T 2 := by
    refine (sq_lt_sq₀
      (mul_nonneg (sideLength_nonneg T 0) (angleBisectorLength_nonneg T 0))
      (mul_nonneg (sideLength_nonneg T 2) (angleBisectorLength_nonneg T 2))).mp ?_
    rw [hsq0, hsq2]
    norm_num
  exact ⟨T, h01, h12, h02, hCA,
    angleBisector_aux_lower_bound_printed_false T h01 h12 h02⟩

end Papers.arxiv_2602_15054
