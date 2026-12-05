module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Periodic
public import Papers.arxiv_2604_19898.DominantRoots

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Dominant Singularities for `n = 1, 2, 3`

This module formalizes Lemma 5.1 and Ren's full bound
`\eqref{rhon}` (`ρ_1 ≤ ρ_n < 1`) of Emmanuel Pedon, *Analytical properties of `q`-metallic
numbers* (`arXiv:2604.19898v2`), together with explicit counterexample witnesses for the source
discrepancies in `\eqref{delta}` and the cubic formula for `z` in Lemma 5.1(3). All results are
proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{rhon}` (L551): `ren_bounds`.
  - Lemma 5.1 (`\label{lem-dominant}`, `\eqref{q1gold}`, `\eqref{q1silver}`, `\eqref{delta}`,
    `\eqref{q1bronze}`, L1139–1231): `q1Gold`, `qMetallicRadius_one`, `dominantRoots_one`,
    `deltaSilver`, `q2Silver`, `norm_q2Silver`, `qMetallicRadius_two`, `dominantRoots_two`,
    `zBronze`, `tBronze`, `q3Bronze`, `rBronze`, `norm_q3Bronze_bounds`, `qMetallicRadius_three`,
    `dominantRoots_three`.

## Formalization notes

* `\eqref{delta}` (L1196) prints `/ 4` in place of `/ 2` (`deltaSilverLiteral_sq_ne`).
* Lemma 5.1(3) (L1160–1161, L1211–1212) includes extra factors of `3` in `z` and reverses the
  conjugate sign relative to `\eqref{q1bronze}` (`zBronzeLiteral_cubic_ne`, `q3Literal_erratum`).
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial

private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow w two_ne_zero

private theorem aeval_ofNat_eq (z : ℂ) (n : ℕ) [n.AtLeastTwo] :
    Polynomial.aeval z (OfNat.ofNat n : ℤ[X]) = OfNat.ofNat n := by
  simpa only [eq_intCast] using map_ofNat (Polynomial.aeval z : ℤ[X] →ₐ[ℤ] ℂ) n

private theorem ofReal_sqrt_sq (n : ℕ) [n.AtLeastTwo] :
    (Real.sqrt (OfNat.ofNat n) : ℂ) ^ 2 = OfNat.ofNat n := by
  have hnn : (0 : ℝ) ≤ OfNat.ofNat n := by
    change (0 : ℝ) ≤ ((OfNat.ofNat n : ℕ) : ℝ); exact Nat.cast_nonneg _
  rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]; norm_cast

private theorem sqrt_gt_of_sq_gt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x :=
  (Real.sqrt_sq ha) ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private theorem sqrt_lt_of_lt_sq {x b : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h : x < b ^ 2) :
    Real.sqrt x < b := (Real.sqrt_sq hb) ▸ Real.sqrt_lt_sqrt hx h

/-! ### Lemma 5.1 (`n = 1, 2, 3`) and Formalization Notes Witnesses -/

/-- Dominant singularity `q_1 = (-3 + √5) / 2` of the `q`-golden ratio (`n = 1`). -/
noncomputable def q1Gold : ℝ := (-3 + Real.sqrt 5) / 2

/-- Definitional unfolding of `q1Gold`. -/
theorem q1Gold_def : q1Gold = (-3 + Real.sqrt 5) / 2 := by rfl

/-- Connection `q_1 = -φ_1^{-2}` with `GenContFract.metallicMean 1`. -/
theorem q1Gold_eq_neg_inv_sq_metallicMean : q1Gold = -((GenContFract.metallicMean 1)⁻¹ ^ 2) := by
  rw [q1Gold_def, GenContFract.metallicMean_inv]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [show (1 : ℝ) ^ 2 + 4 = 5 by norm_num]

/-- Exact quadratic factorization of `Q_1(z)` over `ℂ`. -/
theorem evalQ_one_eq_mul (z : ℂ) :
    evalQ 1 z = (z - (q1Gold : ℂ)) * (z - ((-3 - Real.sqrt 5 : ℝ) / 2 : ℂ)) := by
  rw [evalQ_def, qMetallicQ_one, q1Gold_def]
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_X_pow]
  rw [aeval_ofNat_eq z 3]; push_cast; linear_combination (ofReal_sqrt_sq 5) / 4

private theorem gold_root_summary :
    qMetallicRadius 1 = (3 - Real.sqrt 5) / 2 ∧ dominantRoots 1 = {(q1Gold : ℂ)} := by
  let q1c : ℝ := (-3 - Real.sqrt 5) / 2
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := sqrt_gt_of_sq_gt (by norm_num) (by norm_num)
  have h5_lt : Real.sqrt 5 < 3 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hnorm1 : ‖(q1Gold : ℂ)‖ = (3 - Real.sqrt 5) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by rw [q1Gold_def]; linarith),
      q1Gold_def]; ring
  have hnorm2 : ‖(q1c : ℂ)‖ = (3 + Real.sqrt 5) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by dsimp [q1c]; linarith)]
    dsimp [q1c]; ring
  have hres := qMetallicRadius_eq_of_roots (n := 1) le_rfl (S := {(q1Gold : ℂ), (q1c : ℂ)})
    (fun z ↦ by rw [evalQ_one_eq_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero]; simp [q1c])
    ⟨(q1Gold : ℂ), by simp, hnorm1⟩ (fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hnorm1.ge
      · rw [Finset.mem_singleton.mp hz', hnorm2]; linarith)
  refine ⟨hres.1, ?_⟩; rw [hres.2]; ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hn⟩ ↦ h.elim id fun h2 ↦ by rw [h2, hnorm2] at hn; linarith,
    fun h ↦ ⟨Or.inl h, h ▸ hnorm1⟩⟩

/-- Radius of convergence `ρ_1 = (3 - √5) / 2` for `n = 1`. -/
theorem qMetallicRadius_one : qMetallicRadius 1 = (3 - Real.sqrt 5) / 2 := gold_root_summary.1

/-- Dominant root set `{(q1Gold : ℂ)}` for `n = 1` (Lemma 5.1(1)). -/
theorem dominantRoots_one : dominantRoots 1 = {(q1Gold : ℂ)} := gold_root_summary.2

/-- Ren's inequalities `(3 - √5) / 2 ≤ ρ_n < 1` (`\eqref{rhon}`) for all `n ≥ 1`. -/
theorem ren_bounds {n : ℕ} (hn : 1 ≤ n) :
    (3 - Real.sqrt 5) / 2 ≤ qMetallicRadius n ∧ qMetallicRadius n < 1 :=
  ⟨(eq_or_lt_of_le hn).elim (fun h ↦ by subst h; rw [qMetallicRadius_one])
    fun h ↦ (ren_strict_lower_bound h).le, qMetallicRadius_lt_one hn⟩

private theorem cpow_half_re_pos (w : ℂ) (hw : w.im ≠ 0) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧
      (w.im < 0 → (w ^ (1 / 2 : ℂ)).im < 0) ∧ (0 < w.im → 0 < (w ^ (1 / 2 : ℂ)).im) := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by rw [h, Complex.zero_im])
  have harg_ne0 : Complex.arg w ≠ 0 := fun h0 ↦ hw (by
    rw [← Complex.exp_log hw0, Complex.exp_im, Complex.log_im, h0, Real.sin_zero, mul_zero])
  have harg_lt : Complex.arg w < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ hw (Complex.arg_eq_pi_iff.mp hpi).2
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re, Complex.exp_im,
    show (Complex.log w * (1 / 2 : ℂ)).im = Complex.arg w / 2 by simp [Complex.log_im]; ring]
  refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith⟩),
    fun hneg ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith [Complex.arg_neg_iff.mpr hneg])
      (by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos])),
    fun _ ↦ by
      have hnn : 0 ≤ Complex.arg w := by
        by_contra hlt; push Not at hlt; linarith [Complex.arg_neg_iff.mp hlt]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_mem_Ioo ⟨by linarith [lt_of_le_of_ne hnn harg_ne0.symm], by linarith⟩)⟩

private theorem quad_root_inv_mul (w z : ℂ) :
    let q := (w - (w ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2
    q⁻¹ = (w + (w ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 ∧ (z - q) * (z - q⁻¹) = z ^ 2 - w * z + 1 := by
  have hsq : ((w ^ 2 - 4) ^ (1 / 2 : ℂ)) ^ 2 = w ^ 2 - 4 := cpow_half_sq _
  have hinv : ((w - (w ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2)⁻¹ = (w + (w ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hsq / 4)
  exact ⟨hinv, by rw [hinv]; linear_combination -hsq / 4⟩

private theorem dominant_pair_norm_lt {q : ℂ} (hq1 : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ‖starRingEnd ℂ q‖ = ‖q‖ ∧ ‖q‖ < ‖q⁻¹‖ ∧ ‖q‖ < ‖(starRingEnd ℂ q)⁻¹‖ := by
  have hinv : ‖q‖ < ‖q⁻¹‖ := by
    rw [norm_inv]; exact lt_trans hq1 ((one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq1)
  exact ⟨Complex.norm_conj q, hinv, by rw [norm_inv, Complex.norm_conj, ← norm_inv]; exact hinv⟩

private theorem dominant_pair_summary {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq1 : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hS : ∀ z : ℂ, evalQ n z = 0 ↔
      z = q ∨ z = q⁻¹ ∨ z = starRingEnd ℂ q ∨ z = (starRingEnd ℂ q)⁻¹) :
    qMetallicRadius n = ‖q‖ ∧ dominantRoots n = {q, starRingEnd ℂ q} := by
  obtain ⟨hc, hi, hci⟩ := dominant_pair_norm_lt hq1 hq0
  have hres := qMetallicRadius_eq_of_roots hn
    (S := {q, q⁻¹, starRingEnd ℂ q, (starRingEnd ℂ q)⁻¹})
    (fun z ↦ by simp [hS]) ⟨q, by simp, rfl⟩ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        first | exact le_rfl | exact hi.le | exact hc.ge | exact hci.le
  refine ⟨hres.1, ?_⟩; rw [hres.2]; ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hn⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> first
      | exact Or.inl rfl | exact Or.inr rfl | exact absurd hn hi.ne' | exact absurd hn hci.ne',
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

private theorem cpow_half_norm_lt_one {w : ℂ} (hw_im : 0 < w.im) (hw_re : 0 < w.re) :
    ‖(w - (w ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2‖ < 1 := by
  have hww : 0 < (w ^ 2 - 4).im := by
    simp only [Complex.sub_im, Complex.im_ofNat, sub_zero, sq, Complex.mul_im]; nlinarith
  set s : ℂ := (w ^ 2 - 4) ^ (1 / 2 : ℂ)
  have hs1 := (cpow_half_re_pos (w ^ 2 - 4) hww.ne').1
  have hs2 := (cpow_half_re_pos (w ^ 2 - 4) hww.ne').2.2 hww
  have hprod : ‖(w - s) / 2‖ * ‖(w + s) / 2‖ = 1 := by
    rw [← norm_mul, show ((w - s) / 2) * ((w + s) / 2) = 1 by
      linear_combination -(cpow_half_sq (w ^ 2 - 4)) / 4, norm_one]
  have hlt : ‖w - s‖ < ‖w + s‖ := by
    have hdiff : ‖w + s‖ ^ 2 - ‖w - s‖ ^ 2 = 4 * (w.re * s.re + w.im * s.im) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    nlinarith [norm_nonneg (w - s), norm_nonneg (w + s)]
  have hlt2 : ‖(w - s) / 2‖ < ‖(w + s) / 2‖ := by
    rw [norm_div, norm_div]; exact div_lt_div_of_pos_right hlt (by norm_num)
  nlinarith [norm_nonneg ((w - s) / 2), norm_nonneg ((w + s) / 2)]

/-- Corrected auxiliary radical `δ` for the `q`-silver ratio (`n = 2`, `\eqref{delta}`). -/
noncomputable def deltaSilver : ℂ :=
  ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) - Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 2

/-- Definitional unfolding of `deltaSilver`. -/
theorem deltaSilver_def : deltaSilver = ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) -
    Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 2 := by rfl

/-- Dominant singularity `q_2` of the `q`-silver ratio (`n = 2`, `\eqref{q1silver}`). -/
noncomputable def q2Silver : ℂ := (Complex.I * Real.sqrt 7 - 1) / 4 +
  ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) - Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 4

/-- Definitional unfolding of `q2Silver`. -/
theorem q2Silver_def : q2Silver = (Complex.I * Real.sqrt 7 - 1) / 4 +
    ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) -
      Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 4 := by rfl

/-- Relation `q_2 = (i √7 - 1) / 4 + δ / 2`. -/
theorem q2Silver_eq_deltaSilver :
    q2Silver = (Complex.I * Real.sqrt 7 - 1) / 4 + deltaSilver / 2 := by
  rw [q2Silver_def, deltaSilver_def]; ring

private theorem eight_sqrt_two_gt_eleven : (11 : ℝ) < 8 * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]

private theorem silver_radicals :
    Real.sqrt (8 * Real.sqrt 2 - 11) ^ 2 = 8 * Real.sqrt 2 - 11 ∧
      Real.sqrt (8 * Real.sqrt 2 + 11) ^ 2 = 8 * Real.sqrt 2 + 11 ∧
      Real.sqrt (8 * Real.sqrt 2 - 11) * Real.sqrt (8 * Real.sqrt 2 + 11) = Real.sqrt 7 := by
  have ha : 0 < 8 * Real.sqrt 2 - 11 := sub_pos.mpr eight_sqrt_two_gt_eleven
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨Real.sq_sqrt ha.le, Real.sq_sqrt (by linarith), by
    rw [← Real.sqrt_mul ha.le, show (8 * Real.sqrt 2 - 11) * (8 * Real.sqrt 2 + 11) = 7 by
      nlinarith]⟩

/-- Squared identity `δ^2 = -(11 + i √7) / 2` for the repaired `deltaSilver`. -/
theorem deltaSilver_sq : deltaSilver ^ 2 = -(11 + Complex.I * Real.sqrt 7) / 2 := by
  obtain ⟨hsa, hsb, hab⟩ := silver_radicals
  have hsaC : (Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) ^ 2 = 8 * (Real.sqrt 2 : ℂ) - 11 := by
    exact_mod_cast hsa
  have hsbC : (Real.sqrt (8 * Real.sqrt 2 + 11) : ℂ) ^ 2 = 8 * (Real.sqrt 2 : ℂ) + 11 := by
    exact_mod_cast hsb
  have habC : (Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) * Real.sqrt (8 * Real.sqrt 2 + 11) =
      Real.sqrt 7 := by exact_mod_cast hab
  rw [deltaSilver_def, div_pow, sub_sq, mul_pow, Complex.I_sq, hsaC, hsbC]
  linear_combination -Complex.I / 2 * habC

/-- Principal square root identification `(-(11 + i √7) / 2)^{1/2} = deltaSilver`. -/
theorem cpow_half_silver_eq_deltaSilver :
    (-(11 + Complex.I * Real.sqrt 7) / 2 : ℂ) ^ (1 / 2 : ℂ) = deltaSilver := by
  set w : ℂ := -(11 + Complex.I * Real.sqrt 7) / 2
  have hw_im : w.im < 0 := by simp [w]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
  have hs_pos := (cpow_half_re_pos w hw_im.ne).1
  rcases mul_eq_zero.mp (by linear_combination cpow_half_sq w - deltaSilver_sq :
      (w ^ (1 / 2 : ℂ) - deltaSilver) * (w ^ (1 / 2 : ℂ) + deltaSilver) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hd_pos : 0 < deltaSilver.re := by
      simp only [deltaSilver_def, Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im]
      nlinarith [Real.sqrt_pos.mpr (sub_pos.mpr eight_sqrt_two_gt_eleven)]
    have hre := congr_arg Complex.re h; simp at hre; linarith

/-- Literal expression printed in `\eqref{delta}` (L1196) with the factor `1 / 4`. -/
noncomputable def deltaSilverLiteral : ℂ :=
  ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) - Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 4

/-- Definitional unfolding of `deltaSilverLiteral`. -/
theorem deltaSilverLiteral_def : deltaSilverLiteral = ((Real.sqrt (8 * Real.sqrt 2 - 11) : ℂ) -
    Complex.I * Real.sqrt (8 * Real.sqrt 2 + 11)) / 4 := by rfl

/-- Counterexample witness for `\eqref{delta}`: squaring `deltaSilverLiteral` yields
`-(11 + i √7) / 8 ≠ -(11 + i √7) / 2`. -/
theorem deltaSilverLiteral_sq_ne :
    deltaSilverLiteral ^ 2 ≠ -(11 + Complex.I * Real.sqrt 7) / 2 := by
  rw [show deltaSilverLiteral = deltaSilver / 2 by
    rw [deltaSilverLiteral_def, deltaSilver_def]; ring, div_pow, deltaSilver_sq]
  intro h; have hre := congr_arg Complex.re h
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre; norm_num at hre

/-- Exact quartic factorization `\eqref{Q_2}` of `Q_2(z)` over `ℂ`. -/
theorem evalQ_two_eq_mul (z : ℂ) :
    evalQ 2 z = (z - q2Silver) * (z - q2Silver⁻¹) *
      (z - starRingEnd ℂ q2Silver) * (z - (starRingEnd ℂ q2Silver)⁻¹) := by
  have hI7 : (Complex.I * Real.sqrt 7) ^ 2 = -7 := by
    rw [mul_pow, Complex.I_sq, ofReal_sqrt_sq 7]; ring
  have hprod : ((Complex.I * Real.sqrt 7 - 1) / 4) ^ 2 - (deltaSilver / 2) ^ 2 = 1 := by
    rw [div_pow, div_pow, deltaSilver_sq]; linear_combination hI7 / 16
  have hinv : q2Silver⁻¹ = (Complex.I * Real.sqrt 7 - 1) / 4 - deltaSilver / 2 :=
    inv_eq_of_mul_eq_one_right (by rw [q2Silver_eq_deltaSilver]; linear_combination hprod)
  have hfac1 : (z - q2Silver) * (z - q2Silver⁻¹) =
      z ^ 2 + (1 - Complex.I * Real.sqrt 7) / 2 * z + 1 := by
    rw [hinv, q2Silver_eq_deltaSilver]; linear_combination hprod
  have hfac2 : (z - starRingEnd ℂ q2Silver) * (z - (starRingEnd ℂ q2Silver)⁻¹) =
      z ^ 2 + (1 + Complex.I * Real.sqrt 7) / 2 * z + 1 := by
    have hc : ((-Complex.I * Real.sqrt 7 - 1) / 4) ^ 2 -
        (starRingEnd ℂ deltaSilver / 2) ^ 2 = 1 := by
      simpa only [map_sub, map_pow, map_div₀, map_mul, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, neg_mul] using congr_arg (starRingEnd ℂ) hprod
    rw [← map_inv₀, hinv, q2Silver_eq_deltaSilver]
    simp only [map_add, map_sub, map_div₀, map_mul, map_one, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]; linear_combination hc
  calc evalQ 2 z = 1 + z + 4 * z ^ 2 + z ^ 3 + z ^ 4 := by
        rw [evalQ_def, qMetallicQ_two]
        simp only [map_add, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_X_pow]
        rw [aeval_ofNat_eq z 4]
    _ = ((z - q2Silver) * (z - q2Silver⁻¹)) *
          ((z - starRingEnd ℂ q2Silver) * (z - (starRingEnd ℂ q2Silver)⁻¹)) := by
        rw [hfac1, hfac2]; linear_combination z ^ 2 / 4 * hI7
    _ = _ := by ring

/-- `q_2` is nonreal: `q_2 ≠ \overline{q_2}`. -/
theorem q2Silver_ne_conj : q2Silver ≠ starRingEnd ℂ q2Silver := fun h ↦ by
  have him := congr_arg Complex.im h
  have h7 : Real.sqrt 7 < Real.sqrt (8 * Real.sqrt 2 + 11) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith [eight_sqrt_two_gt_eleven])
  have him_neg : q2Silver.im < 0 := by simp [q2Silver_def]; linarith
  have him_conj : (starRingEnd ℂ q2Silver).im = -q2Silver.im := by simp
  linarith

/-- Exact modulus `|q_2| = (1 + √2 - √(2√2 - 1)) / 2`. -/
theorem norm_q2Silver : ‖q2Silver‖ = (1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1)) / 2 := by
  obtain ⟨hsa, hsb, hab⟩ := silver_radicals
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sqrt (2 * Real.sqrt 2 - 1) ^ 2 = 2 * Real.sqrt 2 - 1 :=
    Real.sq_sqrt (by nlinarith [eight_sqrt_two_gt_eleven])
  have h1s2 : 1 < Real.sqrt 2 := sqrt_gt_of_sq_gt (by norm_num) (by norm_num)
  have hr_pos : 0 < (1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1)) / 2 := by
    have : Real.sqrt (2 * Real.sqrt 2 - 1) ^ 2 < (1 + Real.sqrt 2) ^ 2 := by rw [hsc]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * Real.sqrt 2 - 1)]
  have hcross : Real.sqrt (8 * Real.sqrt 2 - 11) +
      Real.sqrt 7 * Real.sqrt (8 * Real.sqrt 2 + 11) =
      4 * (1 + Real.sqrt 2) * Real.sqrt (2 * Real.sqrt 2 - 1) := by
    have hsq_eq : (Real.sqrt (8 * Real.sqrt 2 - 11) +
          Real.sqrt 7 * Real.sqrt (8 * Real.sqrt 2 + 11)) ^ 2 =
        (4 * (1 + Real.sqrt 2) * Real.sqrt (2 * Real.sqrt 2 - 1)) ^ 2 := by
      rw [add_sq, mul_pow, mul_pow, mul_pow, hsa, hsb, h7, hsc, mul_assoc 2,
        show Real.sqrt (8 * Real.sqrt 2 - 11) * (Real.sqrt 7 * Real.sqrt (8 * Real.sqrt 2 + 11)) =
          Real.sqrt 7 * (Real.sqrt (8 * Real.sqrt 2 - 11) * Real.sqrt (8 * Real.sqrt 2 + 11)) by
          ring, hab, Real.mul_self_sqrt (by norm_num)]; nlinarith [hs2]
    nlinarith [show 0 ≤ Real.sqrt (8 * Real.sqrt 2 - 11) +
        Real.sqrt 7 * Real.sqrt (8 * Real.sqrt 2 + 11) by positivity,
      show 0 ≤ 4 * (1 + Real.sqrt 2) * Real.sqrt (2 * Real.sqrt 2 - 1) by positivity]
  have hre : q2Silver.re = (Real.sqrt (8 * Real.sqrt 2 - 11) - 1) / 4 := by
    simp [q2Silver_def]; ring
  have him : q2Silver.im = (Real.sqrt 7 - Real.sqrt (8 * Real.sqrt 2 + 11)) / 4 := by
    simp [q2Silver_def]; ring
  have hsq : ‖q2Silver‖ ^ 2 = ((1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1)) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; nlinarith
  nlinarith [norm_nonneg q2Silver]

private theorem silver_root_summary :
    qMetallicRadius 2 = ‖q2Silver‖ ∧ dominantRoots 2 = {q2Silver, starRingEnd ℂ q2Silver} := by
  have h1s2 : 1 < Real.sqrt 2 := sqrt_gt_of_sq_gt (by norm_num) (by norm_num)
  have hlt1 : ‖q2Silver‖ < 1 := by
    rw [norm_q2Silver]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 2 - 1) ^ 2 < Real.sqrt (2 * Real.sqrt 2 - 1) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * Real.sqrt 2 - 1)]
  have hq0 : q2Silver ≠ 0 := fun h ↦ by
    have := evalQ_two_eq_mul 0; rw [h, evalQ_zero (n := 2) (by omega)] at this; simp at this
  exact dominant_pair_summary (by omega) hlt1 hq0 fun z ↦ by
    rw [evalQ_two_eq_mul]; simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Radius of convergence `ρ_2 = |q_2|` for `n = 2`. -/
theorem qMetallicRadius_two : qMetallicRadius 2 = ‖q2Silver‖ := silver_root_summary.1

/-- Closed radical form `ρ_2 = (1 + √2 - √(2√2 - 1)) / 2` for `n = 2`. -/
theorem qMetallicRadius_two_eq :
    qMetallicRadius 2 = (1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1)) / 2 := by
  rw [qMetallicRadius_two, norm_q2Silver]

/-- Dominant root set `{q_2, \overline{q_2}}` for `n = 2` (Lemma 5.1(2)). -/
theorem dominantRoots_two : dominantRoots 2 = {q2Silver, starRingEnd ℂ q2Silver} :=
  silver_root_summary.2

/-- Auxiliary cube root `c_{57} = (23 - 3 √57)^{1/3}` for the `q`-bronze ratio (`n = 3`). -/
noncomputable def c57 : ℝ := (23 - 3 * Real.sqrt 57) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `c57`. -/
theorem c57_def : c57 = (23 - 3 * Real.sqrt 57) ^ (1 / 3 : ℝ) := by rfl

/-- Complex conjugate `z̄` of the nonreal root of `Y^3 + Y^2 - Y + 3` (`n = 3`). -/
noncomputable def zBronzeBar : ℂ := let r22 : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  (-1 + (r22 : ℂ) * (1 - Complex.I * Real.sqrt 3) / (c57 : ℂ) +
    (c57 : ℂ) * (1 + Complex.I * Real.sqrt 3) / (r22 : ℂ)) / 3

/-- Definitional unfolding of `zBronzeBar`. -/
theorem zBronzeBar_def : zBronzeBar = (-1 + (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
    (1 - Complex.I * Real.sqrt 3) / (c57 : ℂ) +
    (c57 : ℂ) * (1 + Complex.I * Real.sqrt 3) / (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)) / 3 := by rfl

/-- Corrected nonreal root `z` of `Y^3 + Y^2 - Y + 3` with `z.im > 0` (`n = 3`). -/
noncomputable def zBronze : ℂ := starRingEnd ℂ zBronzeBar

/-- Definitional unfolding of `zBronze`. -/
theorem zBronze_def : zBronze = starRingEnd ℂ zBronzeBar := by rfl

/-- Real root `t` of `Y^3 + Y^2 - Y + 3` (`n = 3`). -/
noncomputable def tBronze : ℝ :=
  -(1 + (2 : ℝ) ^ (5 / 3 : ℝ) / c57 + (2 * (23 - 3 * Real.sqrt 57)) ^ (1 / 3 : ℝ)) / 3

/-- Definitional unfolding of `tBronze`. -/
theorem tBronze_def : tBronze = -(1 + (2 : ℝ) ^ (5 / 3 : ℝ) / c57 +
    (2 * (23 - 3 * Real.sqrt 57)) ^ (1 / 3 : ℝ)) / 3 := by rfl

/-- Dominant singularity `q_3 = (z - √(z^2 - 4)) / 2` of the `q`-bronze ratio (`n = 3`,
`\eqref{q1bronze}`). -/
noncomputable def q3Bronze : ℂ := (zBronze - (zBronze ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2

/-- Definitional unfolding of `q3Bronze`. -/
theorem q3Bronze_def : q3Bronze = (zBronze - (zBronze ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 := by rfl

/-- Real root `r = (t - √(t^2 - 4)) / 2` of `Q_3` (`n = 3`). -/
noncomputable def rBronze : ℝ := (tBronze - Real.sqrt (tBronze ^ 2 - 4)) / 2

/-- Definitional unfolding of `rBronze`. -/
theorem rBronze_def : rBronze = (tBronze - Real.sqrt (tBronze ^ 2 - 4)) / 2 := by rfl

private noncomputable def bronzeP1 : ℝ := (2 : ℝ) ^ (5 / 3 : ℝ) / c57

private noncomputable def bronzeP2 : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * c57

private theorem rpow_cube_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem bronze_p1_p2_props :
    0 < c57 ∧ 0 < bronzeP1 ∧ bronzeP1 * bronzeP2 = 4 ∧
      bronzeP1 ^ 3 + bronzeP2 ^ 3 = 92 ∧ (2 : ℝ) ^ (2 / 3 : ℝ) / c57 = bronzeP1 / 2 ∧
      c57 / (2 : ℝ) ^ (2 / 3 : ℝ) = bronzeP2 / 2 ∧
      (2 * (23 - 3 * Real.sqrt 57)) ^ (1 / 3 : ℝ) = bronzeP2 ∧ bronzeP2 ^ 3 < bronzeP1 ^ 3 := by
  have hs : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have hd_pos : (0 : ℝ) < 23 - 3 * Real.sqrt 57 := by nlinarith [Real.sqrt_nonneg 57]
  have hc_pos : 0 < c57 := Real.rpow_pos_of_pos hd_pos _
  have hr21_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr25 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hr21_mul_22 : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hr25_mul_21 : (2 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
    rw [← Real.rpow_add (by norm_num), show (5 / 3 : ℝ) + 1 / 3 = 2 by norm_num]; norm_num
  have hc3 : c57 ^ 3 = 23 - 3 * Real.sqrt 57 := rpow_cube_eq hd_pos.le
  have h25_3 : ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp1_3 : bronzeP1 ^ 3 = 2 * (23 + 3 * Real.sqrt 57) := by
    rw [bronzeP1, div_pow, h25_3, hc3]
    have h16 : (23 - 3 * Real.sqrt 57) * (23 + 3 * Real.sqrt 57) = 16 := by nlinarith
    have hne : 23 - 3 * Real.sqrt 57 ≠ 0 := hd_pos.ne'; field_simp; linarith
  have hp2_3 : bronzeP2 ^ 3 = 2 * (23 - 3 * Real.sqrt 57) := by
    rw [bronzeP2, mul_pow, rpow_cube_eq (by norm_num), hc3]
  have hs_pos : 0 < Real.sqrt 57 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hc_pos, div_pos (Real.rpow_pos_of_pos (by norm_num) _) hc_pos, ?_, by linarith,
    by rw [bronzeP1, hr25]; ring, ?_,
    by rw [Real.mul_rpow (by norm_num) hd_pos.le]; rfl, by linarith⟩
  · rw [bronzeP1, bronzeP2]; field_simp [hc_pos.ne']; exact hr25_mul_21
  · rw [show c57 / (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * c57 /
      ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) by field_simp [hr21_pos.ne'], hr21_mul_22]
    rfl

private theorem bronze_coords :
    zBronzeBar = (-1 + (bronzeP1 : ℂ) / 2 * (1 - Complex.I * Real.sqrt 3) +
        (bronzeP2 : ℂ) / 2 * (1 + Complex.I * Real.sqrt 3)) / 3 ∧
      zBronze = (-1 + (bronzeP1 : ℂ) / 2 * (1 + Complex.I * Real.sqrt 3) +
        (bronzeP2 : ℂ) / 2 * (1 - Complex.I * Real.sqrt 3)) / 3 ∧
      tBronze = -(1 + bronzeP1 + bronzeP2) / 3 := by
  obtain ⟨_, _, _, _, hp1_eq, hp2_eq, hp2_mul, _⟩ := bronze_p1_p2_props
  have h1C : (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) / (c57 : ℂ) = (bronzeP1 : ℂ) / 2 := by
    exact_mod_cast hp1_eq
  have h2C : (c57 : ℂ) / (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) = (bronzeP2 : ℂ) / 2 := by
    exact_mod_cast hp2_eq
  have hzb : zBronzeBar = (-1 + (bronzeP1 : ℂ) / 2 * (1 - Complex.I * Real.sqrt 3) +
      (bronzeP2 : ℂ) / 2 * (1 + Complex.I * Real.sqrt 3)) / 3 := by
    rw [zBronzeBar_def, ← h1C, ← h2C]; ring
  refine ⟨hzb, ?_, by rw [tBronze_def, hp2_mul, bronzeP1]⟩
  rw [zBronze_def, hzb]; simp only [map_add, map_sub, map_div₀, map_mul, map_one, map_neg,
    map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

private theorem bronze_vieta :
    zBronze + zBronzeBar + tBronze = -1 ∧
      zBronze * zBronzeBar + (zBronze + zBronzeBar) * tBronze = -1 ∧
      zBronze * zBronzeBar * tBronze = -3 := by
  obtain ⟨_, _, hp_prod, hp_cub, _, _, _, _⟩ := bronze_p1_p2_props
  obtain ⟨hzb, hz, ht⟩ := bronze_coords
  have hp_prodC : (bronzeP1 : ℂ) * (bronzeP2 : ℂ) = 4 := by exact_mod_cast hp_prod
  have hp_cubC : (bronzeP1 : ℂ) ^ 3 + (bronzeP2 : ℂ) ^ 3 = 92 := by exact_mod_cast hp_cub
  have htC : (tBronze : ℂ) = -(1 + (bronzeP1 : ℂ) + (bronzeP2 : ℂ)) / 3 := by exact_mod_cast ht
  rw [hz, hzb, htC]; refine ⟨by ring, ?_, ?_⟩
  · ring_nf; rw [Complex.I_sq, ofReal_sqrt_sq 3]; linear_combination -hp_prodC / 3
  · ring_nf; rw [Complex.I_sq, ofReal_sqrt_sq 3]; linear_combination -hp_cubC / 27 + hp_prodC / 9

private theorem cubic_eq_mul_bronze (Y : ℂ) :
    Y ^ 3 + Y ^ 2 - Y + 3 = (Y - zBronze) * (Y - zBronzeBar) * (Y - tBronze) := by
  obtain ⟨hv1, hv2, hv3⟩ := bronze_vieta; linear_combination hv1 * Y ^ 2 - hv2 * Y + hv3

/-- Cubic root identity for `zBronzeBar`. -/
theorem zBronzeBar_cubic : zBronzeBar ^ 3 + zBronzeBar ^ 2 - zBronzeBar + 3 = 0 := by
  rw [cubic_eq_mul_bronze]; ring

/-- Cubic root identity for `zBronze`. -/
theorem zBronze_cubic : zBronze ^ 3 + zBronze ^ 2 - zBronze + 3 = 0 := by
  rw [cubic_eq_mul_bronze]; ring

/-- Cubic root identity for `tBronze`. -/
theorem tBronze_cubic : tBronze ^ 3 + tBronze ^ 2 - tBronze + 3 = 0 := by
  exact_mod_cast (by rw [cubic_eq_mul_bronze]; ring :
    (tBronze : ℂ) ^ 3 + (tBronze : ℂ) ^ 2 - (tBronze : ℂ) + 3 = 0)

private theorem zBronze_pos_re_im : 0 < zBronze.re ∧ 0 < zBronze.im := by
  obtain ⟨_, hp1_pos, hp_prod, _, _, _, _, hp_cub_lt⟩ := bronze_p1_p2_props
  obtain ⟨_, hz, _⟩ := bronze_coords
  have hp_gt : bronzeP2 < bronzeP1 := by
    by_contra hle; push Not at hle
    exact absurd (pow_le_pow_left₀ hp1_pos.le hle 3) (not_le_of_gt hp_cub_lt)
  have hre : zBronze.re = (-1 + (bronzeP1 + bronzeP2) / 2) / 3 := by rw [hz]; simp; ring
  have him : zBronze.im = (bronzeP1 - bronzeP2) * Real.sqrt 3 / 6 := by rw [hz]; simp; ring
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by nlinarith [sq_nonneg (bronzeP1 - bronzeP2)], by rw [him]; positivity⟩

private theorem tBronze_lt_neg_two : tBronze < -2 := by
  have hneg_cub := tBronze_cubic; by_contra hge; push Not at hge
  have : (0 : ℝ) < (tBronze + 2) * (tBronze ^ 2 - tBronze + 1) + 1 := by
    nlinarith [sq_nonneg (tBronze - 1 / 2)]
  linarith [show tBronze ^ 3 + tBronze ^ 2 - tBronze + 3 =
    (tBronze + 2) * (tBronze ^ 2 - tBronze + 1) + 1 by ring]

/-- Conjugate root identity `(z̄ - √(z̄^2 - 4)) / 2 = \overline{q_3}` for `n = 3`. -/
theorem q3Bronze_conj_eq :
    (zBronzeBar - (zBronzeBar ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 = starRingEnd ℂ q3Bronze := by
  have hz := zBronze_pos_re_im
  have hzb : zBronzeBar = starRingEnd ℂ zBronze := by rw [zBronze_def]; simp
  have hw_pos : 0 < (zBronze ^ 2 - 4).im := by
    simp only [Complex.sub_im, Complex.im_ofNat, sub_zero, sq, Complex.mul_im]; nlinarith
  have hwb_neg : (zBronzeBar ^ 2 - 4).im < 0 := by
    rw [show zBronzeBar ^ 2 - 4 = starRingEnd ℂ (zBronze ^ 2 - 4) by
      rw [hzb, map_sub, map_pow, map_ofNat], Complex.conj_im]; linarith
  have hs1 := (cpow_half_re_pos (zBronze ^ 2 - 4) hw_pos.ne').1
  have hs2 := (cpow_half_re_pos (zBronzeBar ^ 2 - 4) hwb_neg.ne).1
  have hsq1 : (starRingEnd ℂ ((zBronze ^ 2 - 4) ^ (1 / 2 : ℂ))) ^ 2 = zBronzeBar ^ 2 - 4 := by
    rw [← map_pow, cpow_half_sq, zBronze_def]
    simp only [map_sub, map_pow, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hroot_eq : (zBronzeBar ^ 2 - 4) ^ (1 / 2 : ℂ) =
      starRingEnd ℂ ((zBronze ^ 2 - 4) ^ (1 / 2 : ℂ)) := by
    rcases mul_eq_zero.mp (by linear_combination cpow_half_sq (zBronzeBar ^ 2 - 4) - hsq1 :
      ((zBronzeBar ^ 2 - 4) ^ (1 / 2 : ℂ) - starRingEnd ℂ ((zBronze ^ 2 - 4) ^ (1 / 2 : ℂ))) *
      ((zBronzeBar ^ 2 - 4) ^ (1 / 2 : ℂ) +
        starRingEnd ℂ ((zBronze ^ 2 - 4) ^ (1 / 2 : ℂ))) = 0) with h | h
    · exact sub_eq_zero.mp h
    · exfalso; have hre := congr_arg Complex.re h; simp at hre; linarith
  rw [q3Bronze_def, hroot_eq]; simp only [map_div₀, map_sub, map_ofNat, zBronze_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Exact sextic factorization of `Q_3(z)` over `ℂ`. -/
theorem evalQ_three_eq_mul (z : ℂ) :
    evalQ 3 z = (z - q3Bronze) * (z - q3Bronze⁻¹) *
      (z - starRingEnd ℂ q3Bronze) * (z - (starRingEnd ℂ q3Bronze)⁻¹) *
      (z - (rBronze : ℂ)) * (z - (rBronze : ℂ)⁻¹) := by
  have hfac1 : (z - q3Bronze) * (z - q3Bronze⁻¹) = z ^ 2 - zBronze * z + 1 := by
    rw [q3Bronze_def]; exact (quad_root_inv_mul zBronze z).2
  have hfac2 : (z - starRingEnd ℂ q3Bronze) * (z - (starRingEnd ℂ q3Bronze)⁻¹) =
      z ^ 2 - zBronzeBar * z + 1 := by
    rw [← q3Bronze_conj_eq]; exact (quad_root_inv_mul zBronzeBar z).2
  have hsq_t : Real.sqrt (tBronze ^ 2 - 4) ^ 2 = tBronze ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith [tBronze_lt_neg_two])
  have hr_inv : (rBronze : ℂ)⁻¹ = ((tBronze + Real.sqrt (tBronze ^ 2 - 4)) / 2 : ℝ) := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast inv_eq_of_mul_eq_one_right (by rw [rBronze_def]; linear_combination -hsq_t / 4)
  have hfac3 : (z - (rBronze : ℂ)) * (z - (rBronze : ℂ)⁻¹) = z ^ 2 - (tBronze : ℂ) * z + 1 := by
    have hsq_tC : (Real.sqrt (tBronze ^ 2 - 4) : ℂ) ^ 2 = (tBronze : ℂ) ^ 2 - 4 := by
      exact_mod_cast hsq_t
    rw [hr_inv, rBronze_def]; push_cast; linear_combination -hsq_tC / 4
  obtain ⟨hv1, hv2, hv3⟩ := bronze_vieta
  calc evalQ 3 z = 1 + z + 2 * z ^ 2 + 5 * z ^ 3 + 2 * z ^ 4 + z ^ 5 + z ^ 6 := by
        rw [evalQ_def, qMetallicQ_three]; simp only [map_add, map_mul, map_one,
          Polynomial.aeval_X, Polynomial.aeval_X_pow]; rw [aeval_ofNat_eq z 2, aeval_ofNat_eq z 5]
    _ = ((z - q3Bronze) * (z - q3Bronze⁻¹)) * ((z - starRingEnd ℂ q3Bronze) *
          (z - (starRingEnd ℂ q3Bronze)⁻¹)) * ((z - (rBronze : ℂ)) * (z - (rBronze : ℂ)⁻¹)) := by
        rw [hfac1, hfac2, hfac3]
        linear_combination hv1 * (z ^ 5 + 2 * z ^ 3 + z) - hv2 * (z ^ 4 + z ^ 2) + hv3 * z ^ 3
    _ = _ := by ring

/-- Imaginary part sign `q_3.im < 0`, matching `0.148582 - 0.578415 i` (`\eqref{q1bronze}`). -/
theorem q3Bronze_im_neg : q3Bronze.im < 0 := by
  have hz := zBronze_pos_re_im
  have hw_pos : 0 < (zBronze ^ 2 - 4).im := by
    simp only [Complex.sub_im, Complex.im_ofNat, sub_zero, sq, Complex.mul_im]; nlinarith
  set s : ℂ := (zBronze ^ 2 - 4) ^ (1 / 2 : ℂ)
  have hs1 := (cpow_half_re_pos (zBronze ^ 2 - 4) hw_pos.ne').1
  have hs2 := (cpow_half_re_pos (zBronze ^ 2 - 4) hw_pos.ne').2.2 hw_pos
  have hsq : s ^ 2 = zBronze ^ 2 - 4 := cpow_half_sq _
  have hre_sq : s.re ^ 2 - s.im ^ 2 = zBronze.re ^ 2 - zBronze.im ^ 2 - 4 := by
    have h := congr_arg Complex.re hsq
    simp only [Complex.sub_re, Complex.re_ofNat, sq, Complex.mul_re] at h; linarith
  have him_eq : s.re * s.im = zBronze.re * zBronze.im := by
    have h := congr_arg Complex.im hsq
    simp only [Complex.sub_im, Complex.im_ofNat, sub_zero, sq, Complex.mul_im] at h; linarith
  have hsim_gt : zBronze.im < s.im := by
    by_contra hle; push Not at hle
    have hre_ge : zBronze.re ≤ s.re :=
      le_of_mul_le_mul_right (him_eq.symm ▸ mul_le_mul_of_nonneg_left hle hs1.le) hz.2
    linarith [mul_self_le_mul_self hz.1.le hre_ge, mul_self_le_mul_self hs2.le hle]
  rw [q3Bronze_def]; change ((zBronze - s) / 2).im < 0; simp [Complex.div_ofNat_im]; linarith

/-- `q_3` is nonreal: `q_3 ≠ \overline{q_3}`. -/
theorem q3Bronze_ne_conj : q3Bronze ≠ starRingEnd ℂ q3Bronze := fun h ↦ by
  have him := congr_arg Complex.im h; simp at him; linarith [q3Bronze_im_neg]

private theorem rpow_one_third_bounds {x a b : ℝ} (ha : 0 ≤ a)
    (hlo : a ^ 3 < x) (hhi : x < b ^ 3) : a < x ^ (1 / 3 : ℝ) ∧ x ^ (1 / 3 : ℝ) < b := by
  have hx_pos : 0 < x := lt_of_le_of_lt (pow_nonneg ha 3) hlo
  have hb_nonneg : 0 ≤ b := by
    by_contra hneg; push Not at hneg; have : b ^ 3 < 0 := by nlinarith [sq_nonneg b]
    linarith
  have hpow : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (1 / 3 : ℝ) = y := fun y hy ↦ by
    rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy]; norm_num
  exact ⟨hpow a ha ▸ Real.rpow_lt_rpow (pow_nonneg ha 3) hlo (by norm_num),
    hpow b hb_nonneg ▸ Real.rpow_lt_rpow hx_pos.le hhi (by norm_num)⟩

private theorem bronze_p_bounds :
    (4502849 / 1000000 : ℝ) < bronzeP1 ∧ bronzeP1 < 4502883 / 1000000 ∧
      (888321 / 1000000 : ℝ) < bronzeP2 ∧ bronzeP2 < 888327 / 1000000 ∧
      (1732050 / 1000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1732051 / 1000000 := by
  have h57_lo := sqrt_gt_of_sq_gt (by norm_num) (by norm_num : (7549834 / 1000000 : ℝ) ^ 2 < 57)
  have h57_hi := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    (by norm_num : (57 : ℝ) < (7549835 / 1000000) ^ 2)
  have hc_bnd := rpow_one_third_bounds (by norm_num)
    (show (705061 / 1000000 : ℝ) ^ 3 < 23 - 3 * Real.sqrt 57 by linarith)
    (show 23 - 3 * Real.sqrt 57 < (705065 / 1000000 : ℝ) ^ 3 by linarith)
  rw [← c57_def] at hc_bnd
  have h2_bnd := rpow_one_third_bounds (by norm_num)
    (show (1259921 / 1000000 : ℝ) ^ 3 < (2 : ℝ) by norm_num)
    (show (2 : ℝ) < (1259922 / 1000000 : ℝ) ^ 3 by norm_num)
  have hc_pos := bronze_p1_p2_props.1
  have h25 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul h2.le,
      show (5 / 3 : ℝ) = 1 + 1 / 3 * (2 : ℕ) by norm_num, Real.rpow_add h2, Real.rpow_one]
  have h2_sq_lo : (1259921 / 1000000 : ℝ) ^ 2 < ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    nlinarith [h2_bnd.1]
  have h2_sq_hi : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (1259922 / 1000000 : ℝ) ^ 2 := by
    nlinarith [h2_bnd.2]
  exact ⟨by rw [bronzeP1, h25, lt_div_iff₀ hc_pos]; nlinarith [hc_bnd.2, h2_sq_lo],
    by rw [bronzeP1, h25, div_lt_iff₀ hc_pos]; nlinarith [hc_bnd.1, h2_sq_hi],
    by dsimp [bronzeP2]; nlinarith [hc_bnd.1, h2_bnd.1],
    by dsimp [bronzeP2]; nlinarith [hc_bnd.2, h2_bnd.2],
    sqrt_gt_of_sq_gt (by norm_num) (by norm_num : (1732050 / 1000000 : ℝ) ^ 2 < 3),
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
      (by norm_num : (3 : ℝ) < (1732051 / 1000000) ^ 2)⟩

private theorem zBronze_re_im_bounds :
    (565195 / 1000000 : ℝ) < zBronze.re ∧ zBronze.re < 565202 / 1000000 ∧
      (1043422 / 1000000 : ℝ) < zBronze.im ∧ zBronze.im < 1043435 / 1000000 ∧
      (-214 / 100 : ℝ) < tBronze ∧ tBronze < -212 / 100 := by
  obtain ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi, h3_lo, h3_hi⟩ := bronze_p_bounds
  obtain ⟨_, hz, ht⟩ := bronze_coords
  have hre : zBronze.re = (-1 + (bronzeP1 + bronzeP2) / 2) / 3 := by rw [hz]; simp; ring
  have him : zBronze.im = (bronzeP1 - bronzeP2) * Real.sqrt 3 / 6 := by rw [hz]; simp; ring
  exact ⟨by linarith, by linarith, by rw [him]; nlinarith, by rw [him]; nlinarith,
    by linarith, by linarith⟩

private def bronzePoly (W x y : ℝ) : ℝ :=
  (W - 2) * (W + 2) - (W - 2) * x ^ 2 - (W + 2) * y ^ 2

private theorem bronze_W_quad :
    let r : ℝ := ‖q3Bronze‖ ^ 2; let W : ℝ := r + r⁻¹
    0 < r ∧ r < 1 ∧ 2 < W ∧ bronzePoly W zBronze.re zBronze.im = 0 := by
  have hq0 : q3Bronze ≠ 0 := fun h ↦ by
    have := evalQ_three_eq_mul 0; rw [h, evalQ_zero (n := 3) (by omega)] at this; simp at this
  have hinv_eq : q3Bronze + q3Bronze⁻¹ = zBronze := by
    have h := (quad_root_inv_mul zBronze 0).1
    rw [← q3Bronze_def] at h; rw [h, q3Bronze_def]; ring
  set r : ℝ := ‖q3Bronze‖ ^ 2
  have hr_pos : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hq0)
  have hr_lt1 : r < 1 := by
    have := cpow_half_norm_lt_one zBronze_pos_re_im.2 zBronze_pos_re_im.1
    rw [← q3Bronze_def] at this; nlinarith [norm_nonneg q3Bronze]
  have hx_eq : zBronze.re = q3Bronze.re * (1 + r⁻¹) := by
    have hre := congr_arg Complex.re hinv_eq
    simp only [Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq] at hre
    rw [← hre]; change q3Bronze.re + q3Bronze.re / r = _; field_simp [hr_pos.ne']
  have hy_eq : zBronze.im = q3Bronze.im * (1 - r⁻¹) := by
    have him := congr_arg Complex.im hinv_eq
    simp only [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq] at him
    rw [← him]; change q3Bronze.im + -q3Bronze.im / r = _; field_simp [hr_pos.ne']; ring
  have hre_im_sq : q3Bronze.re ^ 2 + q3Bronze.im ^ 2 = r := by
    have h0 := Complex.normSq_eq_norm_sq q3Bronze; rw [Complex.normSq_apply] at h0; linarith
  set W : ℝ := r + r⁻¹
  have hW_gt2 : 2 < W := by
    have : W - 2 = (1 - r) ^ 2 / r := by dsimp [W]; field_simp [hr_pos.ne']; ring
    linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hr_lt1)) hr_pos]
  refine ⟨hr_pos, hr_lt1, hW_gt2, ?_⟩
  have h1 : W + 2 = (1 + r⁻¹) ^ 2 * r := by dsimp [W]; field_simp [hr_pos.ne']; ring
  have h2 : W - 2 = (1 - r⁻¹) ^ 2 * r := by dsimp [W]; field_simp [hr_pos.ne']; ring
  rw [bronzePoly, show (W - 2) * (W + 2) - (W - 2) * zBronze.re ^ 2 - (W + 2) * zBronze.im ^ 2 =
    r * (1 - r⁻¹) ^ 2 * (1 + r⁻¹) ^ 2 * (r - (q3Bronze.re ^ 2 + q3Bronze.im ^ 2)) by
    rw [h1, h2, hx_eq, hy_eq]; ring, hre_im_sq]; ring

private theorem inv_sum_lt_of_unit_lt {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hW : a + a⁻¹ < b + b⁻¹) : b < a := by
  have hid : (a - b) * (1 - a * b) = ((b + b⁻¹) - (a + a⁻¹)) * (a * b) := by
    field_simp [ha0.ne', hb0.ne']; ring
  have hpos : 0 < (a - b) * (1 - a * b) := by
    rw [hid]; exact mul_pos (sub_pos.mpr hW) (mul_pos ha0 hb0)
  exact sub_pos.mp (pos_of_mul_pos_left hpos (sub_pos.mpr (by nlinarith)).le)

private theorem bronzePoly_anti {W x0 x1 y0 y1 : ℝ} (hW : 2 < W)
    (hx0 : 0 ≤ x0) (hx : x0 < x1) (hy0 : 0 ≤ y0) (hy : y0 < y1) :
    bronzePoly W x1 y1 < bronzePoly W x0 y0 := by
  have h1 := mul_lt_mul_of_pos_left (by nlinarith : x0 ^ 2 < x1 ^ 2) (sub_pos.mpr hW)
  have h2 := mul_lt_mul_of_pos_left (by nlinarith : y0 ^ 2 < y1 ^ 2) (by linarith : 0 < W + 2)
  dsimp [bronzePoly]; linarith

/-- Tight numerical enclosure `0.59719 < |q_3| < 0.59720` (`\eqref{q1bronze}`). -/
theorem norm_q3Bronze_bounds : (0.59719 : ℝ) < ‖q3Bronze‖ ∧ ‖q3Bronze‖ < 0.59720 := by
  obtain ⟨hr_pos, hr_lt1, hW_gt2, hW_quad⟩ := bronze_W_quad
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi, _, _⟩ := zBronze_re_im_bounds
  set r : ℝ := ‖q3Bronze‖ ^ 2; set W : ℝ := r + r⁻¹
  set x : ℝ := zBronze.re; set y : ℝ := zBronze.im
  let r1 : ℝ := 59719 / 100000; let r2 : ℝ := 59720 / 100000
  let W1 : ℝ := r1 ^ 2 + (r1 ^ 2)⁻¹; let W2 : ℝ := r2 ^ 2 + (r2 ^ 2)⁻¹
  have hW2_lt : bronzePoly W2 x y < 0 := lt_trans
    (bronzePoly_anti (by dsimp [W2, r2]; norm_num) (by norm_num) hx_lo (by norm_num) hy_lo)
    (by dsimp [bronzePoly, W2, r2]; norm_num)
  have hW1_gt : 0 < bronzePoly W1 x y := lt_trans (by dsimp [bronzePoly, W1, r1]; norm_num)
    (bronzePoly_anti (by dsimp [W1, r1]; norm_num) (by linarith) hx_hi (by linarith) hy_hi)
  have hxy_lt4 : x ^ 2 + y ^ 2 < 4 := by nlinarith
  have hW_gt_W2 : W2 < W := by
    have : (W - W2) * (W + W2 - (x ^ 2 + y ^ 2)) = bronzePoly W x y - bronzePoly W2 x y := by
      dsimp [bronzePoly]; ring
    have : 2 < W2 := by dsimp [W2, r2]; norm_num
    nlinarith
  have hW_lt_W1 : W < W1 := by
    have : (W1 - W) * (W1 + W - (x ^ 2 + y ^ 2)) = bronzePoly W1 x y - bronzePoly W x y := by
      dsimp [bronzePoly]; ring
    have : 2 < W1 := by dsimp [W1, r1]; norm_num
    nlinarith
  have hr_gt := inv_sum_lt_of_unit_lt hr_pos hr_lt1
    (by dsimp [r1]; norm_num) (by dsimp [r1]; norm_num) hW_lt_W1
  have hr_lt := inv_sum_lt_of_unit_lt
    (by dsimp [r2]; norm_num) (by dsimp [r2]; norm_num) hr_pos hr_lt1 hW_gt_W2
  have hr1_pos : (0 : ℝ) < r1 := by dsimp [r1]; norm_num
  have hr2_pos : (0 : ℝ) < r2 := by dsimp [r2]; norm_num
  exact ⟨(show (0.59719 : ℝ) = r1 by dsimp [r1]; norm_num) ▸ by nlinarith [norm_nonneg q3Bronze],
    (show (0.59720 : ℝ) = r2 by dsimp [r2]; norm_num) ▸ by nlinarith [norm_nonneg q3Bronze]⟩

private theorem bronze_root_summary :
    qMetallicRadius 3 = ‖q3Bronze‖ ∧ dominantRoots 3 = {q3Bronze, starRingEnd ℂ q3Bronze} := by
  have hq0 : q3Bronze ≠ 0 := fun h ↦ by
    have := evalQ_three_eq_mul 0; rw [h, evalQ_zero (n := 3) (by omega)] at this; simp at this
  have hq_lt1 : ‖q3Bronze‖ < 1 := by
    rw [q3Bronze_def]; exact cpow_half_norm_lt_one zBronze_pos_re_im.2 zBronze_pos_re_im.1
  obtain ⟨hconj_norm, hinv_gt, hcinv_gt⟩ := dominant_pair_norm_lt hq_lt1 hq0
  have ht_bounds := zBronze_re_im_bounds.2.2.2.2
  have hsq_t : Real.sqrt (tBronze ^ 2 - 4) ^ 2 = tBronze ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith [tBronze_lt_neg_two])
  have hr_neg1 : rBronze < -1 := by
    have hs : 0 < Real.sqrt (tBronze ^ 2 - 4) :=
      Real.sqrt_pos.mpr (by nlinarith [tBronze_lt_neg_two])
    rw [rBronze_def]; linarith [tBronze_lt_neg_two]
  have hr_gt_neg32 : (-3 / 2 : ℝ) < rBronze := by
    have hr_sum : rBronze + rBronze⁻¹ = tBronze := by
      rw [inv_eq_of_mul_eq_one_right (by rw [rBronze_def]; linear_combination -hsq_t / 4 :
        rBronze * ((tBronze + Real.sqrt (tBronze ^ 2 - 4)) / 2) = 1), rBronze_def]; ring
    have hne : rBronze ≠ 0 := by linarith
    by_contra hle; push Not at hle
    have h1 : 0 ≤ (-rBronze - 3 / 2) * (1 - 2 / (3 * (-rBronze))) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (div_le_one (by linarith) |>.mpr (by linarith)))
    have h2 : (-rBronze - 3 / 2) * (1 - 2 / (3 * (-rBronze))) =
        (-rBronze + (-rBronze)⁻¹) - 13 / 6 := by field_simp [hne]; ring
    linarith [show -rBronze + (-rBronze)⁻¹ = -tBronze by rw [← hr_sum]; ring]
  have hr_norm_gt : ‖q3Bronze‖ < ‖(rBronze : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith [norm_q3Bronze_bounds.2]
  have hrinv_norm_gt : ‖q3Bronze‖ < ‖(rBronze : ℂ)⁻¹‖ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have : (2 / 3 : ℝ) < (-rBronze)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    linarith [norm_q3Bronze_bounds.2]
  have hres := qMetallicRadius_eq_of_roots (n := 3) (by omega)
    (S := {q3Bronze, q3Bronze⁻¹, starRingEnd ℂ q3Bronze, (starRingEnd ℂ q3Bronze)⁻¹,
      (rBronze : ℂ), (rBronze : ℂ)⁻¹})
    (fun z ↦ by rw [evalQ_three_eq_mul]; simp [mul_eq_zero, sub_eq_zero, or_assoc])
    ⟨q3Bronze, by simp, rfl⟩ (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact le_rfl | exact hinv_gt.le | exact hconj_norm.ge
        | exact hcinv_gt.le | exact hr_norm_gt.le | exact hrinv_norm_gt.le)
  refine ⟨hres.1, ?_⟩; rw [hres.2]; ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hn⟩ ↦ by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hn hinv_gt.ne'
        | exact absurd hn hcinv_gt.ne' | exact absurd hn hr_norm_gt.ne'
        | exact absurd hn hrinv_norm_gt.ne',
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

/-- Radius of convergence `ρ_3 = |q_3|` for `n = 3`. -/
theorem qMetallicRadius_three : qMetallicRadius 3 = ‖q3Bronze‖ := bronze_root_summary.1

/-- Tight numerical enclosure `0.59719 < ρ_3 < 0.59720` for `n = 3`. -/
theorem qMetallicRadius_three_bounds :
    (0.59719 : ℝ) < qMetallicRadius 3 ∧ qMetallicRadius 3 < 0.59720 := by
  rw [qMetallicRadius_three]; exact norm_q3Bronze_bounds

/-- Dominant root set `{q_3, \overline{q_3}}` for `n = 3` (Lemma 5.1(3)). -/
theorem dominantRoots_three : dominantRoots 3 = {q3Bronze, starRingEnd ℂ q3Bronze} :=
  bronze_root_summary.2

/-- Literal expression printed for `z` in Lemma 5.1(3) (L1160–1161 and L1211–1212) with extra
factors of `3` in the inner denominators. -/
noncomputable def zBronzeLiteral : ℂ :=
  let r22 : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  (-1 + (r22 : ℂ) * (1 - Complex.I * Real.sqrt 3) / (3 * (c57 : ℂ)) +
    (c57 : ℂ) * (1 + Complex.I * Real.sqrt 3) / (3 * (r22 : ℂ))) / 3

/-- Definitional unfolding of `zBronzeLiteral`. -/
theorem zBronzeLiteral_def : zBronzeLiteral = (-1 + (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
    (1 - Complex.I * Real.sqrt 3) / (3 * (c57 : ℂ)) +
    (c57 : ℂ) * (1 + Complex.I * Real.sqrt 3) / (3 * (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ))) / 3 := by
  rfl

/-- Literal expression `q_3` computed from `zBronzeLiteral`. -/
noncomputable def q3Literal : ℂ := (zBronzeLiteral - (zBronzeLiteral ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2

/-- Definitional unfolding of `q3Literal`. -/
theorem q3Literal_def :
    q3Literal = (zBronzeLiteral - (zBronzeLiteral ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 := by rfl

private theorem zBronzeLiteral_re_im_bounds :
    (-1 / 10 : ℝ) < zBronzeLiteral.re ∧ zBronzeLiteral.re < 0 ∧
      (-1 / 2 : ℝ) < zBronzeLiteral.im ∧ zBronzeLiteral.im < 0 := by
  obtain ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi, h3_lo, h3_hi⟩ := bronze_p_bounds
  obtain ⟨_, _, _, _, hp1_eq, hp2_eq, _, _⟩ := bronze_p1_p2_props
  have h1C : (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) / (3 * (c57 : ℂ)) = (bronzeP1 : ℂ) / 6 := by
    exact_mod_cast (show (2 : ℝ) ^ (2 / 3 : ℝ) / (3 * c57) = bronzeP1 / 6 by
      rw [div_mul_eq_div_div_swap, hp1_eq]; ring)
  have h2C : (c57 : ℂ) / (3 * (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)) = (bronzeP2 : ℂ) / 6 := by
    exact_mod_cast (show c57 / (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) = bronzeP2 / 6 by
      rw [div_mul_eq_div_div_swap, hp2_eq]; ring)
  have hzlit : zBronzeLiteral = (-1 + (bronzeP1 : ℂ) / 6 * (1 - Complex.I * Real.sqrt 3) +
      (bronzeP2 : ℂ) / 6 * (1 + Complex.I * Real.sqrt 3)) / 3 := by
    rw [zBronzeLiteral_def]; linear_combination
      (1 - Complex.I * Real.sqrt 3) / 3 * h1C + (1 + Complex.I * Real.sqrt 3) / 3 * h2C
  have hre : zBronzeLiteral.re = (-1 + (bronzeP1 + bronzeP2) / 6) / 3 := by rw [hzlit]; simp; ring
  have him : zBronzeLiteral.im = (bronzeP2 - bronzeP1) * Real.sqrt 3 / 18 := by
    rw [hzlit]; simp; ring
  exact ⟨by linarith, by linarith, by rw [him]; nlinarith, by rw [him]; nlinarith⟩

/-- Counterexample witness for Lemma 5.1(3): `zBronzeLiteral` is not a root of
`Y^3 + Y^2 - Y + 3`. -/
theorem zBronzeLiteral_cubic_ne :
    zBronzeLiteral ^ 3 + zBronzeLiteral ^ 2 - zBronzeLiteral + 3 ≠ 0 := by
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := zBronzeLiteral_re_im_bounds
  intro h0; have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.zero_re, pow_three,
    sq, Complex.mul_re, Complex.mul_im] at hre
  nlinarith [sq_nonneg zBronzeLiteral.re, sq_nonneg zBronzeLiteral.im]

/-- Counterexample witness for Lemma 5.1(3): `q3Literal` is neither a root of `Q_3` nor inside the
unit disk. -/
theorem q3Literal_erratum : evalQ 3 q3Literal ≠ 0 ∧ 1 < ‖q3Literal‖ := by
  have hq0 : q3Literal ≠ 0 := fun h ↦ by
    have := (quad_root_inv_mul zBronzeLiteral 0).2; rw [← q3Literal_def, h] at this
    norm_num at this
  have hinv : q3Literal⁻¹ = (zBronzeLiteral + (zBronzeLiteral ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 := by
    rw [q3Literal_def]; exact (quad_root_inv_mul zBronzeLiteral 0).1
  have hne0 : evalQ 3 q3Literal ≠ 0 := fun hq ↦ by
    have hsum : q3Literal + q3Literal⁻¹ = zBronzeLiteral := by rw [hinv, q3Literal_def]; ring
    have hQ : evalQ 3 q3Literal =
        q3Literal ^ 3 * (zBronzeLiteral ^ 3 + zBronzeLiteral ^ 2 - zBronzeLiteral + 3) := by
      rw [evalQ_def, qMetallicQ_three, ← hsum]
      simp only [map_add, map_mul, map_one, map_pow, Polynomial.aeval_X]
      rw [aeval_ofNat_eq q3Literal 2, aeval_ofNat_eq q3Literal 5]; field_simp [hq0]; ring
    rw [hq] at hQ
    exact (mul_eq_zero.mp hQ.symm).elim (pow_ne_zero 3 hq0) zBronzeLiteral_cubic_ne
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := zBronzeLiteral_re_im_bounds
  have hinv_lt1 : ‖q3Literal‖⁻¹ < 1 := by
    rw [← norm_inv, ← norm_neg, show -q3Literal⁻¹ = (-zBronzeLiteral -
      ((-zBronzeLiteral) ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2 by rw [hinv, neg_sq]; ring]
    exact cpow_half_norm_lt_one (by simp; linarith) (by simp; linarith)
  exact ⟨hne0, (inv_lt_one₀ (norm_pos_iff.mpr hq0)).mp hinv_lt1⟩

end Papers.arxiv_2604_19898
