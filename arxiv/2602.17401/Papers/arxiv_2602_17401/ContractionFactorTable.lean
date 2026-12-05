module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17401.ContractionFactor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Table 1 Exact Minimizers and 4-Decimal Bounds for `F(c)`

This module establishes the exact integer-block minimizers `t₀` and certified 4-decimal
rounding bounds `|F(c) - v| < 0.00005` for every row `(c, t₀, v)` of Table 1 in Omar
(`arXiv:2602.17401v2`), namely `(17, 48, 2.8766)`, `(20, 57, 2.8552)`, `(30, 84, 2.8126)`,
`(50, 138, 2.7758)`, `(100, 274, 2.7453)`, and `(200, 545, 2.7284)`. All results are proved
unconditionally under standard Lean axioms via Robbins' Stirling bounds (`log_factorial_div_le`,
`factorial_rpow_inv_le`, `le_factorial_rpow_inv`) and Taylor-polynomial logarithm estimates.

## Main declarations

* `Papers.arxiv_2602_17401.contractionFactor_seventeen_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_seventeen_lt_28766`,
  `Papers.arxiv_2602_17401.contractionFactor_seventeen_abs_sub_lt`:
  Table 1 row `c = 17` (`t = 48`).
* `Papers.arxiv_2602_17401.contractionFactor_twenty_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_twenty_lt`,
  `Papers.arxiv_2602_17401.contractionFactor_twenty_abs_sub_lt`:
  Table 1 row `c = 20` (`t = 57`).
* `Papers.arxiv_2602_17401.contractionFactor_thirty_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_thirty_lt`,
  `Papers.arxiv_2602_17401.contractionFactor_thirty_abs_sub_lt`:
  Table 1 row `c = 30` (`t = 84`).
* `Papers.arxiv_2602_17401.contractionFactor_fifty_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_fifty_lt`,
  `Papers.arxiv_2602_17401.contractionFactor_fifty_abs_sub_lt`:
  Table 1 row `c = 50` (`t = 138`).
* `Papers.arxiv_2602_17401.contractionFactor_hundred_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_hundred_lt`,
  `Papers.arxiv_2602_17401.contractionFactor_hundred_bounds`,
  `Papers.arxiv_2602_17401.contractionFactor_hundred_abs_sub_lt`:
  Table 1 row `c = 100` (`t = 274`, including `2.7453 < F(100) < 2.74532`).
* `Papers.arxiv_2602_17401.contractionFactor_two_hundred_eq`,
  `Papers.arxiv_2602_17401.contractionFactor_two_hundred_lt`,
  `Papers.arxiv_2602_17401.contractionFactor_two_hundred_abs_sub_lt`:
  Table 1 row `c = 200` (`t = 545`).
* `Papers.arxiv_2602_17401.contractionFactor_table_values`: bundled 4-decimal rounding
  verification across all six rows of Table 1.

## Source correspondence

* Table 1 (`\label{tab}`, `main__8_.tex`, lines 86–99): exact minimizers, sharp upper bounds, and
  4-decimal rounding bounds `|F(c) - v| < 0.00005` for `c ∈ {17, 20, 30, 50, 100, 200}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

/-! ### Explicit rational upper bounds and exact minimizers for Table 1 -/

/-- Individual `t`-contraction ratio `((t!)^{1/t} \cdot 15^{c/t}) / c`. -/
private noncomputable def contractionTerm (c : ℝ) (t : ℕ) : ℝ :=
  (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c

private theorem contractionTerm_pow_mul_succ {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) :
    contractionTerm (n : ℝ) t ^ (t * (t + 1)) =
      ((t.factorial : ℝ) ^ t * (15 : ℝ) ^ (n * t) / (n : ℝ) ^ (t * (t + 1))) *
        ((t.factorial : ℝ) * (15 : ℝ) ^ n) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hfac :
      ((t.factorial : ℝ) ^ (1 / (t : ℝ))) ^ (t * (t + 1)) = (t.factorial : ℝ) ^ (t + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 / (t : ℝ)) * ((t * (t + 1) : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [ht_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have h15 :
      ((15 : ℝ) ^ ((n : ℝ) / (t : ℝ))) ^ (t * (t + 1)) = (15 : ℝ) ^ (n * (t + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp :
        ((n : ℝ) / (t : ℝ)) * ((t * (t + 1) : ℕ) : ℝ) = ((n * (t + 1) : ℕ) : ℝ) := by
      push_cast
      field_simp [ht_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  unfold contractionTerm
  rw [div_pow, mul_pow, hfac, h15, pow_succ, mul_add, mul_one, pow_add]
  field_simp [hn_ne]

private theorem contractionTerm_succ_pow_mul_succ {n t : ℕ} (hn : 0 < n) :
    contractionTerm (n : ℝ) (t + 1) ^ (t * (t + 1)) =
      ((t.factorial : ℝ) ^ t * (15 : ℝ) ^ (n * t) / (n : ℝ) ^ (t * (t + 1))) *
        (((t + 1 : ℕ) : ℝ) ^ t) := by
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hfac :
      (((t + 1).factorial : ℝ) ^ (1 / ((t + 1 : ℕ) : ℝ))) ^ (t * (t + 1)) =
        ((t + 1 : ℕ) : ℝ) ^ t * (t.factorial : ℝ) ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 / ((t + 1 : ℕ) : ℝ)) * ((t * (t + 1) : ℕ) : ℝ) = (t : ℝ) := by
      push_cast
      field_simp [ht1_pos.ne']
    rw [hexp, Real.rpow_natCast, Nat.factorial_succ, Nat.cast_mul, mul_pow]
  have h15 :
      ((15 : ℝ) ^ ((n : ℝ) / ((t + 1 : ℕ) : ℝ))) ^ (t * (t + 1)) = (15 : ℝ) ^ (n * t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp :
        ((n : ℝ) / ((t + 1 : ℕ) : ℝ)) * ((t * (t + 1) : ℕ) : ℝ) = ((n * t : ℕ) : ℝ) := by
      push_cast
      field_simp [ht1_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  unfold contractionTerm
  rw [Nat.cast_add, Nat.cast_one] at hfac h15 ⊢
  rw [div_pow, mul_pow, hfac, h15]
  field_simp [hn_ne]

private theorem contractionTerm_le_succ_of_le {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    (hle : 15 ^ n * t.factorial ≤ (t + 1) ^ t) :
    contractionTerm (n : ℝ) t ≤ contractionTerm (n : ℝ) (t + 1) := by
  have hpow_ne : t * (t + 1) ≠ 0 := by positivity
  have ht_nonneg : 0 ≤ contractionTerm (n : ℝ) t := by unfold contractionTerm; positivity
  have hs_nonneg : 0 ≤ contractionTerm (n : ℝ) (t + 1) := by unfold contractionTerm; positivity
  rw [← pow_le_pow_iff_left₀ ht_nonneg hs_nonneg hpow_ne,
    contractionTerm_pow_mul_succ hn ht, contractionTerm_succ_pow_mul_succ hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcast : ((15 ^ n * t.factorial : ℕ) : ℝ) ≤ (((t + 1) ^ t : ℕ) : ℝ) := by
    exact_mod_cast hle
  simpa [mul_comm] using hcast

private theorem contractionTerm_succ_le_of_le {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    (hle : (t + 1) ^ t ≤ 15 ^ n * t.factorial) :
    contractionTerm (n : ℝ) (t + 1) ≤ contractionTerm (n : ℝ) t := by
  have hpow_ne : t * (t + 1) ≠ 0 := by positivity
  have ht_nonneg : 0 ≤ contractionTerm (n : ℝ) t := by unfold contractionTerm; positivity
  have hs_nonneg : 0 ≤ contractionTerm (n : ℝ) (t + 1) := by unfold contractionTerm; positivity
  rw [← pow_le_pow_iff_left₀ hs_nonneg ht_nonneg hpow_ne,
    contractionTerm_pow_mul_succ hn ht, contractionTerm_succ_pow_mul_succ hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcast : (((t + 1) ^ t : ℕ) : ℝ) ≤ ((15 ^ n * t.factorial : ℕ) : ℝ) := by
    exact_mod_cast hle
  simpa [mul_comm] using hcast

private theorem nat_step_up {n t : ℕ} (h : 15 ^ n * t.factorial ≤ (t + 1) ^ t) :
    15 ^ n * (t + 1).factorial ≤ (t + 2) ^ (t + 1) := by
  calc
    15 ^ n * (t + 1).factorial = (t + 1) * (15 ^ n * t.factorial) := by
      rw [Nat.factorial_succ]; ring
    _ ≤ (t + 1) * (t + 1) ^ t := Nat.mul_le_mul_left (t + 1) h
    _ = (t + 1) ^ (t + 1) := (Nat.pow_succ' (m := t + 1) (n := t)).symm
    _ ≤ (t + 2) ^ (t + 1) := Nat.pow_le_pow_left (by omega) (t + 1)

private theorem nat_step_down {n t : ℕ} (h : (t + 2) ^ (t + 1) ≤ 15 ^ n * (t + 1).factorial) :
    (t + 1) ^ t ≤ 15 ^ n * t.factorial := by
  have hmul : (t + 1) * (t + 1) ^ t ≤ (t + 1) * (15 ^ n * t.factorial) := by
    calc
      (t + 1) * (t + 1) ^ t = (t + 1) ^ (t + 1) := (Nat.pow_succ' (m := t + 1) (n := t)).symm
      _ ≤ (t + 2) ^ (t + 1) := Nat.pow_le_pow_left (by omega) (t + 1)
      _ ≤ 15 ^ n * (t + 1).factorial := h
      _ = (t + 1) * (15 ^ n * t.factorial) := by rw [Nat.factorial_succ]; ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private theorem contractionFactor_eq_of_opt {n t₀ : ℕ} (hn : 0 < n) (ht₀ : 1 ≤ t₀)
    (hprev : 2 ≤ t₀ → t₀ ^ (t₀ - 1) ≤ 15 ^ n * (t₀ - 1).factorial)
    (hnext : 15 ^ n * t₀.factorial ≤ (t₀ + 1) ^ t₀) :
    contractionFactor (n : ℝ) =
      (((t₀.factorial : ℝ) ^ (1 / (t₀ : ℝ))) * ((15 : ℝ) ^ ((n : ℝ) / (t₀ : ℝ)))) /
        (n : ℝ) := by
  have hc_pos : (0 : ℝ) < (n : ℝ) := by positivity
  change contractionFactor (n : ℝ) = contractionTerm (n : ℝ) t₀
  refine le_antisymm (contractionFactor_le_of_one_le hc_pos ht₀) ?_
  rw [le_contractionFactor_iff hc_pos]
  intro t ht
  change contractionTerm (n : ℝ) t₀ ≤ contractionTerm (n : ℝ) t
  rcases le_or_gt t₀ t with hge | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hnat : ∀ m : ℕ, 15 ^ n * (t₀ + m).factorial ≤ (t₀ + m + 1) ^ (t₀ + m) := by
      intro m
      induction m with
      | zero => simpa using hnext
      | succ m ih => simpa [Nat.add_assoc] using nat_step_up ih
    clear hge ht
    induction k with
    | zero => simp
    | succ k ih =>
      exact ih.trans (contractionTerm_le_succ_of_le hn (by omega) (hnat k))
  · have ht₀2 : 2 ≤ t₀ := by omega
    have hprev' := hprev ht₀2
    have hdown_all : ∀ d : ℕ, ∀ s : ℕ, s + d = t₀ - 1 →
        (s + 1) ^ s ≤ 15 ^ n * s.factorial := by
      intro d
      induction d with
      | zero =>
        intro s hs
        have hseq : s = t₀ - 1 := by omega
        subst hseq
        have hs1 : t₀ - 1 + 1 = t₀ := by omega
        simpa [hs1] using hprev'
      | succ d ih =>
        intro s hs
        exact nat_step_down (ih (s + 1) (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hrec : ∀ m s : ℕ, 1 ≤ s → s + m = t₀ →
        contractionTerm (n : ℝ) t₀ ≤ contractionTerm (n : ℝ) s := by
      intro m
      induction m with
      | zero =>
        intro s _ hs
        have hseq : s = t₀ := by omega
        rw [hseq]
      | succ m ih =>
        intro s hs₁ hs
        have hstep1 := ih (s + 1) (by omega) (by omega)
        have hle_nat := hdown_all m s (by omega)
        exact hstep1.trans (contractionTerm_succ_le_of_le hn hs₁ hle_nat)
    exact hrec (d + 1) t ht (by omega)

private theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have hu1 : (0 : ℝ) < 1 + u := by have : 0 ≤ u := hu; linarith
    convert (((hasDerivAt_id u).const_add 1).log hu1.ne').sub
      ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hu1.ne']
      ring
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd u (interior_subset hu)).deriv]
        rw [interior_Ici] at hu
        have : 0 < u := hu
        positivity)
  have h0x := hm Set.self_mem_Ici hx hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0x
  dsimp only [f] at h0x; linarith

private theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (-(u ^ 3) / (1 + u)) u := fun u hu ↦ by
    have hu1 : (0 : ℝ) < 1 + u := by have : 0 ≤ u := hu; linarith
    convert (((hasDerivAt_id u).const_add 1).log hu1.ne').sub (((hasDerivAt_id u).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 3 u).div_const 3)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hu1.ne']
      ring
  have ha : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd u (interior_subset hu)).deriv, interior_Ici] at *
        have : 0 < u := hu
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith))
  have h0x := ha Set.self_mem_Ici hx hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0x
  dsimp only [f] at h0x; linarith

private theorem log_one_add_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (u ^ 4 / (1 + u)) u := fun u hu ↦ by
    have hu1 : (0 : ℝ) < 1 + u := by have : 0 ≤ u := hu; linarith
    convert (((hasDerivAt_id u).const_add 1).log hu1.ne').sub ((((hasDerivAt_id u).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 3 u).div_const 3)).sub
      ((hasDerivAt_pow 4 u).div_const 4)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hu1.ne']
      ring
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd u (interior_subset hu)).deriv]
        rw [interior_Ici] at hu
        have : 0 < u := hu
        positivity)
  have h0x := hm Set.self_mem_Ici hx hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0x
  dsimp only [f] at h0x; linarith

private theorem log_near_one_bounds {y : ℝ} (hy : 0 < y) :
    (1 ≤ y → (y - 1) - (y - 1) ^ 2 / 2 + (y - 1) ^ 3 / 3 - (y - 1) ^ 4 / 4 ≤ Real.log y ∧
        Real.log y ≤ (y - 1) - (y - 1) ^ 2 / 2 + (y - 1) ^ 3 / 3) ∧
      (y ≤ 1 → -((1 / y - 1) - (1 / y - 1) ^ 2 / 2 + (1 / y - 1) ^ 3 / 3) ≤ Real.log y ∧
        Real.log y ≤ -((1 / y - 1) - (1 / y - 1) ^ 2 / 2 + (1 / y - 1) ^ 3 / 3 -
          (1 / y - 1) ^ 4 / 4)) := by
  refine ⟨fun hy1 ↦ ?_, fun hy1 ↦ ?_⟩
  · have h1 : 1 + (y - 1) = y := by ring
    exact ⟨by simpa [h1] using log_one_add_ge_quartic (sub_nonneg.mpr hy1),
      by simpa [h1] using log_one_add_le (sub_nonneg.mpr hy1)⟩
  · have h1 : 1 + (1 / y - 1) = 1 / y := by ring
    rw [show Real.log y = -Real.log (1 / y) by rw [one_div, Real.log_inv, neg_neg]]
    exact ⟨neg_le_neg (by
        simpa [h1] using log_one_add_le (sub_nonneg.mpr ((one_le_div hy).mpr hy1))),
      neg_le_neg (by
        simpa [h1] using log_one_add_ge_quartic (sub_nonneg.mpr ((one_le_div hy).mpr hy1)))⟩

private theorem log_ge_of_smooth_mul_le {r x : ℝ} (hr : 0 < r) (hrx : r ≤ x) :
    Real.log r + ((x / r - 1) - (x / r - 1) ^ 2 / 2 + (x / r - 1) ^ 3 / 3 -
        (x / r - 1) ^ 4 / 4) ≤ Real.log x := by
  have hx : 0 < x := hr.trans_le hrx
  have h1 : Real.log x = Real.log r + Real.log (x / r) := by
    rw [← Real.log_mul hr.ne' (by positivity), mul_div_cancel₀ _ hr.ne']
  linarith [((log_near_one_bounds (y := x / r) (by positivity)).1 ((one_le_div hr).mpr hrx)).1]

private theorem log_le_of_smooth_mul_le {r x : ℝ} (hr : 0 < r) (hrx : r ≤ x) :
    Real.log x ≤ Real.log r + ((x / r - 1) - (x / r - 1) ^ 2 / 2 + (x / r - 1) ^ 3 / 3) := by
  have hx : 0 < x := hr.trans_le hrx
  have h1 : Real.log x = Real.log r + Real.log (x / r) := by
    rw [← Real.log_mul hr.ne' (by positivity), mul_div_cancel₀ _ hr.ne']
  linarith [((log_near_one_bounds (y := x / r) (by positivity)).1 ((one_le_div hr).mpr hrx)).2]

private theorem log_smoothFrac_bounds (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    (a₁ : ℝ) * 0.6931471803 + (b₁ : ℝ) * 1.0986122885 + (c₁ : ℝ) * 1.6094379123 -
        ((a₂ : ℝ) * 0.6931471808 + (b₂ : ℝ) * 1.0986122888 + (c₂ : ℝ) * 1.6094379126) ≤
      Real.log (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
        ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) ∧
      Real.log (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) ≤
        (a₁ : ℝ) * 0.6931471808 + (b₁ : ℝ) * 1.0986122888 + (c₁ : ℝ) * 1.6094379126 -
          ((a₂ : ℝ) * 0.6931471803 + (b₂ : ℝ) * 1.0986122885 + (c₂ : ℝ) * 1.6094379123) := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have h2a := Real.log_two_gt_d9; have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9; have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9; have h5b := Real.log_five_lt_d9
  constructor <;> gcongr

private theorem log_bounds_of_smoothFrac_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) {x : ℝ}
    (hle : ((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
      ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂) ≤ x) :
    ((a₁ : ℝ) * 0.6931471803 + (b₁ : ℝ) * 1.0986122885 + (c₁ : ℝ) * 1.6094379123 -
        ((a₂ : ℝ) * 0.6931471808 + (b₂ : ℝ) * 1.0986122888 + (c₂ : ℝ) * 1.6094379126)) +
      ((x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) -
        (x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) ^ 2 / 2 +
        (x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) ^ 3 / 3 -
        (x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) ^ 4 / 4) ≤ Real.log x ∧
      Real.log x ≤
        ((a₁ : ℝ) * 0.6931471808 + (b₁ : ℝ) * 1.0986122888 + (c₁ : ℝ) * 1.6094379126 -
          ((a₂ : ℝ) * 0.6931471803 + (b₂ : ℝ) * 1.0986122885 + (c₂ : ℝ) * 1.6094379123)) +
          ((x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
            ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) -
            (x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
              ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) ^ 2 / 2 +
            (x / (((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
              ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) - 1) ^ 3 / 3) := by
  have ⟨hs₁, hs₂⟩ := log_smoothFrac_bounds a₁ b₁ c₁ a₂ b₂ c₂
  exact ⟨by linarith only [hs₁, log_ge_of_smooth_mul_le (by positivity) hle],
    by linarith only [hs₂, log_le_of_smooth_mul_le (by positivity) hle]⟩

private theorem log_bounds_of_le_smoothFrac (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) {x : ℝ} (hx : 0 < x)
    (hle : x ≤ ((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
      ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) :
    ((a₁ : ℝ) * 0.6931471803 + (b₁ : ℝ) * 1.0986122885 + (c₁ : ℝ) * 1.6094379123 -
        ((a₂ : ℝ) * 0.6931471808 + (b₂ : ℝ) * 1.0986122888 + (c₂ : ℝ) * 1.6094379126)) -
      (((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) -
        ((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) ^ 2 / 2 +
        ((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
          ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) ^ 3 / 3) ≤ Real.log x ∧
      Real.log x ≤
        ((a₁ : ℝ) * 0.6931471808 + (b₁ : ℝ) * 1.0986122888 + (c₁ : ℝ) * 1.6094379126 -
          ((a₂ : ℝ) * 0.6931471803 + (b₂ : ℝ) * 1.0986122885 + (c₂ : ℝ) * 1.6094379123)) -
          (((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
            ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) -
            ((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
              ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) ^ 2 / 2 +
            ((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
              ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) ^ 3 / 3 -
            ((((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
              ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)) / x - 1) ^ 4 / 4) := by
  let r : ℝ := ((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁ * (5 : ℝ) ^ c₁) /
    ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂ * (5 : ℝ) ^ c₂)
  have hr : 0 < r := by positivity
  have h1 : Real.log x = Real.log r + Real.log (x / r) := by
    rw [← Real.log_mul hr.ne' (by positivity), mul_div_cancel₀ _ hr.ne']
  have hnb := (log_near_one_bounds (y := x / r) (by positivity)).2 ((div_le_one hr).mpr hle)
  rw [show 1 / (x / r) = r / x by field_simp [hx.ne', hr.ne']] at hnb
  have ⟨hs₁, hs₂⟩ := log_smoothFrac_bounds a₁ b₁ c₁ a₂ b₂ c₂
  exact ⟨by linarith only [hs₁, h1, hnb.1], by linarith only [hs₂, h1, hnb.2]⟩

private theorem log_two_pi_bounds :
    1.83787685 < Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) < 1.83787718 := by
  have hmul : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have ⟨hlo, _⟩ := log_bounds_of_smoothFrac_le 0 0 2 3 0 0 (x := 3.141592) (by norm_num)
  have ⟨_, hhi⟩ := log_bounds_of_smoothFrac_le 0 0 2 3 0 0 (x := 3.141593) (by norm_num)
  have hpi1 : Real.log 3.141592 < Real.log Real.pi := Real.log_lt_log (by norm_num) Real.pi_gt_d6
  have hpi2 : Real.log Real.pi < Real.log 3.141593 := Real.log_lt_log Real.pi_pos Real.pi_lt_d6
  norm_num at hlo hhi
  rw [hmul]
  exact ⟨by linarith only [hlo, hpi1, Real.log_two_gt_d9],
    by linarith only [hhi, hpi2, Real.log_two_lt_d9]⟩

private theorem contractionFactor_eq_of_stirling {n t₀ : ℕ} {L₁ L₂ : ℝ}
    (hn : 0 < n) (ht₀ : 2 ≤ t₀)
    (hL₁ : L₁ ≤ Real.log ((t₀ - 1 : ℕ) : ℝ)) (hL₂ : Real.log (t₀ : ℝ) ≤ L₂)
    (hprev : 1 ≤ (n : ℝ) * 2.7080502008 - ((t₀ - 1 : ℕ) : ℝ) + (1.7917594688 + L₁) / 2)
    (hnext : (n : ℝ) * 2.7080502014 + (1.8562979917 + L₂) / 2 + 1 / (12 * (t₀ : ℝ)) -
        (t₀ : ℝ) ≤ (t₀ : ℝ) / ((t₀ : ℝ) + 1)) :
    contractionFactor (n : ℝ) =
      (((t₀.factorial : ℝ) ^ (1 / (t₀ : ℝ))) * ((15 : ℝ) ^ ((n : ℝ) / (t₀ : ℝ)))) /
        (n : ℝ) := by
  have hlog15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h15_lo : 2.7080502008 < Real.log 15 := by
    rw [hlog15]; linarith only [Real.log_three_gt_d9, Real.log_five_gt_d9]
  have h15_hi : Real.log 15 < 2.7080502014 := by
    rw [hlog15]; linarith only [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have h2pi_lo : 1.7917594688 < Real.log (2 * Real.pi) := by
    have h1 : Real.log 6 < Real.log (2 * Real.pi) :=
      Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_three])
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h1, h6, Real.log_two_gt_d9, Real.log_three_gt_d9]
  have h2pi_hi : Real.log (2 * Real.pi) < 1.8562979917 := by
    have h1 : Real.log (2 * Real.pi) < Real.log (32 / 5 : ℝ) :=
      Real.log_lt_log (by positivity) (by linarith [Real.pi_lt_d4])
    have h32 : Real.log (32 / 5 : ℝ) = 5 * Real.log 2 - Real.log 5 := by
      rw [show (32 / 5 : ℝ) = 2 ^ 5 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    linarith only [h1, h32, Real.log_two_lt_d9, Real.log_five_gt_d9]
  refine contractionFactor_eq_of_opt hn (by omega) ?_ ?_
  · intro _
    let m : ℕ := t₀ - 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := by omega
      positivity
    have ht₀_eq : (t₀ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (show t₀ = m + 1 by omega)
    have hm_log : (m : ℝ) * (Real.log (t₀ : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
      calc (m : ℝ) * (Real.log (t₀ : ℝ) - Real.log (m : ℝ))
          = (m : ℝ) * Real.log ((t₀ : ℝ) / (m : ℝ)) := by
            rw [Real.log_div (by positivity) hm_pos.ne']
        _ ≤ (m : ℝ) * ((t₀ : ℝ) / (m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hm_pos.le
        _ = 1 := by rw [ht₀_eq]; field_simp [hm_pos.ne']; ring
    have hstir := Stirling.le_log_factorial_stirling (by omega : m ≠ 0)
    have hL₁' : L₁ ≤ Real.log (m : ℝ) := hL₁
    have hprev' : 1 ≤ (n : ℝ) * 2.7080502008 - (m : ℝ) + (1.7917594688 + L₁) / 2 := hprev
    have hcast : ((t₀ ^ m : ℕ) : ℝ) ≤ ((15 ^ n * m.factorial : ℕ) : ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity)]
      push_cast; rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hn15 : (n : ℝ) * 2.7080502008 ≤ (n : ℝ) * Real.log 15 :=
        mul_le_mul_of_nonneg_left h15_lo.le (by positivity)
      linarith only [hm_log, hstir, hL₁', hprev', h2pi_lo, hn15]
    exact_mod_cast hcast
  · have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by positivity
    have hstir_mul :
        Real.log (t₀.factorial : ℝ) ≤
          (t₀ : ℝ) * Real.log (t₀ : ℝ) - (t₀ : ℝ) +
            (Real.log (2 * Real.pi) + Real.log (t₀ : ℝ)) / 2 + 1 / (12 * (t₀ : ℝ)) := by
      have hd := (div_le_iff₀ ht₀_pos).mp (log_factorial_div_le (by omega))
      rw [Real.log_mul (by positivity) ht₀_pos.ne'] at hd
      have hring : ((Real.log (t₀ : ℝ) - 1) + (Real.log (2 * Real.pi) + Real.log (t₀ : ℝ)) /
            (2 * (t₀ : ℝ)) + 1 / (12 * (t₀ : ℝ) ^ 2)) * (t₀ : ℝ) =
          (t₀ : ℝ) * Real.log (t₀ : ℝ) - (t₀ : ℝ) +
            (Real.log (2 * Real.pi) + Real.log (t₀ : ℝ)) / 2 + 1 / (12 * (t₀ : ℝ)) := by
        field_simp [ht₀_pos.ne']
      linarith only [hd, hring]
    have hrhs_log :
        (t₀ : ℝ) / ((t₀ : ℝ) + 1) ≤ (t₀ : ℝ) * (Real.log ((t₀ : ℝ) + 1) - Real.log (t₀ : ℝ)) := by
      have hsub := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((t₀ : ℝ) + 1) / (t₀ : ℝ))
      rw [Real.log_div (by positivity) ht₀_pos.ne', inv_div] at hsub
      calc (t₀ : ℝ) / ((t₀ : ℝ) + 1) = (t₀ : ℝ) * (1 - (t₀ : ℝ) / ((t₀ : ℝ) + 1)) := by
            field_simp; ring
        _ ≤ (t₀ : ℝ) * (Real.log ((t₀ : ℝ) + 1) - Real.log (t₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub ht₀_pos.le
    have hcast : ((15 ^ n * t₀.factorial : ℕ) : ℝ) ≤ (((t₀ + 1) ^ t₀ : ℕ) : ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity)]
      push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hn15 : (n : ℝ) * Real.log 15 ≤ (n : ℝ) * 2.7080502014 :=
        mul_le_mul_of_nonneg_left h15_hi.le (by positivity)
      linarith only [hstir_mul, hrhs_log, hL₂, hnext, h2pi_hi, hn15]
    exact_mod_cast hcast

private theorem log_stirlingTerm_eq {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) (err : ℝ) :
    Real.log ((((t : ℝ) / Real.exp 1) * ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
        Real.exp err * ((15 : ℝ) ^ ((n : ℝ) / (t : ℝ)))) / (n : ℝ)) =
      Real.log (t : ℝ) - 1 + (Real.log (2 * Real.pi) + Real.log (t : ℝ)) / (2 * (t : ℝ)) +
        err + ((n : ℝ) / (t : ℝ)) * Real.log 15 - Real.log (n : ℝ) := by
  have hc_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rw [Real.log_div (by positivity) hc_pos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow (by positivity),
    Real.log_exp, Real.log_rpow (by norm_num), Real.log_mul (by positivity) ht_pos.ne']
  ring

private theorem contractionFactor_lt_of_stirling {n t : ℕ} {B lt_hi ln_lo lB_lo : ℝ}
    (hn : 0 < n) (ht : 1 ≤ t) (hB : 0 < B)
    (ht_hi : Real.log (t : ℝ) ≤ lt_hi) (hn_lo : ln_lo ≤ Real.log (n : ℝ))
    (hB_lo : lB_lo ≤ Real.log B)
    (hnum : lt_hi - 1 + (1.83787718 + lt_hi) / (2 * (t : ℝ)) + 1 / (12 * (t : ℝ) ^ 2) +
        ((n : ℝ) / (t : ℝ)) * 2.7080502014 - ln_lo < lB_lo) :
    contractionFactor (n : ℝ) < B := by
  let ub : ℝ := (((t : ℝ) / Real.exp 1) * ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
      Real.exp (1 / (12 * (t : ℝ) ^ 2)) * ((15 : ℝ) ^ ((n : ℝ) / (t : ℝ)))) / (n : ℝ)
  have hle : contractionFactor (n : ℝ) ≤ ub :=
    (contractionFactor_le_of_one_le (by positivity) ht).trans (by
      dsimp only [ub]; gcongr; exact factorial_rpow_inv_le ht)
  have h15 : Real.log 15 < 2.7080502014 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hmul15 : ((n : ℝ) / (t : ℝ)) * Real.log 15 ≤ ((n : ℝ) / (t : ℝ)) * 2.7080502014 :=
    mul_le_mul_of_nonneg_left h15.le (by positivity)
  have hdivt : (Real.log (2 * Real.pi) + Real.log (t : ℝ)) / (2 * (t : ℝ)) ≤
      (1.83787718 + lt_hi) / (2 * (t : ℝ)) :=
    div_le_div_of_nonneg_right (add_le_add log_two_pi_bounds.2.le ht_hi) (by positivity)
  have hlog : Real.log ub < Real.log B := by
    rw [log_stirlingTerm_eq hn ht]; linarith only [ht_hi, hn_lo, hB_lo, hmul15, hdivt, hnum]
  exact hle.trans_lt ((Real.log_lt_log_iff (by dsimp only [ub]; positivity) hB).mp hlog)

private theorem contractionFactor_gt_of_stirling {n t₀ : ℕ} {A lt_lo ln_hi lA_hi : ℝ}
    (hn : 0 < n) (ht₀ : 1 ≤ t₀) (hA : 0 < A)
    (hopt : contractionFactor (n : ℝ) =
      (((t₀.factorial : ℝ) ^ (1 / (t₀ : ℝ))) * ((15 : ℝ) ^ ((n : ℝ) / (t₀ : ℝ)))) / (n : ℝ))
    (ht_lo : lt_lo ≤ Real.log (t₀ : ℝ)) (hn_hi : Real.log (n : ℝ) ≤ ln_hi)
    (hA_hi : Real.log A ≤ lA_hi)
    (hnum : lA_hi < lt_lo - 1 + (1.83787685 + lt_lo) / (2 * (t₀ : ℝ)) +
        1 / ((t₀ : ℝ) * (12 * (t₀ : ℝ) + 1)) + ((n : ℝ) / (t₀ : ℝ)) * 2.7080502008 - ln_hi) :
    A < contractionFactor (n : ℝ) := by
  let lb : ℝ := (((t₀ : ℝ) / Real.exp 1) * ((2 * Real.pi * (t₀ : ℝ)) ^ (1 / (2 * (t₀ : ℝ)))) *
      Real.exp (1 / ((t₀ : ℝ) * (12 * (t₀ : ℝ) + 1))) *
      ((15 : ℝ) ^ ((n : ℝ) / (t₀ : ℝ)))) / (n : ℝ)
  have hle : lb ≤ contractionFactor (n : ℝ) := by
    rw [hopt]; dsimp only [lb]; gcongr; exact le_factorial_rpow_inv ht₀
  have h15 : 2.7080502008 < Real.log 15 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hmul15 : ((n : ℝ) / (t₀ : ℝ)) * 2.7080502008 ≤ ((n : ℝ) / (t₀ : ℝ)) * Real.log 15 :=
    mul_le_mul_of_nonneg_left h15.le (by positivity)
  have hdivt : (1.83787685 + lt_lo) / (2 * (t₀ : ℝ)) ≤
      (Real.log (2 * Real.pi) + Real.log (t₀ : ℝ)) / (2 * (t₀ : ℝ)) :=
    div_le_div_of_nonneg_right (add_le_add log_two_pi_bounds.1.le ht_lo) (by positivity)
  have hlog : Real.log A < Real.log lb := by
    rw [log_stirlingTerm_eq hn ht₀]; linarith only [ht_lo, hn_hi, hA_hi, hmul15, hdivt, hnum]
  exact ((Real.log_lt_log_iff hA (by dsimp only [lb]; positivity)).mp hlog).trans_le hle

/-- Exact minimizer for `c = 17` (Table 1): the infimum is attained at `t = 48`. -/
theorem contractionFactor_seventeen_eq :
    contractionFactor 17 =
      ((((48 : ℕ).factorial : ℝ) ^ (1 / (48 : ℝ))) * ((15 : ℝ) ^ ((17 : ℝ) / (48 : ℝ)))) /
        (17 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 0 2 1 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((48 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (48 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 4 1 0 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 17) (t₀ := 48)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(17) < 2.8766` obtained by evaluating at `t = 48`. -/
theorem contractionFactor_seventeen_lt_28766 : contractionFactor 17 < 2.8766 :=
  contractionFactor_lt_of_stirling (n := 17) (t := 48) (B := 2.8766) (by norm_num) (by norm_num)
    (by norm_num) ((Real.log_le_log (by norm_num) (by norm_num)).trans
      (log_smoothFrac_bounds 4 1 0 0 0 0).2)
    (log_bounds_of_le_smoothFrac 8 0 0 0 1 1 (x := 17) (by norm_num) (by norm_num)).1
    (log_bounds_of_le_smoothFrac 3 2 0 0 0 2 (x := 2.8766) (by norm_num) (by norm_num)).1
    (by norm_num)

/-- Four-decimal rounding verification at `c = 17` (Table 1): `|F(17) - 2.8766| < 0.00005`. -/
theorem contractionFactor_seventeen_abs_sub_lt : |contractionFactor 17 - 2.8766| < 0.00005 := by
  have hlow := contractionFactor_gt_of_stirling (n := 17) (t₀ := 48) (A := 2.87655)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_seventeen_eq)
    ((log_smoothFrac_bounds 4 1 0 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_le_smoothFrac 8 0 0 0 1 1 (x := 17) (by norm_num) (by norm_num)).2
    (log_bounds_of_le_smoothFrac 3 2 0 0 0 2 (x := 2.87655) (by norm_num) (by norm_num)).2
    (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith only [contractionFactor_seventeen_lt_28766],
    by linarith only [hlow]⟩

/-- Exact minimizer for `c = 20` (Table 1): the infimum is attained at `t = 57`. -/
theorem contractionFactor_twenty_eq :
    contractionFactor 20 =
      ((((57 : ℕ).factorial : ℝ) ^ (1 / (57 : ℝ))) * ((15 : ℝ) ^ ((20 : ℝ) / (57 : ℝ)))) /
        (20 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 1 3 0 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((57 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (57 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 2 1 1 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 20) (t₀ := 57)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(20) < 2.8552` obtained by evaluating at `t = 57`. -/
theorem contractionFactor_twenty_lt : contractionFactor 20 < 2.8552 :=
  contractionFactor_lt_of_stirling (n := 20) (t := 57) (B := 2.8552) (by norm_num) (by norm_num)
    (by norm_num) (log_bounds_of_smoothFrac_le 9 0 0 0 2 0 (x := 57) (by norm_num)).2
    ((log_smoothFrac_bounds 2 0 1 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_le_smoothFrac 1 0 5 0 7 0 (x := 2.8552) (by norm_num) (by norm_num)).1
    (by norm_num)

/-- Four-decimal rounding verification at `c = 20` (Table 1): `|F(20) - 2.8552| < 0.00005`. -/
theorem contractionFactor_twenty_abs_sub_lt : |contractionFactor 20 - 2.8552| < 0.00005 := by
  have hlow := contractionFactor_gt_of_stirling (n := 20) (t₀ := 57) (A := 2.85515)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_twenty_eq)
    (log_bounds_of_smoothFrac_le 9 0 0 0 2 0 (x := 57) (by norm_num)).1
    ((Real.log_le_log (by norm_num) (by norm_num)).trans (log_smoothFrac_bounds 2 0 1 0 0 0).2)
    (log_bounds_of_le_smoothFrac 1 0 5 0 7 0 (x := 2.85515) (by norm_num) (by norm_num)).2
    (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith only [contractionFactor_twenty_lt], by linarith only [hlow]⟩

/-- Exact minimizer for `c = 30` (Table 1): the infimum is attained at `t = 84`. -/
theorem contractionFactor_thirty_eq :
    contractionFactor 30 =
      ((((84 : ℕ).factorial : ℝ) ^ (1 / (84 : ℝ))) * ((15 : ℝ) ^ ((30 : ℝ) / (84 : ℝ)))) /
        (30 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 0 4 0 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((84 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (84 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 1 2 1 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 30) (t₀ := 84)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(30) < 2.8126` obtained by evaluating at `t = 84`. -/
theorem contractionFactor_thirty_lt : contractionFactor 30 < 2.8126 :=
  contractionFactor_lt_of_stirling (n := 30) (t := 84) (B := 2.8126) (by norm_num) (by norm_num)
    (by norm_num) (log_bounds_of_smoothFrac_le 0 4 0 0 0 0 (x := 84) (by norm_num)).2
    ((log_smoothFrac_bounds 1 1 1 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_smoothFrac_le 0 2 1 4 0 0 (x := 2.8126) (by norm_num)).1
    (by norm_num)

/-- Four-decimal rounding verification at `c = 30` (Table 1): `|F(30) - 2.8126| < 0.00005`. -/
theorem contractionFactor_thirty_abs_sub_lt : |contractionFactor 30 - 2.8126| < 0.00005 := by
  have hlow := contractionFactor_gt_of_stirling (n := 30) (t₀ := 84) (A := 2.81255)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_thirty_eq)
    (log_bounds_of_smoothFrac_le 0 4 0 0 0 0 (x := 84) (by norm_num)).1
    ((Real.log_le_log (by norm_num) (by norm_num)).trans (log_smoothFrac_bounds 1 1 1 0 0 0).2)
    (log_bounds_of_smoothFrac_le 0 2 1 4 0 0 (x := 2.81255) (by norm_num)).2
    (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith only [contractionFactor_thirty_lt], by linarith only [hlow]⟩

/-- Exact minimizer for `c = 50` (Table 1): the infimum is attained at `t = 138`. -/
theorem contractionFactor_fifty_eq :
    contractionFactor 50 =
      ((((138 : ℕ).factorial : ℝ) ^ (1 / (138 : ℝ))) * ((15 : ℝ) ^ ((50 : ℝ) / (138 : ℝ)))) /
        (50 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 0 3 1 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((138 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (138 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 4 2 0 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 50) (t₀ := 138)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(50) < 2.7758` obtained by evaluating at `t = 138`. -/
theorem contractionFactor_fifty_lt : contractionFactor 50 < 2.7758 :=
  contractionFactor_lt_of_stirling (n := 50) (t := 138) (B := 2.7758) (by norm_num) (by norm_num)
    (by norm_num) (log_bounds_of_smoothFrac_le 0 3 1 0 0 0 (x := 138) (by norm_num)).2
    ((log_smoothFrac_bounds 1 0 2 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_le_smoothFrac 0 0 2 0 2 0 (x := 2.7758) (by norm_num) (by norm_num)).1
    (by norm_num)

/-- Four-decimal rounding verification at `c = 50` (Table 1): `|F(50) - 2.7758| < 0.00005`. -/
theorem contractionFactor_fifty_abs_sub_lt : |contractionFactor 50 - 2.7758| < 0.00005 := by
  have hlow := contractionFactor_gt_of_stirling (n := 50) (t₀ := 138) (A := 2.77575)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_fifty_eq)
    (log_bounds_of_smoothFrac_le 0 3 1 0 0 0 (x := 138) (by norm_num)).1
    ((Real.log_le_log (by norm_num) (by norm_num)).trans (log_smoothFrac_bounds 1 0 2 0 0 0).2)
    (log_bounds_of_le_smoothFrac 0 0 2 0 2 0 (x := 2.77575) (by norm_num) (by norm_num)).2
    (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith only [contractionFactor_fifty_lt], by linarith only [hlow]⟩

/-- Exact minimizer for `c = 100` (Table 1): the infimum is attained at `t = 274`. -/
theorem contractionFactor_hundred_eq :
    contractionFactor 100 =
      ((((274 : ℕ).factorial : ℝ) ^ (1 / (274 : ℝ))) * ((15 : ℝ) ^ ((100 : ℝ) / (274 : ℝ)))) /
        (100 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 1 3 1 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((274 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (274 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 5 2 0 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 100) (t₀ := 274)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(100) < 2.74532` obtained by evaluating at `t = 274`. -/
theorem contractionFactor_hundred_lt : contractionFactor 100 < 2.74532 :=
  contractionFactor_lt_of_stirling (n := 100) (t := 274) (B := 2.74532) (by norm_num) (by norm_num)
    (by norm_num) (log_bounds_of_smoothFrac_le 1 3 1 0 0 0 (x := 274) (by norm_num)).2
    ((log_smoothFrac_bounds 2 0 2 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_smoothFrac_le 4 0 3 0 6 0 (x := 2.74532) (by norm_num)).1
    (by norm_num)

/-- Tight two-sided numerical bounds at `c = 100` (Table 1): `2.7453 < F(100) < 2.74532`. -/
theorem contractionFactor_hundred_bounds :
    2.7453 < contractionFactor 100 ∧ contractionFactor 100 < 2.74532 := by
  refine ⟨?_, contractionFactor_hundred_lt⟩
  exact contractionFactor_gt_of_stirling (n := 100) (t₀ := 274) (A := 2.7453)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_hundred_eq)
    (log_bounds_of_smoothFrac_le 1 3 1 0 0 0 (x := 274) (by norm_num)).1
    ((Real.log_le_log (by norm_num) (by norm_num)).trans (log_smoothFrac_bounds 2 0 2 0 0 0).2)
    (log_bounds_of_smoothFrac_le 4 0 3 0 6 0 (x := 2.7453) (by norm_num)).2
    (by norm_num)

/-- Four-decimal rounding verification at `c = 100` (Table 1): `|F(100) - 2.7453| < 0.00005`. -/
theorem contractionFactor_hundred_abs_sub_lt : |contractionFactor 100 - 2.7453| < 0.00005 := by
  have ⟨hlow, hhigh⟩ := contractionFactor_hundred_bounds
  exact abs_sub_lt_iff.mpr ⟨by linarith only [hhigh], by linarith only [hlow]⟩

/-- Exact minimizer for `c = 200` (Table 1): the infimum is attained at `t = 545`. -/
theorem contractionFactor_two_hundred_eq :
    contractionFactor 200 =
      ((((545 : ℕ).factorial : ℝ) ^ (1 / (545 : ℝ))) * ((15 : ℝ) ^ ((200 : ℝ) / (545 : ℝ)))) /
        (200 : ℝ) := by
  have hL₁ := (log_smoothFrac_bounds 2 3 1 0 0 0).1.trans
    (Real.log_le_log (by positivity) (by norm_num : _ ≤ ((545 - 1 : ℕ) : ℝ)))
  have hL₂ := (Real.log_le_log (by norm_num) (by norm_num : (545 : ℝ) ≤ _)).trans
    (log_smoothFrac_bounds 6 2 0 0 0 0).2
  simpa only [Nat.cast_ofNat] using contractionFactor_eq_of_stirling (n := 200) (t₀ := 545)
    (by norm_num) (by norm_num) hL₁ hL₂ (by norm_num) (by norm_num)

/-- Sharp numerical upper bound `F(200) < 2.7284` obtained by evaluating at `t = 545`. -/
theorem contractionFactor_two_hundred_lt : contractionFactor 200 < 2.7284 :=
  contractionFactor_lt_of_stirling (n := 200) (t := 545) (B := 2.7284) (by norm_num) (by norm_num)
    (by norm_num) (log_bounds_of_smoothFrac_le 2 3 1 0 0 0 (x := 545) (by norm_num)).2
    ((log_smoothFrac_bounds 3 0 2 0 0 0).1.trans (Real.log_le_log (by positivity) (by norm_num)))
    (log_bounds_of_le_smoothFrac 10 0 0 0 1 3 (x := 2.7284) (by norm_num) (by norm_num)).1
    (by norm_num)

/-- Four-decimal rounding verification at `c = 200` (Table 1): `|F(200) - 2.7284| < 0.00005`. -/
theorem contractionFactor_two_hundred_abs_sub_lt :
    |contractionFactor 200 - 2.7284| < 0.00005 := by
  have hlow := contractionFactor_gt_of_stirling (n := 200) (t₀ := 545) (A := 2.72835)
    (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using contractionFactor_two_hundred_eq)
    (log_bounds_of_smoothFrac_le 2 3 1 0 0 0 (x := 545) (by norm_num)).1
    ((Real.log_le_log (by norm_num) (by norm_num)).trans (log_smoothFrac_bounds 3 0 2 0 0 0).2)
    (log_bounds_of_le_smoothFrac 10 0 0 0 1 3 (x := 2.72835) (by norm_num) (by norm_num)).2
    (by norm_num)
  exact abs_sub_lt_iff.mpr ⟨by linarith only [contractionFactor_two_hundred_lt],
    by linarith only [hlow]⟩

/-- Bundled exact-minimizer and 4-decimal rounding verification for all six rows of Table 1. -/
theorem contractionFactor_table_values :
    |contractionFactor 17 - 2.8766| < 0.00005 ∧
      |contractionFactor 20 - 2.8552| < 0.00005 ∧
      |contractionFactor 30 - 2.8126| < 0.00005 ∧
      |contractionFactor 50 - 2.7758| < 0.00005 ∧
      |contractionFactor 100 - 2.7453| < 0.00005 ∧
      |contractionFactor 200 - 2.7284| < 0.00005 :=
  ⟨contractionFactor_seventeen_abs_sub_lt, contractionFactor_twenty_abs_sub_lt,
    contractionFactor_thirty_abs_sub_lt, contractionFactor_fifty_abs_sub_lt,
    contractionFactor_hundred_abs_sub_lt, contractionFactor_two_hundred_abs_sub_lt⟩

end Papers.arxiv_2602_17401
