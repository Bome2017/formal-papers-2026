module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longcheng Li, Qian Li, Xingjian Li, Qipeng
   Liu, "Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM",
   arXiv:2608.03824, https://arxiv.org/abs/2608.03824. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Markov Inequality on the Boolean Cube (`lem:discrete-markov`)

Formalizes Lemma 2.3 (`lem:discrete-markov`, cited from Kothari et al. 2026 / Nisan–Szegedy 1994)
of "Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM" (`arXiv:2608.03824`).

## Main results

* `Papers.arxiv_2608_03824.discrete_markov_sq_bound`: if `r : (Fin b → Bool) → ℝ` satisfies
  `|r x| ≤ 1` everywhere, `|r 0^b| = 1`, and `r x * r 0^b ≤ 0` on all weight-`1` inputs, then
  `b ≤ 2 * (totalDegree r) ^ 2`.
* `Papers.arxiv_2608_03824.discrete_markov_sqrt_bound`: the equivalent square-root form
  `√(b / 2) ≤ totalDegree r`.
-/

public section

namespace Papers.arxiv_2608_03824

open Finset Polynomial Cslib.BitString

/-! ### Elementary cosine bounds on `[0, ∞)` -/

/-- If `f 0 = 0` and `f` has nonnegative derivative `f'` on `[0, ∞)`, then `0 ≤ f t` for all
`t ≥ 0`. -/
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' s) s)
    (hf' : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s (interior_subset hs)).deriv]
        exact hf' s (interior_subset hs))
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  linarith

private theorem one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2))
    (f' := fun s ↦ s - Real.sin s) (by simp) (fun s _ ↦ by
      have h1 := Real.hasDerivAt_cos s
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2) using 1
        ring
      convert h1.sub h2 using 1
      ring)
    (fun s hs ↦ by linarith [Real.sin_le hs]) ht
  linarith

private theorem sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.sin s - (s - s ^ 3 / 6))
    (f' := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)) (by simp) (fun s _ ↦ by
      have h1 := Real.hasDerivAt_sin s
      have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        convert (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6) using 1
        norm_num
        ring
      exact h1.sub h2)
    (fun s hs ↦ by linarith [one_sub_sq_div_two_le_cos hs]) ht
  linarith

private theorem cos_le_one_sub_sq_div_two_add_pow_four {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
    (f' := fun s ↦ Real.sin s - (s - s ^ 3 / 6)) (by simp) (fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
        have h2 := (hasDerivAt_pow 2 s).div_const 2
        have h4 := (hasDerivAt_pow 4 s).div_const 24
        convert ((hasDerivAt_const s (1 : ℝ)).sub h2).add h4 using 1
        ring
      convert h1.sub (Real.hasDerivAt_cos s) using 1
      ring)
    (fun s hs ↦ by linarith [sub_cube_div_six_le_sin hs]) ht
  linarith

/-! ### Second-order Rolle bound and interior maximum bound -/

private theorem poly_continuous (f : ℝ[X]) : Continuous (fun t ↦ f.eval t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (f.hasDerivAt t).continuousAt

/-- If `f` is a real polynomial with `f'(a) = 0` and `|f''| ≤ K` on `[-1, 1]`, then for any
`a, y ∈ [-1, 1]`, `|f(y) - f(a)| ≤ (K / 2) (y - a)^2`. -/
private theorem abs_eval_sub_le_half_mul_sq {f : ℝ[X]} {a y K : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hfa : (derivative f).eval a = 0)
    (hK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(derivative (derivative f)).eval t| ≤ K) :
    |f.eval y - f.eval a| ≤ K / 2 * (y - a) ^ 2 := by
  by_cases hya : y = a
  · simp [hya]
  have hsqpos : 0 < (y - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hya)
  let c : ℝ := (f.eval y - f.eval a) / (y - a) ^ 2
  let g : ℝ → ℝ := fun t ↦ f.eval t - f.eval a - c * (t - a) ^ 2
  let g' : ℝ → ℝ := fun t ↦ (derivative f).eval t - 2 * c * (t - a)
  let g'' : ℝ → ℝ := fun t ↦ (derivative (derivative f)).eval t - 2 * c
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 := f.hasDerivAt t
    have h2 : HasDerivAt (fun u : ℝ ↦ c * (u - a) ^ 2) (2 * c * (t - a)) t := by
      have hu : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
      have hp := (hu.pow 2).const_mul c
      convert hp using 1
      ring
    exact (h1.sub_const (f.eval a)).sub h2
  have hg'_deriv : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := (derivative f).hasDerivAt t
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * c * (u - a)) (2 * c) t := by
      have hu : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
      convert hu.const_mul (2 * c) using 1
      ring
    exact h1.sub h2
  have hga : g a = 0 := by simp [g]
  have hgy : g y = 0 := by
    simp only [g, c]
    rw [div_mul_cancel₀ _ hsqpos.ne']
    ring
  have hg'a : g' a = 0 := by simp [g', hfa]
  have hex2 : ∃ ξ ∈ Set.Icc (-1 : ℝ) 1, g'' ξ = 0 := by
    rcases lt_or_gt_of_ne hya with hlt | hgt
    · obtain ⟨ξ₁, hξ₁, hdg₁⟩ := exists_hasDerivAt_eq_zero hlt
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (hgy.trans hga.symm)
        (fun t _ ↦ hg_deriv t)
      obtain ⟨ξ₂, hξ₂, hdg₂⟩ := exists_hasDerivAt_eq_zero hξ₁.2
        (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) (hdg₁.trans hg'a.symm)
        (fun t _ ↦ hg'_deriv t)
      exact ⟨ξ₂, ⟨hy.1.trans (hξ₁.1.trans hξ₂.1).le, hξ₂.2.le.trans ha.2⟩, hdg₂⟩
    · obtain ⟨ξ₁, hξ₁, hdg₁⟩ := exists_hasDerivAt_eq_zero hgt
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (hga.trans hgy.symm)
        (fun t _ ↦ hg_deriv t)
      obtain ⟨ξ₂, hξ₂, hdg₂⟩ := exists_hasDerivAt_eq_zero hξ₁.1
        (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) (hg'a.trans hdg₁.symm)
        (fun t _ ↦ hg'_deriv t)
      exact ⟨ξ₂, ⟨ha.1.trans hξ₂.1.le, (hξ₂.2.trans hξ₁.2).le.trans hy.2⟩, hdg₂⟩
  obtain ⟨ξ, hξ, hξ0⟩ := hex2
  have hc_eq : 2 * c = (derivative (derivative f)).eval ξ := by linarith [hξ0]
  have hc_abs : |c| ≤ K / 2 := by
    have h1 : 2 * |c| ≤ K := by
      have h2 : |2 * c| = 2 * |c| := by rw [abs_mul, abs_of_pos two_pos]
      rw [← h2, hc_eq]
      exact hK ξ hξ
    linarith
  have heq : f.eval y - f.eval a = c * (y - a) ^ 2 := by
    simp only [c]
    rw [div_mul_cancel₀ _ hsqpos.ne']
  rw [heq, abs_mul, abs_of_pos hsqpos]
  exact mul_le_mul_of_nonneg_right hc_abs hsqpos.le

/-- If `p : ℝ[X]` has degree at most `d ≥ 2`, `2 * d ^ 2 < b`, and `|p(1 - 2k/b)| ≤ 1` for all
`k ≤ b`, then `|p(x)| < 8 / 7` for all `x ∈ [-1, 1]`. -/
private theorem abs_eval_lt_eight_sevenths {d b : ℕ} (hd : 2 ≤ d) (hb : 2 * d ^ 2 < b)
    {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hgrid : ∀ k : ℕ, k ≤ b → |p.eval (1 - 2 * (k : ℝ) / b)| ≤ 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| < 8 / 7 := by
  have hbpos : (0 : ℝ) < b := by
    have : 0 < b := by nlinarith
    exact_mod_cast this
  obtain ⟨xStar, hxStar, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      (continuous_abs.comp (poly_continuous p)).continuousOn
  set M := |p.eval xStar|
  have hMle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M := hmax
  suffices hMlt : M < 8 / 7 by
    intro x hx
    exact (hMle x hx).trans_lt hMlt
  by_cases hM0 : M = 0
  · linarith
  have hMpos : 0 < M := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hM0)
  by_cases hend : xStar = -1 ∨ xStar = 1
  · rcases hend with rfl | rfl
    · have h1 := hgrid b le_rfl
      have heq : (1 : ℝ) - 2 * (b : ℝ) / b = -1 := by field_simp [hbpos.ne']; ring
      rw [heq] at h1
      linarith
    · have h1 := hgrid 0 (Nat.zero_le _)
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero] at h1
      linarith
  have hxoo : xStar ∈ Set.Ioo (-1 : ℝ) 1 := by
    push Not at hend
    exact ⟨lt_of_le_of_ne hxStar.1 (Ne.symm hend.1), lt_of_le_of_ne hxStar.2 hend.2⟩
  have hderiv0 : (derivative p).eval xStar = 0 := by
    have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds xStar := Icc_mem_nhds hxoo.1 hxoo.2
    rcases le_or_gt 0 (p.eval xStar) with hge | hlt
    · have hloc : IsLocalMax (fun t ↦ p.eval t) xStar := by
        filter_upwards [hnhds] with t ht
        calc
          p.eval t ≤ |p.eval t| := le_abs_self _
          _ ≤ M := hMle t ht
          _ = p.eval xStar := abs_of_nonneg hge
      have h0 := hloc.deriv_eq_zero
      rwa [Polynomial.deriv] at h0
    · have hloc : IsLocalMin (fun t ↦ p.eval t) xStar := by
        filter_upwards [hnhds] with t ht
        have habs : |p.eval t| ≤ -p.eval xStar := by
          simpa only [M, abs_of_neg hlt] using hMle t ht
        linarith [(abs_le.mp habs).1]
      have h0 := hloc.deriv_eq_zero
      rwa [Polynomial.deriv] at h0
  -- Choose the nearest grid point `x_k = 1 - 2k/b`
  let k : ℕ := ⌊(b : ℝ) * (1 - xStar) / 2 + 1 / 2⌋₊
  have hk_nonneg : 0 ≤ (b : ℝ) * (1 - xStar) / 2 + 1 / 2 := by
    have : 0 ≤ 1 - xStar := by linarith [hxStar.2]
    positivity
  have hk_le_real : (k : ℝ) ≤ (b : ℝ) * (1 - xStar) / 2 + 1 / 2 := Nat.floor_le hk_nonneg
  have hk_gt_real : (b : ℝ) * (1 - xStar) / 2 + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkb : k ≤ b := by
    have h1 : (k : ℝ) < (b : ℝ) + 1 := by
      have : (b : ℝ) * (1 - xStar) / 2 ≤ b := by nlinarith [hxStar.1]
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h1)
  let xk : ℝ := 1 - 2 * (k : ℝ) / b
  have hxk_mem : xk ∈ Set.Icc (-1 : ℝ) 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkbR : (k : ℝ) ≤ b := by exact_mod_cast hkb
    constructor
    · simp only [xk]
      have : 2 * (k : ℝ) / b ≤ 2 := by
        rw [div_le_iff₀ hbpos]
        linarith
      linarith
    · simp only [xk]
      have : 0 ≤ 2 * (k : ℝ) / b := by positivity
      linarith
  have hxk_dist : |xk - xStar| ≤ 1 / (b : ℝ) := by
    rw [abs_le]
    have hdiff : xk - xStar = ((b : ℝ) * (1 - xStar) - 2 * (k : ℝ)) / b := by
      simp only [xk]
      field_simp [hbpos.ne']
      ring
    rw [hdiff, ← neg_div, div_le_div_iff_of_pos_right hbpos, div_le_div_iff_of_pos_right hbpos]
    constructor <;> linarith
  -- Apply Markov's inequality twice on `[-1, 1]`
  have hdp_deg : (derivative p).natDegree ≤ d - 1 := by
    have h1 := Polynomial.natDegree_derivative_le p
    by_cases hp0 : p.natDegree = 0
    · have : (derivative p).natDegree = 0 := by
        rw [Polynomial.derivative_of_natDegree_zero hp0, Polynomial.natDegree_zero]
      omega
    · have hlt := Polynomial.natDegree_derivative_lt hp0
      omega
  have hdp_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(derivative p).eval t| ≤ (d : ℝ) ^ 2 * M :=
    fun t ht ↦ Polynomial.abs_eval_derivative_le_sq_mul hp hMle ht
  have hddp_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(derivative (derivative p)).eval t| ≤ ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) :=
    fun t ht ↦ Polynomial.abs_eval_derivative_le_sq_mul hdp_deg hdp_bound ht
  have hrolle := abs_eval_sub_le_half_mul_sq hxStar hxk_mem hderiv0 hddp_bound
  have hMsub : M - 1 ≤ |p.eval xk - p.eval xStar| := by
    have h1 : M - |p.eval xk| ≤ |p.eval xStar - p.eval xk| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    linarith [hgrid k hkb]
  have hsq_dist : (xk - xStar) ^ 2 ≤ (1 / (b : ℝ)) ^ 2 := by
    rw [← sq_abs (xk - xStar)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxk_dist 2
  have hcoeff_nonneg : 0 ≤ ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / 2 := by positivity
  have hMbound : M - 1 ≤ ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / (2 * (b : ℝ) ^ 2) := by
    calc
      M - 1 ≤ |p.eval xk - p.eval xStar| := hMsub
      _ ≤ ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / 2 * (xk - xStar) ^ 2 := hrolle
      _ ≤ ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / 2 * (1 / (b : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_dist hcoeff_nonneg
      _ = ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / (2 * (b : ℝ) ^ 2) := by ring
  have hd_sub : ((d - 1 : ℕ) : ℝ) < d := by exact_mod_cast (by omega : d - 1 < d)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnum_lt : ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) < (d : ℝ) ^ 4 * M := by
    have hsq : ((d - 1 : ℕ) : ℝ) ^ 2 < (d : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (d - 1)]
    have hdm : 0 < (d : ℝ) ^ 2 * M := by positivity
    nlinarith
  have hb_real : 2 * (d : ℝ) ^ 2 < (b : ℝ) := by exact_mod_cast hb
  have hden_gt : 8 * (d : ℝ) ^ 4 < 2 * (b : ℝ) ^ 2 := by nlinarith
  have hfrac_lt : ((d - 1 : ℕ) : ℝ) ^ 2 * ((d : ℝ) ^ 2 * M) / (2 * (b : ℝ) ^ 2) < M / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ### Alternating-sign root counting -/

/-- A real polynomial of degree at most `d` cannot strictly alternate signs at `d + 2` strictly
increasing points. -/
private theorem not_strict_alternating_signs {d : ℕ} {h : ℝ[X]} (hdeg : h.natDegree ≤ d)
    {pts : Fin (d + 2) → ℝ} (hmono : StrictMono pts)
    (halt : ∀ j : Fin (d + 1), h.eval (pts j.castSucc) * h.eval (pts j.succ) < 0) :
    False := by
  have hne : h ≠ 0 := by
    intro h0
    have := halt ⟨0, by omega⟩
    simp [h0] at this
  have hroot : ∀ j : Fin (d + 1), ∃ r ∈ Set.Ioo (pts j.castSucc) (pts j.succ), h.IsRoot r := by
    intro j
    have hlt : pts j.castSucc < pts j.succ := hmono (Fin.castSucc_lt_succ)
    have hmul := halt j
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hmul.ne) with hneg | hpos
    · have hpos2 : 0 < h.eval (pts j.succ) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (h.eval (pts j.castSucc)) (h.eval (pts j.succ)) :=
        ⟨hneg, hpos2⟩
      obtain ⟨r, hr, hre⟩ :=
        intermediate_value_Ioo hlt.le (poly_continuous h).continuousOn h0mem
      exact ⟨r, hr, hre⟩
    · have hneg2 : h.eval (pts j.succ) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (h.eval (pts j.succ)) (h.eval (pts j.castSucc)) :=
        ⟨hneg2, hpos⟩
      obtain ⟨r, hr, hre⟩ :=
        intermediate_value_Ioo' hlt.le (poly_continuous h).continuousOn h0mem
      exact ⟨r, hr, hre⟩
  let rootsFn : Fin (d + 1) → ℝ := fun j ↦ (hroot j).choose
  have hroots_mem (j : Fin (d + 1)) :
      rootsFn j ∈ Set.Ioo (pts j.castSucc) (pts j.succ) ∧ h.IsRoot (rootsFn j) :=
    (hroot j).choose_spec
  have hroots_lt {a b : Fin (d + 1)} (hab : a < b) : rootsFn a < rootsFn b := by
    have h1 : rootsFn a < pts a.succ := (hroots_mem a).1.2
    have h2 : pts a.succ ≤ pts b.castSucc := hmono.monotone (by
      change (a.val + 1 : ℕ) ≤ b.val
      exact Nat.succ_le_of_lt hab)
    have h3 : pts b.castSucc < rootsFn b := (hroots_mem b).1.1
    linarith
  have hroots_inj : Function.Injective rootsFn := by
    intro i j hij
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hlt
    · exact (hroots_lt hlt).ne hij
    · exact (hroots_lt hlt).ne hij.symm
  have hsub : Finset.univ.image rootsFn ⊆ h.roots.toFinset := by
    intro r hr
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots_mem j).2)
  have hcard : d + 1 ≤ h.natDegree := by
    calc
      d + 1 = (Finset.univ.image rootsFn).card := by
        rw [Finset.card_image_of_injective _ hroots_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ h.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ h.roots.card := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := Polynomial.card_roots' h
  omega

/-! ### Chebyshev comparison estimate for `d ≥ 2`, `b > 2 d^2` -/

/-- For `d ≥ 2` and `b > 2 d^2`, the affine map sending `-1 ↦ -1` and `1 - 2/b ↦ cos(π/(2d))`
maps `1` strictly inside `(-1, 1)` with `T_d(φ(1)) < 0.845`. -/
private theorem chebyshev_eval_affine_lt {d b : ℕ} (hd2 : 2 ≤ d) (hgt : 2 * d ^ 2 < b) :
    let z₀ : ℝ := Real.cos (Real.pi / (2 * d))
    let slope : ℝ := (z₀ + 1) / (2 - 2 / (b : ℝ))
    let y₁ : ℝ := slope * 2 - 1
    z₀ < y₁ ∧ y₁ < 1 ∧ (Chebyshev.T ℝ d).eval y₁ < (0.845 : ℝ) := by
  intro z₀ slope y₁
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by nlinarith : 0 < b)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hb_real : 2 * (d : ℝ) ^ 2 < b := by exact_mod_cast hgt
  let θ₀ : ℝ := Real.pi / (2 * d)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_le : θ₀ ≤ Real.pi / 4 := by
    simp only [θ₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hz₀_pos : 0 < z₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hden_lt : 1 - 1 / (b : ℝ) < 1 := by
    have : 0 < 1 / (b : ℝ) := by positivity
    linarith
  have hden_pos : 0 < 1 - 1 / (b : ℝ) := by
    have : 1 / (b : ℝ) < 1 := by
      rw [div_lt_one hbpos]
      nlinarith
    linarith
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h1_sub_z₀ : (1.16 : ℝ) / (d : ℝ) ^ 2 < 1 - z₀ := by
    have hcos := cos_le_one_sub_sq_div_two_add_pow_four hθ₀_pos.le
    have h1 : (3.14 : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) < θ₀ ^ 2 / 2 := by
      have hsq : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
      calc
        (3.14 : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) < Real.pi ^ 2 / (8 * (d : ℝ) ^ 2) :=
          div_lt_div_of_pos_right hsq (by positivity)
        _ = θ₀ ^ 2 / 2 := by simp only [θ₀]; ring
    have h2 : θ₀ ^ 4 / 24 < (3.15 : ℝ) ^ 4 / (1536 * (d : ℝ) ^ 2) := by
      have hpi4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := by
        have hsq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
        nlinarith [sq_nonneg Real.pi]
      have hd4 : 4 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
        calc
          4 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          _ = (d : ℝ) ^ 4 := by ring
      calc
        θ₀ ^ 4 / 24 = Real.pi ^ 4 / (384 * (d : ℝ) ^ 4) := by simp only [θ₀]; ring
        _ < (3.15 : ℝ) ^ 4 / (384 * (d : ℝ) ^ 4) :=
          div_lt_div_of_pos_right hpi4 (by positivity)
        _ ≤ (3.15 : ℝ) ^ 4 / (1536 * (d : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hnum : (1.16 : ℝ) / (d : ℝ) ^ 2 ≤
        (3.14 : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) - (3.15 : ℝ) ^ 4 / (1536 * (d : ℝ) ^ 2) := by
      have hconst : (1.16 : ℝ) ≤ (3.14 : ℝ) ^ 2 / 8 - (3.15 : ℝ) ^ 4 / 1536 := by norm_num
      calc
        (1.16 : ℝ) / (d : ℝ) ^ 2 ≤
            ((3.14 : ℝ) ^ 2 / 8 - (3.15 : ℝ) ^ 4 / 1536) / (d : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hconst (by positivity)
        _ = (3.14 : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) - (3.15 : ℝ) ^ 4 / (1536 * (d : ℝ) ^ 2) := by
          ring
    linarith
  have hy1_eq : y₁ = (z₀ + 1) / (1 - 1 / (b : ℝ)) - 1 := by
    simp only [y₁, slope]
    have h2 : 2 - 2 / (b : ℝ) = 2 * (1 - 1 / (b : ℝ)) := by ring
    rw [h2, mul_comm, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  have h1_sub_y1 : (0.16 : ℝ) / (d : ℝ) ^ 2 < 1 - y₁ := by
    have hdiff : 1 - y₁ = ((1 - z₀) - 2 / (b : ℝ)) / (1 - 1 / (b : ℝ)) := by
      rw [hy1_eq, eq_div_iff hden_pos.ne']
      calc
        (1 - ((z₀ + 1) / (1 - 1 / (b : ℝ)) - 1)) * (1 - 1 / (b : ℝ)) =
            2 * (1 - 1 / (b : ℝ)) - (z₀ + 1) / (1 - 1 / (b : ℝ)) * (1 - 1 / (b : ℝ)) := by ring
        _ = 2 * (1 - 1 / (b : ℝ)) - (z₀ + 1) := by rw [div_mul_cancel₀ _ hden_pos.ne']
        _ = (1 - z₀) - 2 / (b : ℝ) := by ring
    have h2b_lt : 2 / (b : ℝ) < 1 / (d : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ hbpos (by positivity)]
      linarith
    have hnum_gt : (0.16 : ℝ) / (d : ℝ) ^ 2 < (1 - z₀) - 2 / (b : ℝ) := by
      have : (0.16 : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 = (1.16 : ℝ) / (d : ℝ) ^ 2 := by ring
      linarith
    rw [hdiff, lt_div_iff₀ hden_pos]
    have hpos_lhs : 0 < (0.16 : ℝ) / (d : ℝ) ^ 2 := by positivity
    nlinarith
  have hy1_lt1 : y₁ < 1 := by
    have : 0 < (0.16 : ℝ) / (d : ℝ) ^ 2 := by positivity
    linarith
  have hy1_gt_z₀ : z₀ < y₁ := by
    rw [hy1_eq]
    have : z₀ + 1 < (z₀ + 1) / (1 - 1 / (b : ℝ)) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    linarith
  let α : ℝ := Real.arccos y₁
  have hy1_Icc : y₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hy1_lt1.le⟩
  have hcos_α : Real.cos α = y₁ := Real.cos_arccos hy1_Icc.1 hy1_Icc.2
  have hα_pos : 0 < α := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos hy1_Icc.1 hy1_lt1 le_rfl
  have hα_lt : α < θ₀ := by
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩
    rw [← Real.arccos_cos hθ₀_mem.1 hθ₀_mem.2]
    exact Real.arccos_lt_arccos (by linarith) hy1_gt_z₀ hy1_lt1.le
  have hdα_pos : 0 < (d : ℝ) * α := by positivity
  have hdα_lt : (d : ℝ) * α < Real.pi / 2 := by
    have h1 : (d : ℝ) * α < (d : ℝ) * θ₀ := mul_lt_mul_of_pos_left hα_lt hd_pos
    have h2 : (d : ℝ) * θ₀ = Real.pi / 2 := by
      simp only [θ₀]
      field_simp [hd_pos.ne']
    linarith
  have hdα_sq_gt : (0.32 : ℝ) < ((d : ℝ) * α) ^ 2 := by
    have h1 : 1 - Real.cos α ≤ α ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos hα_pos.le]
    rw [hcos_α] at h1
    have h2 : (0.32 : ℝ) / (d : ℝ) ^ 2 < α ^ 2 := by
      have : (0.32 : ℝ) / (d : ℝ) ^ 2 = 2 * ((0.16 : ℝ) / (d : ℝ) ^ 2) := by ring
      linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    have heq : α ^ 2 * (d : ℝ) ^ 2 = ((d : ℝ) * α) ^ 2 := by ring
    linarith
  have hdα_sq_lt : ((d : ℝ) * α) ^ 2 < (2.5 : ℝ) := by
    have h1 : (d : ℝ) * α < (1.575 : ℝ) := by linarith
    nlinarith
  refine ⟨hy1_gt_z₀, hy1_lt1, ?_⟩
  rw [← hcos_α, Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  have hcos := cos_le_one_sub_sq_div_two_add_pow_four hdα_pos.le
  set u := ((d : ℝ) * α) ^ 2
  have hu4 : ((d : ℝ) * α) ^ 4 = u ^ 2 := by simp only [u]; ring
  rw [hu4] at hcos
  have hpoly : 1 - u / 2 + u ^ 2 / 24 < (0.845 : ℝ) := by
    have hfactor : (u - 0.32) * (12 - (u + 0.32)) > 0 := by nlinarith
    nlinarith
  linarith

/-! ### Univariate discrete Markov bound -/

/-- Univariate form of the discrete Markov lemma: if a polynomial `q` of degree at most `d` has
`|q(k)| ≤ 1` for all `k = 0, …, b`, `q(0) = 1`, and `q(1) ≤ 0` (when `1 ≤ b`), then `b ≤ 2 d^2`. -/
private theorem univariate_discrete_markov {d b : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hgrid : ∀ k : ℕ, k ≤ b → |q.eval (k : ℝ)| ≤ 1)
    (hq0 : q.eval 0 = 1) (hq1 : 1 ≤ b → q.eval 1 ≤ 0) :
    b ≤ 2 * d ^ 2 := by
  by_contra hgt
  push Not at hgt
  -- Case d = 0
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hb1 : 1 ≤ b := by omega
    have hqdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hq
    have hconst : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg0
    have hev1 : q.eval 1 = q.eval 0 := by rw [hconst]; simp
    linarith [hq1 hb1]
  -- Case d = 1
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
  · have hb3 : 3 ≤ b := by norm_num at hgt; omega
    have hlin : ∀ t : ℝ, q.eval t = q.coeff 0 + q.coeff 1 * t := by
      intro t
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
      simp [Finset.sum_range_succ, mul_comm]
    have hc0 : q.coeff 0 = 1 := by simpa [hlin 0] using hq0
    have hc1 : q.coeff 1 ≤ -1 := by
      have h1 := hq1 (by omega)
      rw [hlin 1, hc0, mul_one] at h1
      linarith
    have h3 := hgrid 3 hb3
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hlin 3, hc0] at h3
    linarith [(abs_le.mp h3).1]
  -- Case d ≥ 2
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by nlinarith : 0 < b)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- Map `[-1, 1]` to `[0, b]` via `L(x) = b(1 - x)/2` so `p(1) = q(0) = 1`
  let L : ℝ[X] := C ((b : ℝ) / 2) - C ((b : ℝ) / 2) * X
  have hL_eval (x : ℝ) : L.eval x = (b : ℝ) * (1 - x) / 2 := by
    simp only [L, eval_sub, eval_C, eval_mul, eval_X]
    ring
  have hL_deg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  let p : ℝ[X] := q.comp L
  have hp_deg : p.natDegree ≤ d :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hL_deg)).trans (by simpa using hq)
  have hp_grid : ∀ k : ℕ, k ≤ b → |p.eval (1 - 2 * (k : ℝ) / b)| ≤ 1 := by
    intro k hk
    have hLk : L.eval (1 - 2 * (k : ℝ) / b) = k := by
      rw [hL_eval]
      field_simp [hbpos.ne']
      ring
    simpa [p, eval_comp, hLk] using hgrid k hk
  have hp_lt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| < 8 / 7 :=
    abs_eval_lt_eight_sevenths hd2 hgt hp_deg hp_grid
  have hp1 : p.eval 1 = 1 := by
    simp [p, eval_comp, hL_eval, hq0]
  let x₁ : ℝ := 1 - 2 / (b : ℝ)
  have hpx₁ : p.eval x₁ ≤ 0 := by
    have hL1 : L.eval x₁ = 1 := by
      rw [hL_eval]
      simp only [x₁]
      field_simp [hbpos.ne']
      ring
    simpa [p, eval_comp, hL1] using hq1 (by nlinarith)
  -- Define affine map `φ` sending `-1 ↦ -1` and `x₁ ↦ z₀ = cos(π / (2d))`
  let θ₀ : ℝ := Real.pi / (2 * d)
  let z₀ : ℝ := Real.cos θ₀
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hz₀_pos : 0 < z₀ := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    have hle : θ₀ ≤ Real.pi / 4 := by
      simp only [θ₀]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hx₁_add_pos : 0 < x₁ + 1 := by
    simp only [x₁]
    have hb_real : 2 * (d : ℝ) ^ 2 < b := by exact_mod_cast hgt
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have : 2 / (b : ℝ) < 1 := by
      rw [div_lt_one hbpos]
      nlinarith
    linarith
  let slope : ℝ := (z₀ + 1) / (x₁ + 1)
  have hslope_pos : 0 < slope := by positivity
  let φ : ℝ[X] := C slope * (X + 1) - 1
  have hφ_eval (x : ℝ) : φ.eval x = slope * (x + 1) - 1 := by
    simp [φ]
  have hφ_deg : φ.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hφ_x₁ : φ.eval x₁ = z₀ := by
    rw [hφ_eval]
    simp only [slope]
    rw [div_mul_cancel₀ _ hx₁_add_pos.ne']
    ring
  have hTd_φ1 : (Chebyshev.T ℝ d).eval (φ.eval 1) < (0.845 : ℝ) := by
    have hcheb := (chebyshev_eval_affine_lt hd2 hgt).2.2
    have hφ1_eq : φ.eval 1 = (z₀ + 1) / (2 - 2 / (b : ℝ)) * 2 - 1 := by
      rw [hφ_eval]
      simp only [slope, x₁]
      ring
    simpa only [z₀, θ₀, hφ1_eq] using hcheb
  -- Construct `h = M' * (T_d ∘ φ) + ε - p` and exhibit `d + 2` strictly alternating points
  let M' : ℝ := 8 / 7 + 1 / 100
  let ε : ℝ := 1 / 200
  let h : ℝ[X] := C M' * (Chebyshev.T ℝ d).comp φ + C ε - p
  have hh_deg : h.natDegree ≤ d := by
    have hTdeg : ((Chebyshev.T ℝ d).comp φ).natDegree ≤ d := by
      refine Polynomial.natDegree_comp_le.trans ?_
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      nlinarith
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hp_deg)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans hTdeg
  have hh_eval (x : ℝ) : h.eval x = M' * (Chebyshev.T ℝ d).eval (φ.eval x) + ε - p.eval x := by
    simp [h]
  -- Define `d + 2` points `pts`: `φ⁻¹(cos((d - j)π/d))` for `j < d`, `x₁` at `d`, `1` at `d + 1`
  let φInv (y : ℝ) : ℝ := (y + 1) / slope - 1
  have hφ_φInv (y : ℝ) : φ.eval (φInv y) = y := by
    rw [hφ_eval]
    simp only [φInv]
    ring_nf
    field_simp [hslope_pos.ne']
    ring
  let pts : Fin (d + 2) → ℝ := fun j ↦
    if j.val < d then φInv (Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d))
    else if j.val = d then x₁
    else 1
  have hpts_y (j : Fin (d + 2)) (hj : j.val < d) :
      φ.eval (pts j) = Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d) := by
    simp only [pts, hj, ↓reduceIte, hφ_φInv]
  have hpts_d : pts ⟨d, by omega⟩ = x₁ := by simp [pts]
  have hpts_d1 : pts ⟨d + 1, by omega⟩ = 1 := by simp [pts]
  have hpts_Icc (j : Fin (d + 2)) : pts j ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [pts]
    split_ifs with hj1 hj2
    · have hc_ge : -1 ≤ Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d) := Real.neg_one_le_cos _
      have hc_le : Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d) ≤ z₀ := by
        refine Real.cos_le_cos_of_nonneg_of_le_pi hθ₀_pos.le ?_ ?_
        · rw [div_le_iff₀ hd_pos]
          have hle : ((d - j.val : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d j.val
          nlinarith [Real.pi_pos]
        · simp only [θ₀]
          rw [div_le_div_iff₀ (by positivity) hd_pos]
          have hge1 : (1 : ℝ) ≤ ((d - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ d - j.val)
          have hpd : 0 < Real.pi * (d : ℝ) := by positivity
          nlinarith
      have h1 : -1 ≤ φInv (Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d)) := by
        simp only [φInv]
        have : 0 ≤ (Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d) + 1) / slope := by
          exact div_nonneg (by linarith) hslope_pos.le
        linarith
      have h2 : φInv (Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d)) ≤ x₁ := by
        have : φInv (Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d)) ≤ φInv z₀ := by
          simp only [φInv]
          have := div_le_div_of_nonneg_right (add_le_add hc_le (le_refl (1 : ℝ))) hslope_pos.le
          linarith
        have hφInv_z₀ : φInv z₀ = x₁ := by
          simp only [φInv, slope]
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : (z₀ + 1 : ℝ) ≠ 0)]
          ring
        linarith
      have hx1_le1 : x₁ ≤ 1 := by
        simp only [x₁]
        have : 0 ≤ 2 / (b : ℝ) := by positivity
        linarith
      exact ⟨h1, h2.trans hx1_le1⟩
    · exact ⟨by linarith, by
        simp only [x₁]
        have : 0 ≤ 2 / (b : ℝ) := by positivity
        linarith⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hpts_mono : StrictMono pts := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    change pts j.castSucc < pts j.succ
    by_cases hj : j.val + 1 < d
    · have hj0 : j.val < d := by omega
      simp only [pts, Fin.val_castSucc, Fin.val_succ, hj0, hj, ↓reduceIte, φInv]
      have hcos_lt :
          Real.cos (((d - j.val : ℕ) : ℝ) * Real.pi / d) <
            Real.cos (((d - (j.val + 1) : ℕ) : ℝ) * Real.pi / d) := by
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
        · rw [div_le_iff₀ hd_pos]
          have hle : ((d - j.val : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d j.val
          nlinarith [Real.pi_pos]
        · rw [div_lt_div_iff_of_pos_right hd_pos]
          have hlt : ((d - (j.val + 1) : ℕ) : ℝ) < ((d - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : d - (j.val + 1) < d - j.val)
          exact mul_lt_mul_of_pos_right hlt Real.pi_pos
      have := div_lt_div_of_pos_right (add_lt_add_of_lt_of_le hcos_lt (le_refl (1 : ℝ))) hslope_pos
      linarith
    · by_cases hjd : j.val + 1 = d
      · have hj0 : j.val < d := by omega
        have hsub : d - j.val = 1 := by omega
        simp only [pts, Fin.val_castSucc, Fin.val_succ, hj0, hjd, lt_irrefl, ↓reduceIte, hsub,
          Nat.cast_one, one_mul]
        have hφInv_z₀ : φInv z₀ = x₁ := by
          simp only [φInv, slope]
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : (z₀ + 1 : ℝ) ≠ 0)]
          ring
        rw [← hφInv_z₀]
        simp only [φInv]
        have hcos_lt : Real.cos (Real.pi / d) < z₀ := by
          refine Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀_pos.le ?_ ?_
          · rw [div_le_iff₀ hd_pos]
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            nlinarith [Real.pi_pos]
          · simp only [θ₀]
            rw [div_lt_div_iff₀ (by positivity) hd_pos]
            nlinarith [Real.pi_pos]
        have :=
          div_lt_div_of_pos_right (add_lt_add_of_lt_of_le hcos_lt (le_refl (1 : ℝ))) hslope_pos
        linarith
      · have hjd0 : j.val = d := by omega
        have hnot2 : ¬ d + 1 < d := by omega
        have hne2 : d + 1 ≠ d := by omega
        simp only [pts, Fin.val_castSucc, Fin.val_succ, hjd0, lt_irrefl, hnot2, hne2, ↓reduceIte]
        simp only [x₁]
        have : 0 < 2 / (b : ℝ) := by positivity
        linarith
  -- Check strict sign at each point `pts j` according to parity of `d - j`
  have hsign_even (j : Fin (d + 2)) (hj : j.val ≤ d) (heven : Even (d - j.val)) :
      0 < h.eval (pts j) := by
    rw [hh_eval]
    rcases lt_or_eq_of_le hj with hlt | heq
    · rw [hpts_y j hlt, Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega : d ≠ 0)]
      have hevenZ : Even ((d - j.val : ℕ) : ℤ) := by
        rcases heven with ⟨k, hk⟩
        exact ⟨k, by exact_mod_cast hk⟩
      have hpow : (((d - j.val : ℕ) : ℤ).negOnePow : ℝ) = 1 := by
        rw [Int.negOnePow_even _ hevenZ]
        norm_num
      rw [hpow]
      have hp_bound := (abs_lt.mp (hp_lt (pts j) (hpts_Icc j))).2
      simp only [M', ε]
      linarith
    · have hpt : pts j = x₁ := by
        have : j = ⟨d, by omega⟩ := Fin.ext heq
        rw [this, hpts_d]
      rw [hpt, hφ_x₁]
      have hTd_z₀ : (Chebyshev.T ℝ d).eval z₀ = 0 := by
        simp only [z₀, θ₀]
        rw [Chebyshev.T_real_cos]
        simp only [Int.cast_natCast]
        have harg : (d : ℝ) * (Real.pi / (2 * (d : ℝ))) = Real.pi / 2 := by
          field_simp [hd_pos.ne']
        rw [harg, Real.cos_pi_div_two]
      rw [hTd_z₀]
      simp only [ε]
      linarith
  have hsign_odd (j : Fin (d + 2)) (hj : j.val < d) (hodd : Odd (d - j.val)) :
      h.eval (pts j) < 0 := by
    rw [hh_eval, hpts_y j hj, Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega : d ≠ 0)]
    have hoddZ : Odd ((d - j.val : ℕ) : ℤ) := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by exact_mod_cast hk⟩
    have hpow : (((d - j.val : ℕ) : ℤ).negOnePow : ℝ) = -1 := by
      rw [Int.negOnePow_odd _ hoddZ]
      norm_num
    rw [hpow]
    have hp_bound := (abs_lt.mp (hp_lt (pts j) (hpts_Icc j))).1
    simp only [M', ε]
    linarith
  have hsign_last : h.eval (pts ⟨d + 1, by omega⟩) < 0 := by
    rw [hpts_d1, hh_eval, hp1]
    simp only [M', ε]
    nlinarith
  -- Deduce strict sign alternation on every consecutive pair `(j, j + 1)`
  refine not_strict_alternating_signs hh_deg hpts_mono fun j ↦ ?_
  by_cases hj : j.val < d
  · have hsub : d - j.val = (d - (j.val + 1)) + 1 := by omega
    rcases Nat.even_or_odd (d - (j.val + 1)) with heven | hodd
    · have hodd_j : Odd (d - j.val) := hsub ▸ heven.add_one
      have hneg := hsign_odd j.castSucc hj hodd_j
      have hpos := hsign_even j.succ (by change j.val + 1 ≤ d; omega) heven
      exact mul_neg_of_neg_of_pos hneg hpos
    · have heven_j : Even (d - j.val) := hsub ▸ hodd.add_one
      have hpos := hsign_even j.castSucc hj.le heven_j
      have hlt_succ : j.succ.val < d := by
        by_contra hge
        have hval : j.val + 1 = d := by
          change ¬ j.val + 1 < d at hge
          omega
        rw [hval, Nat.sub_self] at hodd
        exact Nat.not_odd_zero hodd
      have hneg := hsign_odd j.succ hlt_succ hodd
      exact mul_neg_of_pos_of_neg hpos hneg
  · have hjd : j.val = d := by omega
    have hpos : 0 < h.eval (pts j.castSucc) :=
      hsign_even j.castSucc (by change j.val ≤ d; omega)
        (by change Even (d - j.val); rw [hjd]; simp)
    have hneg : h.eval (pts j.succ) < 0 := by
      have : j.succ = ⟨d + 1, by omega⟩ := Fin.ext (by change j.val + 1 = d + 1; omega)
      rw [this]
      exact hsign_last
    exact mul_neg_of_pos_of_neg hpos hneg

/-- **Lemma 2.3 (`lem:discrete-markov`, Kothari et al. 2026 / Nisan–Szegedy 1994)**, integer
square form: if `r : (Fin b → Bool) → ℝ` satisfies `|r x| ≤ 1` for all `x`, `|r 0^b| = 1`, and
`r x * r 0^b ≤ 0` for all `x` of Hamming weight `1`, then `b ≤ 2 * (totalDegree r) ^ 2`. -/
theorem discrete_markov_sq_bound {b : ℕ} {r : (Fin b → Bool) → ℝ}
    (hbound : ∀ x, |r x| ≤ 1)
    (hzero : |r (fun _ ↦ false)| = 1)
    (hsign : ∀ x, weight x = 1 → r x * r (fun _ ↦ false) ≤ 0) :
    b ≤ 2 * totalDegree r ^ 2 := by
  classical
  let s : ℝ := r (fun _ ↦ false)
  let r₀ : (Fin b → Bool) → ℝ := fun x ↦ s * r x
  have hs2 : s ^ 2 = 1 := by
    have := sq_abs s
    rw [hzero, one_pow] at this
    exact this.symm
  have hr₀_deg : r₀ ∈ lowDegree ℝ (Fin b) (totalDegree r) :=
    Submodule.smul_mem _ s (mem_lowDegree_totalDegree r)
  obtain ⟨q, hqdeg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage hr₀_deg
  have hlayer (k : ℕ) (hk : k ≤ b) :
      ({x : Fin b → Bool | weight x = k} : Finset (Fin b → Bool)).Nonempty :=
    weightLayer_nonempty hk
  have hr₀_bound (x : Fin b → Bool) : |r₀ x| ≤ 1 := by
    simp only [r₀, s, abs_mul, hzero, one_mul]
    exact hbound x
  have hqgrid (k : ℕ) (hk : k ≤ b) : |q.eval (k : ℝ)| ≤ 1 := by
    rw [hq k (by rw [Fintype.card_fin]; exact hk), layerAverage]
    rw [abs_le]
    exact ⟨Finset.le_expect (hlayer k hk) fun y _ ↦ (abs_le.mp (hr₀_bound y)).1,
      Finset.expect_le (hlayer k hk) fun y _ ↦ (abs_le.mp (hr₀_bound y)).2⟩
  have hq0 : q.eval 0 = 1 := by
    have h0 := hq 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h0
    rw [h0, layerAverage]
    have hset : ({x : Fin b → Bool | weight x = 0} : Finset (Fin b → Bool)) =
        {fun _ ↦ false} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        funext i
        by_contra hxi
        have htrue : x i = true := by cases hx : x i <;> simp_all
        have hmem : i ∈ (Finset.univ.filter fun j ↦ x j = true) := by simp [htrue]
        have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      · rintro rfl
        simp [weight]
    rw [hset, Finset.expect_singleton]
    change s * s = 1
    simpa [sq] using hs2
  have hq1 (hb1 : 1 ≤ b) : q.eval 1 ≤ 0 := by
    have h1 := hq 1 (by rw [Fintype.card_fin]; exact hb1)
    rw [Nat.cast_one] at h1
    rw [h1, layerAverage]
    refine Finset.expect_le (hlayer 1 hb1) fun y hy ↦ ?_
    have hwy : weight y = 1 := (Finset.mem_filter.mp hy).2
    simpa [r₀, mul_comm] using hsign y hwy
  exact univariate_discrete_markov hqdeg hqgrid hq0 hq1

/-- **Lemma 2.3 (`lem:discrete-markov`, Kothari et al. 2026 / Nisan–Szegedy 1994)**, square-root
form: `√(b / 2) ≤ deg(r)`. -/
theorem discrete_markov_sqrt_bound {b : ℕ} {r : (Fin b → Bool) → ℝ}
    (hbound : ∀ x, |r x| ≤ 1)
    (hzero : |r (fun _ ↦ false)| = 1)
    (hsign : ∀ x, weight x = 1 → r x * r (fun _ ↦ false) ≤ 0) :
    Real.sqrt ((b : ℝ) / 2) ≤ (totalDegree r : ℝ) := by
  have hsq := discrete_markov_sq_bound hbound hzero hsign
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  have hsqR : (b : ℝ) ≤ 2 * (totalDegree r : ℝ) ^ 2 := by exact_mod_cast hsq
  linarith

end Papers.arxiv_2608_03824

end
