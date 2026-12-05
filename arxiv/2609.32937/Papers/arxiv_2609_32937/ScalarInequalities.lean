module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, "Sharper Zarankiewicz and
   Diagonal Bipartite Ramsey Bounds", arXiv:2609.32937, https://arxiv.org/abs/2609.32937.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar and Analytic Inequalities

Scalar, convexity, and analytic inequalities for Dhruv Mubayi's paper
*"Sharper Zarankiewicz and Diagonal Bipartite Ramsey Bounds"* (`arXiv:2609.32937`),
formalized under standard Lean axioms.

## Main declarations

* `sum_mul_log_le_log_sum`, `fin_sum_mul_log_le_log_sum`, `avg_log_le_log_avg`,
  `neg_log_avg_inv_le_avg_log`: weighted AM--GM / Jensen inequalities for `Real.log` and
  uniform-average logarithmic corollaries.
* `psi`, `psi_nonneg`, `sq_sub_div_two_mul_le_psi`, `sq_sub_le_two_mul_psi`: the Bregman
  divergence $\psi(s, t) = s \log(s / t) - s + t$ of $x \log x$, its nonnegativity, and its
  quadratic lower bound $(s - t)^2 / (2M) \le \psi(s, t)$.
* `sum_inv_sq_Icc_le`, `ninety_seven_div_144_lt_log_two`, `exp_sum_inv_sq_lt_two`:
  the partial-sum bound $\sum_{j=2}^k j^{-2} \le 97/144 < \log 2$ and exponential bound
  $< 2$ for inductive thresholds.
* `rpow_sub_rpow_le`, `pow_sub_pow_le`, `convex_rpow_two_term`: derivative and convexity
  bounds for $z^r$ ($r \ge 1$) on $[0, \infty)$.
* `log_one_sub_ge`, `twenty_mul_log_one_sub_ge`, `small_deletion_bound`,
  `error_factor_lt_rpow`, `error_coeff_bound`: Taylor lower bound for $20 \log(1 - q)$,
  exponential deletion bound, and density-error coefficient bounds.

## Source correspondence

* Appendix A (Standard inequalities): weighted log inequality and Bregman divergence $\psi$.
* Section 1 & Section 6: threshold bound $\exp(\sum_{j=2}^k j^{-2}) < 2$, Taylor inequality
  for $20\log(1-q)$, small-deletion bound, and error-coefficient bound.
* Section 4: power-difference upper bound $q^r - (q')^r \le r q^{r-1} (q - q')$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_32937

/-! ### Weighted AM--GM / Jensen inequality for `Real.log` -/

private theorem weighted_sum_pos {ι : Type*} {S : Finset ι} {lam x : ι → ℝ}
    (hlam : ∀ a ∈ S, 0 ≤ lam a) (hsum : ∑ a ∈ S, lam a = 1) (hx : ∀ a ∈ S, 0 < x a) :
    0 < ∑ a ∈ S, lam a * x a := by
  have hnonneg : 0 ≤ ∑ a ∈ S, lam a * x a :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (hlam a ha) (hx a ha).le
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hterm : ∀ a ∈ S, lam a * x a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ mul_nonneg (hlam a ha) (hx a ha).le).mp
      hzero.symm
  have hlam0 : ∀ a ∈ S, lam a = 0 := fun a ha ↦
    (mul_eq_zero.mp (hterm a ha)).resolve_right (hx a ha).ne'
  have : ∑ a ∈ S, lam a = 0 := Finset.sum_eq_zero hlam0
  linarith

/-- Weighted Jensen / AM--GM inequality for `Real.log` over an arbitrary finite set:
if weights `lam a ≥ 0` sum to `1` over `S` and `x a > 0` for all `a ∈ S`, then
`∑ a ∈ S, lam a * Real.log (x a) ≤ Real.log (∑ a ∈ S, lam a * x a)`. -/
theorem sum_mul_log_le_log_sum {ι : Type*} {S : Finset ι} {lam x : ι → ℝ}
    (hlam : ∀ a ∈ S, 0 ≤ lam a) (hsum : ∑ a ∈ S, lam a = 1)
    (hx : ∀ a ∈ S, 0 < x a) :
    ∑ a ∈ S, lam a * Real.log (x a) ≤ Real.log (∑ a ∈ S, lam a * x a) := by
  set M := ∑ a ∈ S, lam a * x a
  have hM : 0 < M := weighted_sum_pos hlam hsum hx
  have hle : ∀ a ∈ S, lam a * (Real.log (x a) - Real.log M) ≤ lam a * (x a / M - 1) := by
    intro a ha
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hx a ha) hM)
    rw [Real.log_div (hx a ha).ne' hM.ne'] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hlam a ha)
  have hsum_le := Finset.sum_le_sum hle
  have hLHS : ∑ a ∈ S, lam a * (Real.log (x a) - Real.log M) =
      (∑ a ∈ S, lam a * Real.log (x a)) - Real.log M := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hRHS : ∑ a ∈ S, lam a * (x a / M - 1) = 0 := by
    have h1 : ∑ a ∈ S, lam a * (x a / M) = (∑ a ∈ S, lam a * x a) / M := by
      simp_rw [← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1, hsum]
    change M / M - 1 = 0
    rw [div_self hM.ne', sub_self]
  linarith

/-- Finite-tuple form of the weighted AM--GM / Jensen inequality for `Real.log`. -/
theorem fin_sum_mul_log_le_log_sum {s : ℕ} {lam x : Fin s → ℝ}
    (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a, lam a = 1) (hx : ∀ a, 0 < x a) :
    ∑ a, lam a * Real.log (x a) ≤ Real.log (∑ a, lam a * x a) :=
  sum_mul_log_le_log_sum (fun a _ ↦ hlam a) hsum (fun a _ ↦ hx a)

/-- Uniform-weight Jensen inequality for `Real.log` over a nonempty finite set `S`:
the average of `Real.log (x a)` is at most the logarithm of the average of `x a`. -/
theorem avg_log_le_log_avg {ι : Type*} {S : Finset ι} {x : ι → ℝ}
    (hS : S.Nonempty) (hx : ∀ a ∈ S, 0 < x a) :
    (∑ a ∈ S, Real.log (x a)) / (S.card : ℝ) ≤
      Real.log ((∑ a ∈ S, x a) / (S.card : ℝ)) := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hlam : ∀ a ∈ S, (0 : ℝ) ≤ 1 / (S.card : ℝ) := fun _ _ ↦ by positivity
  have hsum : ∑ _a ∈ S, (1 : ℝ) / (S.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcard.ne']
  have h := sum_mul_log_le_log_sum hlam hsum hx
  have hLHS : ∑ a ∈ S, (1 : ℝ) / (S.card : ℝ) * Real.log (x a) =
      (∑ a ∈ S, Real.log (x a)) / (S.card : ℝ) := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  have hRHS : ∑ a ∈ S, (1 : ℝ) / (S.card : ℝ) * x a =
      (∑ a ∈ S, x a) / (S.card : ℝ) := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  rwa [hLHS, hRHS] at h

/-- Sum form of `avg_log_le_log_avg` over a nonempty finite set `S`. -/
theorem sum_log_le_card_mul_log_avg {ι : Type*} {S : Finset ι} {x : ι → ℝ}
    (hS : S.Nonempty) (hx : ∀ a ∈ S, 0 < x a) :
    ∑ a ∈ S, Real.log (x a) ≤
      (S.card : ℝ) * Real.log ((∑ a ∈ S, x a) / (S.card : ℝ)) := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact (div_le_iff₀' hcard).mp (avg_log_le_log_avg hS hx)

/-- Reciprocal form of `avg_log_le_log_avg`:
`-Real.log ((∑ a ∈ S, (x a)⁻¹) / (S.card : ℝ)) ≤ (∑ a ∈ S, Real.log (x a)) / (S.card : ℝ)`. -/
theorem neg_log_avg_inv_le_avg_log {ι : Type*} {S : Finset ι} {x : ι → ℝ}
    (hS : S.Nonempty) (hx : ∀ a ∈ S, 0 < x a) :
    -Real.log ((∑ a ∈ S, (x a)⁻¹) / (S.card : ℝ)) ≤
      (∑ a ∈ S, Real.log (x a)) / (S.card : ℝ) := by
  have h := avg_log_le_log_avg hS fun a ha ↦ inv_pos.mpr (hx a ha)
  simp_rw [Real.log_inv, Finset.sum_neg_distrib, neg_div] at h
  linarith

/-! ### Bregman divergence `psi` of `x ↦ x * log x` -/

/-- The Bregman divergence of $x \log x$, defined by
$\psi(s, t) = s \log(s / t) - s + t$. Since `Real.log 0 = 0`, this evaluates to `t`
at `s = 0` and `0` at `s = t = 0`. -/
noncomputable def psi (s t : ℝ) : ℝ :=
  s * Real.log (s / t) - s + t

/-- Unfolding formula for `psi`. -/
theorem psi_def (s t : ℝ) : psi s t = s * Real.log (s / t) - s + t := by simp [psi]

/-- Boundary evaluation `psi 0 t = t`. -/
@[simp, grind =]
theorem psi_zero_left (t : ℝ) : psi 0 t = t := by
  simp [psi]

/-- Diagonal vanishing `psi t t = 0`. -/
@[simp, grind =]
theorem psi_self (t : ℝ) : psi t t = 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · simp [psi, div_self ht]

/-- Positive-argument expansion of `psi s t`. -/
theorem psi_pos_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    psi s t = s * Real.log s - s * Real.log t - s + t := by
  rw [psi, Real.log_div hs.ne' ht.ne']
  ring

/-- `psi` is homogeneous of degree `1` under scaling both arguments by `c : ℝ`. -/
theorem psi_mul_left (c s t : ℝ) : psi (c * s) (c * t) = c * psi s t := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [psi, psi, mul_div_mul_left s t hc]
    ring

/-- Nonnegativity of `psi s t` for `s ≥ 0` and `t > 0`. -/
theorem psi_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) : 0 ≤ psi s t := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simpa using ht.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ht hs')
    rw [← inv_div s t, Real.log_inv, inv_div] at hlog
    have hmul : s * (1 - t / s) ≤ s * Real.log (s / t) :=
      mul_le_mul_of_nonneg_left (by linarith) hs'.le
    have hst : s * (1 - t / s) = s - t := by
      field_simp [hs'.ne']
    rw [psi]
    linarith

/-- Nonnegativity of `psi s t` including the boundary case `s = t = 0`. -/
theorem psi_nonneg_of_zero {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h0 : t = 0 → s = 0) :
    0 ≤ psi s t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [h0 rfl, psi_zero_left]
  · exact psi_nonneg hs ht'

private theorem continuousOn_psi_sub_quad (t M : ℝ) (ht0 : 0 < t) :
    ContinuousOn (fun x : ℝ ↦ psi x t - (x - t) ^ 2 / (2 * M)) (Set.Icc 0 M) := by
  let h : ℝ → ℝ := fun x ↦
    x * Real.log x - x * Real.log t - x + t - (x - t) ^ 2 / (2 * M)
  have hcont : Continuous h :=
    (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub continuous_id).add
      continuous_const).sub (((continuous_id.sub continuous_const).pow 2).div_const (2 * M))
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hx'
  · simp [h, psi]
  · rw [psi_pos_eq hx' ht0]

private theorem hasDerivAt_psi_sub_quad {x t M : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ psi y t - (y - t) ^ 2 / (2 * M))
      (Real.log (x / t) - (x - t) / M) x := by
  let h : ℝ → ℝ := fun y ↦
    y * Real.log y - y * Real.log t - y + t - (y - t) ^ 2 / (2 * M)
  have hd_mul_log : HasDerivAt (fun y ↦ y * Real.log y) (Real.log x + 1) x :=
    Real.hasDerivAt_mul_log hx.ne'
  have hd_lin1 : HasDerivAt (fun y ↦ y * Real.log t) (Real.log t) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log t)
  have hd_quad : HasDerivAt (fun y ↦ (y - t) ^ 2 / (2 * M)) (2 * (x - t) / (2 * M)) x := by
    have hp := ((hasDerivAt_id x).sub_const t).pow 2
    simpa [Nat.cast_ofNat] using hp.div_const (2 * M)
  have hd_h : HasDerivAt h (Real.log (x / t) - (x - t) / M) x := by
    have heq : Real.log x + 1 - Real.log t - 1 - 2 * (x - t) / (2 * M) =
        Real.log (x / t) - (x - t) / M := by
      rw [Real.log_div hx.ne' ht.ne']
      ring
    rw [← heq]
    exact ((((hd_mul_log.sub hd_lin1).sub (hasDerivAt_id x)).add_const t).sub hd_quad)
  refine hd_h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  simp only [h, psi_pos_eq hy ht]

/-- Quadratic lower bound for `psi`: if `0 ≤ s ≤ M` and `0 < t ≤ M`, then
`(s - t)^2 / (2 * M) ≤ psi s t`. -/
theorem sq_sub_div_two_mul_le_psi {s t M : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (ht0 : 0 < t) (htM : t ≤ M) :
    (s - t) ^ 2 / (2 * M) ≤ psi s t := by
  have hM : 0 < M := lt_of_lt_of_le ht0 htM
  let g : ℝ → ℝ := fun x ↦ psi x t - (x - t) ^ 2 / (2 * M)
  let g' : ℝ → ℝ := fun x ↦ Real.log (x / t) - (x - t) / M
  have hgt : g t = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Icc 0 M) := continuousOn_psi_sub_quad t M ht0
  have hnonneg : 0 ≤ g s := by
    rcases le_total s t with hst | hts
    · have hanti : AntitoneOn g (Set.Icc 0 t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc 0 t)
          (hcont.mono (Set.Icc_subset_Icc_right htM)) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_psi_sub_quad hx.1 ht0).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hlog : Real.log (x / t) ≤ x / t - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hx.1 ht0)
          have hinv : 1 / M ≤ 1 / t := one_div_le_one_div_of_le ht0 htM
          have hsub : x - t ≤ 0 := (sub_nonpos.mpr hx.2.le)
          have hmul : (x - t) * (1 / t) ≤ (x - t) * (1 / M) :=
            mul_le_mul_of_nonpos_left hinv hsub
          have hcmp : x / t - 1 ≤ (x - t) / M := by
            have : x / t - 1 = (x - t) * (1 / t) := by field_simp [ht0.ne']
            rw [this, div_eq_mul_one_div (x - t) M]
            exact hmul
          dsimp [g']
          linarith
      rw [← hgt]
      exact hanti ⟨hs0, hst⟩ ⟨ht0.le, le_rfl⟩ hst
    · have hmono : MonotoneOn g (Set.Icc t M) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc t M)
          (hcont.mono (Set.Icc_subset_Icc_left ht0.le)) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_psi_sub_quad (ht0.trans hx.1) ht0).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := ht0.trans hx.1
          have hlog : 1 - (x / t)⁻¹ ≤ Real.log (x / t) :=
            Real.one_sub_inv_le_log_of_pos (div_pos hx0 ht0)
          have hinv : 1 / M ≤ 1 / x := one_div_le_one_div_of_le hx0 hx.2.le
          have hsub : 0 ≤ x - t := sub_nonneg.mpr hx.1.le
          have hmul : (x - t) * (1 / M) ≤ (x - t) * (1 / x) :=
            mul_le_mul_of_nonneg_left hinv hsub
          have hcmp : (x - t) / M ≤ 1 - (x / t)⁻¹ := by
            have : 1 - (x / t)⁻¹ = (x - t) * (1 / x) := by
              rw [inv_div]
              field_simp [hx0.ne']
            rw [this, div_eq_mul_one_div]
            exact hmul
          dsimp [g']
          linarith
      rw [← hgt]
      exact hmono ⟨le_rfl, htM⟩ ⟨hts, hsM⟩ hts
  change 0 ≤ psi s t - (s - t) ^ 2 / (2 * M) at hnonneg
  linarith

/-- Product form of the quadratic lower bound for `psi`, including the boundary case
`s = t = 0`. -/
theorem sq_sub_le_two_mul_psi {s t M : ℝ}
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M) (h0 : t = 0 → s = 0) :
    (s - t) ^ 2 ≤ 2 * M * psi s t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht'
  · rw [h0 rfl, psi_zero_left]
    simp
  · have h2M : 0 < 2 * M := by linarith
    have h := sq_sub_div_two_mul_le_psi hs0 hsM ht' htM
    rwa [div_le_iff₀' h2M] at h

/-! ### Inverse-square partial sums and inductive threshold bound -/

/-- Telescoping upper bound for $\sum_{j=2}^k j^{-2}$ when `k ≥ 4`. -/
theorem sum_inv_sq_Icc_le_sub {k : ℕ} (hk : 4 ≤ k) :
    ∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 97 / 144 - 1 / (k : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero =>
    have hIcc : Finset.Icc 2 (0 + 4) = {2, 3, 4} := by decide
    rw [hIcc]
    norm_num
  | succ n ih =>
    have ih' := ih (by omega)
    have hle : 2 ≤ n + 1 + 4 := by omega
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, Finset.sum_Icc_succ_top hle]
    have hstep : (1 : ℝ) / (((n + 4 + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((n + 4 : ℕ) : ℝ) - 1 / ((n + 4 + 1 : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < (n + 4 : ℕ) := by positivity
      have hb : (0 : ℝ) < (n + 4 + 1 : ℕ) := by positivity
      have hsub : ((n + 4 + 1 : ℕ) : ℝ) = ((n + 4 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      have hdiff : 1 / ((n + 4 : ℕ) : ℝ) - 1 / ((n + 4 + 1 : ℕ) : ℝ) =
          1 / (((n + 4 : ℕ) : ℝ) * ((n + 4 + 1 : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']
        linarith
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ hb.le
      linarith
    linarith

/-- Uniform upper bound $\sum_{j=2}^k j^{-2} \le 97/144$ for all `k : ℕ`. -/
theorem sum_inv_sq_Icc_le (k : ℕ) :
    ∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 97 / 144 := by
  rcases le_or_gt 4 k with hk | hk
  · have h := sum_inv_sq_Icc_le_sub hk
    have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  · interval_cases k
    · simp; norm_num
    · simp; norm_num
    · norm_num
    · have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
      rw [hIcc]
      norm_num

/-- Elementary comparison `97 / 144 < Real.log 2`. -/
theorem ninety_seven_div_144_lt_log_two : (97 : ℝ) / 144 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Exponential threshold bound $\exp(\sum_{j=2}^k j^{-2}) < 2$ for all `k : ℕ`. -/
theorem exp_sum_inv_sq_lt_two (k : ℕ) :
    Real.exp (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2)) < 2 := by
  have hlt : ∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2) < Real.log 2 :=
    (sum_inv_sq_Icc_le k).trans_lt ninety_seven_div_144_lt_log_two
  calc
    Real.exp (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2))
        < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
    _ = 2 := Real.exp_log two_pos

/-- Upper bound $2^{40} \exp(\sum_{j=2}^k j^{-2}) < 2^{41}$ on the inductive threshold. -/
theorem threshold_exp_lt_two_pow_41 (k : ℕ) :
    (2 : ℝ) ^ 40 * Real.exp (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / ((j : ℝ) ^ 2)) < (2 : ℝ) ^ 41 := by
  have h := mul_lt_mul_of_pos_left (exp_sum_inv_sq_lt_two k) (by positivity : (0 : ℝ) < 2 ^ 40)
  linarith [show (2 : ℝ) ^ 40 * 2 = (2 : ℝ) ^ 41 by norm_num]

/-! ### Power derivative and convexity inequalities -/

/-- Mean-value upper bound $q^r - (q')^r \le r q^{r-1} (q - q')$ for `r ≥ 1` and
`0 ≤ q' ≤ q`. -/
theorem rpow_sub_rpow_le {q q' r : ℝ} (hr : 1 ≤ r) (hq' : 0 ≤ q') (hqq' : q' ≤ q) :
    q ^ r - q' ^ r ≤ r * q ^ (r - 1) * (q - q') := by
  let f : ℝ → ℝ := fun x ↦ x ^ r
  have hf_diff : Differentiable ℝ f := Real.differentiable_rpow_const hr
  refine (convex_Icc q' q).image_sub_le_mul_sub_of_deriv_le
    hf_diff.continuous.continuousOn hf_diff.differentiableOn ?_ q'
    ⟨le_rfl, hqq'⟩ q ⟨hqq', le_rfl⟩ hqq'
  intro x hx
  rw [interior_Icc] at hx
  rw [Real.deriv_rpow_const x r]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hr)
  exact Real.rpow_le_rpow (hq'.trans hx.1.le) hx.2.le (sub_nonneg.mpr hr)

/-- Natural-exponent version of `rpow_sub_rpow_le` for `n ≥ 1` and `0 ≤ q' ≤ q`. -/
theorem pow_sub_pow_le {q q' : ℝ} {n : ℕ} (hn : 1 ≤ n) (hq' : 0 ≤ q') (hqq' : q' ≤ q) :
    q ^ n - q' ^ n ≤ (n : ℝ) * q ^ (n - 1) * (q - q') := by
  have hr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := rpow_sub_rpow_le hr hq' hqq'
  rwa [Real.rpow_natCast, Real.rpow_natCast, ← Nat.cast_pred hn, Real.rpow_natCast] at h

/-- Two-term convexity of `z ↦ z ^ r` on `[0, ∞)` for `r ≥ 1`. -/
theorem convex_rpow_two_term {r a b x y : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a * x + b * y) ^ r ≤ a * x ^ r + b * y ^ r := by
  simpa only [smul_eq_mul] using (convexOn_rpow hr).2 hx hy ha hb hab

/-! ### Taylor and Section 6 analytic estimates -/

/-- Elementary quadratic lower bound $\log(1 - u) \ge -u - 2 u^2$ for all `u ≤ 1 / 2`. -/
theorem log_one_sub_ge {u : ℝ} (hu : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by
  let f : ℝ → ℝ := fun v ↦ Real.log (1 - v) + v + 2 * v ^ 2
  let f' : ℝ → ℝ := fun v ↦ -(1 - v)⁻¹ + 1 + 4 * v
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ v, v < 1 → HasDerivAt f (f' v) v := by
    intro v hv
    have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
    have hd_sub : HasDerivAt (fun w ↦ 1 - w) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub 1
    have hd_log : HasDerivAt (fun w ↦ Real.log (1 - w)) (-(1 - v)⁻¹) v := by
      have hc := (Real.hasDerivAt_log h1v).comp v hd_sub
      exact hc.congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun w ↦ 2 * w ^ 2) (4 * v) v := by
      have hp := ((hasDerivAt_id v).pow 2).const_mul 2
      exact hp.congr_deriv (by dsimp; ring)
    have hadd := (hd_log.add (hasDerivAt_id v)).add hd_sq
    exact hadd
  have hderiv_eq : ∀ v, v < 1 → f' v = v * (3 - 4 * v) / (1 - v) := by
    intro v hv
    have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
    dsimp [f']
    field_simp [h1v]
    ring
  have hf_nonneg : 0 ≤ f u := by
    rcases le_total u 0 with hu0 | hu0
    · have hcont : ContinuousOn f (Set.Iic 0) := fun v hv ↦
        (hf_deriv v (lt_of_le_of_lt hv zero_lt_one)).continuousAt.continuousWithinAt
      have hanti : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Iic 0) hcont ?_ ?_
        · intro v hv
          rw [interior_Iic] at hv
          exact (hf_deriv v (hv.trans zero_lt_one)).hasDerivWithinAt
        · intro v hv
          rw [interior_Iic, Set.mem_Iio] at hv
          have hv1 : v < 1 := hv.trans zero_lt_one
          rw [hderiv_eq v hv1]
          have hnum : v * (3 - 4 * v) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hv.le (by linarith)
          exact div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.mpr hv1).le
      rw [← hf0]
      exact hanti hu0 le_rfl hu0
    · have hcont : ContinuousOn f (Set.Icc 0 (1 / 2)) := fun v hv ↦
        (hf_deriv v (lt_of_le_of_lt hv.2 (by norm_num))).continuousAt.continuousWithinAt
      have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 (1 / 2)) hcont ?_ ?_
        · intro v hv
          rw [interior_Icc] at hv
          exact (hf_deriv v (hv.2.trans (by norm_num))).hasDerivWithinAt
        · intro v hv
          rw [interior_Icc, Set.mem_Ioo] at hv
          have hv1 : v < 1 := hv.2.trans (by norm_num)
          rw [hderiv_eq v hv1]
          have hnum : 0 ≤ v * (3 - 4 * v) :=
            mul_nonneg hv.1.le (by linarith)
          exact div_nonneg hnum (sub_pos.mpr hv1).le
      rw [← hf0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  dsimp [f] at hf_nonneg
  linarith

/-- Quadratic Taylor lower bound for $20 \log(1 - q)$ around `ρ` when `ρ < 1` and
`q ≤ (1 + ρ) / 2`. -/
theorem twenty_mul_log_one_sub_ge {ρ q : ℝ} (hρ1 : ρ < 1) (hq : q ≤ (1 + ρ) / 2) :
    20 * Real.log (1 - q) ≥
      20 * Real.log (1 - ρ) - 20 * (q - ρ) / (1 - ρ) - 40 * (q - ρ) ^ 2 / (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1q : 0 < 1 - q := by linarith
  set u : ℝ := (q - ρ) / (1 - ρ)
  have hu : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h1ρ two_pos]
    linarith
  have h1u : 1 - u = (1 - q) / (1 - ρ) := by
    dsimp [u]
    field_simp [h1ρ.ne']
    ring
  have hlog := log_one_sub_ge hu
  rw [h1u, Real.log_div h1q.ne' h1ρ.ne'] at hlog
  have h20 : 20 * (-u - 2 * u ^ 2) ≤ 20 * (Real.log (1 - q) - Real.log (1 - ρ)) := by
    linarith
  have hu_eq : 20 * (-u - 2 * u ^ 2) =
      -(20 * (q - ρ) / (1 - ρ)) - 40 * (q - ρ) ^ 2 / (1 - ρ) ^ 2 := by
    dsimp [u]
    field_simp [h1ρ.ne']
    ring
  rw [hu_eq] at h20
  linarith

/-- Lower bound on `1 - ρ` forced by the density restriction
`(2 : ℝ) ^ 40 / (2 * k) < (ρ * (1 - ρ)) ^ 20`. -/
theorem one_sub_gt_sqrt_div {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : 0 < k)
    (hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20) :
    Real.sqrt ((2 : ℝ) ^ 40 / (2 * (k : ℝ))) ≤ 1 - ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hprod : ρ * (1 - ρ) ≤ 1 - ρ := by nlinarith
  have hpow20 : (ρ * (1 - ρ)) ^ 20 ≤ (1 - ρ) ^ 20 :=
    pow_le_pow_left₀ (mul_nonneg hρ0.le h1ρ.le) hprod 20
  have hpow2 : (1 - ρ) ^ 20 ≤ (1 - ρ) ^ 2 :=
    pow_le_pow_of_le_one h1ρ.le (by linarith) (by norm_num : 2 ≤ 20)
  have hsq : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (1 - ρ) ^ 2 :=
    lt_of_lt_of_le hρk (hpow20.trans hpow2)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact (Real.sqrt_le_left h1ρ.le).mpr hsq.le

/-- Exponential deletion bound for links with `q ≤ (1 + ρ) / 2` under the threshold and
density hypotheses. -/
theorem small_deletion_bound {F_prev ρ q : ℝ} {k : ℕ}
    (hF : (2 : ℝ) ^ 40 ≤ F_prev) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq0 : 0 ≤ q) (hq : q ≤ (1 + ρ) / 2)
    (hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20)
    (hk : (2 : ℝ) ^ 39 < (k : ℝ)) :
    5 * ((k : ℝ) + 19) * q ^ (k + 18) ≤ F_prev / ((k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < k := lt_trans (by norm_num) hk
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hprod : ρ * (1 - ρ) ≤ 1 - ρ := by nlinarith
  have hpow20 : (ρ * (1 - ρ)) ^ 20 ≤ (1 - ρ) ^ 20 :=
    pow_le_pow_left₀ (mul_nonneg hρ0.le h1ρ.le) hprod 20
  have hpow2 : (1 - ρ) ^ 20 ≤ (1 - ρ) ^ 2 :=
    pow_le_pow_of_le_one h1ρ.le (by linarith) (by norm_num : 2 ≤ 20)
  have h1ρ_sq : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (1 - ρ) ^ 2 :=
    lt_of_lt_of_le hρk (hpow20.trans hpow2)
  have hq_le1 : q ≤ 1 := by linarith
  have hq_pow : q ^ (k + 18) ≤ q ^ k :=
    pow_le_pow_of_le_one hq0 hq_le1 (by omega)
  have hq_exp : q ≤ Real.exp (-((1 - ρ) / 2)) := by
    have hq_sub : q ≤ -((1 - ρ) / 2) + 1 := by linarith
    exact hq_sub.trans (Real.add_one_le_exp _)
  set x : ℝ := (k : ℝ) * (1 - ρ) / 2
  have hx_pos : 0 < x := by positivity
  have hpow_exp : q ^ k ≤ Real.exp (-x) := by
    calc
      q ^ k ≤ (Real.exp (-((1 - ρ) / 2))) ^ k := pow_le_pow_left₀ hq0 hq_exp k
      _ = Real.exp ((k : ℝ) * (-((1 - ρ) / 2))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-x) := by
        congr 1
        dsimp [x]
        ring
  have hx2 : (2 : ℝ) ^ 40 * (k : ℝ) / 8 < x ^ 2 := by
    have hmul : (k : ℝ) ^ 2 * ((2 : ℝ) ^ 40 / (2 * (k : ℝ))) / 4 <
        (k : ℝ) ^ 2 * (1 - ρ) ^ 2 / 4 := by
      gcongr
    have hleft : (k : ℝ) ^ 2 * ((2 : ℝ) ^ 40 / (2 * (k : ℝ))) / 4 =
        (2 : ℝ) ^ 40 * (k : ℝ) / 8 := by
      field_simp [hkpos.ne']
      ring
    have hright : (k : ℝ) ^ 2 * (1 - ρ) ^ 2 / 4 = x ^ 2 := by
      dsimp [x]; ring
    linarith
  have hx6 : (2 : ℝ) ^ 120 * (k : ℝ) ^ 3 / 512 < x ^ 6 := by
    have h3 : ((2 : ℝ) ^ 40 * (k : ℝ) / 8) ^ 3 < (x ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hx2 (by positivity) (by norm_num)
    have hleft : ((2 : ℝ) ^ 40 * (k : ℝ) / 8) ^ 3 = (2 : ℝ) ^ 120 * (k : ℝ) ^ 3 / 512 := by
      ring
    have hright : (x ^ 2) ^ 3 = x ^ 6 := by ring
    linarith
  have hexp_ge : x ^ 6 / 720 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 7
    have hmem : 6 ∈ Finset.range 7 := by simp
    have hsingle : x ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.range 7, x ^ i / ((Nat.factorial i : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / ((Nat.factorial i : ℕ) : ℝ))
        (fun i _ ↦ by positivity) hmem
    have hfact : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num
    rw [hfact] at hsingle
    exact hsingle.trans hsum
  have hexp_neg : Real.exp (-x) ≤ 720 / x ^ 6 := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (by positivity : 0 ≤ (Real.exp x)⁻¹)
    rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hmul
    calc
      1 / Real.exp x * x ^ 6 = 720 * ((x ^ 6 / 720) * (Real.exp x)⁻¹) := by
        rw [one_div]; ring
      _ ≤ 720 * 1 := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 720 := mul_one 720
  have h19 : (k : ℝ) + 19 ≤ 2 * (k : ℝ) := by linarith
  have hq_final : q ^ (k + 18) ≤ 720 * 512 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3) := by
    have hx6_inv : 720 / x ^ 6 ≤ 720 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3 / 512) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hx6.le
    have heq : 720 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3 / 512) =
        720 * 512 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3) := by ring
    exact hq_pow.trans (hpow_exp.trans (hexp_neg.trans (hx6_inv.trans_eq heq)))
  have hmain : 5 * ((k : ℝ) + 19) * q ^ (k + 18) ≤
      (10 * (k : ℝ)) * (720 * 512 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3)) :=
    mul_le_mul (by linarith) hq_final (by positivity) (by positivity)
  have hnum : (10 * (k : ℝ)) * (720 * 512 / ((2 : ℝ) ^ 120 * (k : ℝ) ^ 3)) =
      (3686400 / (2 : ℝ) ^ 120) / (k : ℝ) ^ 2 := by
    field_simp [hkpos.ne']
    norm_num
  have hconst : (3686400 : ℝ) / (2 : ℝ) ^ 120 ≤ (2 : ℝ) ^ 40 := by norm_num
  have hdiv : (3686400 / (2 : ℝ) ^ 120) / (k : ℝ) ^ 2 ≤ F_prev / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (hconst.trans hF) (by positivity)
  linarith [hmain.trans_eq hnum]

private theorem zpow_neg_five (r : ℝ) : r ^ (-5 : ℤ) = (r ^ 5)⁻¹ := by
  rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]

/-- Exponent-ratio estimate $\rho^{-5}(1-\rho)^{-2} < (2k / 2^{40})^{1/4}$ from the
density restriction `(2 : ℝ) ^ 40 / (2 * k) < (ρ * (1 - ρ)) ^ 20`. -/
theorem error_factor_lt_rpow {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : 0 < k)
    (hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20) :
    ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 < ((2 * (k : ℝ)) / (2 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set y : ℝ := ((2 * (k : ℝ)) / (2 : ℝ) ^ 40) ^ ((1 : ℝ) / 4)
  have hy_pos : 0 < y := by positivity
  have hy4 : y ^ 4 = (2 * (k : ℝ)) / (2 : ℝ) ^ 40 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hinv4 : (y⁻¹) ^ 4 = (2 : ℝ) ^ 40 / (2 * (k : ℝ)) := by
    rw [inv_pow, hy4, inv_div]
  have h20 : (ρ * (1 - ρ)) ^ 20 = ((ρ * (1 - ρ)) ^ 5) ^ 4 := by ring
  have hpow4 : (y⁻¹) ^ 4 < ((ρ * (1 - ρ)) ^ 5) ^ 4 := by
    rwa [hinv4, ← h20]
  have hlt5 : y⁻¹ < (ρ * (1 - ρ)) ^ 5 :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  have hinv5 : ((ρ * (1 - ρ)) ^ 5)⁻¹ < y := by
    simpa only [inv_inv] using inv_strictAnti₀ (by positivity) hlt5
  have h1ρ_le : (1 - ρ) ^ 5 ≤ (1 - ρ) ^ 2 :=
    pow_le_pow_of_le_one h1ρ.le (by linarith) (by norm_num : 2 ≤ 5)
  have hdenom : (ρ * (1 - ρ)) ^ 5 ≤ ρ ^ 5 * (1 - ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1ρ_le (by positivity)
  have hle : ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 ≤ ((ρ * (1 - ρ)) ^ 5)⁻¹ := by
    have hz : ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 = (ρ ^ 5 * (1 - ρ) ^ 2)⁻¹ := by
      rw [zpow_neg_five]
      field_simp [hρ0.ne', h1ρ.ne']
    rw [hz]
    exact inv_anti₀ (by positivity) hdenom
  exact hle.trans_lt hinv5

/-- Inductive-step error-coefficient bound: under the density and threshold conditions,
$10^4 \rho^{-5} (1 - \rho)^{-2} (60 + 12 \log(2k)) \le k$. -/
theorem error_coeff_bound {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20)
    (hk : (2 : ℝ) ^ 39 < (k : ℝ)) :
    (10 ^ 4 : ℝ) * ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 *
        (60 + 12 * Real.log (2 * (k : ℝ))) ≤ (k : ℝ) := by
  have hkpos_nat : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num at hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos_nat
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set y : ℝ := ((2 * (k : ℝ)) / (2 : ℝ) ^ 40) ^ ((1 : ℝ) / 4)
  have hratio : 1 < (2 * (k : ℝ)) / (2 : ℝ) ^ 40 := by
    rw [one_lt_div (by positivity)]
    linarith [show (2 : ℝ) ^ 40 = 2 * (2 : ℝ) ^ 39 by norm_num]
  have hy1 : 1 < y := Real.one_lt_rpow hratio (by norm_num)
  have hy_pos : 0 < y := zero_lt_one.trans hy1
  have hy4 : y ^ 4 = (2 * (k : ℝ)) / (2 : ℝ) ^ 40 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hk_eq : (k : ℝ) = (2 : ℝ) ^ 39 * y ^ 4 := by
    rw [hy4]
    ring
  have h2k_eq : 2 * (k : ℝ) = (2 : ℝ) ^ 40 * y ^ 4 := by
    rw [hy4]
    ring
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 28 + 4 * y := by
    rw [h2k_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    push_cast
    linarith
  have hbracket : 60 + 12 * Real.log (2 * (k : ℝ)) ≤ 444 * y := by
    linarith [show 396 ≤ 396 * y by nlinarith]
  have hlog_nonneg : 0 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 39 by norm_num])
  have hfac : ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 ≤ y :=
    (error_factor_lt_rpow hρ0 hρ1 hkpos_nat hρk).le
  have hfac_nonneg : 0 ≤ ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 := by
    rw [zpow_neg_five]
    positivity
  have hmul : (10 ^ 4 : ℝ) * (ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2) *
        (60 + 12 * Real.log (2 * (k : ℝ))) ≤
      (10 ^ 4 : ℝ) * y * (444 * y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hbracket (by linarith)
      (by positivity)
  have hy2_le4 : y ^ 2 ≤ y ^ 4 := by
    have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1.le
    nlinarith [sq_nonneg y]
  have hconst : (10 ^ 4 : ℝ) * y * (444 * y) ≤ (2 : ℝ) ^ 39 * y ^ 4 := by
    have hleft : (10 ^ 4 : ℝ) * y * (444 * y) = 4440000 * y ^ 2 := by ring
    rw [hleft]
    calc
      4440000 * y ^ 2 ≤ 4440000 * y ^ 4 := mul_le_mul_of_nonneg_left hy2_le4 (by norm_num)
      _ ≤ (2 : ℝ) ^ 39 * y ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [← hk_eq] at hconst
  calc
    (10 ^ 4 : ℝ) * ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2 * (60 + 12 * Real.log (2 * (k : ℝ)))
        = (10 ^ 4 : ℝ) * (ρ ^ (-5 : ℤ) / (1 - ρ) ^ 2) *
            (60 + 12 * Real.log (2 * (k : ℝ))) := by ring
    _ ≤ (10 ^ 4 : ℝ) * y * (444 * y) := hmul
    _ ≤ (k : ℝ) := hconst

/-- Division form of `error_coeff_bound` with `1 / ρ ^ 5` instead of `ρ ^ (-5 : ℤ)`. -/
theorem error_coeff_bound_div {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20)
    (hk : (2 : ℝ) ^ 39 < (k : ℝ)) :
    (10 ^ 4 : ℝ) * (1 / ρ ^ 5) / (1 - ρ) ^ 2 *
        (60 + 12 * Real.log (2 * (k : ℝ))) ≤ (k : ℝ) := by
  have h := error_coeff_bound hρ0 hρ1 hρk hk
  rwa [zpow_neg_five, ← one_div] at h

/-- Auxiliary bound combining the linear and quadratic error coefficients when `0 ≤ ρ < 1`. -/
theorem error_linear_add_quad_le {ρ : ℝ} {k : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    20 / (1 - ρ) + (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 ≤
      (60 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hle : 20 / (1 - ρ) ≤ 20 / (1 - ρ) ^ 2 := by
    have : 20 / (1 - ρ) = 20 * (1 - ρ) / (1 - ρ) ^ 2 := by
      field_simp [h1ρ.ne']
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [show 1 - ρ ≤ 1 by linarith]
  calc
    20 / (1 - ρ) + (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2
        ≤ 20 / (1 - ρ) ^ 2 + (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 := by linarith
    _ = (60 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 := by ring

/-- High-`q` logarithmic loss bound for `q > (1 + ρ) / 2`:
`Real.log (2 * k ^ 3) ≤ 12 * Real.log (2 * k) / (1 - ρ) ^ 2 * (q - ρ) ^ 2` for `k ≥ 1`. -/
theorem log_two_mul_cube_le_quad {ρ q : ℝ} {k : ℕ}
    (hρ1 : ρ < 1) (hk : 1 ≤ k) (hq : (1 + ρ) / 2 < q) :
    Real.log (2 * (k : ℝ) ^ 3) ≤
      12 * Real.log (2 * (k : ℝ)) / (1 - ρ) ^ 2 * (q - ρ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcube : 2 * (k : ℝ) ^ 3 ≤ (2 * (k : ℝ)) ^ 3 := by
    have : (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 3 := by ring
    nlinarith [pow_pos (by positivity : (0 : ℝ) < k) 3]
  have hlog_le : Real.log (2 * (k : ℝ) ^ 3) ≤ 3 * Real.log (2 * (k : ℝ)) := by
    calc
      Real.log (2 * (k : ℝ) ^ 3) ≤ Real.log ((2 * (k : ℝ)) ^ 3) :=
        Real.log_le_log (by positivity) hcube
      _ = 3 * Real.log (2 * (k : ℝ)) := by
        rw [Real.log_pow]
        push_cast
        ring
  have hdiff : (1 - ρ) / 2 < q - ρ := by linarith
  have hsq : (1 - ρ) ^ 2 / 4 ≤ (q - ρ) ^ 2 := by
    have : ((1 - ρ) / 2) ^ 2 ≤ (q - ρ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff.le 2
    linarith [show ((1 - ρ) / 2) ^ 2 = (1 - ρ) ^ 2 / 4 by ring]
  have hlog_nonneg : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  have hquad : 3 * Real.log (2 * (k : ℝ)) ≤
      12 * Real.log (2 * (k : ℝ)) / (1 - ρ) ^ 2 * (q - ρ) ^ 2 := by
    have heq : 3 * Real.log (2 * (k : ℝ)) =
        12 * Real.log (2 * (k : ℝ)) / (1 - ρ) ^ 2 * ((1 - ρ) ^ 2 / 4) := by
      field_simp [h1ρ.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  exact hlog_le.trans hquad

end Papers.arxiv_2609_32937
