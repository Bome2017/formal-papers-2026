module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. A. Garmanova, I. A. Sheipak, "On Sharp
   Estimates of Derivatives of Even Order", arXiv:2606.22646, https://arxiv.org/abs/2606.22646.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiBrandenInterlacing
public import Papers.arxiv_2606_22646.LegendreRecurrence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Derivative Identity and Local Extrema of `A^2_{n,k}`

Formalizes the derivative and local-extremum analysis in Section 3 (and Section 4, lines 879–894)
of T. A. Garmanova and I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order in Sobolev
Spaces* (`arXiv:2606.22646`):

1. **Polynomial form and Lemma 1**:
   `A^2_{n,k,[0,1]}(x)` coincides on `[0, 1]` with the polynomial `pointConstSqUnitPoly n k`, and
   its derivative on `(0, 1)` is `-P_{n-1}^{(k - n + 1)}(x) P_n^{(k - n + 1)}(x)`.
2. **Remark 1**:
   strict interlacing of the `(0, 1)` roots of `P_{n-1}^{(k - n + 1)}` and `P_n^{(k - n + 1)}`.
3. **Lemma 2**:
   exact characterization of all interior local maxima of `A^2_{n,k,[0,1]}` as the zeros of
   `P_n^{(k - n + 1)}` and all interior local minima as the zeros of `P_{n-1}^{(k - n + 1)}`,
   together with midpoint parity (`1/2` is a local maximum iff `k` is even and a local minimum iff
   `k` is odd).

## Main declarations

* `Papers.arxiv_2606_22646.pointConstSqUnitPoly`,
  `Papers.arxiv_2606_22646.pointConstSqUnit_eq_eval_poly`,
  `Papers.arxiv_2606_22646.continuous_pointConstSqUnit`,
  `Papers.arxiv_2606_22646.derivative_pointConstSqUnitPoly`,
  `Papers.arxiv_2606_22646.hasDerivAt_pointConstSqUnit`.
* `Papers.arxiv_2606_22646.exists_root_pred_between_roots_succ`,
  `Papers.arxiv_2606_22646.isLocalMax_pointConstSqUnit_at_unitJacobiZero`,
  `Papers.arxiv_2606_22646.isLocalMin_pointConstSqUnit_at_unitJacobiZero`,
  `Papers.arxiv_2606_22646.isLocalMax_pointConstSqUnit_iff`,
  `Papers.arxiv_2606_22646.isLocalMin_pointConstSqUnit_iff`,
  `Papers.arxiv_2606_22646.isLocalMax_pointConstSqUnit_half_iff`,
  `Papers.arxiv_2606_22646.isLocalMin_pointConstSqUnit_half_iff`.

## Source correspondence

* `glob_max_1-ENG.tex` (`arXiv:2606.22646`):
  - Section 3, Lemma 1 (`\label{lem:APP}`, lines 538–597):
    `derivative_pointConstSqUnitPoly`, `hasDerivAt_pointConstSqUnit`.
  - Section 3, Remark 1 (`\label{rim}`, lines 599–607): `exists_root_pred_between_roots_succ`.
  - Section 3, Lemma 2 (`\label{lem:zeroes}`, lines 616–741) and Section 4 (lines 879–894):
    `isLocalMax_pointConstSqUnit_iff`, `isLocalMin_pointConstSqUnit_iff`,
    `isLocalMax_pointConstSqUnit_half_iff`, `isLocalMin_pointConstSqUnit_half_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2606_22646

section PolynomialFormAndLemmaAPP

/-- Explicit polynomial `Q_{n,k} ∈ ℝ[X]` agreeing with `A^2_{n,k,[0,1]}` on `[0, 1]`. -/
def pointConstSqUnitPoly : ℕ → ℕ → ℝ[X]
  | n, 0 => C ((((n - 1)! : ℝ) ^ 2 * (2 * (n : ℝ) - 1))⁻¹) * (X - X ^ 2) ^ (2 * n - 1)
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
      pointConstSqUnitPoly n k - C (2 * (n : ℝ) + 1) * (legendreUnitDeriv n k) ^ 2

/-- On `[0, 1]`, `A^2_{n,k,[0,1]}(x)` coincides with the polynomial `pointConstSqUnitPoly n k`. -/
theorem pointConstSqUnit_eq_eval_poly {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pointConstSqUnit n k hk x = (pointConstSqUnitPoly n k).eval x := by
  match n, k with
  | n, 0 =>
    rw [pointConstSqUnit_zero_right hk hx, pointConstSqUnitPoly]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, div_eq_inv_mul]
  | 0, k + 1 => exact absurd hk (Nat.not_lt_zero _)
  | n + 1, k + 1 =>
    rw [pointConstSqUnit_succ (Nat.lt_of_succ_lt_succ hk) hx,
      pointConstSqUnit_eq_eval_poly (Nat.lt_of_succ_lt_succ hk) hx, pointConstSqUnitPoly]
    simp only [eval_sub, eval_mul, eval_C, eval_pow]

/-- Continuity of `pointConstSqUnit n k hk` on `ℝ` (hence on `[0, 1]`). -/
theorem continuous_pointConstSqUnit {n k : ℕ} (hk : k < n) :
    Continuous (pointConstSqUnit n k hk) := by
  have hEq : pointConstSqUnit n k hk =
      fun x ↦ (pointConstSqUnitPoly n k).eval (Set.projIcc (0 : ℝ) 1 zero_le_one x).1 := by
    ext x
    rw [pointConstSqUnit_projIcc,
      pointConstSqUnit_eq_eval_poly hk (Set.projIcc (0 : ℝ) 1 zero_le_one x).2]
  rw [hEq]
  exact (pointConstSqUnitPoly n k).continuous.comp (continuous_subtype_val.comp continuous_projIcc)

/-- **Polynomial derivative identity for `A^2_{n,k,[0,1]}`**:
`(pointConstSqUnitPoly n k)' = -P_{n-1}^{(k - n + 1)} * P_n^{(k - n + 1)}` for `k < n`. -/
theorem derivative_pointConstSqUnitPoly {n k : ℕ} (hk : k < n) :
    derivative (pointConstSqUnitPoly n k) =
      -(legendreUnitDeriv (n - 1) k * legendreUnitDeriv n (k + 1)) := by
  match n, k with
  | n, 0 =>
    cases n with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ m =>
      rw [pointConstSqUnitPoly, Nat.add_sub_cancel, legendreUnitDeriv_zero_right,
        legendreUnitDeriv_one_right (Nat.succ_pos m), Nat.succ_sub_one,
        derivative_C_mul, derivative_pow,
        show derivative (X - X ^ 2 : ℝ[X]) = -(C 2 * X - 1) by
          rw [derivative_sub, derivative_X, derivative_X_sq, C_ofNat]; ring]
      have hpow1 : (X - X ^ 2 : ℝ[X]) ^ (2 * (m + 1) - 1 - 1) = (X ^ 2 - X : ℝ[X]) ^ (2 * m) := by
        rw [show 2 * (m + 1) - 1 - 1 = 2 * m by omega,
          show (X - X ^ 2 : ℝ[X]) = -(X ^ 2 - X) by ring, neg_pow, pow_mul, neg_one_sq, one_pow,
          one_mul]
      rw [hpow1, show (X ^ 2 - X : ℝ[X]) ^ (2 * m) = (X ^ 2 - X) ^ m * (X ^ 2 - X) ^ m by
          rw [← pow_add, two_mul],
        show (2 * (m + 1) - 1 : ℕ) = 2 * m + 1 by omega]
      have hne1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hne2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hc : C ((((m ! : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) - 1))⁻¹)) * C ((2 * m + 1 : ℕ) : ℝ) =
          C ((m ! : ℝ)⁻¹) * C ((m ! : ℝ)⁻¹) := by
        rw [← C_mul, ← C_mul]
        congr 1
        push_cast
        rw [show (2 : ℝ) * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
        field_simp [hne1, hne2]
      calc C (((m ! : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) - 1))⁻¹) *
            (C ((2 * m + 1 : ℕ) : ℝ) * ((X ^ 2 - X) ^ m * (X ^ 2 - X) ^ m) * -(C 2 * X - 1))
          = -(C (((m ! : ℝ) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) - 1))⁻¹) * C ((2 * m + 1 : ℕ) : ℝ) *
              ((X ^ 2 - X) ^ m * (X ^ 2 - X) ^ m) * (C 2 * X - 1)) := by ring
        _ = -(C ((m ! : ℝ)⁻¹) * C ((m ! : ℝ)⁻¹) *
              ((X ^ 2 - X) ^ m * (X ^ 2 - X) ^ m) * (C 2 * X - 1)) := by rw [hc]
        _ = -(C ((m ! : ℝ)⁻¹) * (X ^ 2 - X) ^ m *
              (C ((m ! : ℝ)⁻¹) * (X ^ 2 - X) ^ m * (C 2 * X - 1))) := by ring
  | 0, k + 1 => exact absurd hk (Nat.not_lt_zero _)
  | n + 1, k + 1 =>
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    rw [pointConstSqUnitPoly, derivative_sub, derivative_C_mul, derivative_pow,
      derivative_legendreUnitDeriv, derivative_pointConstSqUnitPoly hk', Nat.add_sub_cancel]
    have hrec := legendreUnitDeriv_sub_k hk'
    have h2 : (C (2 : ℝ) : ℝ[X]) * C (2 * (n : ℝ) + 1) = C (2 * (2 * (n : ℝ) + 1)) := by
      rw [← C_mul]
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    calc -(legendreUnitDeriv (n - 1) k * legendreUnitDeriv n (k + 1)) -
          C (2 * (n : ℝ) + 1) * (C 2 * legendreUnitDeriv n k * legendreUnitDeriv n (k + 1))
        = -(legendreUnitDeriv (n - 1) k * legendreUnitDeriv n (k + 1)) -
          (C (2 : ℝ) * C (2 * (n : ℝ) + 1) * legendreUnitDeriv n k) *
            legendreUnitDeriv n (k + 1) := by ring
      _ = -(legendreUnitDeriv (n - 1) k * legendreUnitDeriv n (k + 1)) -
          (legendreUnitDeriv (n + 1) (k + 2) - legendreUnitDeriv (n - 1) k) *
            legendreUnitDeriv n (k + 1) := by rw [h2, hrec]
      _ = -(legendreUnitDeriv n (k + 1) * legendreUnitDeriv (n + 1) (k + 2)) := by ring

/-- **Interior derivative of `A^2_{n,k,[0,1]}`**:
for `k < n` and every `x ∈ (0, 1)`,
`(A^2_{n,k,[0,1]})'(x) = -P_{n-1}^{(k - n + 1)}(x) * P_n^{(k - n + 1)}(x)`. -/
theorem hasDerivAt_pointConstSqUnit {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (pointConstSqUnit n k hk)
      (-((legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 1)).eval x)) x := by
  have hev : pointConstSqUnit n k hk =ᶠ[𝓝 x] fun t ↦ (pointConstSqUnitPoly n k).eval t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact pointConstSqUnit_eq_eval_poly hk (Ioo_subset_Icc_self ht)
  have hd := (pointConstSqUnitPoly n k).hasDerivAt x
  rw [derivative_pointConstSqUnitPoly hk, eval_neg, eval_mul] at hd
  exact hd.congr_of_eventuallyEq hev

end PolynomialFormAndLemmaAPP

section RemarkAndLemmaZeroes

/-- **Root separation between `P_n^{(k - n + 1)}` and `P_{n-1}^{(k - n + 1)}`**:
between any two consecutive `(0, 1)` roots of `P_n^{(k - n + 1)}`, there lies a `(0, 1)` root of
`P_{n-1}^{(k - n + 1)}`. -/
theorem exists_root_pred_between_roots_succ {n k : ℕ} (hk : k < n) (j : Fin k) :
    let α : ℝ := (n : ℝ) - 1 - k
    ∃ y ∈ Set.Ioo
      (unitJacobiZero α α (k + 1) j.castSucc)
      (unitJacobiZero α α (k + 1) j.succ),
      (legendreUnitDeriv (n - 1) k).eval y = 0 := by
  intro α
  have hα : -1 < α := by dsimp only [α]; linarith [show (k + 1 : ℝ) ≤ n from mod_cast hk]
  refine ⟨unitJacobiZero α α k j, unitJacobiZero_strict_interlace hα hα k j, ?_⟩
  have hcast : ((n - 1 : ℕ) : ℝ) - k = α := by
    dsimp only [α]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa only [hcast] using eval_legendreUnitDeriv_unitJacobiZero (n := n - 1) (r := k) (by omega) j

private lemma strictLocalMax_of_deriv_zero_second_neg {f f' : ℝ → ℝ} {x d : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'0 : f' x = 0) (hf'' : HasDerivAt f' d x) (hd : d < 0) :
    ∀ᶠ y in 𝓝[≠] x, f y < f x := by
  have hslope := hf''.tendsto_slope_zero
  have hev_neg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (f' (x + t) - f' x) < 0 := by
    simpa only [slope_def_field, div_eq_inv_mul, smul_eq_mul] using
      hslope.eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  rcases hev_neg with ⟨ε, hεpos, hε⟩
  set δ := min (min ε (x / 2)) ((1 - x) / 2)
  have hδpos : 0 < δ := lt_min (lt_min hεpos (by linarith [hx.1])) (by linarith [hx.2])
  have hsub : Set.Ioo (x - δ) (x + δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun y hy ↦ by
    have h1 : δ ≤ x / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : δ ≤ (1 - x) / 2 := min_le_right _ _
    exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩
  have hsignL : ∀ y ∈ Set.Ioo (x - δ) x, 0 < f' y := fun y hy ↦ by
    have hdist : dist (y - x) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [hy.2])]
      have : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hy.1]
    have hne : y - x ≠ 0 := by linarith [hy.2]
    have h := hε hdist hne
    rw [add_sub_cancel, hf'0, sub_zero] at h
    have hinv_neg : (y - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hy.2])
    nlinarith [mul_neg_iff.mp h]
  have hsignR : ∀ y ∈ Set.Ioo x (x + δ), f' y < 0 := fun y hy ↦ by
    have hdist : dist (y - x) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hy.1])]
      have : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hy.2]
    have hne : y - x ≠ 0 := by linarith [hy.1]
    have h := hε hdist hne
    rw [add_sub_cancel, hf'0, sub_zero] at h
    have hinv_pos : 0 < (y - x)⁻¹ := inv_pos.mpr (by linarith [hy.1])
    nlinarith [mul_neg_iff.mp h]
  have hmonoL : StrictMonoOn f (Set.Icc (x - δ / 2) x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun y hy ↦
        (hf y (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hf y (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).deriv]
      exact hsignL y ⟨by linarith [hy.1], hy.2⟩
  have hantiR : StrictAntiOn f (Set.Icc x (x + δ / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact fun y hy ↦
        (hf y (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hf y (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).deriv]
      exact hsignR y ⟨hy.1, by linarith [hy.2]⟩
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : x - δ / 2 < x)
    (by linarith : x < x + δ / 2)), self_mem_nhdsWithin] with y hy hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmonoL ⟨hy.1.le, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hantiR ⟨le_rfl, by linarith⟩ ⟨hgt.le, hy.2.le⟩ hgt

private lemma hasDerivAt_pointConstSqUnit_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t ↦ -((legendreUnitDeriv (n - 1) k).eval t * (legendreUnitDeriv n (k + 1)).eval t))
      (-((legendreUnitDeriv (n - 1) (k + 1)).eval x * (legendreUnitDeriv n (k + 1)).eval x +
        (legendreUnitDeriv (n - 1) k).eval x * (legendreUnitDeriv n (k + 2)).eval x)) x :=
  ((hasDerivAt_eval_legendreUnitDeriv (n - 1) k x).mul
    (hasDerivAt_eval_legendreUnitDeriv n (k + 1) x)).fun_neg

/-- Every `(0, 1)` zero of `P_n^{(k - n + 1)}` is a local maximum of `A^2_{n,k,[0,1]}`. -/
theorem isLocalMax_pointConstSqUnit_at_unitJacobiZero {n k : ℕ} (hk : k < n)
    (i : Fin (k + 1)) :
    IsLocalMax (pointConstSqUnit n k hk)
      (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) (k + 1) i) := by
  set α : ℝ := (n : ℝ) - 1 - k
  have hα : -1 < α := by dsimp only [α]; linarith [show (k + 1 : ℝ) ≤ n from mod_cast hk]
  set x := unitJacobiZero α α (k + 1) i
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := unitJacobiZero_mem_Ioo hα hα (k + 1) i
  have hcast : (n : ℝ) - ((k + 1 : ℕ) : ℝ) = α := by dsimp only [α]; push_cast; ring
  have hzero : (legendreUnitDeriv n (k + 1)).eval x = 0 := by
    simpa only [hcast] using eval_legendreUnitDeriv_unitJacobiZero (n := n) (r := k + 1) hk i
  have h2pos := legendreUnitDeriv_mul_deriv_pos_at_unitJacobiZero hk i
  have hstrict := strictLocalMax_of_deriv_zero_second_neg hx
    (fun t ht ↦ hasDerivAt_pointConstSqUnit hk ht)
    (by rw [hzero, mul_zero, neg_zero])
    (hasDerivAt_pointConstSqUnit_deriv n k x)
    (by rw [hzero, mul_zero, zero_add]; linarith)
  rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
  rw [eventually_nhdsWithin_iff] at hstrict
  rcases eventually_nhds_iff.mp hstrict with ⟨U, hU, hUopen, hxU⟩
  exact ⟨U, fun y hy ↦ by
    by_cases hyx : y = x
    · rw [hyx]
    · exact (hU y hy hyx).le, hUopen, hxU⟩

/-- Every `(0, 1)` zero of `P_{n-1}^{(k - n + 1)}` is a local minimum of `A^2_{n,k,[0,1]}`. -/
theorem isLocalMin_pointConstSqUnit_at_unitJacobiZero {n k : ℕ} (hk0 : 1 ≤ k) (hk : k < n)
    (j : Fin k) :
    IsLocalMin (pointConstSqUnit n k hk)
      (unitJacobiZero ((n : ℝ) - 1 - k) ((n : ℝ) - 1 - k) k j) := by
  set α : ℝ := (n : ℝ) - 1 - k
  have hα : -1 < α := by dsimp only [α]; linarith [show (k + 1 : ℝ) ≤ n from mod_cast hk]
  set y := unitJacobiZero α α k j
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := unitJacobiZero_mem_Ioo hα hα k j
  have hcast : ((n - 1 : ℕ) : ℝ) - k = α := by
    dsimp only [α]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hzero : (legendreUnitDeriv (n - 1) k).eval y = 0 := by
    simpa only [hcast] using
      eval_legendreUnitDeriv_unitJacobiZero (n := n - 1) (r := k) (by omega) j
  have h2neg := legendreUnitDeriv_deriv_mul_succ_neg_at_unitJacobiZero hk0 hk j
  have hstrict := strictLocalMax_of_deriv_zero_second_neg
    (f := fun t ↦ -pointConstSqUnit n k hk t)
    (f' := fun t ↦ (legendreUnitDeriv (n - 1) k).eval t * (legendreUnitDeriv n (k + 1)).eval t)
    hy
    (fun t ht ↦ by simpa only [neg_neg] using (hasDerivAt_pointConstSqUnit hk ht).fun_neg)
    (by rw [hzero, zero_mul])
    (by simpa only [neg_neg] using (hasDerivAt_pointConstSqUnit_deriv n k y).fun_neg)
    (by rw [hzero, zero_mul, add_zero]; exact h2neg)
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
  rw [eventually_nhdsWithin_iff] at hstrict
  rcases eventually_nhds_iff.mp hstrict with ⟨U, hU, hUopen, hyU⟩
  exact ⟨U, fun z hz ↦ by
    by_cases hzy : z = y
    · rw [hzy]
    · linarith [hU z hz hzy], hUopen, hyU⟩

/-- **Exact characterization of interior local maxima**:
for `k < n` and `x ∈ (0, 1)`, `x` is a local maximum of `A^2_{n,k,[0,1]}` iff
`P_n^{(k - n + 1)}(x) = 0`. -/
theorem isLocalMax_pointConstSqUnit_iff {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMax (pointConstSqUnit n k hk) x ↔ (legendreUnitDeriv n (k + 1)).eval x = 0 := by
  constructor
  · intro hmax
    have hd0 := hmax.hasDerivAt_eq_zero (hasDerivAt_pointConstSqUnit hk hx)
    rw [neg_eq_zero, mul_eq_zero] at hd0
    rcases hd0 with hpred | hsucc
    · exfalso
      cases k with
      | zero =>
        rw [legendreUnitDeriv_zero_right, eval_mul, eval_C, eval_pow, eval_sub, eval_pow,
          eval_X] at hpred
        have hfac : ((n - 1)! : ℝ)⁻¹ ≠ 0 :=
          inv_ne_zero (Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero)
        have hquad : x ^ 2 - x ≠ 0 := by nlinarith [hx.1, hx.2]
        exact mul_ne_zero hfac (pow_ne_zero _ hquad) hpred
      | succ k' =>
        have hroot := (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n - 1) (r := k' + 1)
          (by omega) hx).mp hpred
        rcases hroot with ⟨j, hj⟩
        have hcast : ((n - 1 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ) =
            (n : ℝ) - 1 - ((k' + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast] at hj
        have h2neg := legendreUnitDeriv_deriv_mul_succ_neg_at_unitJacobiZero (Nat.succ_pos k') hk j
        rw [hj] at h2neg
        have hstrict := strictLocalMax_of_deriv_zero_second_neg
          (f := fun t ↦ -pointConstSqUnit n (k' + 1) hk t)
          (f' := fun t ↦ (legendreUnitDeriv (n - 1) (k' + 1)).eval t *
            (legendreUnitDeriv n (k' + 2)).eval t)
          hx
          (fun t ht ↦ by simpa only [neg_neg] using (hasDerivAt_pointConstSqUnit hk ht).fun_neg)
          (by rw [hpred, zero_mul])
          (by simpa only [neg_neg] using (hasDerivAt_pointConstSqUnit_deriv n (k' + 1) x).fun_neg)
          (by rw [hpred, zero_mul, add_zero]; exact h2neg)
        have hcomb := hstrict.and (hmax.filter_mono nhdsWithin_le_nhds)
        exact hcomb.exists.elim fun _ hp ↦ by linarith [hp.1, hp.2]
    · exact hsucc
  · intro hz
    have hroot := (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n) (r := k + 1) hk hx).mp hz
    rcases hroot with ⟨i, hi⟩
    have hcast : (n : ℝ) - ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 1 - k := by push_cast; ring
    rw [← hi, hcast]
    exact isLocalMax_pointConstSqUnit_at_unitJacobiZero hk i

/-- **Exact characterization of interior local minima**:
for `k < n` and `x ∈ (0, 1)`, `x` is a local minimum of `A^2_{n,k,[0,1]}` iff
`P_{n-1}^{(k - n + 1)}(x) = 0`. -/
theorem isLocalMin_pointConstSqUnit_iff {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMin (pointConstSqUnit n k hk) x ↔ (legendreUnitDeriv (n - 1) k).eval x = 0 := by
  constructor
  · intro hmin
    have hd0 := hmin.hasDerivAt_eq_zero (hasDerivAt_pointConstSqUnit hk hx)
    rw [neg_eq_zero, mul_eq_zero] at hd0
    rcases hd0 with hpred | hsucc
    · exact hpred
    · exfalso
      have hroot := (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n) (r := k + 1) hk hx).mp hsucc
      rcases hroot with ⟨i, hi⟩
      have hcast : (n : ℝ) - ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 1 - k := by push_cast; ring
      rw [hcast] at hi
      have h2pos := legendreUnitDeriv_mul_deriv_pos_at_unitJacobiZero hk i
      rw [hi] at h2pos
      have hstrict := strictLocalMax_of_deriv_zero_second_neg hx
        (fun t ht ↦ hasDerivAt_pointConstSqUnit hk ht)
        (by rw [hsucc, mul_zero, neg_zero])
        (hasDerivAt_pointConstSqUnit_deriv n k x)
        (by rw [hsucc, mul_zero, zero_add]; linarith)
      have hcomb := hstrict.and (hmin.filter_mono nhdsWithin_le_nhds)
      exact hcomb.exists.elim fun _ hp ↦ by linarith [hp.1, hp.2]
  · intro hz
    cases k with
    | zero =>
      rw [legendreUnitDeriv_zero_right, eval_mul, eval_C, eval_pow, eval_sub, eval_pow,
        eval_X] at hz
      have hfac : ((n - 1)! : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero)
      have hquad : x ^ 2 - x ≠ 0 := by nlinarith [hx.1, hx.2]
      exact absurd hz (mul_ne_zero hfac (pow_ne_zero _ hquad))
    | succ k' =>
      have hroot := (eval_legendreUnitDeriv_eq_zero_iff_on_Ioo (n := n - 1) (r := k' + 1)
        (by omega) hx).mp hz
      rcases hroot with ⟨j, hj⟩
      have hcast : ((n - 1 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ) =
          (n : ℝ) - 1 - ((k' + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← hj, hcast]
      exact isLocalMin_pointConstSqUnit_at_unitJacobiZero (Nat.succ_pos k') hk j

/-- **Midpoint local maximum criterion**:
`x = 1 / 2` is a local maximum of `A^2_{n,k,[0,1]}` iff `k` is even. -/
theorem isLocalMax_pointConstSqUnit_half_iff {n k : ℕ} (hk : k < n) :
    IsLocalMax (pointConstSqUnit n k hk) (1 / 2) ↔ Even k :=
  (isLocalMax_pointConstSqUnit_iff hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).trans
    (legendreUnitDeriv_eval_half_eq_zero_iff hk)

/-- **Midpoint local minimum criterion**:
`x = 1 / 2` is a local minimum of `A^2_{n,k,[0,1]}` iff `k` is odd. -/
theorem isLocalMin_pointConstSqUnit_half_iff {n k : ℕ} (hk : k < n) :
    IsLocalMin (pointConstSqUnit n k hk) (1 / 2) ↔ Odd k := by
  rw [isLocalMin_pointConstSqUnit_iff hk (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
  cases k with
  | zero =>
    constructor
    · intro hz
      rw [legendreUnitDeriv_zero_right, eval_mul, eval_C, eval_pow, eval_sub, eval_pow,
        eval_X] at hz
      have hfac : ((n - 1)! : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero)
      exact absurd hz (mul_ne_zero hfac (pow_ne_zero _ (by norm_num)))
    · intro hodd; exact absurd hodd (by decide)
  | succ k' =>
    rw [legendreUnitDeriv_eval_half_eq_zero_iff (n := n - 1) (k := k') (by omega)]
    exact (Nat.odd_add_one.trans Nat.not_odd_iff_even).symm

end RemarkAndLemmaZeroes

end Papers.arxiv_2606_22646
