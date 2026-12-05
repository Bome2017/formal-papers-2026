module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Appendix: Probing-Ratio Sums and Gaussian One-Sided Moments

Formalization of Appendix A (`\label{app:stepsize_sums}` and `\label{app:gaussian}`) of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* Even index sets `[T]_2 = {0, 2, ..., T - 2}` and diminishing probing ratios
  `δ_t = 1 / √(t + 1)`.
* Lower and upper bounds on sums of diminishing probing ratios
  (Lemma A.1, `\eqref{eq:sum_delta_lower}` and
  `\eqref{eq:sum_delta_sq_upper}`).
* Isotropic Gaussian `scaledGaussian p` modeling `N(0, (1 / p) I_p)` on
  `EuclideanSpace ℝ (Fin p)` and its second moment, one-sided directional expectation, and
  half-space second moment (Lemma A.2,
  `\eqref{eq:descent_product}` and `\eqref{eq:descent_norm}`).

## Main declarations

* `Papers.arxiv_2608_08979.evenIndices`: the finite set `{0, 2, ..., T - 2}` for `T : ℕ`.
* `Papers.arxiv_2608_08979.diminishingRatio`: the diminishing probing ratio `1 / √(t + 1)`.
* `Papers.arxiv_2608_08979.sum_diminishingRatio_ge`,
  `Papers.arxiv_2608_08979.sum_diminishingRatio_sq_le`: Lemma A.1.
* `Papers.arxiv_2608_08979.scaledGaussian`: the centered isotropic Gaussian `N(0, (1 / p) I_p)`
  on `EuclideanSpace ℝ (Fin p)`.
* `Papers.arxiv_2608_08979.integral_norm_sq_scaledGaussian`,
  `Papers.arxiv_2608_08979.integral_posPart_neg_inner_scaledGaussian`,
  `Papers.arxiv_2608_08979.integral_norm_sq_indicator_inner_neg_scaledGaussian`:
  Lemma A.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_08979

/-! ### Even Index Sets and Diminishing Probing-Ratio Sums -/

section EvenIndices

/-- The set `[T]_2 = {0, 2, ..., T - 2}` of nonnegative even indices strictly less than `T`. -/
def evenIndices (T : ℕ) : Finset ℕ :=
  (Finset.range (T / 2)).image (2 * ·)

/-- Defining formula for `evenIndices`. -/
theorem evenIndices_def (T : ℕ) : evenIndices T = (Finset.range (T / 2)).image (2 * ·) := rfl

/-- Membership characterization for `evenIndices`. -/
@[simp, grind =]
theorem mem_evenIndices_iff {T t : ℕ} :
    t ∈ evenIndices T ↔ Even t ∧ t < 2 * (T / 2) := by
  rw [evenIndices_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    exact ⟨even_two_mul k, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    refine ⟨k, Finset.mem_range.mpr (by omega), by ring⟩

/-- Membership characterization for `evenIndices` when `T` is even. -/
theorem mem_evenIndices_iff_of_even {T t : ℕ} (hT : Even T) :
    t ∈ evenIndices T ↔ Even t ∧ t < T := by
  rw [mem_evenIndices_iff, Nat.two_mul_div_two_of_even hT]

/-- For `T ≥ 2`, `0` belongs to `evenIndices T`. -/
theorem zero_mem_evenIndices {T : ℕ} (hT : 2 ≤ T) : 0 ∈ evenIndices T := by
  rw [mem_evenIndices_iff]
  exact ⟨Even.zero, by omega⟩

/-- For `T ≥ 2`, `evenIndices T` is nonempty. -/
theorem evenIndices_nonempty {T : ℕ} (hT : 2 ≤ T) : (evenIndices T).Nonempty :=
  ⟨0, zero_mem_evenIndices hT⟩

/-- Cardinality of `evenIndices T` equals `T / 2`. -/
@[simp]
theorem card_evenIndices (T : ℕ) : (evenIndices T).card = T / 2 := by
  rw [evenIndices_def, Finset.card_image_of_injective _ (mul_right_injective₀ (by decide)),
    Finset.card_range]

/-- Summing over `evenIndices T` equals summing over `k < T / 2` evaluated at `2 * k`. -/
theorem sum_evenIndices_eq (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ evenIndices T, f t = ∑ k ∈ Finset.range (T / 2), f (2 * k) := by
  rw [evenIndices_def, Finset.sum_image]
  intro a _ b _ hab
  exact mul_left_cancel₀ (by decide) hab

/-- Pairing consecutive even and odd terms recovers the full sum over `Finset.range T` for even
`T`. -/
theorem sum_evenIndices_add_odd {T : ℕ} (hT : Even T) (f : ℕ → ℝ) :
    ∑ t ∈ evenIndices T, (f t + f (t + 1)) = ∑ t ∈ Finset.range T, f t := by
  rw [sum_evenIndices_eq]
  obtain ⟨m, rfl⟩ := hT
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : m + 1 + (m + 1) = (m + m) + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    ring_nf

end EvenIndices

section DiminishingSums

/-- Diminishing probing ratio `δ_t = 1 / √(t + 1)`. -/
def diminishingRatio (t : ℕ) : ℝ :=
  1 / √((t : ℝ) + 1)

/-- Defining formula for `diminishingRatio`. -/
theorem diminishingRatio_def (t : ℕ) : diminishingRatio t = 1 / √((t : ℝ) + 1) := rfl

/-- Evaluation formula for `diminishingRatio`. -/
@[simp, grind =]
theorem diminishingRatio_apply (t : ℕ) : diminishingRatio t = 1 / √((t : ℝ) + 1) := rfl

/-- Positivity of `diminishingRatio t`. -/
theorem diminishingRatio_pos (t : ℕ) : 0 < diminishingRatio t := by
  rw [diminishingRatio_def]
  positivity

/-- Nonnegativity of `diminishingRatio t`. -/
theorem diminishingRatio_nonneg (t : ℕ) : 0 ≤ diminishingRatio t :=
  (diminishingRatio_pos t).le

/-- Monotonicity (antitone) of `diminishingRatio`. -/
theorem diminishingRatio_antitone : Antitone diminishingRatio := by
  intro i j hij
  rw [diminishingRatio_def, diminishingRatio_def, one_div_le_one_div
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
  exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma integral_inv_sqrt_two_mul_add_one (m : ℕ) :
    ∫ x in (0 : ℝ)..(m : ℝ), (1 : ℝ) / √(2 * x + 1) = √(2 * (m : ℝ) + 1) - 1 := by
  let F : ℝ → ℝ := fun x ↦ √(2 * x + 1)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (m : ℝ),
      HasDerivAt F ((1 : ℝ) / √(2 * x + 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hx
    have hpos : 2 * x + 1 ≠ 0 := by linarith [hx.1]
    have hinner : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
    have hsqrt := HasDerivAt.sqrt hinner hpos
    refine hsqrt.congr_deriv ?_
    have hsqpos : 0 < √(2 * x + 1) := Real.sqrt_pos.mpr (by linarith [hx.1])
    field_simp
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / √(2 * x + 1)) (Set.uIcc 0 (m : ℝ)) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuous_const.mul continuous_id |>.add continuous_const).sqrt.continuousOn
    · intro x hx
      rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hx
      exact (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [F]

private lemma inv_two_mul_add_one_le_integral {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
      ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 : ℝ) / (2 * x) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let c : ℝ := 2 * (k : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let L : ℝ → ℝ := fun x ↦ 1 / c - (2 / c ^ 2) * (x - ((k : ℝ) + 1 / 2))
  have hL_le : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), L x ≤ 1 / (2 * x) := by
    intro x hx
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    have hid : 1 / (2 * x) - L x = (c - 2 * x) ^ 2 / (2 * x * c ^ 2) := by
      dsimp only [L]
      field_simp
      ring
    have hnonneg : 0 ≤ (c - 2 * x) ^ 2 / (2 * x * c ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hL_int : IntervalIntegrable L volume (k : ℝ) ((k : ℝ) + 1) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hR_int : IntervalIntegrable (fun x : ℝ ↦ 1 / (2 * x)) volume (k : ℝ) ((k : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.div continuousOn_const (continuous_const.mul continuous_id).continuousOn ?_
    intro x hx
    linarith [hx.1, hk_pos]
  have hmono := intervalIntegral.integral_mono_on (by linarith) hL_int hR_int hL_le
  have hL_eval : ∫ x in (k : ℝ)..((k : ℝ) + 1), L x = 1 / c := by
    let F : ℝ → ℝ := fun x ↦ x / c - (x - ((k : ℝ) + 1 / 2)) ^ 2 / c ^ 2
    have hF_deriv : ∀ x ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1), HasDerivAt F (L x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ y / c) (1 / c) x :=
        (hasDerivAt_id x).div_const c
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - ((k : ℝ) + 1 / 2)) ^ 2 / c ^ 2)
          (2 * (x - ((k : ℝ) + 1 / 2)) ^ (2 - 1) * 1 / c ^ 2) x :=
        (((hasDerivAt_id x).sub_const _).pow 2).div_const _
      refine (h1.sub h2).congr_deriv ?_
      dsimp only [L]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hL_int]
    dsimp only [F]
    ring
  exact hL_eval ▸ hmono

/-- Lower bound for the sum of diminishing probing ratios: for even `T ≥ 2`,
`∑_{t ∈ [T]_2} δ_t ≥ √T / (√2 + 1)`. -/
theorem sum_diminishingRatio_ge {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T) :
    √(T : ℝ) / (√2 + 1) ≤ ∑ t ∈ evenIndices T, diminishingRatio t := by
  rw [sum_evenIndices_eq]
  let m := T / 2
  have hm_eq : (2 : ℝ) * m = T := by
    exact_mod_cast Nat.two_mul_div_two_of_even hTeven
  let f : ℝ → ℝ := fun x ↦ 1 / √(2 * x + 1)
  have hf_anti : AntitoneOn f (Set.Icc 0 (0 + (m : ℝ))) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hx0 : 0 < 2 * x + 1 := by linarith [hx.1]
    have hy0 : 0 < 2 * y + 1 := by linarith [hy.1]
    rw [one_div_le_one_div (Real.sqrt_pos.mpr hy0) (Real.sqrt_pos.mpr hx0)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcomp := AntitoneOn.integral_le_sum hf_anti
  simp only [zero_add] at hcomp
  have hsum_eq : ∑ i ∈ Finset.range m, f (i : ℝ) =
      ∑ k ∈ Finset.range (T / 2), diminishingRatio (2 * k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f]
  rw [hsum_eq] at hcomp
  have hint : ∫ x in (0 : ℝ)..(m : ℝ), f x = √((T : ℝ) + 1) - 1 := by
    rw [integral_inv_sqrt_two_mul_add_one m, hm_eq]
  rw [hint] at hcomp
  refine le_trans ?_ hcomp
  have hT_pos : (0 : ℝ) < T := by positivity
  have hid : (√((T : ℝ) + 1) - 1) * (√((T : ℝ) + 1) + 1) = (T : ℝ) := by
    have hsq : √((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt (by positivity)
    linarith
  have hle_den : √((T : ℝ) + 1) + 1 ≤ (√2 + 1) * √(T : ℝ) := by
    have h1 : √((T : ℝ) + 1) ≤ √(2 * (T : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : T + 1 ≤ 2 * T))
    have h2 : √(2 * (T : ℝ)) = √2 * √(T : ℝ) := Real.sqrt_mul (by norm_num) _
    have h3 : (1 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ T))
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    √(T : ℝ) = (√(T : ℝ) * √(T : ℝ)) / √(T : ℝ) := by
      rw [mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hT_pos)]
    _ = (T : ℝ) / √(T : ℝ) := by rw [Real.mul_self_sqrt hT_pos.le]
    _ = ((√((T : ℝ) + 1) - 1) * (√((T : ℝ) + 1) + 1)) / √(T : ℝ) := by rw [hid]
    _ ≤ ((√((T : ℝ) + 1) - 1) * ((√2 + 1) * √(T : ℝ))) / √(T : ℝ) := by
      gcongr
      exact sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith))
    _ = (√((T : ℝ) + 1) - 1) * (√2 + 1) := by
      have : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
      field_simp

/-- Upper bound for the sum of diminishing probing ratios over `[T]_2`:
`∑_{t ∈ [T]_2} δ_t ≤ 2 √T`. -/
theorem sum_diminishingRatio_le (T : ℕ) :
    ∑ t ∈ evenIndices T, diminishingRatio t ≤ 2 * √(T : ℝ) := by
  rw [sum_evenIndices_eq]
  rcases Nat.eq_zero_or_pos (T / 2) with hm0 | hm_pos
  · simp [hm0]
  have hT_ge : 2 ≤ T := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [hn, Finset.sum_range_succ']
  simp only [mul_zero, Nat.cast_zero, zero_add, diminishingRatio_def, Real.sqrt_one, div_one]
  let f : ℝ → ℝ := fun x ↦ 1 / √(2 * x + 1)
  have hf_anti : AntitoneOn f (Set.Icc 0 (0 + (n : ℝ))) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hx0 : 0 < 2 * x + 1 := by linarith [hx.1]
    have hy0 : 0 < 2 * y + 1 := by linarith [hy.1]
    rw [one_div_le_one_div (Real.sqrt_pos.mpr hy0) (Real.sqrt_pos.mpr hx0)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcomp := AntitoneOn.sum_le_integral hf_anti
  simp only [zero_add] at hcomp
  have hsum_eq : ∑ i ∈ Finset.range n, f ((i + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range n, diminishingRatio (2 * (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f, Nat.cast_add, Nat.cast_mul, mul_add]
  have hint : ∫ x in (0 : ℝ)..(n : ℝ), f x = √(2 * (n : ℝ) + 1) - 1 :=
    integral_inv_sqrt_two_mul_add_one n
  have hsum_bd : ∑ k ∈ Finset.range n, diminishingRatio (2 * (k + 1)) ≤
      √(2 * (n : ℝ) + 1) - 1 := by
    rw [← hsum_eq, ← hint]
    exact hcomp
  have hm1_cast : 2 * (n : ℝ) + 1 ≤ T := by
    have : 2 * n + 1 ≤ T := by omega
    exact_mod_cast this
  have hsqrt : √(2 * (n : ℝ) + 1) ≤ √(T : ℝ) := Real.sqrt_le_sqrt hm1_cast
  have h1 : (1 : ℝ) ≤ √(T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ T))
  have hsum_raw : ∑ k ∈ Finset.range n, (1 : ℝ) / √(↑(2 * (k + 1)) + 1) =
      ∑ k ∈ Finset.range n, diminishingRatio (2 * (k + 1)) := rfl
  linarith

/-- Upper bound for the sum of squared diminishing probing ratios: for `T ≥ 2`,
`∑_{t ∈ [T]_2} δ_t^2 ≤ 1 + (1 / 2) log T`. -/
theorem sum_diminishingRatio_sq_le {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 ≤ 1 + (1 / 2 : ℝ) * Real.log (T : ℝ) := by
  rw [sum_evenIndices_eq]
  let m := T / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hsum_sq : ∀ k : ℕ, diminishingRatio (2 * k) ^ 2 = 1 / (2 * (k : ℝ) + 1) := fun k ↦ by
    rw [diminishingRatio_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  simp_rw [hsum_sq]
  have hsplit : ∑ k ∈ Finset.range m, (1 : ℝ) / (2 * (k : ℝ) + 1) =
      1 + ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    norm_num
  rw [hsplit]
  have hbound_Ico : ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
      ∑ k ∈ Finset.Ico 1 m, ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 : ℝ) / (2 * x) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact inv_two_mul_add_one_le_integral (Finset.mem_Ico.mp hk).1
  have hadj_int : ∀ k ∈ Set.Ico 1 m,
      IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / (2 * x)) volume (k : ℝ) ↑(k + 1) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : k ≤ k + 1))]
    refine ContinuousOn.div continuousOn_const (continuous_const.mul continuous_id).continuousOn ?_
    intro x hx
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    linarith [hx.1, hk_pos]
  have hadj : ∑ k ∈ Finset.Ico 1 m, ∫ x in (k : ℝ)..((k : ℝ) + 1), (1 : ℝ) / (2 * x) =
      ∫ x in ((1 : ℕ) : ℝ)..(m : ℝ), (1 : ℝ) / (2 * x) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
        (f := fun x : ℝ ↦ (1 : ℝ) / (2 * x)) (a := (Nat.cast : ℕ → ℝ)) hm_pos hadj_int
  have hint_log : ∫ x in ((1 : ℕ) : ℝ)..(m : ℝ), (1 : ℝ) / (2 * x) =
      (1 / 2 : ℝ) * Real.log (m : ℝ) := by
    have hrew : (fun x : ℝ ↦ (1 : ℝ) / (2 * x)) = fun x ↦ (1 / 2 : ℝ) * x⁻¹ := by
      ext x; ring
    rw [hrew, intervalIntegral.integral_const_mul (1 / 2 : ℝ) (fun x : ℝ ↦ x⁻¹), Nat.cast_one,
      integral_inv_of_pos (a := (1 : ℝ)) (b := (m : ℝ)) zero_lt_one hm_rpos, div_one]
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (T : ℝ) := by
    refine Real.log_le_log hm_rpos ?_
    exact_mod_cast (by omega : m ≤ T)
  linarith

end DiminishingSums

/-! ### Isotropic Gaussian `N(0, (1 / p) I_p)` and One-Sided Moments -/

section GaussianOneSided

/-- Centered isotropic Gaussian measure `N(0, (1 / p) I_p)` on `EuclideanSpace ℝ (Fin p)`. -/
def scaledGaussian (p : ℕ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun z ↦ (√(p : ℝ))⁻¹ • z)

/-- Defining formula for `scaledGaussian`. -/
theorem scaledGaussian_def (p : ℕ) :
    scaledGaussian p =
      (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun z ↦ (√(p : ℝ))⁻¹ • z) := rfl

instance isProbabilityMeasure_scaledGaussian (p : ℕ) :
    IsProbabilityMeasure (scaledGaussian p) := by
  rw [scaledGaussian_def]
  infer_instance

instance isGaussian_scaledGaussian (p : ℕ) :
    IsGaussian (scaledGaussian p) := by
  rw [scaledGaussian_def]
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (√(p : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))
  have hL : (fun z : EuclideanSpace ℝ (Fin p) ↦ (√(p : ℝ))⁻¹ • z) = L := rfl
  rw [hL]
  infer_instance

/-- Characterization of `scaledGaussian p` as `multivariateGaussian 0 ((p : ℝ)⁻¹ • 1)`. -/
theorem scaledGaussian_eq_multivariateGaussian (p : ℕ) :
    scaledGaussian p =
      multivariateGaussian 0 ((p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  apply Measure.ext_of_charFun
  ext t
  have hpsd : ((p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hcf1 : charFun (scaledGaussian p) t =
      Complex.exp (-((p : ℝ)⁻¹ * ‖t‖ ^ 2) / 2) := by
    rw [scaledGaussian_def, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hrew : (fun z : EuclideanSpace ℝ (Fin p) ↦
        Complex.exp (⟪(√(p : ℝ))⁻¹ • z, t⟫ * Complex.I)) =
        fun z ↦ Complex.exp (⟪z, (√(p : ℝ))⁻¹ • t⟫ * Complex.I) := by
      ext z
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [hrew, ← charFun_apply, charFun_stdGaussian]
    have hnorm : ‖(√(p : ℝ))⁻¹ • t‖ ^ 2 = (p : ℝ)⁻¹ * ‖t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [← Complex.ofReal_pow, hnorm]
    push_cast
    ring
  have hdot : t.ofLp ⬝ᵥ ((p : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec t.ofLp =
      (p : ℝ)⁻¹ * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hcf1, charFun_multivariateGaussian hpsd]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hdot, neg_div]
  push_cast
  rfl

private lemma integral_id_scaledGaussian (p : ℕ) :
    ∫ v, v ∂scaledGaussian p = 0 := by
  rw [scaledGaussian_def, integral_map (by fun_prop) (by fun_prop), integral_smul,
    integral_id_stdGaussian, smul_zero]

/-- Negation preserves `scaledGaussian p`. -/
theorem map_neg_scaledGaussian (p : ℕ) :
    (scaledGaussian p).map (fun v ↦ -v) = scaledGaussian p :=
  IsGaussian.map_neg_eq_self (μ := scaledGaussian p) (integral_id_scaledGaussian p)

/-- Any nonzero vector has almost surely nonzero inner product with `v ~ scaledGaussian p`. -/
theorem ae_inner_ne_zero_scaledGaussian {p : ℕ} [NeZero p]
    {g : EuclideanSpace ℝ (Fin p)} (hg : g ≠ 0) :
    ∀ᵐ v ∂scaledGaussian p, ⟪g, v⟫ ≠ 0 := by
  rw [scaledGaussian_def, ae_map_iff (by fun_prop)]
  · filter_upwards [ProbabilityTheory.ae_inner_ne_zero_stdGaussian hg] with z hz
    have hp : (√(p : ℝ))⁻¹ ≠ 0 := by
      rw [ne_eq, inv_eq_zero]
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))).ne'
    rw [real_inner_smul_right]
    exact mul_ne_zero hp hz
  · exact (measurableSet_singleton (0 : ℝ)).preimage
      ((continuous_const.inner continuous_id).measurable) |>.compl

/-- Second moment of `‖v‖` for `v ~ N(0, (1 / p) I_p)` with `p ≥ 1`: `E[‖v‖^2] = 1`. -/
theorem integral_norm_sq_scaledGaussian (p : ℕ) [NeZero p] :
    ∫ v, ‖v‖ ^ 2 ∂scaledGaussian p = 1 := by
  rw [scaledGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  have hnorm : (fun z : EuclideanSpace ℝ (Fin p) ↦ ‖(√(p : ℝ))⁻¹ • z‖ ^ 2) =
      fun z ↦ (p : ℝ)⁻¹ * ∑ i : Fin p, (z i) ^ 2 := by
    ext z
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg p), EuclideanSpace.real_norm_sq_eq]
  have hint_coord : ∀ i : Fin p,
      Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ (z i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := fun i ↦ by
    have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) 2
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
      refine (IsGaussian.memLp_two_id
        (μ := stdGaussian (EuclideanSpace ℝ (Fin p)))).mono (by fun_prop) ?_
      filter_upwards with z
      simpa only [id_eq, Real.norm_eq_abs] using PiLp.norm_apply_le z i
    simpa [pow_two] using hmem.integrable_sq
  have hval_coord : ∀ i : Fin p,
      ∫ z : EuclideanSpace ℝ (Fin p), (z i) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin p)) = 1 := by
    intro i
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) = gaussianReal 0 1 := by
      have heq := measurePreserving_eval_multivariateGaussian (ι := Fin p)
        (μ := 0) (S := 1) Matrix.PosSemidef.one (i := i) |>.map_eq
      simpa using heq
    calc
      ∫ z, (z i) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin p))
          = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
        rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = 1 := by simp [TauCeti.Probability.integral_sq_gaussianReal]
  rw [hnorm, integral_const_mul, integral_finsetSum _ (fun i _ ↦ hint_coord i)]
  simp_rw [hval_coord]
  simp [NeZero.ne p]

/-- First-moment norm bound `E[‖v‖] ≤ 1` for `v ~ N(0, (1 / p) I_p)`. -/
theorem integral_norm_scaledGaussian_le_one (p : ℕ) [NeZero p] :
    ∫ v, ‖v‖ ∂scaledGaussian p ≤ 1 := by
  have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖) (scaledGaussian p) :=
    (IsGaussian.integrable_id (μ := scaledGaussian p)).norm
  have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖ ^ 2) (scaledGaussian p) :=
    (IsGaussian.memLp_two_id (μ := scaledGaussian p)).norm.integrable_sq
  set c : ℝ := ∫ v, ‖v‖ ∂scaledGaussian p
  have hint_sub : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖ ^ 2 - 2 * c * ‖v‖)
      (scaledGaussian p) :=
    hint2.sub (hint1.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ v, ((‖v‖ ^ 2 - 2 * c * ‖v‖) + c ^ 2) ∂scaledGaussian p :=
    integral_nonneg fun v ↦ by
      have : (‖v‖ - c) ^ 2 = (‖v‖ ^ 2 - 2 * c * ‖v‖) + c ^ 2 := by ring
      rw [← this]
      exact sq_nonneg _
  rw [integral_add hint_sub (integrable_const (c ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_norm_sq_scaledGaussian] at hnonneg
  have hsq : c ^ 2 ≤ 1 := by nlinarith
  have hc_nonneg : 0 ≤ c := integral_nonneg fun v ↦ norm_nonneg v
  nlinarith

/-- One-sided directional expectation: for `v ~ N(0, (1 / p) I_p)` and any
`g : EuclideanSpace ℝ (Fin p)`, `E[(-⟪g, v⟫)_+] = ‖g‖ / √(2 π p)`. -/
theorem integral_posPart_neg_inner_scaledGaussian {p : ℕ} [NeZero p]
    (g : EuclideanSpace ℝ (Fin p)) :
    ∫ v, max (-⟪g, v⟫) 0 ∂scaledGaussian p = ‖g‖ / √(2 * Real.pi * p) := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ g
  have hmap : (scaledGaussian p).map L =
      gaussianReal 0 ((‖g‖ ^ 2 / (p : ℝ)).toNNReal) := by
    rw [scaledGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : L ∘ (fun z : EuclideanSpace ℝ (Fin p) ↦ (√(p : ℝ))⁻¹ • z) =
        ((√(p : ℝ))⁻¹ • L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) := by
      ext z
      simp [L, real_inner_smul_right]
    rw [hcomp, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    have hvar : ‖(√(p : ℝ))⁻¹ • L‖ ^ 2 = ‖g‖ ^ 2 / (p : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), innerSL_apply_norm, inv_mul_eq_div]
    rw [hvar]
  have hLHS : ∫ v, max (-⟪g, v⟫) 0 ∂scaledGaussian p =
      ∫ x : ℝ, max (-x) 0 ∂(scaledGaussian p).map L := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hLHS, hmap]
  let v : ℝ≥0 := (‖g‖ ^ 2 / (p : ℝ)).toNNReal
  have hsym : ∫ x : ℝ, max (-x) 0 ∂gaussianReal 0 v = ∫ x : ℝ, max x 0 ∂gaussianReal 0 v := by
    have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by simp
    calc
      ∫ x : ℝ, max (-x) 0 ∂gaussianReal 0 v
          = ∫ x : ℝ, max x 0 ∂(gaussianReal 0 v).map (fun x : ℝ ↦ -x) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x : ℝ, max x 0 ∂gaussianReal 0 v := by rw [hneg]
  have hint_pos : Integrable (fun x : ℝ ↦ max x 0) (gaussianReal 0 v) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono
      (by fun_prop) (ae_of_all _ fun x ↦ by simp [abs_le, le_abs_self])
  have hint_neg : Integrable (fun x : ℝ ↦ max (-x) 0) (gaussianReal 0 v) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono
      (by fun_prop) (ae_of_all _ fun x ↦ by simp [abs_le, neg_le_abs])
  have hsum : ∫ x : ℝ, max (-x) 0 ∂gaussianReal 0 v + ∫ x : ℝ, max x 0 ∂gaussianReal 0 v =
      ∫ x : ℝ, |x| ∂gaussianReal 0 v := by
    rw [← integral_add hint_neg hint_pos]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases le_total x 0 with hx | hx <;> simp [abs_of_nonpos, abs_of_nonneg, hx]
  have habs : ∫ x : ℝ, |x| ∂gaussianReal 0 v = √(2 * (‖g‖ ^ 2 / (p : ℝ)) / Real.pi) := by
    rw [TauCeti.Probability.integral_abs_gaussianReal v, Real.coe_toNNReal _ (by positivity)]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hcalc : √(2 * (‖g‖ ^ 2 / (p : ℝ)) / Real.pi) / 2 = ‖g‖ / √(2 * Real.pi * p) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  change ∫ x : ℝ, max (-x) 0 ∂gaussianReal 0 v = ‖g‖ / √(2 * Real.pi * p)
  linarith

/-- Half-space second moment: for `v ~ N(0, (1 / p) I_p)` with `p ≥ 1` and `g ≠ 0`,
`E[‖v‖^2 1_{⟪g, v⟫ < 0}] = 1 / 2`. -/
theorem integral_norm_sq_indicator_inner_neg_scaledGaussian {p : ℕ} [NeZero p]
    {g : EuclideanSpace ℝ (Fin p)} (hg : g ≠ 0) :
    ∫ v, (if ⟪g, v⟫ < 0 then ‖v‖ ^ 2 else 0) ∂scaledGaussian p = 1 / 2 := by
  let fNeg : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ if ⟪g, v⟫ < 0 then ‖v‖ ^ 2 else 0
  let fPos : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ if 0 < ⟪g, v⟫ then ‖v‖ ^ 2 else 0
  have hfNeg_meas : Measurable fNeg := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
  have hfPos_meas : Measurable fPos := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  have hnorm_int : Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖ ^ 2) (scaledGaussian p) :=
    (IsGaussian.memLp_two_id (μ := scaledGaussian p)).norm.integrable_sq
  have hfNeg_int : Integrable fNeg (scaledGaussian p) := by
    refine hnorm_int.mono hfNeg_meas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    by_cases h : ⟪g, v⟫ < 0 <;> simp [fNeg, h]
  have hfPos_int : Integrable fPos (scaledGaussian p) := by
    refine hnorm_int.mono hfPos_meas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    by_cases h : 0 < ⟪g, v⟫ <;> simp [fPos, h]
  have hsym : ∫ v, fNeg v ∂scaledGaussian p = ∫ v, fPos v ∂scaledGaussian p := by
    have hcomp : ∀ v : EuclideanSpace ℝ (Fin p), fNeg (-v) = fPos v := fun v ↦ by
      simp [fNeg, fPos, inner_neg_right, norm_neg]
    calc
      ∫ v, fNeg v ∂scaledGaussian p
          = ∫ v, fNeg v ∂(scaledGaussian p).map (fun v ↦ -v) := by
        rw [map_neg_scaledGaussian]
      _ = ∫ v, fNeg (-v) ∂scaledGaussian p :=
        integral_map (by fun_prop) hfNeg_meas.aestronglyMeasurable
      _ = ∫ v, fPos v ∂scaledGaussian p := by simp_rw [hcomp]
  have hae : (fun v ↦ fNeg v + fPos v) =ᵐ[scaledGaussian p] (fun v ↦ ‖v‖ ^ 2) := by
    filter_upwards [ae_inner_ne_zero_scaledGaussian hg] with v hv
    rcases lt_trichotomy ⟪g, v⟫ 0 with hlt | heq | hgt
    · simp [fNeg, fPos, hlt, hlt.not_gt]
    · exact absurd heq hv
    · simp [fNeg, fPos, hgt, hgt.not_gt]
  have hsum : ∫ v, fNeg v ∂scaledGaussian p + ∫ v, fPos v ∂scaledGaussian p =
      ∫ v, ‖v‖ ^ 2 ∂scaledGaussian p := by
    rw [← integral_add hfNeg_int hfPos_int, integral_congr_ae hae]
  rw [integral_norm_sq_scaledGaussian] at hsum
  linarith

/-- Square-integrability of the identity on `scaledGaussian p`. -/
theorem memLp_two_id_scaledGaussian (p : ℕ) :
    MemLp (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) 2 (scaledGaussian p) :=
  IsGaussian.memLp_two_id

/-- Integrability of `‖v‖` under `scaledGaussian p`. -/
theorem integrable_norm_scaledGaussian (p : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ ‖v‖) (scaledGaussian p) :=
  (IsGaussian.integrable_id (μ := scaledGaussian p)).norm

end GaussianOneSided

end Papers.arxiv_2608_08979

end
