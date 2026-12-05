module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Critical Slicing Blow-Up Lemma (Lemma 3.2)

Slicing-method blow-up upper bounds for the critical logarithmic double integral inequality
arising in the functional method for 1D semilinear wave equations with spatial-derivative
nonlinearity.

## Main declarations

- `slicingLimitConst`: infinite product $\prod_{k=1}^{\infty} (1 + 2^{-k})$ controlling the
  dyadic slicing domain shift, together with `multipliable_slicingFactors`,
  `slicingLimitConst_pos`, `one_lt_slicingLimitConst`, and `finprod_le_slicingLimitConst`.
- `lem3Const`: critical blow-up constant $D(B, p, c, z)$.
- `lem3_critical_blowup`: critical slicing blow-up upper bound on $[R, T)$ for $-1 < z + c p$
  with exact constant $D(B, p, c, z)$ under $0 \le z$ and $0 < x + z + 1 + (c - b)(p - 1)$.

## Source correspondence

- `arXiv:2605.07310`, Section 3, Lemma 3.2 (`\label{lem3}`, `LRST_arXiv.tex:769-796`, quoting
  Theorem 1 in `\cite{SST2025}`): `slicingLimitConst`, `lem3Const`, `lem3_critical_blowup`.

## Formalization Notes

In Lemma 3.2 (`\label{lem3}`, `LRST_arXiv.tex:769-796`):
1. The exponent denominator in `\eqref{seq*}` line 789 writes `s + z + 1 + (c - b)(p - 1)`
   (typographical slip for `x + z + 1 + (c - b)(p - 1)`) and omits the positivity condition
   `0 < x + z + 1 + (c - b)(p - 1)`.
2. The statement omits `0 ≤ z`. Without `0 ≤ z`, monotonicity of
   `(log (r / R_n)) ^ z ≤ (log (r / R)) ^ z` reverses for `z < 0`, and parameter choices such as
   `p = 2, a = 1, b = 0, c = 1000, x = 0, y = -3, z = -1000, A = 1, B = 400` admit continuous
   subsolutions on `[R, T]` beyond the stated upper bound (see `Errata.lean` and
   `README.md#formalization-notes`).
   Note that when `0 ≤ z` and `-1 < z + c * p < 0`, we have `c < 0`, which forces `T ≤ R` by
   boundedness of `H` near `R⁺`, so the exact constant `lem3Const` holds for all `-1 < z + c * p`.
   In Section 3, Lemma 3.2 is applied with `z = 0, c = 1, x = -(p - 1)`, where both omitted
   conditions hold.
-/

public section

namespace Papers.arxiv_2605_07310

open Filter MeasureTheory Set intervalIntegral
open scoped Interval

/-! ### Private recurrence helpers -/

private lemma log_seq_lower {u : ℕ → ℝ} {p α β : ℝ} (hp : 1 < p)
    (hrec : ∀ n, u (n + 1) ≥ p * u n - (n + 1 : ℝ) * α + β) (n : ℕ) :
    u n ≥ p ^ n * (u 0 - (p * α / (p - 1) ^ 2 - β / (p - 1))) +
      n * (α / (p - 1)) + (p * α / (p - 1) ^ 2 - β / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hshift : ∀ k, u k - (k * c₁ + c₀) ≥ p ^ k * (u 0 - c₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hrec k
      have hp0 : 0 ≤ p := by linarith
      have hmul : p * (u k - (k * c₁ + c₀)) ≥ p * (p ^ k * (u 0 - c₀)) :=
        mul_le_mul_of_nonneg_left ih hp0
      have hid : ((k + 1 : ℕ) : ℝ) * c₁ + c₀ =
          p * (k * c₁ + c₀) - (k + 1 : ℝ) * α + β := by
        simp only [Nat.cast_add, Nat.cast_one, c₁, c₀]
        field_simp [hp1]
        ring
      rw [pow_succ']
      linarith
  linarith [hshift n]

private lemma blowup_contradiction_of_log_bound {p γ c₁ c₀ Hval : ℝ} (hp : 1 < p)
    (hγ : 0 < γ) (hc₁ : 0 ≤ c₁)
    (hbd : ∀ n : ℕ, 1 ≤ n → Real.exp (p ^ n * γ + n * c₁ + c₀) ≤ Hval) : False := by
  have htend : Tendsto (fun n : ℕ ↦ p ^ n * γ + c₀) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const hγ).atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Real.tendsto_exp_atTop.comp htend).eventually_gt_atTop Hval
    |>.exists_forall_of_atTop
  have hle := hbd (max N 1) (le_max_right N 1)
  have hlt := hN (max N 1) (le_max_left N 1)
  have hpow_ge : p ^ (max N 1) * γ + c₀ ≤ p ^ (max N 1) * γ + (max N 1 : ℕ) * c₁ + c₀ := by
    have hnn : 0 ≤ ((max N 1 : ℕ) : ℝ) * c₁ := mul_nonneg (Nat.cast_nonneg _) hc₁
    linarith
  exact (hlt.trans_le ((Real.exp_le_exp.mpr hpow_ge).trans hle)).false

/-! ### Critical slicing constants and product bounds -/

/-- Infinite product constant $\prod_{k=1}^\infty (1 + 2^{-k})$ controlling the dyadic slicing
domain shift. -/
noncomputable def slicingLimitConst : ℝ :=
  ∏' k : ℕ, (1 + (2 : ℝ)⁻¹ ^ (k + 1))

lemma slicingLimitConst_def :
    slicingLimitConst = ∏' k : ℕ, (1 + (2 : ℝ)⁻¹ ^ (k + 1)) := by
  rfl

/-- Multipliability of the dyadic slicing factors $1 + 2^{-(k+1)}$. -/
lemma multipliable_slicingFactors :
    Multipliable (fun k : ℕ ↦ (1 : ℝ) + (2 : ℝ)⁻¹ ^ (k + 1)) := by
  refine Real.multipliable_one_add_of_summable ?_
  simpa [pow_succ'] using summable_geometric_two.mul_left ((2 : ℝ)⁻¹)

lemma finprod_le_slicingLimitConst (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (i + 1))) ≤ slicingLimitConst := by
  rw [slicingLimitConst_def]
  have hmono : Monotone (fun m : ℕ ↦ ∏ i ∈ Finset.range m, (1 + (2 : ℝ)⁻¹ ^ (i + 1))) :=
    monotone_nat_of_le_succ fun m ↦ by
      rw [Finset.prod_range_succ]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (le_add_of_nonneg_right (by positivity))
  exact hmono.ge_of_tendsto multipliable_slicingFactors.hasProd.tendsto_prod_nat n

lemma one_lt_slicingLimitConst : 1 < slicingLimitConst := by
  calc (1 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ 1 := by norm_num
    _ = ∏ i ∈ Finset.range 1, (1 + (2 : ℝ)⁻¹ ^ (i + 1)) := by simp
    _ ≤ slicingLimitConst := finprod_le_slicingLimitConst 1

lemma slicingLimitConst_pos : 0 < slicingLimitConst :=
  zero_lt_one.trans one_lt_slicingLimitConst

/-- Critical blow-up constant
$$D(B, p, c, z) = 2^{c + \frac{p + (z + 1)(p - 1)}{(p - 1)^2}} p^{\frac{p}{(p - 1)^2}}
\left(\frac{1}{B} \max\left\{c + \frac{z + 1}{p - 1}, c + \frac{z + 1}{p}\right\}\right)
^{\frac{1}{p - 1}}$$
for the critical slicing inequality. -/
noncomputable def lem3Const (B p c z : ℝ) : ℝ :=
  2 ^ (c + (p + (z + 1) * (p - 1)) / (p - 1) ^ 2) * p ^ (p / (p - 1) ^ 2) *
    (B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)) ^ (1 / (p - 1))

lemma lem3Const_def (B p c z : ℝ) :
    lem3Const B p c z =
      2 ^ (c + (p + (z + 1) * (p - 1)) / (p - 1) ^ 2) * p ^ (p / (p - 1) ^ 2) *
        (B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)) ^ (1 / (p - 1)) := by
  rfl

lemma lem3Const_pos {B p c z : ℝ} (hp : 1 < p) (hB : 0 < B) (hzc : -1 < z + c * p) :
    0 < lem3Const B p c z := by
  rw [lem3Const_def]
  have hp_pos : 0 < p := by linarith
  have hmax : 0 < max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) := by
    have h2 : 0 < c + (z + 1) / p := by
      have : p * (c + (z + 1) / p) = z + c * p + 1 := by field_simp [hp_pos.ne']; ring
      nlinarith
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  have h3 : 0 < B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) :=
    mul_pos (inv_pos.mpr hB) hmax
  positivity

/-! ### Private slicing integral and sequence helpers -/

private lemma rpow_tangent_ineq {γ x y : ℝ} (hγ : 1 ≤ γ) (hx : 0 ≤ x) (hy : 0 < y) :
    y ^ γ + γ * y ^ (γ - 1) * (x - y) ≤ x ^ γ := by
  have hconv := convexOn_rpow hγ
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hconv.slope_le_of_hasDerivAt hx hy.le hxy
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at hslope
    linarith
  · simp
  · have hslope := hconv.le_slope_of_hasDerivAt hy.le hx hyx
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hyx)] at hslope
    linarith

private lemma integral_sub_half_mul_exp_neg_nonpos {b : ℝ} (hb : 0 ≤ b) :
    ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v) ≤ 0 := by
  have hsymm : ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v) =
      ∫ v in (0 : ℝ)..b, -(v - b / 2) * Real.exp (-(b - v)) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u - b / 2) * Real.exp (-u)) b (a := 0) (b := b)
    rw [sub_self, sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    ring
  have hadd : 2 * ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v) =
      ∫ v in (0 : ℝ)..b, (v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v))) := by
    have hi1 : IntervalIntegrable (fun v ↦ (v - b / 2) * Real.exp (-v)) volume 0 b :=
      ((continuous_id.sub continuous_const).mul continuous_neg.rexp).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun v ↦ -(v - b / 2) * Real.exp (-(b - v))) volume 0 b :=
      (((continuous_id.sub continuous_const).neg).mul
        (continuous_const.sub continuous_id).neg.rexp).intervalIntegrable _ _
    calc 2 * ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v)
        = (∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v)) +
            ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v) := two_mul _
      _ = (∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v)) +
            ∫ v in (0 : ℝ)..b, -(v - b / 2) * Real.exp (-(b - v)) := by rw [hsymm]
      _ = ∫ v in (0 : ℝ)..b,
            ((v - b / 2) * Real.exp (-v) + -(v - b / 2) * Real.exp (-(b - v))) :=
          (intervalIntegral.integral_add hi1 hi2).symm
      _ = ∫ v in (0 : ℝ)..b, (v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v))) := by
          refine intervalIntegral.integral_congr fun v _ ↦ by ring
  have hneg : ∫ v in (0 : ℝ)..b, (v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v))) ≤ 0 := by
    have h0 : 0 ≤ ∫ v in (0 : ℝ)..b, -((v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v)))) := by
      refine intervalIntegral.integral_nonneg hb fun v _ ↦ ?_
      by_cases hv : v ≤ b / 2
      · have hp : (v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
        linarith
      · push Not at hv
        have hp : (v - b / 2) * (Real.exp (-v) - Real.exp (-(b - v))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
        linarith
    rw [intervalIntegral.integral_neg] at h0
    linarith
  linarith

private lemma slicing_integral_ge_of_one_le {R_n t γ : ℝ} {n : ℕ} (hR : 0 < R_n)
    (hγ : 1 ≤ γ) (ht : R_n * (1 + (2 : ℝ)⁻¹ ^ (n + 1)) ≤ t) :
    (t / 2 ^ (n + 1)) * (Real.log (t / (R_n * (1 + (2 : ℝ)⁻¹ ^ (n + 1))))) ^ γ ≤
      ∫ s in R_n..t, (Real.log (s / R_n)) ^ γ := by
  set u : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (n + 1) ≥ 2 := by
      calc (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ _ _
        _ ≥ 1 * 2 := by gcongr; exact one_le_pow₀ one_le_two
        _ = 2 := one_mul 2
    simpa [u, inv_pow, one_div] using inv_anti₀ zero_lt_two h1
  set δ := Real.log (1 + u)
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  set L := Real.log (t / R_n)
  have hRn_lt_t : R_n < t := lt_of_lt_of_le (lt_mul_of_one_lt_right hR (by linarith)) ht
  have ht_pos : 0 < t := hR.trans hRn_lt_t
  have hδL : δ ≤ L := Real.log_le_log (by positivity) ((le_div_iff₀ hR).mpr (by linarith))
  have hL_pos : 0 < L := hδ_pos.trans_le hδL
  have hL_eq : L - δ = Real.log (t / (R_n * (1 + u))) := by
    simp only [L, δ]
    rw [← Real.log_div (div_pos ht_pos hR).ne' (by positivity), div_div]
  have hsubst : ∫ s in R_n..t, (Real.log (s / R_n)) ^ γ =
      t * ∫ v in (0 : ℝ)..L, (L - v) ^ γ * Real.exp (-v) := by
    have hf_cont : ContinuousOn (fun s ↦ (Real.log (s / R_n)) ^ γ)
        ((fun v ↦ t * Real.exp (-v)) '' [[(0 : ℝ), L]]) := by
      refine ContinuousOn.rpow_const (ContinuousOn.log ?_ ?_) (fun _ _ ↦ Or.inr (by linarith))
      · fun_prop
      · rintro s ⟨v, _, rfl⟩
        exact (div_pos (mul_pos ht_pos (Real.exp_pos _)) hR).ne'
    have hsub := intervalIntegral.integral_comp_mul_deriv'
      (f := fun v ↦ t * Real.exp (-v)) (f' := fun v ↦ -t * Real.exp (-v))
      (g := fun s ↦ (Real.log (s / R_n)) ^ γ) (a := 0) (b := L)
      (fun v _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ t * Real.exp (-x)) (t * (Real.exp (-v) * (-1))) v :=
          ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).const_mul t
        convert hd using 1; ring)
      (by fun_prop) hf_cont
    have hf0 : t * Real.exp (-(0 : ℝ)) = t := by simp
    have hfL : t * Real.exp (-L) = R_n := by
      simp only [L, Real.exp_neg, Real.exp_log (div_pos ht_pos hR)]
      field_simp [hR.ne', ht_pos.ne']
    rw [hf0, hfL, integral_symm R_n t] at hsub
    have hlhs : (∫ v in (0 : ℝ)..L, ((fun s ↦ (Real.log (s / R_n)) ^ γ) ∘
        fun v ↦ t * Real.exp (-v)) v * (-t * Real.exp (-v))) =
        -t * ∫ v in (0 : ℝ)..L, (L - v) ^ γ * Real.exp (-v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [Function.comp_apply]
      have hlog : Real.log (t * Real.exp (-v) / R_n) = L - v := by
        rw [mul_div_right_comm, Real.log_mul (div_pos ht_pos hR).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        simp only [L]; ring
      rw [hlog]; ring
    rw [hlhs] at hsub
    linarith
  set b := min L (2 * δ)
  have hb_nonneg : 0 ≤ b := le_min hL_pos.le (by linarith)
  have hb_le_L : b ≤ L := min_le_left _ _
  have hb_le_2δ : b ≤ 2 * δ := min_le_right _ _
  have hmid_pos : 0 < L - b / 2 := by linarith
  have h_restrict : ∫ v in (0 : ℝ)..b, (L - v) ^ γ * Real.exp (-v) ≤
      ∫ v in (0 : ℝ)..L, (L - v) ^ γ * Real.exp (-v) := by
    refine intervalIntegral.integral_mono_interval le_rfl hb_nonneg hb_le_L ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hv.2]) _) (Real.exp_nonneg _)
    · exact (((continuousOn_const.sub continuousOn_id).rpow_const
        (fun _ _ ↦ Or.inr (by linarith))).mul continuousOn_neg.rexp).intervalIntegrable
  have h_tangent : (1 - Real.exp (-b)) * (L - b / 2) ^ γ ≤
      ∫ v in (0 : ℝ)..b, (L - v) ^ γ * Real.exp (-v) := by
    set C₀ := (L - b / 2) ^ γ
    set C₁ := γ * (L - b / 2) ^ (γ - 1)
    have hC₁_nonneg : 0 ≤ C₁ := by positivity
    have hpt : ∀ v ∈ Icc 0 b,
        C₀ * Real.exp (-v) - C₁ * ((v - b / 2) * Real.exp (-v)) ≤
          (L - v) ^ γ * Real.exp (-v) := by
      intro v hv
      have htan := rpow_tangent_ineq hγ (x := L - v) (y := L - b / 2)
        (by linarith [hv.2]) hmid_pos
      have hsub : (L - v) - (L - b / 2) = -(v - b / 2) := by ring
      rw [hsub] at htan
      have hmul := mul_le_mul_of_nonneg_right htan (Real.exp_pos (-v)).le
      linarith
    have hi_left : IntervalIntegrable
        (fun v ↦ C₀ * Real.exp (-v) - C₁ * ((v - b / 2) * Real.exp (-v))) volume 0 b :=
      ((continuous_const.mul continuous_neg.rexp).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).mul
          continuous_neg.rexp))).intervalIntegrable _ _
    have hi_right : IntervalIntegrable (fun v ↦ (L - v) ^ γ * Real.exp (-v)) volume 0 b :=
      (((continuous_const.sub continuous_id).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul continuous_neg.rexp).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hb_nonneg hi_left hi_right hpt
    have hexp_int : ∫ v in (0 : ℝ)..b, Real.exp (-v) = 1 - Real.exp (-b) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := b)
        (f := fun v ↦ -Real.exp (-v)) (f' := fun v ↦ Real.exp (-v))
        (fun v _ ↦ by
          have hd : HasDerivAt (fun x ↦ -Real.exp (-x)) (-(Real.exp (-v) * (-1))) v :=
            ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).neg
          convert hd using 1; ring)
        (continuous_neg.rexp.intervalIntegrable 0 b)
      rw [h]; norm_num; ring
    have hsub_int : ∫ v in (0 : ℝ)..b,
        (C₀ * Real.exp (-v) - C₁ * ((v - b / 2) * Real.exp (-v))) =
        C₀ * (1 - Real.exp (-b)) - C₁ * ∫ v in (0 : ℝ)..b, (v - b / 2) * Real.exp (-v) := by
      have ha1 : IntervalIntegrable (fun v ↦ C₀ * Real.exp (-v)) volume 0 b :=
        (continuous_const.mul continuous_neg.rexp).intervalIntegrable _ _
      have ha2 : IntervalIntegrable (fun v ↦ C₁ * ((v - b / 2) * Real.exp (-v))) volume 0 b :=
        (continuous_const.mul ((continuous_id.sub continuous_const).mul
          continuous_neg.rexp)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub ha1 ha2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hexp_int]
    have hnonpos :=
      mul_nonpos_of_nonneg_of_nonpos hC₁_nonneg (integral_sub_half_mul_exp_neg_nonpos hb_nonneg)
    linarith
  have h2δ_bound : u ≤ 1 - Real.exp (-2 * δ) := by
    have hexp : Real.exp (-2 * δ) = (1 + u)⁻¹ ^ 2 := by
      have hmul : -2 * δ = -δ + -δ := by ring
      rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), sq]
    rw [hexp]
    have hdiff : 1 - (1 + u)⁻¹ ^ 2 - u = u * (1 - u - u ^ 2) / (1 + u) ^ 2 := by
      field_simp [(by linarith : 1 + u ≠ 0)]
      ring
    have hnum : 0 ≤ 1 - u - u ^ 2 := by nlinarith
    have hpos : 0 ≤ 1 - (1 + u)⁻¹ ^ 2 - u := by
      rw [hdiff]; positivity
    linarith
  have h_case : u * (L - δ) ^ γ ≤ (1 - Real.exp (-b)) * (L - b / 2) ^ γ := by
    by_cases hL2δ : 2 * δ ≤ L
    · have hb_eq : b = 2 * δ := min_eq_right hL2δ
      rw [hb_eq, show 2 * δ / 2 = δ by ring, show -(2 * δ) = -2 * δ by ring]
      exact mul_le_mul_of_nonneg_right h2δ_bound (Real.rpow_nonneg (by linarith) _)
    · push Not at hL2δ
      have hb_eq : b = L := min_eq_left hL2δ.le
      rw [hb_eq]
      rcases eq_or_lt_of_le hδL with hδL_eq | hδL_lt
      · rw [← hδL_eq, sub_self, Real.zero_rpow (by linarith), mul_zero]
        exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
          (Real.rpow_nonneg (by linarith) _)
      · set θ := L / (2 * δ)
        have hθ_nonneg : 0 ≤ θ := by positivity
        have hθ1_nonneg : 0 ≤ 1 - θ := by
          rw [sub_nonneg, div_le_one (by linarith)]; exact hL2δ.le
        have hexp_conv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-2 * δ))
          hθ1_nonneg hθ_nonneg (by ring)
        have harg : (1 - θ) • (0 : ℝ) + θ • (-2 * δ) = -L := by
          simp only [smul_eq_mul, θ]
          field_simp [hδ_pos.ne']
          ring
        rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hexp_conv
        have h1exp : θ * u ≤ 1 - Real.exp (-L) := by
          have h1 : θ * (1 - Real.exp (-2 * δ)) ≤ 1 - Real.exp (-L) := by linarith
          exact (mul_le_mul_of_nonneg_left h2δ_bound hθ_nonneg).trans h1
        have hpow_ge : (L / 2) * (L - δ) ^ (γ - 1) ≤ (L / 2) ^ γ := by
          have hLhalf_gt : L - δ < L / 2 := by linarith
          have h1 : (L - δ) ^ (γ - 1) ≤ (L / 2) ^ (γ - 1) :=
            Real.rpow_le_rpow (by linarith) hLhalf_gt.le (by linarith)
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ L / 2)
          have h3 : (L / 2) * (L / 2) ^ (γ - 1) = (L / 2) ^ γ := by
            rw [← Real.rpow_one_add' (by linarith : 0 ≤ L / 2) (by linarith : 1 + (γ - 1) ≠ 0)]
            ring_nf
          linarith
        have hquad : L - δ ≤ θ * (L / 2) := by
          simp only [θ]
          rw [div_mul_div_comm, le_div_iff₀ (by linarith)]
          nlinarith [sq_nonneg (L - 2 * δ)]
        have hpow_eq : (L - δ) * (L - δ) ^ (γ - 1) = (L - δ) ^ γ := by
          rw [← Real.rpow_one_add' (by linarith : 0 ≤ L - δ) (by linarith : 1 + (γ - 1) ≠ 0)]
          ring_nf
        calc u * (L - δ) ^ γ
            = u * ((L - δ) * (L - δ) ^ (γ - 1)) := by rw [hpow_eq]
          _ ≤ u * (θ * (L / 2) * (L - δ) ^ (γ - 1)) := by gcongr
          _ = (θ * u) * ((L / 2) * (L - δ) ^ (γ - 1)) := by ring
          _ ≤ (1 - Real.exp (-L)) * (L / 2) ^ γ :=
              mul_le_mul h1exp hpow_ge (by positivity)
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
          _ = (1 - Real.exp (-L)) * (L - L / 2) ^ γ := by
              rw [show L - L / 2 = L / 2 by ring]
  have hfinal : t * u * (L - δ) ^ γ ≤ ∫ s in R_n..t, (Real.log (s / R_n)) ^ γ := by
    rw [hsubst]
    calc t * u * (L - δ) ^ γ
        = t * (u * (L - δ) ^ γ) := by ring
      _ ≤ t * ∫ v in (0 : ℝ)..L, (L - v) ^ γ * Real.exp (-v) :=
          mul_le_mul_of_nonneg_left (h_case.trans (h_tangent.trans h_restrict)) ht_pos.le
  rw [hL_eq] at hfinal
  simpa [u, div_eq_mul_inv, mul_assoc] using hfinal

private noncomputable def lem3B (p x : ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  p ^ n * (b - x / (p - 1)) + x / (p - 1)

private noncomputable def lem3C (p c z : ℝ) (n : ℕ) : ℝ :=
  p ^ n * (c + (z + 1) / (p - 1)) - (z + 1) / (p - 1)

private lemma lem3B_zero (p x b : ℝ) : lem3B p x b 0 = b := by
  simp [lem3B]

private lemma lem3B_succ {p : ℝ} (hp : 1 < p) (x b : ℝ) (n : ℕ) :
    lem3B p x b (n + 1) = p * lem3B p x b n - x := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  simp only [lem3B, pow_succ']
  field_simp [hp1]
  ring

private lemma lem3B_nonneg {p x b : ℝ} (hp : 1 < p) (hb : max 0 (x / (p - 1)) ≤ b) (n : ℕ) :
    0 ≤ lem3B p x b n := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hb0 : 0 ≤ b := (le_max_left _ _).trans hb
  have hbx : x / (p - 1) ≤ b := (le_max_right _ _).trans hb
  by_cases hx : 0 ≤ x
  · have h1 : 0 ≤ p ^ n * (b - x / (p - 1)) :=
      mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
    have h2 : 0 ≤ x / (p - 1) := div_nonneg hx hp1.le
    unfold lem3B; linarith
  · push Not at hx
    have hp_ge : 1 ≤ p ^ n := one_le_pow₀ hp.le
    have hneg : 0 ≤ (p ^ n - 1) * (-x / (p - 1)) :=
      mul_nonneg (sub_nonneg.mpr hp_ge) (div_nonneg (neg_nonneg.mpr hx.le) hp1.le)
    have hid : lem3B p x b n = p ^ n * b + (p ^ n - 1) * (-x / (p - 1)) := by
      unfold lem3B; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hb0) hneg

private lemma lem3C_zero (p c z : ℝ) : lem3C p c z 0 = c := by
  simp [lem3C]

private lemma lem3C_succ {p : ℝ} (hp : 1 < p) (c z : ℝ) (n : ℕ) :
    lem3C p c z (n + 1) = p * lem3C p c z n + z + 1 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  simp only [lem3C, pow_succ']
  field_simp [hp1]
  ring

private lemma lem3C_one_pos {p c z : ℝ} (hp : 1 < p) (hzc : -1 < z + c * p) :
    0 < lem3C p c z 1 := by
  rw [lem3C_succ hp, lem3C_zero]
  linarith

private lemma lem3C_one_ge_one {p c z : ℝ} (hp : 1 < p) (hzc : 0 ≤ z + c * p) :
    1 ≤ lem3C p c z 1 := by
  rw [lem3C_succ hp, lem3C_zero]
  linarith

private lemma lem3C_mono {p c z : ℝ} (hp : 1 < p) (hzc' : c - 1 ≤ z + c * p) :
    ∀ n, lem3C p c z n ≤ lem3C p c z (n + 1) := by
  intro n
  induction n with
  | zero => rw [lem3C_zero, lem3C_succ hp, lem3C_zero]; linarith
  | succ n ih =>
    rw [lem3C_succ hp, lem3C_succ hp]
    nlinarith

private lemma lem3C_ge_one {p c z : ℝ} (hp : 1 < p) (hzc : 0 ≤ z + c * p)
    (hzc' : c - 1 ≤ z + c * p) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ lem3C p c z n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h | h
    · cases h; exact lem3C_one_ge_one hp hzc
    · exact (ih (by omega)).trans (lem3C_mono hp hzc' k)

private lemma lem3C_pos {p c z : ℝ} (hp : 1 < p) (hzc : -1 < z + c * p)
    (hzc' : c - 1 ≤ z + c * p) {n : ℕ} (hn : 1 ≤ n) : 0 < lem3C p c z n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h | h
    · cases h; exact lem3C_one_pos hp hzc
    · exact (ih (by omega)).trans_le (lem3C_mono hp hzc' k)

private lemma lem3C_le {p c z : ℝ} (hp : 1 < p) (n : ℕ) :
    lem3C p c z (n + 1) ≤ p ^ (n + 1) * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  by_cases hz1 : 0 ≤ z + 1
  · have hsub : 0 ≤ (z + 1) / (p - 1) := div_nonneg hz1 hp1_pos.le
    calc lem3C p c z (n + 1)
        = p ^ (n + 1) * (c + (z + 1) / (p - 1)) - (z + 1) / (p - 1) := rfl
      _ ≤ p ^ (n + 1) * (c + (z + 1) / (p - 1)) := by linarith
      _ ≤ p ^ (n + 1) * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hp_pos.le _)
  · push Not at hz1
    have hpow_ge : p ≤ p ^ (n + 1) := by
      calc p = 1 * p := (one_mul p).symm
        _ ≤ p ^ n * p := by gcongr; exact one_le_pow₀ hp.le
        _ = p ^ (n + 1) := (pow_succ p n).symm
    have hterm : -(z + 1) / (p - 1) ≤ p ^ (n + 1) * (-(z + 1) / (p * (p - 1))) := by
      have hnonneg : 0 ≤ -(z + 1) / (p * (p - 1)) :=
        div_nonneg (by linarith) (mul_nonneg hp_pos.le hp1_pos.le)
      calc -(z + 1) / (p - 1)
          = p * (-(z + 1) / (p * (p - 1))) := by field_simp [hp_pos.ne', hp1_pos.ne']
        _ ≤ p ^ (n + 1) * (-(z + 1) / (p * (p - 1))) := mul_le_mul_of_nonneg_right hpow_ge hnonneg
    have hid : c + (z + 1) / (p - 1) - (z + 1) / (p * (p - 1)) = c + (z + 1) / p := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    calc lem3C p c z (n + 1)
        = p ^ (n + 1) * (c + (z + 1) / (p - 1)) + -(z + 1) / (p - 1) := by
          unfold lem3C; ring
      _ ≤ p ^ (n + 1) * (c + (z + 1) / (p - 1)) + p ^ (n + 1) * (-(z + 1) / (p * (p - 1))) := by
          linarith
      _ = p ^ (n + 1) * (c + (z + 1) / p) := by
          rw [← hid]; ring
      _ ≤ p ^ (n + 1) * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hp_pos.le _)

private noncomputable def lem3R (R : ℝ) (n : ℕ) : ℝ :=
  R * ∏ i ∈ Finset.range n, (1 + (2 : ℝ)⁻¹ ^ (i + 1))

private lemma lem3R_zero (R : ℝ) : lem3R R 0 = R := by
  simp [lem3R]

private lemma lem3R_succ (R : ℝ) (n : ℕ) :
    lem3R R (n + 1) = lem3R R n * (1 + (2 : ℝ)⁻¹ ^ (n + 1)) := by
  simp [lem3R, Finset.prod_range_succ, mul_assoc]

private lemma lem3R_mono {R : ℝ} (hR : 0 < R) : Monotone (lem3R R) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [lem3R_succ]
    have hpos : 0 ≤ lem3R R n := by
      unfold lem3R
      exact mul_nonneg hR.le (Finset.prod_nonneg fun _ _ ↦ by positivity)
    exact le_mul_of_one_le_right hpos (le_add_of_nonneg_right (by positivity))

private lemma lem3R_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < lem3R R n := by
  have h0 : 0 < lem3R R 0 := by simpa [lem3R_zero] using hR
  exact h0.trans_le (lem3R_mono hR (Nat.zero_le n))

private lemma lem3R_le_limit {R : ℝ} (hR : 0 < R) (n : ℕ) :
    lem3R R n ≤ R * slicingLimitConst :=
  mul_le_mul_of_nonneg_left (finprod_le_slicingLimitConst n) hR.le

private lemma lem3_critical_engine {a b c x y z p A B R T factor : ℝ} {H : ℝ → ℝ}
    (hp : 1 < p) (ha : a ≤ 1) (hb : max 0 (x / (p - 1)) ≤ b) (hy : y + p * a = -1)
    (hz : 0 ≤ z) (hzc : -1 < z + c * p) (hzc' : c - 1 ≤ z + c * p)
    (hdenom : 0 < x + z + 1 + (c - b) * (p - 1))
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R)
    (hH_cont : ContinuousOn H (Ico R T))
    (hH1 : ∀ t ∈ Ico R T, A * t ^ a * (Real.log t) ^ (-b) * (Real.log (t / R)) ^ c ≤ H t)
    (hH2 : ∀ t ∈ Ico R T, B * (Real.log t) ^ x *
      ∫ s in R..t, ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤ H t)
    (hfactor : 0 < factor)
    (hslicing : ∀ n : ℕ, ∀ t γ : ℝ, 0 < lem3R R n →
      (n = 0 ∧ γ = z + c * p + 1 ∨ 1 ≤ n ∧ γ = lem3C p c z (n + 1)) →
      lem3R R (n + 1) ≤ t →
      (t / (factor * 2 ^ (n + 1))) * (Real.log (t / lem3R R (n + 1))) ^ γ ≤
        ∫ s in lem3R R n..t, (Real.log (s / lem3R R n)) ^ γ) :
    T ≤ Real.exp (max (2 * Real.log (R * slicingLimitConst))
      ((A⁻¹ * (factor ^ (1 / (p - 1)) * lem3Const B p c z)) ^
        ((p - 1) / (x + z + 1 + (c - b) * (p - 1))))) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_exp, ht_T⟩ := exists_between hlt
  have hR_pos : 0 < R := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have ht_pos : 0 < t := (Real.exp_pos _).trans ht_exp
  have hlog_t : max (2 * Real.log (R * slicingLimitConst))
      ((A⁻¹ * (factor ^ (1 / (p - 1)) * lem3Const B p c z)) ^
        ((p - 1) / (x + z + 1 + (c - b) * (p - 1)))) < Real.log t :=
    (Real.lt_log_iff_exp_lt ht_pos).mpr ht_exp
  have hlog_Rinf : 2 * Real.log (R * slicingLimitConst) < Real.log t :=
    (le_max_left _ _).trans_lt hlog_t
  have hlog_bd : (A⁻¹ * (factor ^ (1 / (p - 1)) * lem3Const B p c z)) ^
      ((p - 1) / (x + z + 1 + (c - b) * (p - 1))) < Real.log t :=
    (le_max_right _ _).trans_lt hlog_t
  have hRinf_gt_one : 1 < R * slicingLimitConst := by
    nlinarith [one_lt_slicingLimitConst]
  have hlog_t_pos : 0 < Real.log t :=
    (mul_pos zero_lt_two (Real.log_pos hRinf_gt_one)).trans hlog_Rinf
  have ht_ge_Rn : ∀ n, lem3R R n ≤ t := by
    intro n
    have h1 : Real.log (lem3R R n) ≤ Real.log (R * slicingLimitConst) :=
      Real.log_le_log (lem3R_pos hR_pos n) (lem3R_le_limit hR_pos n)
    have h2 : Real.log (R * slicingLimitConst) ≤ Real.log t := by
      have : 0 < Real.log (R * slicingLimitConst) := Real.log_pos hRinf_gt_one
      linarith
    exact (Real.log_le_log_iff (lem3R_pos hR_pos n) ht_pos).mp (h1.trans h2)
  let C : ℕ → ℝ := Nat.rec A (fun n cn ↦
    B * cn ^ p / (factor * 2 ^ (n + 1) * lem3C p c z (n + 1)))
  have hC_zero : C 0 = A := rfl
  have hC_succ : ∀ n, C (n + 1) =
      B * (C n) ^ p / (factor * 2 ^ (n + 1) * lem3C p c z (n + 1)) := fun _ ↦ rfl
  have hC_pos : ∀ n, 0 < C n := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [hC_succ]
      exact div_pos (mul_pos hB (Real.rpow_pos_of_pos ih _))
        (mul_pos (mul_pos hfactor (pow_pos two_pos _)) (lem3C_pos hp hzc hzc' (Nat.succ_pos n)))
  have hinner_int : ∀ s ∈ Ico R T,
      IntervalIntegrable (fun r ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R s := by
    intro s hs
    have h1 : ContinuousOn (fun r ↦ r ^ y) (Icc R s) :=
      (continuousOn_id (s := Icc R s)).rpow_const fun r hr ↦
        Or.inl (lt_of_lt_of_le hR_pos hr.1).ne'
    have h2 : ContinuousOn (fun r ↦ (Real.log (r / R)) ^ z) (Icc R s) :=
      (((continuousOn_id (s := Icc R s)).div_const R).log fun r hr ↦
        (div_pos (lt_of_lt_of_le hR_pos hr.1) hR_pos).ne').rpow_const fun _ _ ↦ Or.inr hz
    have h3 : ContinuousOn (fun r ↦ |H r| ^ p) (Icc R s) :=
      (hH_cont.mono (Icc_subset_Ico_right hs.2)).abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    have hcont : ContinuousOn (fun r ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) (uIcc R s) := by
      rw [uIcc_of_le hs.1]
      exact (h1.mul h2).mul h3
    exact hcont.intervalIntegrable
  have hH_iter : ∀ n, ∀ s ∈ Ico (lem3R R n) T,
      C n * s ^ a * (Real.log s) ^ (-lem3B p x b n) *
        (Real.log (s / lem3R R n)) ^ (lem3C p c z n) ≤ H s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [hC_zero, lem3B_zero, lem3C_zero, lem3R_zero]
      rw [lem3R_zero] at hs
      exact hH1 s hs
    | succ n ih =>
      intro s hs
      have hsRn1 : lem3R R (n + 1) ≤ s := hs.1
      have hsT : s < T := hs.2
      have hRn_pos : 0 < lem3R R n := lem3R_pos hR_pos n
      have hR_le_Rn : R ≤ lem3R R n := by
        simpa [lem3R_zero] using lem3R_mono hR_pos (Nat.zero_le n)
      have hsR : R ≤ s := hR_le_Rn.trans ((lem3R_mono hR_pos (Nat.le_succ n)).trans hsRn1)
      have hs_gt_one : 1 < s := lt_of_lt_of_le hR hsR
      have hs_pos : 0 < s := by linarith
      have hlog_s_pos : 0 < Real.log s := Real.log_pos hs_gt_one
      have hbn_nonneg : 0 ≤ lem3B p x b n := lem3B_nonneg hp hb n
      have hcn1_pos : 0 < lem3C p c z (n + 1) := lem3C_pos hp hzc hzc' (Nat.succ_pos n)
      have hsub_inner : ∀ w ∈ Icc (lem3R R n) s,
          (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
            ((Real.log (w / lem3R R n)) ^ (lem3C p c z (n + 1)) / lem3C p c z (n + 1)) ≤
            ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
        intro w hw
        have hwR : R ≤ w := hR_le_Rn.trans hw.1
        have hwT : w < T := hw.2.trans_lt hsT
        set γ_c := lem3C p c z (n + 1)
        have hF_log_c : ContinuousOn (fun r ↦ Real.log (r / lem3R R n)) (Icc (lem3R R n) w) :=
          ((continuousOn_id (s := Icc (lem3R R n) w)).div_const _).log fun r hr ↦
            (div_pos (lt_of_lt_of_le hRn_pos hr.1) hRn_pos).ne'
        have hF_cont : ContinuousOn
            (fun r ↦ (Real.log (r / lem3R R n)) ^ γ_c / γ_c) (Icc (lem3R R n) w) :=
          (hF_log_c.rpow_const fun _ _ ↦ Or.inr hcn1_pos.le).div_const _
        have hF_deriv : ∀ r ∈ Ioo (lem3R R n) w,
            HasDerivAt (fun r ↦ (Real.log (r / lem3R R n)) ^ γ_c / γ_c)
              (r⁻¹ * (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n)) r := by
          intro r hr
          have hr_pos : 0 < r := hRn_pos.trans hr.1
          have hlog_r_pos : 0 < Real.log (r / lem3R R n) :=
            Real.log_pos ((one_lt_div hRn_pos).mpr hr.1)
          have h1 : HasDerivAt (fun r ↦ Real.log (r / lem3R R n)) r⁻¹ r := by
            refine (((hasDerivAt_id' r).div_const (lem3R R n)).log
              (div_pos hr_pos hRn_pos).ne').congr_deriv ?_
            field_simp [hr_pos.ne', hRn_pos.ne']
          refine ((h1.rpow_const (p := γ_c) (Or.inl hlog_r_pos.ne')).div_const γ_c).congr_deriv ?_
          have hexp : γ_c - 1 = z + p * lem3C p c z n := by
            dsimp [γ_c]; rw [lem3C_succ hp]; ring
          rw [hexp]
          field_simp [hcn1_pos.ne']
        have hint0 : IntervalIntegrable
            (fun r ↦ r⁻¹ * (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n))
            volume (lem3R R n) w :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.1).mpr
            (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv fun r hr ↦
              mul_nonneg (inv_nonneg.mpr (hRn_pos.trans hr.1).le)
                (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hRn_pos).mpr hr.1.le)) _))
        have hw_log_calc :
            ∫ r in lem3R R n..w, r⁻¹ * (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n) =
              (Real.log (w / lem3R R n)) ^ γ_c / γ_c := by
          have h_calc :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw.1 hF_cont hF_deriv hint0
          simpa [div_self hRn_pos.ne', Real.zero_rpow hcn1_pos.ne'] using h_calc
        have h_mon : ∫ r in lem3R R n..w,
            (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
              (r⁻¹ * (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n)) ≤
            ∫ r in lem3R R n..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
          have hint_left := hint0.const_mul ((C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n))
          have hint_right : IntervalIntegrable
              (fun r ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume (lem3R R n) w := by
            have hfull := hinner_int w ⟨hwR, hwT⟩
            refine hfull.mono_set ?_
            rw [uIcc_of_le hwR, uIcc_of_le hw.1]
            exact Icc_subset_Icc_left hR_le_Rn
          refine intervalIntegral.integral_mono_ae_restrict hw.1 hint_left hint_right ?_
          have h_ae : ∀ᵐ r ∂volume, r ≠ lem3R R n := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h_ae] with
            r hr_icc hr_ne
          have hr_gt : lem3R R n < r := lt_of_le_of_ne hr_icc.1 hr_ne.symm
          have hr_pos : 0 < r := hRn_pos.trans hr_gt
          have hr_gt_one : 1 < r := lt_of_lt_of_le hR (hR_le_Rn.trans hr_gt.le)
          have hlog_r_pos : 0 < Real.log r := Real.log_pos hr_gt_one
          have hlog_rn_pos : 0 < Real.log (r / lem3R R n) :=
            Real.log_pos ((one_lt_div hRn_pos).mpr hr_gt)
          have hlog_rR_ge : Real.log (r / lem3R R n) ≤ Real.log (r / R) :=
            Real.log_le_log (div_pos hr_pos hRn_pos)
              (div_le_div_of_nonneg_left hr_pos.le hR_pos hR_le_Rn)
          have hr_ind := ih r ⟨hr_gt.le, (hr_icc.2.trans hw.2).trans_lt hsT⟩
          have hr_nonneg : 0 ≤ C n * r ^ a * (Real.log r) ^ (-lem3B p x b n) *
              (Real.log (r / lem3R R n)) ^ (lem3C p c z n) :=
            mul_nonneg (mul_nonneg (mul_nonneg (hC_pos n).le (Real.rpow_nonneg hr_pos.le _))
              (Real.rpow_nonneg hlog_r_pos.le _)) (Real.rpow_nonneg hlog_rn_pos.le _)
          have hHp : (C n * r ^ a * (Real.log r) ^ (-lem3B p x b n) *
              (Real.log (r / lem3R R n)) ^ (lem3C p c z n)) ^ p ≤ |H r| ^ p :=
            Real.rpow_le_rpow hr_nonneg (hr_ind.trans (le_abs_self _)) hp_pos.le
          have hHp_eq : (C n * r ^ a * (Real.log r) ^ (-lem3B p x b n) *
              (Real.log (r / lem3R R n)) ^ (lem3C p c z n)) ^ p =
              (C n) ^ p * r ^ (p * a) * (Real.log r) ^ (-p * lem3B p x b n) *
                (Real.log (r / lem3R R n)) ^ (p * lem3C p c z n) := by
            rw [Real.mul_rpow (mul_nonneg (mul_nonneg (hC_pos n).le
              (Real.rpow_nonneg hr_pos.le _)) (Real.rpow_nonneg hlog_r_pos.le _))
              (Real.rpow_nonneg hlog_rn_pos.le _),
              Real.mul_rpow (mul_nonneg (hC_pos n).le (Real.rpow_nonneg hr_pos.le _))
                (Real.rpow_nonneg hlog_r_pos.le _),
              Real.mul_rpow (hC_pos n).le (Real.rpow_nonneg hr_pos.le _),
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hlog_r_pos.le,
              ← Real.rpow_mul hlog_rn_pos.le]
            have he1 : a * p = p * a := mul_comm a p
            have he2 : -lem3B p x b n * p = -p * lem3B p x b n := by ring
            have he3 : lem3C p c z n * p = p * lem3C p c z n := mul_comm _ p
            rw [he1, he2, he3]
          have hlog_pow_le : (Real.log s) ^ (-p * lem3B p x b n) ≤
              (Real.log r) ^ (-p * lem3B p x b n) := by
            refine Real.rpow_le_rpow_of_nonpos hlog_r_pos ?_ (by nlinarith)
            exact Real.log_le_log hr_pos (hr_icc.2.trans hw.2)
          have hlog_z_le : (Real.log (r / lem3R R n)) ^ z ≤ (Real.log (r / R)) ^ z :=
            Real.rpow_le_rpow hlog_rn_pos.le hlog_rR_ge hz
          have hCn_pos : 0 < C n := hC_pos n
          have hr_inv : r ^ y * r ^ (p * a) = r⁻¹ := by
            rw [← Real.rpow_add hr_pos, hy, Real.rpow_neg_one]
          have hlog_z_add : (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n) =
              (Real.log (r / lem3R R n)) ^ z * (Real.log (r / lem3R R n)) ^ (p * lem3C p c z n) :=
            Real.rpow_add hlog_rn_pos _ _
          have hlog_rR_nn : 0 ≤ Real.log (r / R) :=
            Real.log_nonneg ((one_le_div hR_pos).mpr (hR_le_Rn.trans hr_gt.le))
          calc (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
                (r⁻¹ * (Real.log (r / lem3R R n)) ^ (z + p * lem3C p c z n))
              = (C n) ^ p * r⁻¹ * (Real.log s) ^ (-p * lem3B p x b n) *
                  ((Real.log (r / lem3R R n)) ^ z *
                    (Real.log (r / lem3R R n)) ^ (p * lem3C p c z n)) := by
                  rw [hlog_z_add]; ring
            _ ≤ (C n) ^ p * r⁻¹ * (Real.log r) ^ (-p * lem3B p x b n) *
                  ((Real.log (r / R)) ^ z *
                    (Real.log (r / lem3R R n)) ^ (p * lem3C p c z n)) := by
                  gcongr
            _ = r ^ y * (Real.log (r / R)) ^ z *
                  ((C n) ^ p * r ^ (p * a) * (Real.log r) ^ (-p * lem3B p x b n) *
                    (Real.log (r / lem3R R n)) ^ (p * lem3C p c z n)) := by
                  rw [← hr_inv]; ring
            _ ≤ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p :=
                  mul_le_mul_of_nonneg_left (hHp_eq ▸ hHp)
                    (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hlog_rR_nn _))
        have h_domain : ∫ r in lem3R R n..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤
            ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
          refine intervalIntegral.integral_mono_interval hR_le_Rn hw.1 le_rfl ?_
            (hinner_int w ⟨hwR, hwT⟩)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (hR_pos.trans hr.1).le _)
            (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hR_pos).mpr hr.1.le)) _))
            (Real.rpow_nonneg (abs_nonneg _) _)
        rw [intervalIntegral.integral_const_mul, hw_log_calc] at h_mon
        exact h_mon.trans h_domain
      have h_inner_full_int : IntervalIntegrable
          (fun w ↦ ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p) volume R s := by
        have h_int : IntegrableOn (fun r ↦ r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p)
            [[R, s]] volume := by
          rw [uIcc_of_le hsR]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsR eNorm_ne_top).mp
            (hinner_int s ⟨hsR, hsT⟩)
        exact (continuousOn_primitive_interval h_int).intervalIntegrable
      have hs_Rn_le : lem3R R n ≤ s := (lem3R_mono hR_pos (Nat.le_succ n)).trans hsRn1
      have h_outer_dom : ∫ w in lem3R R n..s,
          ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤
          ∫ w in R..s, ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
        refine intervalIntegral.integral_mono_interval hR_le_Rn hs_Rn_le le_rfl ?_ h_inner_full_int
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        exact intervalIntegral.integral_nonneg hw.1.le fun r hr ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hR_pos hr.1).le _)
            (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hR_pos).mpr hr.1)) _))
            (Real.rpow_nonneg (abs_nonneg _) _)
      have h_sub_outer_int : IntervalIntegrable
          (fun w ↦ (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
            ((Real.log (w / lem3R R n)) ^ (lem3C p c z (n + 1)) / lem3C p c z (n + 1)))
          volume (lem3R R n) s := by
        have hlog_c : ContinuousOn (fun w ↦ Real.log (w / lem3R R n)) (Icc (lem3R R n) s) :=
          ContinuousOn.log (continuousOn_id.div_const _) fun w hw ↦
            (div_pos (lt_of_lt_of_le hRn_pos hw.1) hRn_pos).ne'
        have hcont : ContinuousOn
            (fun w ↦ (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
              ((Real.log (w / lem3R R n)) ^ (lem3C p c z (n + 1)) / lem3C p c z (n + 1)))
            (Icc (lem3R R n) s) :=
          continuousOn_const.mul
            ((hlog_c.rpow_const fun _ _ ↦ Or.inr hcn1_pos.le).div_const _)
        rw [← uIcc_of_le hs_Rn_le] at hcont
        exact hcont.intervalIntegrable
      have h_outer_mono := intervalIntegral.integral_mono_on hs_Rn_le h_sub_outer_int
        (h_inner_full_int.mono_set (by
          rw [uIcc_of_le hsR, uIcc_of_le hs_Rn_le]
          exact Icc_subset_Icc_left hR_le_Rn))
        hsub_inner
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at h_outer_mono
      have h_sl : (s / (factor * 2 ^ (n + 1))) *
          (Real.log (s / lem3R R (n + 1))) ^ (lem3C p c z (n + 1)) ≤
          ∫ w in lem3R R n..s, (Real.log (w / lem3R R n)) ^ (lem3C p c z (n + 1)) := by
        apply hslicing n s (lem3C p c z (n + 1)) hRn_pos _ hsRn1
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · left; refine ⟨rfl, ?_⟩; rw [lem3C_succ hp, lem3C_zero]; ring
        · right; exact ⟨hn_pos, rfl⟩
      have hsa : s ^ a ≤ s := by
        have h := Real.rpow_le_rpow_of_exponent_le hs_gt_one.le ha
        simpa only [Real.rpow_one] using h
      have hs_log_comb : (Real.log s) ^ x * (Real.log s) ^ (-p * lem3B p x b n) =
          (Real.log s) ^ (-lem3B p x b (n + 1)) := by
        rw [← Real.rpow_add hlog_s_pos, lem3B_succ hp]
        congr 1; ring
      have hRn1_pos : 0 < lem3R R (n + 1) := lem3R_pos hR_pos (n + 1)
      have hlog_s_Rn1 : 0 ≤ Real.log (s / lem3R R (n + 1)) :=
        Real.log_nonneg ((one_le_div hRn1_pos).mpr hsRn1)
      have hCn1_pos : 0 < C (n + 1) := hC_pos (n + 1)
      have hprod_nonneg : 0 ≤ (C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) :=
        mul_nonneg (Real.rpow_nonneg (hC_pos n).le _) (Real.rpow_nonneg hlog_s_pos.le _)
      calc C (n + 1) * s ^ a * (Real.log s) ^ (-lem3B p x b (n + 1)) *
              (Real.log (s / lem3R R (n + 1))) ^ (lem3C p c z (n + 1))
          ≤ C (n + 1) * s * (Real.log s) ^ (-lem3B p x b (n + 1)) *
              (Real.log (s / lem3R R (n + 1))) ^ (lem3C p c z (n + 1)) := by
            gcongr
        _ = B * (Real.log s) ^ x *
              ((C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
                (((s / (factor * 2 ^ (n + 1))) *
                  (Real.log (s / lem3R R (n + 1))) ^ (lem3C p c z (n + 1))) /
                  lem3C p c z (n + 1))) := by
            rw [hC_succ, ← hs_log_comb]
            field_simp [hfactor.ne', hcn1_pos.ne']
        _ ≤ B * (Real.log s) ^ x *
              ((C n) ^ p * (Real.log s) ^ (-p * lem3B p x b n) *
                ((∫ w in lem3R R n..s,
                  (Real.log (w / lem3R R n)) ^ (lem3C p c z (n + 1))) /
                  lem3C p c z (n + 1))) := by
            gcongr
        _ ≤ B * (Real.log s) ^ x *
              ∫ w in lem3R R n..s, ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
            gcongr
        _ ≤ B * (Real.log s) ^ x *
              ∫ w in R..s, ∫ r in R..w, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p := by
            gcongr
        _ ≤ H s := hH2 s ⟨hsR, hsT⟩
  set K := max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)
  have hK_pos : 0 < K := by
    have h2 : 0 < c + (z + 1) / p := by
      have : p * (c + (z + 1) / p) = z + c * p + 1 := by field_simp [hp_pos.ne']; ring
      nlinarith
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  have hlogC : ∀ n, Real.log (C (n + 1)) ≥
      p * Real.log (C n) - (n + 1 : ℝ) * Real.log (2 * p) + Real.log (B / (factor * K)) := by
    intro n
    have hc_le := lem3C_le hp (c := c) (z := z) n
    have hC_ge : (B / (factor * K)) * (C n) ^ p / (2 * p) ^ (n + 1) ≤ C (n + 1) := by
      have hdenom_le : factor * 2 ^ (n + 1) * lem3C p c z (n + 1) ≤
          factor * K * (2 * p) ^ (n + 1) := by
        rw [mul_pow]
        calc factor * 2 ^ (n + 1) * lem3C p c z (n + 1)
            ≤ factor * 2 ^ (n + 1) * (p ^ (n + 1) * K) := by gcongr
          _ = factor * K * (2 ^ (n + 1) * p ^ (n + 1)) := by ring
      have hsub : (B / (factor * K)) * (C n) ^ p / (2 * p) ^ (n + 1) =
          B * (C n) ^ p / (factor * K * (2 * p) ^ (n + 1)) := by ring
      rw [hsub, hC_succ]
      exact div_le_div_of_nonneg_left (mul_nonneg hB.le (Real.rpow_nonneg (hC_pos n).le _))
        (mul_pos (mul_pos hfactor (pow_pos two_pos _)) (lem3C_pos hp hzc hzc' (Nat.succ_pos n)))
        hdenom_le
    have h2p_pos : 0 < 2 * p := by linarith
    have h2p_pow_pos : 0 < (2 * p) ^ (n + 1) := pow_pos h2p_pos _
    have hBK_pos : 0 < B / (factor * K) := div_pos hB (mul_pos hfactor hK_pos)
    have hlog := Real.log_le_log (div_pos (mul_pos hBK_pos (Real.rpow_pos_of_pos (hC_pos n) _))
      h2p_pow_pos) hC_ge
    rw [Real.log_div (mul_pos hBK_pos (Real.rpow_pos_of_pos (hC_pos n) _)).ne' h2p_pow_pos.ne',
      Real.log_mul hBK_pos.ne' (Real.rpow_pos_of_pos (hC_pos n) _).ne',
      Real.log_rpow (hC_pos n), Real.log_pow] at hlog
    rw [Nat.cast_add, Nat.cast_one] at hlog
    linarith
  have hlog_seq := log_seq_lower hp hlogC
  set α := Real.log (2 * p)
  set β := Real.log (B / (factor * K))
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hc₁_nonneg : 0 ≤ c₁ := div_nonneg (Real.log_pos (by linarith)).le hp1_pos.le
  set γ := (Real.log A - c₀) - (c + (z + 1) / (p - 1)) * Real.log 2 +
    (x + z + 1 + (c - b) * (p - 1)) / (p - 1) * Real.log (Real.log t)
  have hγ_pos : 0 < γ := by
    have hconst_pos : 0 < A⁻¹ * (factor ^ (1 / (p - 1)) * lem3Const B p c z) :=
      mul_pos (inv_pos.mpr hA) (mul_pos (Real.rpow_pos_of_pos hfactor _) (lem3Const_pos hp hB hzc))
    have hlog_rpow : A⁻¹ * (factor ^ (1 / (p - 1)) * lem3Const B p c z) <
        (Real.log t) ^ ((x + z + 1 + (c - b) * (p - 1)) / (p - 1)) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hconst_pos.le _) hlog_bd
        (div_pos hdenom hp1_pos)
      rwa [← Real.rpow_mul hconst_pos.le,
        div_mul_div_cancel₀ hdenom.ne', div_self hp1_pos.ne', Real.rpow_one] at h1
    have hlog_lt := Real.log_lt_log hconst_pos hlog_rpow
    have hlem3_pos := lem3Const_pos hp hB hzc (c := c) (z := z)
    rw [Real.log_mul (inv_ne_zero hA.ne') (mul_pos (Real.rpow_pos_of_pos hfactor _) hlem3_pos).ne',
      Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hfactor _).ne' hlem3_pos.ne',
      Real.log_rpow hfactor, Real.log_rpow hlog_t_pos] at hlog_lt
    have hlog_lem3 : Real.log (lem3Const B p c z) + (1 / (p - 1)) * Real.log factor =
        c₀ + (c + (z + 1) / (p - 1)) * Real.log 2 := by
      have hBK_inv_pos : 0 < B⁻¹ * K := mul_pos (inv_pos.mpr hB) hK_pos
      rw [lem3Const_def, Real.log_mul (mul_pos (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_pos_of_pos hp_pos _)).ne' (Real.rpow_pos_of_pos hBK_inv_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_rpow two_pos, Real.log_rpow hp_pos,
        Real.log_rpow hBK_inv_pos,
        Real.log_mul (inv_ne_zero hB.ne') hK_pos.ne', Real.log_inv]
      have hlogβ : β = Real.log B - Real.log factor - Real.log K := by
        simp only [β]
        rw [Real.log_div hB.ne' (mul_pos hfactor hK_pos).ne', Real.log_mul hfactor.ne' hK_pos.ne']
        ring
      have hlogα : α = Real.log 2 + Real.log p := Real.log_mul two_ne_zero hp_pos.ne'
      simp only [c₀, hlogβ, hlogα]
      field_simp [hp1_pos.ne']
      ring
    linarith
  have hlog_half : ∀ n, Real.log t / 2 ≤ Real.log (t / lem3R R n) := by
    intro n
    have h1 : Real.log (lem3R R n) ≤ Real.log (R * slicingLimitConst) :=
      Real.log_le_log (lem3R_pos hR_pos n) (lem3R_le_limit hR_pos n)
    have h2 : Real.log (t / lem3R R n) = Real.log t - Real.log (lem3R R n) :=
      Real.log_div ht_pos.ne' (lem3R_pos hR_pos n).ne'
    linarith
  have h_final : ∀ n : ℕ, 1 ≤ n →
      Real.exp (p ^ n * γ + n * c₁ + (c₀ + a * Real.log t +
        (z + 1) / (p - 1) * Real.log 2 -
        (x / (p - 1) + (z + 1) / (p - 1)) * Real.log (Real.log t))) ≤ H t := by
    intro n hn
    have hCn := hH_iter n t ⟨ht_ge_Rn n, ht_T⟩
    have hcn_pos := lem3C_pos hp hzc hzc' hn
    have hpow_half : (Real.log t / 2) ^ (lem3C p c z n) ≤
        (Real.log (t / lem3R R n)) ^ (lem3C p c z n) :=
      Real.rpow_le_rpow (by positivity) (hlog_half n) hcn_pos.le
    have h1 : C n * t ^ a * (Real.log t) ^ (-lem3B p x b n) *
        (Real.log t / 2) ^ (lem3C p c z n) ≤ H t := by
      calc C n * t ^ a * (Real.log t) ^ (-lem3B p x b n) *
              (Real.log t / 2) ^ (lem3C p c z n)
          ≤ C n * t ^ a * (Real.log t) ^ (-lem3B p x b n) *
              (Real.log (t / lem3R R n)) ^ (lem3C p c z n) := by
            gcongr
            exact mul_nonneg (mul_nonneg (hC_pos n).le (Real.rpow_nonneg ht_pos.le _))
              (Real.rpow_nonneg hlog_t_pos.le _)
        _ ≤ H t := hCn
    have hlog_comb : p ^ n * γ + n * c₁ + (c₀ + a * Real.log t +
        (z + 1) / (p - 1) * Real.log 2 -
        (x / (p - 1) + (z + 1) / (p - 1)) * Real.log (Real.log t)) ≤
        Real.log (C n) + a * Real.log t + (-lem3B p x b n) * Real.log (Real.log t) +
          lem3C p c z n * Real.log (Real.log t / 2) := by
      have hCn_bd := hlog_seq n
      rw [hC_zero] at hCn_bd
      rw [Real.log_div hlog_t_pos.ne' two_ne_zero]
      have hlin : p ^ n * γ + n * c₁ + (c₀ + a * Real.log t +
          (z + 1) / (p - 1) * Real.log 2 -
          (x / (p - 1) + (z + 1) / (p - 1)) * Real.log (Real.log t)) =
          (p ^ n * (Real.log A - c₀) + n * c₁ + c₀) + a * Real.log t +
            (-lem3B p x b n) * Real.log (Real.log t) +
            lem3C p c z n * (Real.log (Real.log t) - Real.log 2) := by
        simp only [γ, lem3B, lem3C]
        field_simp [hp1_pos.ne']
        ring
      linarith
    have hexp_eq : Real.exp (Real.log (C n) + a * Real.log t +
        (-lem3B p x b n) * Real.log (Real.log t) +
        lem3C p c z n * Real.log (Real.log t / 2)) =
        C n * t ^ a * (Real.log t) ^ (-lem3B p x b n) *
          (Real.log t / 2) ^ (lem3C p c z n) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hC_pos n),
        Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos hlog_t_pos,
        Real.rpow_def_of_pos (by positivity : 0 < Real.log t / 2)]
      ring_nf
    exact (Real.exp_le_exp.mpr hlog_comb).trans (hexp_eq ▸ h1)
  exact blowup_contradiction_of_log_bound hp hγ_pos hc₁_nonneg h_final

/-! ### Critical slicing blow-up theorems -/

/-- Critical slicing blow-up upper bound (`\label{lem3}`, exact constant $D(B, p, c, z)$ under
$0 \le z$ and $0 < x + z + 1 + (c - b)(p - 1)$): if $H \in C([R, T))$ satisfies the logarithmic
lower bound and double integral inequality on $[R, T)$ with $R > 1$, then
$$T \le \exp\left(\max\left\{2 \log R_\infty,\;
(A^{-1} D(B, p, c, z))^{\frac{p-1}{x + z + 1 + (c - b)(p - 1)}}\right\}\right).$$ -/
theorem lem3_critical_blowup {a b c x y z p A B R T : ℝ} {H : ℝ → ℝ}
    (hp : 1 < p) (ha : a ≤ 1) (hb : max 0 (x / (p - 1)) ≤ b) (hy : y + p * a = -1)
    (hz : 0 ≤ z) (hzc : -1 < z + c * p) (hzc' : c - 1 ≤ z + c * p)
    (hdenom : 0 < x + z + 1 + (c - b) * (p - 1))
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R)
    (hH_cont : ContinuousOn H (Ico R T))
    (hH1 : ∀ t ∈ Ico R T, A * t ^ a * (Real.log t) ^ (-b) * (Real.log (t / R)) ^ c ≤ H t)
    (hH2 : ∀ t ∈ Ico R T, B * (Real.log t) ^ x *
      ∫ s in R..t, ∫ r in R..s, r ^ y * (Real.log (r / R)) ^ z * |H r| ^ p ≤ H t) :
    T ≤ Real.exp (max (2 * Real.log (R * slicingLimitConst))
      ((A⁻¹ * lem3Const B p c z) ^ ((p - 1) / (x + z + 1 + (c - b) * (p - 1))))) := by
  by_cases hzc0 : 0 ≤ z + c * p
  · have h := lem3_critical_engine (factor := 1) hp ha hb hy hz hzc hzc' hdenom
      hA hB hR hH_cont hH1 hH2 zero_lt_one (fun n t γ hRn hγ ht ↦ by
        have hγ_ge : 1 ≤ γ := by
          rcases hγ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · linarith
          · exact lem3C_ge_one hp hzc0 hzc' (Nat.succ_pos n)
        simpa [lem3R_succ] using
          slicing_integral_ge_of_one_le hRn hγ_ge (by simpa [lem3R_succ] using ht))
    simpa using h
  · push Not at hzc0
    have hR_pos : 0 < R := lt_trans zero_lt_one hR
    have hc_neg : c < 0 := by nlinarith
    have hTR : T ≤ R := by
      by_contra hlt
      push Not at hlt
      set T₁ : ℝ := (R + T) / 2
      have hRT₁ : R < T₁ := by dsimp [T₁]; linarith
      have hT₁T : T₁ < T := by dsimp [T₁]; linarith
      have hT₁_pos : 0 < T₁ := lt_trans hR_pos hRT₁
      have hsub : Icc R T₁ ⊆ Ico R T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT₁T⟩
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hH_cont.mono hsub)).bddAbove
      have hH_le : ∀ t ∈ Icc R T₁, H t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
      have hb0 : 0 ≤ b := (le_max_left _ _).trans hb
      have hlogT₁_pos : 0 < Real.log T₁ := Real.log_pos (lt_trans hR hRT₁)
      set c₀ : ℝ := A * min (R ^ a) (T₁ ^ a) * (Real.log T₁) ^ (-b)
      have hc₀_pos : 0 < c₀ :=
        mul_pos (mul_pos hA (lt_min (Real.rpow_pos_of_pos hR_pos a)
          (Real.rpow_pos_of_pos hT₁_pos a))) (Real.rpow_pos_of_pos hlogT₁_pos (-b))
      set K : ℝ := (max M 1 + 1) / c₀
      have hK_pos : 0 < K := div_pos (by linarith [le_max_right M 1]) hc₀_pos
      have hlog_ratio_pos : 0 < Real.log (T₁ / R) := Real.log_pos ((one_lt_div hR_pos).mpr hRT₁)
      set δ : ℝ := min (Real.log (T₁ / R)) (K ^ c⁻¹)
      have hδ_pos : 0 < δ := lt_min hlog_ratio_pos (Real.rpow_pos_of_pos hK_pos c⁻¹)
      set t : ℝ := R * Real.exp δ
      have hRt : R < t := lt_mul_of_one_lt_right hR_pos (Real.one_lt_exp_iff.mpr hδ_pos)
      have htT₁ : t ≤ T₁ := by
        have hexp_le : Real.exp δ ≤ T₁ / R := by
          calc Real.exp δ ≤ Real.exp (Real.log (T₁ / R)) := Real.exp_le_exp.mpr (min_le_left _ _)
            _ = T₁ / R := Real.exp_log (div_pos hT₁_pos hR_pos)
        calc t = R * Real.exp δ := rfl
          _ ≤ R * (T₁ / R) := mul_le_mul_of_nonneg_left hexp_le hR_pos.le
          _ = T₁ := mul_div_cancel₀ T₁ hR_pos.ne'
      have ht_icc : t ∈ Icc R T₁ := ⟨hRt.le, htT₁⟩
      have ht_pos : 0 < t := lt_trans hR_pos hRt
      have hpow_a : min (R ^ a) (T₁ ^ a) ≤ t ^ a := by
        rcases le_or_gt 0 a with ha0 | ha0
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hR_pos.le hRt.le ha0)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht_pos htT₁ ha0.le)
      have hlog_b : (Real.log T₁) ^ (-b) ≤ (Real.log t) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos (lt_trans hR hRt))
          (Real.log_le_log ht_pos htT₁) (by linarith)
      have hpref : c₀ ≤ A * t ^ a * (Real.log t) ^ (-b) := by
        have h1 : A * min (R ^ a) (T₁ ^ a) ≤ A * t ^ a :=
          mul_le_mul_of_nonneg_left hpow_a hA.le
        exact mul_le_mul h1 hlog_b (Real.rpow_nonneg hlogT₁_pos.le _)
          (mul_nonneg hA.le (Real.rpow_nonneg ht_pos.le _))
      have hlog_tr : Real.log (t / R) = δ := by
        rw [show t / R = Real.exp δ by dsimp [t]; exact mul_div_cancel_left₀ _ hR_pos.ne',
          Real.log_exp]
      have hδ_pow : K ≤ δ ^ c := by
        have hK_eq : (K ^ c⁻¹) ^ c = K := by
          rw [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hc_neg.ne, Real.rpow_one]
        rw [← hK_eq]
        exact Real.rpow_le_rpow_of_nonpos hδ_pos (min_le_right _ _) hc_neg.le
      have hlow : c₀ * K ≤ H t := by
        calc c₀ * K
            ≤ (A * t ^ a * (Real.log t) ^ (-b)) * (Real.log (t / R)) ^ c := by
              rw [hlog_tr]
              exact mul_le_mul hpref hδ_pow hK_pos.le
                (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg ht_pos.le _))
                  (Real.rpow_nonneg (Real.log_pos (lt_trans hR hRt)).le _))
          _ ≤ H t := hH1 t (hsub ht_icc)
      have hc₀K : c₀ * K = max M 1 + 1 := mul_div_cancel₀ _ hc₀_pos.ne'
      linarith [hH_le t ht_icc, le_max_left M 1]
    have hRinf : R < R * slicingLimitConst :=
      lt_mul_of_one_lt_right hR_pos one_lt_slicingLimitConst
    have hlog1 : Real.log R ≤ Real.log (R * slicingLimitConst) :=
      Real.log_le_log hR_pos hRinf.le
    have hlog2 : 0 ≤ Real.log (R * slicingLimitConst) := Real.log_nonneg (by linarith)
    calc T ≤ R := hTR
      _ = Real.exp (Real.log R) := (Real.exp_log hR_pos).symm
      _ ≤ Real.exp (2 * Real.log (R * slicingLimitConst)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (max (2 * Real.log (R * slicingLimitConst)) _) :=
          Real.exp_le_exp.mpr (le_max_left _ _)

end Papers.arxiv_2605_07310
