module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Ghosh, Lior Horesh, Vasileios
   Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru, "Counting Triangles of Graphs via
   Randomized Trace Estimation with Incomplete Matrix-Vector Products", arXiv:2606.22629 (v1),
   https://arxiv.org/abs/2606.22629. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_22629/README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Gaussian Squared Exponential Moment and Sample-Complexity Concentration

This module formalizes the squared sub-Gaussian exponential-moment bound of Zhou (2019) used in
Section 3.3 of Ghosh, Horesh, Kalantzis, Lu, Nowicki, and Ubaru (*Counting Triangles of Graphs via
Randomized Trace Estimation with Incomplete Matrix-Vector Products*, `arXiv:2606.22629v1`),
together with i.i.d. bounded-average Hoeffding and Bernstein $(\varepsilon, \delta)$
sample-complexity guarantees and concrete Rademacher witnesses:

1. **Zhou (2019) squared sub-Gaussian exponential moment**: `zhou_lemma32_subgaussian` for random
   variables satisfying the $L^p$-moment growth bound
   $p^{-1/2} (\mathbb{E}|X|^p)^{1/p} \le K$ ($p \ge 1$), and the Rademacher specialization
   `zhou_lemma32_rademacher` at $K = 1$.
2. **Sample-complexity concentration for i.i.d. bounded averages**: two-sided Hoeffding and
   Bernstein tail bounds (`measureReal_abs_avg_sub_integral_ge_le_hoeffding`,
   `measureReal_abs_avg_sub_integral_ge_le_bernstein`) and their $(\varepsilon, \delta)$
   sample-complexity inversions (`measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding`,
   `measureReal_abs_avg_sub_integral_le_ge_delta_bernstein`).
3. **Concrete Rademacher witnesses**: verification of `zhou_lemma32_subgaussian`, the Hoeffding
   and Bernstein MGF bridges on `TauCeti.Probability.rademacherMeasure`, and the sample-complexity
   theorems on a nontrivial finite product Rademacher space.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2606_22629.zhou_lemma32_subgaussian`
* `Papers.arxiv_2606_22629.zhou_lemma32_rademacher`
* `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_ge_le_hoeffding`
* `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding`
* `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_ge_le_bernstein`
* `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_le_ge_delta_bernstein`
* `Papers.arxiv_2606_22629.exists_nontrivial_rademacher_zhou_and_concentration_witness`

## Source correspondence

* `Triangle_Counting_submission.tex` (`arXiv:2606.22629v1`,
  Section 3.3 `\label{sec3}` / `\label{pro:sample_complexity}`):
  * `\label{eqn:lemma32}` (Zhou 2019, Lemma 3.2):
    `Papers.arxiv_2606_22629.zhou_lemma32_subgaussian`,
    `Papers.arxiv_2606_22629.zhou_lemma32_rademacher`.
  * `\label{eqn:sample_complexity}` (sample-complexity tail and $(\varepsilon, \delta)$ inversion):
    `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_ge_le_hoeffding`,
    `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding`,
    `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_ge_le_bernstein`,
    `Papers.arxiv_2606_22629.measureReal_abs_avg_sub_integral_le_ge_delta_bernstein`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Zhou (2019) Squared Sub-Gaussian Exponential Moment -/

private lemma two_mul_le_exp_sub_exp_neg {z : ℝ} (hz : 0 ≤ z) :
    2 * z ≤ Real.exp z - Real.exp (-z) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp x + Real.exp (-x) - 2) x := by
    intro x _
    have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) ((2 : ℝ) * 1) x :=
      (hasDerivAt_id' x).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hnonneg : ∀ x ∈ interior (Ici (0 : ℝ)), 0 ≤ Real.exp x + Real.exp (-x) - 2 := by
    intro x _
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul : 0 ≤ (Real.exp x + Real.exp (-x) - 2) * Real.exp x := by
      calc (Real.exp x + Real.exp (-x) - 2) * Real.exp x
          = Real.exp x ^ 2 + Real.exp (-x) * Real.exp x - 2 * Real.exp x := by ring
        _ = (Real.exp x - 1) ^ 2 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
        _ ≥ 0 := sq_nonneg _
    exact nonneg_of_mul_nonneg_left hmul hexp_pos
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      hnonneg
  have hle : g 0 ≤ g z := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  simp only [g, neg_zero, Real.exp_zero, sub_self, mul_zero] at hle
  linarith

private lemma exp_le_one_add_add_exp_abs_sub_one_sub_abs (y : ℝ) :
    Real.exp y ≤ 1 + y + (Real.exp |y| - 1 - |y|) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hy]
    have h := two_mul_le_exp_sub_exp_neg (neg_nonneg.mpr hy)
    rw [neg_neg] at h
    linarith

private lemma five_mul_div_exp_pow_le_factorial {k : ℕ} (hk : 4 ≤ k) :
    5 * ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos (Real.exp_pos 1) 4)]
    have hpow : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
    have h_one_add : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
      push_cast; field_simp
    have hpow : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k =
        ((k : ℝ) / Real.exp 1) ^ k * (1 + (k : ℝ)⁻¹) ^ k := by
      rw [hcast, mul_div_right_comm, mul_pow]
    calc 5 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
        = ((k + 1 : ℕ) : ℝ) * (5 * ((k : ℝ) / Real.exp 1) ^ k) *
            ((1 + (k : ℝ)⁻¹) ^ k / Real.exp 1) := by
          rw [pow_succ', hpow]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * 1 := by
          gcongr
          exact (div_le_one (Real.exp_pos 1)).mpr h_one_add
      _ = ((k + 1).factorial : ℝ) := by
          rw [mul_one, Nat.factorial_succ, Nat.cast_mul]

private lemma zhou_constant_lt_sixteen :
    8 + 9 / Real.exp 1 + (2 / 5) * Real.exp 1 ^ 2 < 16 := by
  have h1 : 9 / Real.exp 1 ≤ 9 / 2.7182818283 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.exp_one_gt_d9.le
  have h2 : (2 / 5 : ℝ) * Real.exp 1 ^ 2 ≤ (2 / 5) * 2.7182818286 ^ 2 := by
    gcongr
    exact Real.exp_one_lt_d9.le
  linarith

private lemma integral_sq_pow_le_of_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K : ℝ}
    (hMom : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ ∧
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) ≤ K)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ (X ω ^ 2) ^ k) μ ∧
      ∫ ω, (X ω ^ 2) ^ k ∂μ ≤ ((2 * k : ℕ) : ℝ) ^ k * K ^ (2 * k) := by
  have hp : 1 ≤ 2 * k := by omega
  have hp_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  obtain ⟨hint_abs, hbd⟩ := hMom (2 * k) hp
  have hfn : (fun ω ↦ (X ω ^ 2) ^ k) = fun ω ↦ |X ω| ^ (2 * k) := by
    funext ω; rw [← sq_abs (X ω), ← pow_mul, mul_comm 2 k]
  rw [hfn]
  refine ⟨hint_abs, ?_⟩
  set I : ℝ := ∫ ω, |X ω| ^ (2 * k) ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) _
  have hpow_neg : ((2 * k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
  have hrpow_le : I ^ (((2 * k : ℕ) : ℝ)⁻¹) ≤ ((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * K := by
    calc I ^ (((2 * k : ℕ) : ℝ)⁻¹)
        = ((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            (((2 * k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * I ^ (((2 * k : ℕ) : ℝ)⁻¹)) := by
          rw [← mul_assoc, mul_comm (((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ)), hpow_neg, one_mul]
      _ ≤ ((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hp_pos.le _)
  have hpow_p : (I ^ (((2 * k : ℕ) : ℝ)⁻¹)) ^ (2 * k) ≤
      (((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * K) ^ (2 * k) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hI0 _) hrpow_le (2 * k)
  have hlhs : (I ^ (((2 * k : ℕ) : ℝ)⁻¹)) ^ (2 * k) = I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI0, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hrhs : (((2 * k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * K) ^ (2 * k) =
      ((2 * k : ℕ) : ℝ) ^ k * K ^ (2 * k) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_mul, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * (2 * (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
  exact hlhs ▸ hrhs ▸ hpow_p

private lemma tsum_zhou_tail_series_le {u K : ℝ} (hu0 : 0 ≤ u) (hK : 0 < K)
    (hu_le : u ≤ 1 / (4 * Real.exp 1 * K ^ 2)) :
    let b : ℕ → ℝ := fun k ↦ u ^ k * ((2 * k : ℕ) : ℝ) ^ k * K ^ (2 * k) / (k.factorial : ℝ)
    Summable (fun k ↦ b (k + 2)) ∧ ∑' k : ℕ, b (k + 2) ≤ 16 * u ^ 2 * K ^ 4 := by
  intro b
  set r : ℝ := u * K ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / (4 * Real.exp 1) := by
    dsimp [r]
    calc u * K ^ 2 ≤ (1 / (4 * Real.exp 1 * K ^ 2)) * K ^ 2 :=
          mul_le_mul_of_nonneg_right hu_le (sq_nonneg K)
      _ = 1 / (4 * Real.exp 1) := by field_simp
  have h2er0 : 0 ≤ 2 * Real.exp 1 * r := by positivity
  have h2er_le : 2 * Real.exp 1 * r ≤ 1 / 2 := by
    calc 2 * Real.exp 1 * r ≤ 2 * Real.exp 1 * (1 / (4 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
  have h2er_lt : 2 * Real.exp 1 * r < 1 := lt_of_le_of_lt h2er_le (by norm_num)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp [b]; positivity
  have hb_eq : ∀ k : ℕ, b k = (2 * (k : ℝ) * r) ^ k / (k.factorial : ℝ) := fun k ↦ by
    dsimp [b, r]; push_cast; ring
  have hm4_le : ∀ m : ℕ, b (m + 4) ≤ (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ (m + 4) := by
    intro m
    rw [hb_eq (m + 4)]
    have hm4_pos : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 3)
    have hfac := five_mul_div_exp_pow_le_factorial (k := m + 4) (by omega)
    have hden_pos : 0 < 5 * (((m + 4 : ℕ) : ℝ) / Real.exp 1) ^ (m + 4) := by positivity
    calc (2 * ((m + 4 : ℕ) : ℝ) * r) ^ (m + 4) / ((m + 4).factorial : ℝ)
        ≤ (2 * ((m + 4 : ℕ) : ℝ) * r) ^ (m + 4) /
            (5 * (((m + 4 : ℕ) : ℝ) / Real.exp 1) ^ (m + 4)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hfac
      _ = (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ (m + 4) := by
          rw [div_pow]; field_simp; ring
  have hgeom_m4 : Summable (fun m : ℕ ↦ (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ (m + 4)) := by
    have hs := (summable_geometric_of_lt_one h2er0 h2er_lt).mul_left
      ((1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ 4)
    refine hs.congr fun m ↦ ?_
    rw [pow_add]; ring
  have hsum_m4 : Summable (fun m : ℕ ↦ b (m + 4)) :=
    Summable.of_nonneg_of_le (fun m ↦ hb_nonneg (m + 4)) hm4_le hgeom_m4
  have hsum_m3 : Summable (fun m : ℕ ↦ b (m + 3)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hsum_m4)
  have hsum_m2 : Summable (fun k : ℕ ↦ b (k + 2)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hsum_m3)
  refine ⟨hsum_m2, ?_⟩
  have htsum_split : ∑' k : ℕ, b (k + 2) = b 2 + b 3 + ∑' m : ℕ, b (m + 4) := by
    rw [hsum_m2.tsum_eq_zero_add]
    have h3 : ∑' m : ℕ, b (m + 1 + 2) = b 3 + ∑' m : ℕ, b (m + 4) := by
      have h' := hsum_m3.tsum_eq_zero_add
      simpa [Nat.add_assoc] using h'
    rw [h3, add_assoc]
  have hb2 : b 2 = 8 * r ^ 2 := by
    rw [hb_eq 2]; norm_num [Nat.factorial]; ring
  have hb3 : b 3 ≤ (9 / Real.exp 1) * r ^ 2 := by
    rw [hb_eq 3]
    calc (2 * ((3 : ℕ) : ℝ) * r) ^ 3 / ((3).factorial : ℝ)
        = 36 * r * r ^ 2 := by norm_num [Nat.factorial]; ring
      _ ≤ 36 * (1 / (4 * Real.exp 1)) * r ^ 2 := by gcongr
      _ = (9 / Real.exp 1) * r ^ 2 := by field_simp; ring
  have htsum_m4_le : ∑' m : ℕ, b (m + 4) ≤ (2 / 5 : ℝ) * Real.exp 1 ^ 2 * r ^ 2 := by
    calc ∑' m : ℕ, b (m + 4)
        ≤ ∑' m : ℕ, (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ (m + 4) :=
          hsum_m4.tsum_le_tsum hm4_le hgeom_m4
      _ = (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ 4 * (1 - 2 * Real.exp 1 * r)⁻¹ := by
          have hs := (summable_geometric_of_lt_one h2er0 h2er_lt).hasSum.mul_left
            ((1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ 4)
          rw [tsum_geometric_of_lt_one h2er0 h2er_lt] at hs
          convert hs.tsum_eq using 1
          congr 1; funext m; rw [pow_add]; ring
      _ ≤ (1 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ 4 * 2 := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
      _ = (2 / 5 : ℝ) * (2 * Real.exp 1 * r) ^ 2 * (4 * Real.exp 1 ^ 2 * r ^ 2) := by ring
      _ ≤ (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ 2 * (4 * Real.exp 1 ^ 2 * r ^ 2) := by gcongr
      _ = (2 / 5 : ℝ) * Real.exp 1 ^ 2 * r ^ 2 := by ring
  calc ∑' k : ℕ, b (k + 2)
      = b 2 + b 3 + ∑' m : ℕ, b (m + 4) := htsum_split
    _ ≤ (8 + 9 / Real.exp 1 + (2 / 5) * Real.exp 1 ^ 2) * r ^ 2 := by linarith
    _ ≤ 16 * r ^ 2 := by gcongr; exact zhou_constant_lt_sixteen.le
    _ = 16 * u ^ 2 * K ^ 4 := by dsimp [r]; ring

/-- **Sub-Gaussian squared exponential-moment bound (Zhou, 2019)**: if `X` is a.e.-measurable on a
probability space `(Ω, μ)` with `p^(-1/2) * (∫ |X|^p dμ)^(1/p) ≤ K` for all `p ≥ 1`, and
`0 ≤ γ < 1 / (4 * e * K^2 * A)` with `|a| ≤ A`, then `exp (γ * a * X^2)` is `μ`-integrable and
`∫ exp (γ * a * X^2) dμ ≤ 1 + γ * a * ∫ X^2 dμ + 16 * γ^2 * a^2 * K^4`. -/
theorem zhou_lemma32_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {K A a γ : ℝ}
    (hK : 0 < K) (hA : 0 < A) (ha : |a| ≤ A) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 / (4 * Real.exp 1 * K ^ 2 * A)) (hXm : AEMeasurable X μ)
    (hMom : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ ∧
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) ≤ K) :
    Integrable (fun ω ↦ Real.exp (γ * a * X ω ^ 2)) μ ∧
      ∫ ω, Real.exp (γ * a * X ω ^ 2) ∂μ ≤
        1 + γ * a * ∫ ω, X ω ^ 2 ∂μ + 16 * γ ^ 2 * a ^ 2 * K ^ 4 := by
  set t : ℝ := γ * a
  set u : ℝ := |t|
  have hu0 : 0 ≤ u := abs_nonneg t
  have hu_lt : u < 1 / (4 * Real.exp 1 * K ^ 2) := by
    calc u = γ * |a| := by dsimp [u, t]; rw [abs_mul, abs_of_nonneg hγ0]
      _ ≤ γ * A := mul_le_mul_of_nonneg_left ha hγ0
      _ < (1 / (4 * Real.exp 1 * K ^ 2 * A)) * A := mul_lt_mul_of_pos_right hγ hA
      _ = 1 / (4 * Real.exp 1 * K ^ 2) := by field_simp
  obtain ⟨hsum_b, htsum_b_le⟩ := tsum_zhou_tail_series_le hu0 hK hu_lt.le
  set b : ℕ → ℝ := fun k ↦ u ^ k * ((2 * k : ℕ) : ℝ) ^ k * K ^ (2 * k) / (k.factorial : ℝ)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by dsimp [b]; positivity
  set g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((u * X ω ^ 2) ^ k / (k.factorial : ℝ))
  have hg_meas : ∀ k : ℕ, AEMeasurable (g k) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hXm.pow_const 2).const_mul u).pow_const k).div_const _)
  have hofReal_exp : ∀ ω : Ω,
      ENNReal.ofReal (Real.exp (u * X ω ^ 2)) = ∑' k : ℕ, g k ω := fun ω ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (Real.summable_pow_div_factorial (u * X ω ^ 2))
  have hlint_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω ^ 2)) ∂μ =
      ∑' k : ℕ, ∫⁻ ω, g k ω ∂μ := by
    simp_rw [hofReal_exp]
    exact lintegral_tsum hg_meas
  have hg0 : ∫⁻ ω, g 0 ω ∂μ = ENNReal.ofReal 1 := by
    simp [g]
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa using (integral_sq_pow_le_of_moment_bound hMom (k := 1) le_rfl).1
  have hg1 : ∫⁻ ω, g 1 ω ∂μ = ENNReal.ofReal (u * ∫ ω, X ω ^ 2 ∂μ) := by
    have hfun : (fun ω ↦ g 1 ω) = fun ω ↦ ENNReal.ofReal (u * X ω ^ 2) := by
      funext ω; simp [g]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (hX2_int.const_mul u)
      (.of_forall fun ω ↦ by positivity), integral_const_mul]
  have hgk_le : ∀ k : ℕ, ∫⁻ ω, g (k + 2) ω ∂μ ≤ ENNReal.ofReal (b (k + 2)) := by
    intro k
    obtain ⟨hint_k, hbd_k⟩ := integral_sq_pow_le_of_moment_bound hMom (k := k + 2) (by omega)
    have hint_term : Integrable (fun ω ↦ (u * X ω ^ 2) ^ (k + 2) / ((k + 2).factorial : ℝ)) μ := by
      have h := (hint_k.const_mul (u ^ (k + 2))).div_const ((k + 2).factorial : ℝ)
      refine h.congr (.of_forall fun ω ↦ ?_)
      dsimp; rw [mul_pow]
    have hlint_term : ∫⁻ ω, g (k + 2) ω ∂μ =
        ENNReal.ofReal (∫ ω, (u * X ω ^ 2) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint_term (.of_forall fun ω ↦ by positivity)).symm
    rw [hlint_term]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_eq : ∫ ω, (u * X ω ^ 2) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ =
        u ^ (k + 2) * (∫ ω, (X ω ^ 2) ^ (k + 2) ∂μ) / ((k + 2).factorial : ℝ) := by
      simp_rw [mul_pow, integral_div, integral_const_mul]
    rw [hint_eq]
    dsimp [b]
    rw [mul_assoc (u ^ (k + 2))]
    gcongr
  have htsum_split : ∑' k : ℕ, ∫⁻ ω, g k ω ∂μ =
      (∫⁻ ω, g 0 ω ∂μ) + (∫⁻ ω, g 1 ω ∂μ) + ∑' k : ℕ, ∫⁻ ω, g (k + 2) ω ∂μ := by
    rw [tsum_eq_zero_add' (f := fun k ↦ ∫⁻ ω, g k ω ∂μ) CompleteLattice.summable,
      tsum_eq_zero_add' (f := fun k ↦ ∫⁻ ω, g (k + 1) ω ∂μ) CompleteLattice.summable, add_assoc]
  have htsum_tail_le : ∑' k : ℕ, ∫⁻ ω, g (k + 2) ω ∂μ ≤
      ENNReal.ofReal (16 * u ^ 2 * K ^ 4) := by
    calc ∑' k : ℕ, ∫⁻ ω, g (k + 2) ω ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (b (k + 2)) := tsum_le_tsum hgk_le
      _ = ENNReal.ofReal (∑' k : ℕ, b (k + 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hb_nonneg (k + 2)) hsum_b).symm
      _ ≤ ENNReal.ofReal (16 * u ^ 2 * K ^ 4) := ENNReal.ofReal_le_ofReal htsum_b_le
  have hX2_int_nonneg : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (1 + u * ∫ ω, X ω ^ 2 ∂μ + 16 * u ^ 2 * K ^ 4) := by
    rw [hlint_exp, htsum_split, hg0, hg1]
    calc ENNReal.ofReal 1 + ENNReal.ofReal (u * ∫ ω, X ω ^ 2 ∂μ) +
            ∑' k : ℕ, ∫⁻ ω, g (k + 2) ω ∂μ
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal (u * ∫ ω, X ω ^ 2 ∂μ) +
            ENNReal.ofReal (16 * u ^ 2 * K ^ 4) := by gcongr
      _ = ENNReal.ofReal (1 + u * ∫ ω, X ω ^ 2 ∂μ + 16 * u ^ 2 * K ^ 4) := by
          rw [← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hint_abs : Integrable (fun ω ↦ Real.exp (u * X ω ^ 2)) μ := by
    refine ⟨((hXm.pow_const 2).const_mul u).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖Real.exp (u * X ω ^ 2)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (u * X ω ^ 2)) := by
      funext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint_t : Integrable (fun ω ↦ Real.exp (t * X ω ^ 2)) μ := by
    refine hint_abs.mono' (((hXm.pow_const 2).const_mul t).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _))
  refine ⟨hint_t, ?_⟩
  have hbound_abs : ∫ ω, Real.exp (u * X ω ^ 2) ∂μ ≤
      1 + u * ∫ ω, X ω ^ 2 ∂μ + 16 * u ^ 2 * K ^ 4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_abs (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlint_le
  have hpt : ∀ ω : Ω, Real.exp (t * X ω ^ 2) ≤
      1 + t * X ω ^ 2 + (Real.exp (u * X ω ^ 2) - 1 - u * X ω ^ 2) := fun ω ↦ by
    have habs : |t * X ω ^ 2| = u * X ω ^ 2 := by
      dsimp [u]; rw [abs_mul, abs_of_nonneg (sq_nonneg (X ω))]
    have h := exp_le_one_add_add_exp_abs_sub_one_sub_abs (t * X ω ^ 2)
    rwa [habs] at h
  have hint_l : Integrable (fun ω ↦ 1 + t * X ω ^ 2) μ :=
    (integrable_const 1).add (hX2_int.const_mul t)
  have hint_m : Integrable (fun ω ↦ Real.exp (u * X ω ^ 2) - 1) μ :=
    hint_abs.sub (integrable_const 1)
  have hint_r : Integrable (fun ω ↦ Real.exp (u * X ω ^ 2) - 1 - u * X ω ^ 2) μ :=
    hint_m.sub (hX2_int.const_mul u)
  have hint_rhs : Integrable
      (fun ω ↦ 1 + t * X ω ^ 2 + (Real.exp (u * X ω ^ 2) - 1 - u * X ω ^ 2)) μ :=
    hint_l.add hint_r
  calc ∫ ω, Real.exp (t * X ω ^ 2) ∂μ
      ≤ ∫ ω, (1 + t * X ω ^ 2 + (Real.exp (u * X ω ^ 2) - 1 - u * X ω ^ 2)) ∂μ :=
        integral_mono hint_t hint_rhs hpt
    _ = 1 + t * ∫ ω, X ω ^ 2 ∂μ + (∫ ω, Real.exp (u * X ω ^ 2) ∂μ - 1 - u * ∫ ω, X ω ^ 2 ∂μ) := by
        rw [integral_add hint_l hint_r, integral_add (integrable_const 1) (hX2_int.const_mul t),
          integral_sub hint_m (hX2_int.const_mul u), integral_sub hint_abs (integrable_const 1),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ 1 + t * ∫ ω, X ω ^ 2 ∂μ + 16 * u ^ 2 * K ^ 4 := by linarith
    _ = 1 + γ * a * ∫ ω, X ω ^ 2 ∂μ + 16 * γ ^ 2 * a ^ 2 * K ^ 4 := by
        dsimp [u, t]; rw [sq_abs]; ring

/-- **Rademacher squared exponential-moment bound (Zhou, 2019)**: if `X` has law
`TauCeti.Probability.rademacherMeasure` under `μ`, and `0 ≤ γ < 1 / (4 * e * A)` with `|a| ≤ A`,
then `exp (γ * a * X^2)` is `μ`-integrable and
`∫ exp (γ * a * X^2) dμ ≤ 1 + γ * a * ∫ X^2 dμ + 16 * γ^2 * a^2`. -/
theorem zhou_lemma32_rademacher {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure μ) {A a γ : ℝ}
    (hA : 0 < A) (ha : |a| ≤ A) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / (4 * Real.exp 1 * A)) :
    Integrable (fun ω ↦ Real.exp (γ * a * X ω ^ 2)) μ ∧
      ∫ ω, Real.exp (γ * a * X ω ^ 2) ∂μ ≤
        1 + γ * a * ∫ ω, X ω ^ 2 ∂μ + 16 * γ ^ 2 * a ^ 2 := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hae_pm : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq
  have hae_abs : ∀ᵐ ω ∂μ, |X ω| = 1 :=
    hae_pm.mono fun ω hω ↦ by rcases hω with h1 | h1 <;> simp [h1]
  have hMom : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ |X ω| ^ p) μ ∧
      (p : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ ω, |X ω| ^ p ∂μ) ^ ((p : ℝ)⁻¹) ≤ (1 : ℝ) := by
    intro p hp
    have hae_pow : (fun ω ↦ |X ω| ^ p) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hae_abs.mono fun ω hω ↦ by simp [hω]
    have hint : Integrable (fun ω ↦ |X ω| ^ p) μ :=
      (integrable_const (1 : ℝ)).congr hae_pow.symm
    have hint_eq : ∫ ω, |X ω| ^ p ∂μ = 1 := by
      rw [integral_congr_ae hae_pow, integral_const, probReal_univ, one_smul]
    refine ⟨hint, ?_⟩
    rw [hint_eq, Real.one_rpow, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by norm_num)
  have hres := zhou_lemma32_subgaussian (K := 1) one_pos hA ha hγ0
    (by simpa using hγ) hX.aemeasurable hMom
  simpa using hres

/-! ### 2. Bounded-average concentration and `(ε, δ)` sample complexity -/

private lemma avg_sub_eq_inv_mul_sum_sub {n : ℕ} (hn : 0 < n) (Z : Fin n → ℝ) (m : ℝ) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, Z k - m = (n : ℝ)⁻¹ * ∑ k : Fin n, (Z k - m) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
  field_simp

private lemma measureReal_abs_ge_le_add_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : Ω → ℝ) (ε : ℝ) :
    μ.real {ω | ε ≤ |f ω|} ≤ μ.real {ω | ε ≤ f ω} + μ.real {ω | ε ≤ -f ω} := by
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_abs'.1 hω with hneg | hpos
    · exact Or.inr (by linarith)
    · exact Or.inl hpos
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma one_sub_le_measureReal_le_of_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {ε δ : ℝ}
    (hbound : μ.real {ω | ε ≤ |f ω|} ≤ δ) :
    1 - δ ≤ μ.real {ω | |f ω| ≤ ε} := by
  have huniv : ({ω | |f ω| ≤ ε} ∪ {ω | ε ≤ |f ω|}) = Set.univ := by
    ext ω
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total |f ω| ε
  have hsum : 1 ≤ μ.real {ω | |f ω| ≤ ε} + μ.real {ω | ε ≤ |f ω|} := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real ({ω | |f ω| ≤ ε} ∪ {ω | ε ≤ |f ω|}) := by rw [huniv]
      _ ≤ μ.real {ω | |f ω| ≤ ε} + μ.real {ω | ε ≤ |f ω|} := measureReal_union_le _ _
  linarith

private lemma two_mul_exp_neg_le_delta {n : ℕ} {D ε δ : ℝ} (hD : 0 < D) (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : (2 * D / ε ^ 2) * Real.log (2 / δ) ≤ (n : ℝ)) :
    2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * D)) ≤ δ := by
  have hlog_le : Real.log (2 / δ) ≤ (n : ℝ) * ε ^ 2 / (2 * D) := by
    calc Real.log (2 / δ)
        = (ε ^ 2 / (2 * D)) * ((2 * D / ε ^ 2) * Real.log (2 / δ)) := by field_simp
      _ ≤ (ε ^ 2 / (2 * D)) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_bound (by positivity)
      _ = (n : ℝ) * ε ^ 2 / (2 * D) := by ring
  have hneg_le : -((n : ℝ) * ε ^ 2) / (2 * D) ≤ Real.log (δ / 2) := by
    rw [show Real.log (δ / 2) = -Real.log (2 / δ) by
      rw [← Real.log_inv (2 / δ), inv_div], neg_div]
    linarith
  have hexp_le : Real.exp (-((n : ℝ) * ε ^ 2) / (2 * D)) ≤ δ / 2 :=
    (Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log (by positivity))
  linarith

/-- **Two-sided Hoeffding inequality for empirical averages**: if `Z : Fin n → Ω → ℝ` (`n > 0`)
are independent with common mean `m` and `|Z k| ≤ B` almost surely (`B > 0`), then for `ε ≥ 0`,
`μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k, Z k ω - m|} ≤ 2 * exp (-((n : ℝ) * ε^2) / (2 * B^2))`. -/
theorem measureReal_abs_avg_sub_integral_ge_le_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ k : Fin n, AEMeasurable (Z k) μ) {m B ε : ℝ}
    (hm : ∀ k : Fin n, ∫ ω, Z k ω ∂μ = m) (hB : 0 < B)
    (hb : ∀ k : Fin n, ∀ᵐ ω ∂μ, |Z k ω| ≤ B) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m|} ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * B ^ 2)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Y : Fin n → Ω → ℝ := fun k ω ↦ Z k ω - m
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const
  have hY_neg_indep : iIndepFun (fun k ω ↦ -Y k ω) μ :=
    hY_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  let Bsq : ℝ≥0 := Real.toNNReal (B ^ 2)
  have hBsq_coe : (Bsq : ℝ) = B ^ 2 := Real.coe_toNNReal _ (sq_nonneg B)
  have hY_subG : ∀ k ∈ Finset.univ, HasSubgaussianMGF (Y k) Bsq μ := by
    intro k _
    have hZ_int : Integrable (Z k) μ :=
      Integrable.of_mem_Icc (-B) B (hZ k) ((hb k).mono fun ω hω ↦ abs_le.mp hω)
    have hY_mean : μ[Y k] = 0 := by
      simp [Y, integral_sub hZ_int (integrable_const m), hm k]
    have hY_Icc : ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (-B - m) (B - m) :=
      (hb k).mono fun ω hω ↦ by
        obtain ⟨hl, hr⟩ := abs_le.mp hω
        exact ⟨by linarith, by linarith⟩
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hZ k).sub_const m) hY_Icc hY_mean
    have hc : (‖(B - m) - (-B - m)‖₊ / 2) ^ 2 = Bsq := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, hBsq_coe]
      rw [show (B - m) - (-B - m) = 2 * B by ring, abs_of_pos (by linarith)]
      ring
    exact hc ▸ hsg
  have hY_neg_subG : ∀ k ∈ Finset.univ, HasSubgaussianMGF (fun ω ↦ -Y k ω) Bsq μ :=
    fun k hk ↦ (hY_subG k hk).neg
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
    (ε := (n : ℝ) * ε) (mul_nonneg hn_pos.le hε)
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_neg_indep hY_neg_subG
    (ε := (n : ℝ) * ε) (mul_nonneg hn_pos.le hε)
  have hexp_eq : -((n : ℝ) * ε) ^ 2 / (2 * ((∑ _k : Fin n, Bsq : ℝ≥0) : ℝ)) =
      -((n : ℝ) * ε ^ 2) / (2 * B ^ 2) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hBsq_coe]
    field_simp
  have hset_up : {ω | ε ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m} =
      {ω | (n : ℝ) * ε ≤ ∑ k : Fin n, Y k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, avg_sub_eq_inv_mul_sum_sub hn (fun k ↦ Z k ω) m]
    exact ⟨fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h hn_pos.le,
      fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)⟩
  have hset_lo : {ω | ε ≤ -((n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m)} =
      {ω | (n : ℝ) * ε ≤ ∑ k : Fin n, (-Y k ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, avg_sub_eq_inv_mul_sum_sub hn (fun k ↦ Z k ω) m,
      ← Finset.sum_neg_distrib, ← mul_neg]
    exact ⟨fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h hn_pos.le,
      fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)⟩
  calc μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m|}
      ≤ μ.real {ω | ε ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m} +
          μ.real {ω | ε ≤ -((n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m)} :=
        measureReal_abs_ge_le_add_tails _ _
    _ = μ.real {ω | (n : ℝ) * ε ≤ ∑ k : Fin n, Y k ω} +
          μ.real {ω | (n : ℝ) * ε ≤ ∑ k : Fin n, (-Y k ω)} := by
        rw [hset_up, hset_lo]
    _ ≤ Real.exp (-((n : ℝ) * ε ^ 2) / (2 * B ^ 2)) +
          Real.exp (-((n : ℝ) * ε ^ 2) / (2 * B ^ 2)) := by
        rw [hexp_eq] at hupper hlower
        exact add_le_add hupper hlower
    _ = 2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * B ^ 2)) := by ring

/-- **Hoeffding $(\varepsilon, \delta)$ sample complexity for empirical averages**: under the
hypotheses of `measureReal_abs_avg_sub_integral_ge_le_hoeffding` with `0 < ε` and `0 < δ`,
whenever `(2 * B^2 / ε^2) * log (2 / δ) ≤ n`, we have
`μ.real {ω | |(n : ℝ)⁻¹ * ∑ k, Z k ω - m| ≤ ε} ≥ 1 - δ`. -/
theorem measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ k : Fin n, AEMeasurable (Z k) μ) {m B ε δ : ℝ}
    (hm : ∀ k : Fin n, ∫ ω, Z k ω ∂μ = m) (hB : 0 < B)
    (hb : ∀ k : Fin n, ∀ᵐ ω ∂μ, |Z k ω| ≤ B) (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : (2 * B ^ 2 / ε ^ 2) * Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m| ≤ ε} ≥ 1 - δ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have htail := measureReal_abs_avg_sub_integral_ge_le_hoeffding hn h_indep hZ hm hB hb hε.le
  have hdelta : 2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * B ^ 2)) ≤ δ :=
    two_mul_exp_neg_le_delta (sq_pos_of_pos hB) hε hδ hn_bound
  exact one_sub_le_measureReal_le_of_ge_le (htail.trans hdelta)

/-- **Two-sided Bernstein inequality for empirical averages**: if `Z : Fin n → Ω → ℝ` (`n > 0`)
are independent with common mean `m`, centered bound `|Z k - m| ≤ B` a.s. (`0 ≤ B`), and second
moment `∫ (Z k - m)^2 dμ ≤ v` (`0 ≤ v`), then for `ε ≥ 0`,
`μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k, Z k ω - m|} ≤`
`2 * exp (-((n : ℝ) * ε^2) / (2 * (v + (B/3) * ε)))`. -/
theorem measureReal_abs_avg_sub_integral_ge_le_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ k : Fin n, AEMeasurable (Z k) μ) {m B v ε : ℝ}
    (hm : ∀ k : Fin n, ∫ ω, Z k ω ∂μ = m) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hb : ∀ k : Fin n, ∀ᵐ ω ∂μ, |Z k ω - m| ≤ B)
    (hvar : ∀ k : Fin n, ∫ ω, (Z k ω - m) ^ 2 ∂μ ≤ v) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m|} ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * (v + (B / 3) * ε))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Y : Fin n → Ω → ℝ := fun k ω ↦ Z k ω - m
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const
  let b_nn : ℝ≥0 := Real.toNNReal B
  let v_nn : ℝ≥0 := Real.toNNReal v
  have hb_coe : (b_nn : ℝ) = B := Real.coe_toNNReal B hB
  have hv_coe : (v_nn : ℝ) = v := Real.coe_toNNReal v hv
  have hY_sg : ∀ k ∈ Finset.univ, HasTwoSidedSubGammaMGF (Y k) v_nn (b_nn / 3) μ := by
    intro k _
    have hY_memLp : MemLp (Y k) 2 μ :=
      MemLp.of_bound ((hZ k).sub_const m).aestronglyMeasurable B
        ((hb k).mono fun ω hω ↦ by simpa [Y, Real.norm_eq_abs] using hω)
    have hZ_int : Integrable (Z k) μ :=
      (hY_memLp.integrable one_le_two |>.add (integrable_const m)).congr
        (.of_forall fun ω ↦ by simp [Y])
    have hY_mean : μ[Y k] = 0 := by
      simp [Y, integral_sub hZ_int (integrable_const m), hm k]
    have hb_nn : ∀ᵐ ω ∂μ, |Y k ω| ≤ (b_nn : ℝ) :=
      (hb k).mono fun ω hω ↦ hω.trans_eq hb_coe.symm
    have hbridge := hasTwoSidedSubGammaMGF_of_ae_abs_le ((hZ k).sub_const m) hY_mean hb_nn
    have hvar_nn : Real.toNNReal (∫ ω, (Y k ω) ^ 2 ∂μ) ≤ v_nn := by
      rw [Real.toNNReal_le_iff_le_coe, hv_coe]
      exact hvar k
    exact hbridge.mono hvar_nn le_rfl
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hY_indep hY_sg
  have hsup_le : (Finset.univ : Finset (Fin n)).sup (fun _ ↦ b_nn / 3) ≤ b_nn / 3 :=
    Finset.sup_le fun _ _ ↦ le_rfl
  have hsum_sg' : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ k : Fin n, Y k ω) (n • v_nn) (b_nn / 3) μ := by
    refine hsum_sg.mono ?_ hsup_le
    simp only [Finset.sum_const, Finset.card_fin, le_rfl]
  have htail := hsum_sg'.measureReal_abs_ge_le (t := (n : ℝ) * ε) (mul_nonneg hn_pos.le hε)
  have hset_eq : {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m|} =
      {ω | (n : ℝ) * ε ≤ |∑ k : Fin n, Y k ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, avg_sub_eq_inv_mul_sum_sub hn (fun k ↦ Z k ω) m]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    exact ⟨fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h hn_pos.le,
      fun h ↦ by simpa [hn_pos.ne'] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)⟩
  have hexp_eq : -((n : ℝ) * ε) ^ 2 / (2 * (((n • v_nn : ℝ≥0) : ℝ) +
      ((b_nn / 3 : ℝ≥0) : ℝ) * ((n : ℝ) * ε))) =
      -((n : ℝ) * ε ^ 2) / (2 * (v + (B / 3) * ε)) := by
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_ofNat, hv_coe, hb_coe]
    rw [show 2 * ((n : ℝ) * v + B / 3 * ((n : ℝ) * ε)) = (n : ℝ) * (2 * (v + (B / 3) * ε)) by ring,
      show -((n : ℝ) * ε) ^ 2 = (n : ℝ) * (-((n : ℝ) * ε ^ 2)) by ring]
    exact mul_div_mul_left _ _ hn_pos.ne'
  rw [hset_eq, ← hexp_eq]
  exact htail

/-- **Bernstein $(\varepsilon, \delta)$ sample complexity for empirical averages**: under the
hypotheses of `measureReal_abs_avg_sub_integral_ge_le_bernstein` with `0 < B ∨ 0 < v`, `0 < ε`,
and `0 < δ`, whenever `2 * (v + (B / 3) * ε) / ε^2 * log (2 / δ) ≤ n`, we have
`μ.real {ω | |(n : ℝ)⁻¹ * ∑ k, Z k ω - m| ≤ ε} ≥ 1 - δ`. -/
theorem measureReal_abs_avg_sub_integral_le_ge_delta_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Z : Fin n → Ω → ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ k : Fin n, AEMeasurable (Z k) μ) {m B v ε δ : ℝ}
    (hm : ∀ k : Fin n, ∫ ω, Z k ω ∂μ = m) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hBv : 0 < B ∨ 0 < v)
    (hb : ∀ k : Fin n, ∀ᵐ ω ∂μ, |Z k ω - m| ≤ B)
    (hvar : ∀ k : Fin n, ∫ ω, (Z k ω - m) ^ 2 ∂μ ≤ v)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : 2 * (v + (B / 3) * ε) / ε ^ 2 * Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |(n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω - m| ≤ ε} ≥ 1 - δ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have htail := measureReal_abs_avg_sub_integral_ge_le_bernstein
    hn h_indep hZ hm hB hv hb hvar hε.le
  have hD_pos : 0 < v + (B / 3) * ε := by
    rcases hBv with hBp | hvp
    · linarith [mul_pos (div_pos hBp (by norm_num : (0 : ℝ) < 3)) hε]
    · have : 0 ≤ (B / 3) * ε := by positivity
      linarith
  have hdelta : 2 * Real.exp (-((n : ℝ) * ε ^ 2) / (2 * (v + (B / 3) * ε))) ≤ δ :=
    two_mul_exp_neg_le_delta hD_pos hε hδ hn_bound
  exact one_sub_le_measureReal_le_of_ge_le (htail.trans hdelta)

/-! ### 3. Concrete Rademacher Witnesses -/

/-- Concrete witness verifying `zhou_lemma32_subgaussian`, the Hoeffding and Bernstein MGF
bridges on `TauCeti.Probability.rademacherMeasure`, and the Hoeffding and Bernstein $(\varepsilon,
\delta)$ concentration theorems on the nontrivial `Fin 16 → ℝ` product Rademacher space. -/
theorem exists_nontrivial_rademacher_zhou_and_concentration_witness :
    (Integrable (fun x : ℝ ↦ Real.exp ((1 / 16 : ℝ) * 1 * x ^ 2))
        TauCeti.Probability.rademacherMeasure ∧
      ∫ x : ℝ, Real.exp ((1 / 16 : ℝ) * 1 * x ^ 2) ∂TauCeti.Probability.rademacherMeasure ≤
        1 + (1 / 16 : ℝ) * 1 * ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure +
          16 * (1 / 16 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 4) ∧
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure ∧
    HasTwoSidedSubGammaMGF id 1 (1 / 3) TauCeti.Probability.rademacherMeasure ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Z : Fin 16 → Ω → ℝ),
      IsProbabilityMeasure P ∧
        P.real {ω | 1 ≤ |(16 : ℝ)⁻¹ * ∑ k : Fin 16, Z k ω - 0|} ≤
          2 * Real.exp (-((16 : ℝ) * 1 ^ 2) / (2 * 1 ^ 2)) ∧
        P.real {ω | 1 ≤ |(16 : ℝ)⁻¹ * ∑ k : Fin 16, Z k ω - 0|} ≤
          2 * Real.exp (-((16 : ℝ) * 1 ^ 2) / (2 * (1 + (1 / 3 : ℝ) * 1))) ∧
        (P.real {ω | |(16 : ℝ)⁻¹ * ∑ k : Fin 16, Z k ω - 0| ≤ 1 / 2} ≥ 1 - (1 / 2 : ℝ) ∧
          P.real {ω | |(16 : ℝ)⁻¹ * ∑ k : Fin 16, Z k ω - 0| ≤ 1} ≥ 1 - (1 / 2 : ℝ)) := by
  have hae_pm : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hae_abs : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |x| = 1 :=
    hae_pm.mono fun x hx ↦ by rcases hx with h | h <;> simp [h]
  have hMom : ∀ p : ℕ, 1 ≤ p →
      Integrable (fun x : ℝ ↦ |x| ^ p) TauCeti.Probability.rademacherMeasure ∧
        (p : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∫ x : ℝ, |x| ^ p ∂TauCeti.Probability.rademacherMeasure) ^ ((p : ℝ)⁻¹) ≤ (1 : ℝ) := by
    intro p hp
    refine ⟨TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩
    have hae_pow : (fun x : ℝ ↦ |x| ^ p) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ 1 :=
      hae_abs.mono fun x hx ↦ by simp [hx]
    have hint_eq : ∫ x : ℝ, |x| ^ p ∂TauCeti.Probability.rademacherMeasure = 1 := by
      rw [integral_congr_ae hae_pow, integral_const, probReal_univ, one_smul]
    rw [hint_eq, Real.one_rpow, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by norm_num)
  have hzhou := zhou_lemma32_subgaussian (μ := TauCeti.Probability.rademacherMeasure) (X := id)
    (K := 1) (A := 1) (a := 1) (γ := 1 / 16) one_pos one_pos (by norm_num) (by norm_num)
    (by
      rw [lt_div_iff₀ (by positivity)]
      linarith [Real.exp_one_lt_three])
    aemeasurable_id hMom
  have hhoeff_bridge : HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure := by
    have hIcc : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, (id x) ∈ Set.Icc (-1 : ℝ) 1 :=
      hae_abs.mono fun x hx ↦ abs_le.mp hx.le
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id hIcc
      TauCeti.Probability.integral_id_rademacherMeasure
    have hparam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; norm_num [Real.norm_eq_abs]
    exact hparam ▸ hsg
  have hbern_bridge :
      HasTwoSidedSubGammaMGF id 1 (1 / 3) TauCeti.Probability.rademacherMeasure := by
    have h2 : ∫ x : ℝ, (id x) ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
      simp
    have hbg := hasTwoSidedSubGammaMGF_of_ae_abs_le aemeasurable_id
      TauCeti.Probability.integral_id_rademacherMeasure (b := 1)
      (hae_abs.mono fun x hx ↦ hx.le)
    simpa [h2] using hbg
  let P : Measure (Fin 16 → ℝ) :=
    Measure.pi fun _ : Fin 16 ↦ TauCeti.Probability.rademacherMeasure
  let Z : Fin 16 → (Fin 16 → ℝ) → ℝ := fun k ω ↦ ω k
  have hZ_indep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ_law : ∀ k : Fin 16, HasLaw (Z k) TauCeti.Probability.rademacherMeasure P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hZ_meas : ∀ k : Fin 16, AEMeasurable (Z k) P := fun k ↦ (hZ_law k).aemeasurable
  have hZ_mean : ∀ k : Fin 16, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    rw [(hZ_law k).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hZ_abs : ∀ k : Fin 16, ∀ᵐ ω ∂P, |Z k ω| ≤ 1 := fun k ↦ by
    refine (ae_map_iff (hZ_law k).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).1 ?_
    rw [(hZ_law k).map_eq]
    exact hae_abs.mono fun _ hx ↦ hx.le
  have hZ_abs_sub : ∀ k : Fin 16, ∀ᵐ ω ∂P, |Z k ω - 0| ≤ 1 := fun k ↦ by
    simpa using hZ_abs k
  have hZ_sq : ∀ k : Fin 16, ∫ ω, (Z k ω - 0) ^ 2 ∂P ≤ 1 := fun k ↦ by
    simp only [sub_zero]
    change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ Z k) ω ∂P ≤ 1
    rw [(hZ_law k).integral_comp (by fun_prop),
      TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 1.4 := by
    rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hhoeff_tail := measureReal_abs_avg_sub_integral_ge_le_hoeffding
    (n := 16) (by norm_num) hZ_indep hZ_meas hZ_mean (m := 0) (B := 1) one_pos hZ_abs
    (ε := 1) zero_le_one
  have hbern_tail := measureReal_abs_avg_sub_integral_ge_le_bernstein
    (n := 16) (by norm_num) hZ_indep hZ_meas hZ_mean (m := 0) (B := 1) (v := 1)
    zero_le_one zero_le_one hZ_abs_sub hZ_sq (ε := 1) zero_le_one
  have hhoeff_conc := measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding
    (n := 16) (by norm_num) hZ_indep hZ_meas hZ_mean (m := 0) (B := 1) one_pos hZ_abs
    (ε := 1 / 2) (by norm_num) (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num; linarith)
  have hbern_conc := measureReal_abs_avg_sub_integral_le_ge_delta_bernstein
    (n := 16) (by norm_num) hZ_indep hZ_meas hZ_mean (m := 0) (B := 1) (v := 1)
    zero_le_one zero_le_one (Or.inl one_pos) hZ_abs_sub hZ_sq (ε := 1) one_pos
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num; linarith)
  refine ⟨hzhou, hhoeff_bridge, hbern_bridge, Fin 16 → ℝ, inferInstance, inferInstance, P, Z,
    inferInstance, hhoeff_tail, ?_, hhoeff_conc, hbern_conc⟩
  simpa using hbern_tail

end Papers.arxiv_2606_22629
