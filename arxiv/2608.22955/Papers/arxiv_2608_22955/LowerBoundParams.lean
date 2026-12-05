module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2608_22955.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_22955.ElementaryBounds
import Papers.arxiv_2608_22955.RestrictedPartitions

/-!
# Lower-Bound Parameters and Restricted Family Asymptotics

This module defines the concrete parameter sequences used in the rectangle-packing lower bound for
$p(m, n)$ under standard Lean axioms and establishes their admissibility, column-width capacity,
remaining-area, and asymptotic cardinality estimates:

## Main declarations

* `targetSize` ($T_{a,n} = \lfloor \frac{mn}{H_m a^2} \rfloor$), `colNu`
  ($\nu_{a,n} = \nu_{T_{a,n}}$), `colWidth` ($c_{a,n} = \lceil T_{a,n} / q_a \rceil + \nu_{a,n}$),
  and `thetaRatio` ($\theta_m = \frac{m}{H_m} \sum_{a=2}^m \frac{1}{a^2 \lfloor m/a \rfloor}$).
* `thetaRatio_lt_one`, `tendsto_targetSize_atTop`, `colNu_isBigO_sqrt_log`, `eventually_le_colNu`,
  `eventually_sum_colWidth_le`, `col_capacity_le`, `targetSize_weighted_sum_le`,
  `targetSize_one_add_weighted_sum_le`, and `eventually_sigma_one_add_le_targetSize`: parameter
  growth and geometric packing admissibility inequalities.
* `sum_sqrt_targetSize_sub_isBigO`, `log_card_familyA_targetSize_sub_isBigO`, and
  `sum_log_card_familyA_targetSize_sub_isBigO`: asymptotic evaluation of
  $\sum_{a=1}^m \sqrt{T_{a,n}}$ and the total logarithmic count of independent restricted
  partitions.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`, Section 4 `\label{sec: proof}`,
  lines 612--699 and 709--741).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22955

open scoped Asymptotics BigOperators Finset

/-! ### Concrete Parameter Sequences and Ratio Constant -/

/-- Target partition weight cutoff $T_{a,n} := \lfloor \frac{mn}{H_m a^2} \rfloor$ for height
class $a$ inside an $m \times n$ rectangle. -/
noncomputable def targetSize (m n a : ℕ) : ℕ :=
  Nat.floor ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2))

/-- Definitional unfolding of `targetSize`. -/
theorem targetSize_def (m n a : ℕ) :
    targetSize m n a =
      Nat.floor ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) := by
  rw [targetSize]

private lemma harmonic_cast_nonneg (m : ℕ) : (0 : ℝ) ≤ (harmonic m : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]
  exact Finset.sum_nonneg fun a _ ↦ by positivity

private lemma one_le_harmonic_cast {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ (harmonic m : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]
  calc (1 : ℝ)
      = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ) :=
        Finset.single_le_sum (f := fun a : ℕ ↦ (1 : ℝ) / (a : ℝ))
          (fun a _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)

private lemma targetSize_arg_nonneg (m n a : ℕ) :
    0 ≤ (m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2) := by
  have hh : (0 : ℝ) ≤ (harmonic m : ℝ) := harmonic_cast_nonneg m
  positivity

/-- Integer-cast identity `(targetSize m n a : ℤ) = ⌊m * n / (H_m * a^2)⌋`. -/
theorem targetSize_coe_int_eq_floor (m n a : ℕ) :
    (targetSize m n a : ℤ) =
      ⌊(m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)⌋ := by
  rw [targetSize_def]
  exact Int.natCast_floor_eq_floor (targetSize_arg_nonneg m n a)

/-- Part-size ceiling $\nu_{a,n} := \nu_{T_{a,n}}$ with $K = m^2$ for height class $a$. -/
noncomputable def colNu (m n a : ℕ) : ℕ :=
  nuParam (m ^ 2) (targetSize m n a)

/-- Definitional unfolding of `colNu`. -/
theorem colNu_def (m n a : ℕ) :
    colNu m n a = nuParam (m ^ 2) (targetSize m n a) := by
  rw [colNu]

/-- Reserved column width $c_{a,n} := \lceil T_{a,n} / \lfloor m / a \rfloor \rceil + \nu_{a,n}$
for height class $a$. -/
noncomputable def colWidth (m n a : ℕ) : ℕ :=
  Nat.ceil ((targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ)) + colNu m n a

/-- Definitional unfolding of `colWidth`. -/
theorem colWidth_def (m n a : ℕ) :
    colWidth m n a =
      Nat.ceil ((targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ)) + colNu m n a := by
  rw [colWidth]

/-- Integer-cast identity `(colWidth m n a : ℤ) = ⌈T_{a,n} / ⌊m / a⌋⌉ + ν_{a,n}`. -/
theorem colWidth_coe_int_eq_ceil_add (m n a : ℕ) :
    (colWidth m n a : ℤ) =
      ⌈(targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ)⌉ + (colNu m n a : ℤ) := by
  rw [colWidth_def, Nat.cast_add, Int.natCast_ceil_eq_ceil (by positivity)]

/-- Column-width density ratio
$\theta_m := \frac{m}{H_m} \sum_{a=2}^m \frac{1}{a^2 \lfloor m / a \rfloor}$. -/
noncomputable def thetaRatio (m : ℕ) : ℝ :=
  ((m : ℝ) / (harmonic m : ℝ)) *
    ∑ a ∈ Finset.Icc 2 m, (1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ))

/-- Definitional unfolding of `thetaRatio`. -/
theorem thetaRatio_def (m : ℕ) :
    thetaRatio m =
      ((m : ℝ) / (harmonic m : ℝ)) *
        ∑ a ∈ Finset.Icc 2 m, (1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) := by
  rw [thetaRatio]

/-- For every integer $m \ge 2$, the column-width density ratio satisfies $\theta_m < 1$. -/
theorem thetaRatio_lt_one {m : ℕ} (hm : 2 ≤ m) : thetaRatio m < 1 := by
  rw [thetaRatio_def, div_mul_eq_mul_div, div_lt_one (harmonic_pos (by omega))]
  exact mul_sum_inv_sq_floor_div_lt_harmonic hm

/-! ### Admissibility and Packing Capacity Estimates -/

private lemma targetSize_le_real (m n a : ℕ) :
    (targetSize m n a : ℝ) ≤ (m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2) := by
  rw [targetSize_def]
  exact Nat.floor_le (targetSize_arg_nonneg m n a)

private lemma lt_targetSize_add_one (m n a : ℕ) :
    (m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2) < (targetSize m n a : ℝ) + 1 := by
  rw [targetSize_def]
  exact Nat.lt_floor_add_one _

private lemma targetSize_le_mul {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (n : ℕ) :
    targetSize m n a ≤ m * n := by
  have hh1 : (1 : ℝ) ≤ (harmonic m : ℝ) := one_le_harmonic_cast hm
  have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith
  have hden : (1 : ℝ) ≤ (harmonic m : ℝ) * (a : ℝ) ^ 2 := by nlinarith
  have hreal : (targetSize m n a : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
    (targetSize_le_real m n a).trans (div_le_self (by positivity) hden)
  exact_mod_cast hreal

/-- For fixed $m \ge 1$ and $a \ge 1$, $T_{a,n} \to \infty$ as $n \to \infty$. -/
theorem tendsto_targetSize_atTop {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    Filter.Tendsto (fun n : ℕ ↦ targetSize m n a) Filter.atTop Filter.atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  let c : ℝ := (m : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mpr Filter.tendsto_id
  have hlin : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) + (-1 : ℝ)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hc_pos hnat).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hlin
  have hlt := lt_targetSize_add_one m n a
  have heq : (m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2) = c * (n : ℝ) := by
    dsimp only [c]
    ring
  linarith

private lemma log_targetSize_isBigO_log {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    (fun n : ℕ ↦ Real.log (targetSize m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (max m 2)] with n hn
  have hmn : m ≤ n := (le_max_left m 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right m 2).trans hn
  have hlog_t : 0 ≤ Real.log (targetSize m n a : ℝ) := Real.log_natCast_nonneg _
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_t, Real.norm_eq_abs, abs_of_nonneg hlog_n]
  rcases Nat.eq_zero_or_pos (targetSize m n a) with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero, Real.log_zero]
    linarith
  · have hle_sq : targetSize m n a ≤ n ^ 2 := by
      calc targetSize m n a
          ≤ m * n := targetSize_le_mul hm ha n
        _ ≤ n * n := Nat.mul_le_mul_right n hmn
        _ = n ^ 2 := (sq n).symm
    have hle_real : (targetSize m n a : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_sq
    calc Real.log (targetSize m n a : ℝ)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr ht_pos) hle_real
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num

/-- For fixed $m \ge 1$ and $a \ge 1$, $\nu_{a,n} = O(\sqrt{n}\log n)$ as $n \to \infty$. -/
theorem colNu_isBigO_sqrt_log {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    (fun n : ℕ ↦ (colNu m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (fun n : ℕ ↦ (colNu m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (targetSize m n a : ℝ) * Real.log (targetSize m n a : ℝ) := by
    have hcomp := (nuParam_isBigO_sqrt_log (m ^ 2)).comp_tendsto (tendsto_targetSize_atTop hm ha)
    exact hcomp.congr_left fun n ↦ by rw [colNu_def, Function.comp_apply]
  have hsqrt : (fun n : ℕ ↦ Real.sqrt (targetSize m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt (m : ℝ)) ?_
    filter_upwards with n
    have hle : (targetSize m n a : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      exact_mod_cast targetSize_le_mul hm ha n
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt hle
  exact h1.trans (hsqrt.mul (log_targetSize_isBigO_log hm ha))

private lemma tendsto_partBound_atTop :
    Filter.Tendsto partBound Filter.atTop Filter.atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have hnat : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mpr Filter.tendsto_id
  have hprod : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ) * Real.log (t : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp hnat).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hnat)
  have h2 : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ) * (Real.sqrt (t : ℝ) * Real.log (t : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hprod
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_) h2
  rw [partBound_def]
  linarith [Nat.le_ceil (2 * Real.sqrt (t : ℝ) * Real.log (t : ℝ))]

/-- For fixed $m \ge 1$, eventually $m \le \nu_{a,n}$ holds simultaneously for all
$a \in \{1, \dots, m\}$. -/
theorem eventually_le_colNu {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ Finset.Icc 1 m, m ≤ colNu m n a := by
  rw [Filter.eventually_all_finset]
  intro a ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have htend : Filter.Tendsto (fun n : ℕ ↦ colNu m n a) Filter.atTop Filter.atTop := by
    have hcomp := (tendsto_partBound_atTop.comp (tendsto_sigmaParam_atTop (m ^ 2))).comp
      (tendsto_targetSize_atTop hm ha1)
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, colNu_def, nuParam_def]
  exact htend.eventually_ge_atTop m

private lemma isLittleO_sqrt_mul_log_natCast :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  have hlog : Real.log =o[Filter.atTop] Real.sqrt := by
    refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr_right fun x ↦ ?_
    exact (Real.sqrt_eq_rpow x).symm
  have hid : (fun x : ℝ ↦ Real.sqrt x * Real.log x) =o[Filter.atTop] fun x : ℝ ↦ x := by
    refine ((Asymptotics.isBigO_refl Real.sqrt Filter.atTop).mul_isLittleO hlog).congr'
      Filter.EventuallyEq.rfl ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.mul_self_sqrt hx
  exact hid.comp_tendsto (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)

/-- For fixed $m \ge 2$, the total reserved column width satisfies
$\sum_{a=2}^m c_{a,n} \le n$ for all sufficiently large $n$. -/
theorem eventually_sum_colWidth_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop, ∑ a ∈ Finset.Icc 2 m, colWidth m n a ≤ n := by
  have htheta : 0 < 1 - thetaRatio m := sub_pos.mpr (thetaRatio_lt_one hm)
  have hsum_nu : (fun n : ℕ ↦ ∑ a ∈ Finset.Icc 2 m, (colNu m n a : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    have hs := Asymptotics.IsLittleO.sum fun a (ha : a ∈ Finset.Icc 2 m) ↦
      (colNu_isBigO_sqrt_log (m := m) (a := a) (by omega)
        (le_trans (by norm_num) (Finset.mem_Icc.mp ha).1)).trans_isLittleO
        isLittleO_sqrt_mul_log_natCast
    exact hs.congr_left fun n ↦ Finset.sum_apply n _ _
  have hconst : (fun _ : ℕ ↦ ((m - 1 : ℕ) : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
    refine Asymptotics.isLittleO_const_left.mpr (Or.inr ?_)
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_)
      (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)
    simp only [Function.comp_apply, Real.norm_eq_abs]
    exact le_abs_self (n : ℝ)
  have herr := (hconst.add hsum_nu).bound htheta
  filter_upwards [herr] with n hn
  have herr_nonneg : 0 ≤ ((m - 1 : ℕ) : ℝ) + ∑ a ∈ Finset.Icc 2 m, (colNu m n a : ℝ) :=
    add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, abs_of_nonneg herr_nonneg,
    Real.norm_eq_abs, abs_of_nonneg hn_nonneg] at hn
  have hterm : ∀ a ∈ Finset.Icc 2 m,
      (colWidth m n a : ℝ) ≤
        ((m : ℝ) / (harmonic m : ℝ)) *
          ((1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ))) * (n : ℝ) +
          (1 + (colNu m n a : ℝ)) := by
    intro a ha
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have ham : a ≤ m := (Finset.mem_Icc.mp ha).2
    have hq_pos : 0 < m / a := Nat.div_pos ham (by omega)
    have hq_real_pos : (0 : ℝ) < ((m / a : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
    have hceil : (Nat.ceil ((targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ)) : ℝ) ≤
        (targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv : (targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ) ≤
        ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) / ((m / a : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (targetSize_le_real m n a) hq_real_pos.le
    have halg : ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) / ((m / a : ℕ) : ℝ) =
        ((m : ℝ) / (harmonic m : ℝ)) *
          ((1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ))) * (n : ℝ) := by
      ring
    rw [colWidth_def, Nat.cast_add]
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hcard : ((Finset.Icc 2 m).card : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    have : m + 1 - 2 = m - 1 := by omega
    rw [this]
  have hrhs :
      ∑ a ∈ Finset.Icc 2 m,
        (((m : ℝ) / (harmonic m : ℝ)) *
            ((1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ))) * (n : ℝ) +
          (1 + (colNu m n a : ℝ))) =
        thetaRatio m * (n : ℝ) +
          (((m - 1 : ℕ) : ℝ) + ∑ a ∈ Finset.Icc 2 m, (colNu m n a : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcard, ← Finset.sum_mul, ← Finset.mul_sum, ← thetaRatio_def]
  have htotal_real : ((∑ a ∈ Finset.Icc 2 m, colWidth m n a : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    linarith [hsum_le, hrhs]
  exact_mod_cast htotal_real

private lemma sigmaParam_le_self (K l : ℕ) : sigmaParam K l ≤ l := by
  rw [sigmaParam_def]
  refine Nat.floor_le_of_le ?_
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
  have hnonneg : 0 ≤ (2 * (K : ℝ) + 1) * Real.sqrt (l : ℝ) * Real.log (l : ℝ) := by positivity
  linarith

/-- For $2 \le a \le m$ and every $n$, the strip-packing capacity condition
$\sigma_{T_{a,n}} + q_a \nu_{a,n} \le q_a c_{a,n}$ holds with $q_a = \lfloor m / a \rfloor$. -/
theorem col_capacity_le {m n a : ℕ} (ha2 : 2 ≤ a) (ham : a ≤ m) :
    sigmaParam (m ^ 2) (targetSize m n a) + (m / a) * colNu m n a ≤
      (m / a) * colWidth m n a := by
  have hq_pos : 0 < m / a := Nat.div_pos ham (by omega)
  have hq_real_pos : (0 : ℝ) < ((m / a : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
  let c : ℕ := Nat.ceil ((targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ))
  have htc_real : (targetSize m n a : ℝ) ≤ ((m / a : ℕ) : ℝ) * (c : ℝ) := by
    have hceil : (targetSize m n a : ℝ) / ((m / a : ℕ) : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ hq_real_pos).mp hceil
    linarith
  have htc : targetSize m n a ≤ (m / a) * c := by exact_mod_cast htc_real
  have hsig : sigmaParam (m ^ 2) (targetSize m n a) ≤ (m / a) * c :=
    (sigmaParam_le_self (m ^ 2) (targetSize m n a)).trans htc
  rw [colWidth_def, Nat.mul_add]
  exact Nat.add_le_add_right hsig _

/-- For $m \ge 1$ and every $n$, the area-weighted sum of target sizes satisfies
$\sum_{a=1}^m a T_{a,n} \le m n$. -/
theorem targetSize_weighted_sum_le {m n : ℕ} (hm : 1 ≤ m) :
    ∑ a ∈ Finset.Icc 1 m, a * targetSize m n a ≤ m * n := by
  have hh_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm
  have hterm : ∀ a ∈ Finset.Icc 1 m,
      (a : ℝ) * (targetSize m n a : ℝ) ≤
        ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    calc (a : ℝ) * (targetSize m n a : ℝ)
        ≤ (a : ℝ) * ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (targetSize_le_real m n a) ha_pos.le
      _ = ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
          field_simp [hh_pos.ne', ha_pos.ne']
  have hsum_real : ((∑ a ∈ Finset.Icc 1 m, a * targetSize m n a : ℕ) : ℝ) ≤
      (m : ℝ) * (n : ℝ) := by
    push_cast
    calc ∑ a ∈ Finset.Icc 1 m, (a : ℝ) * (targetSize m n a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 m,
            ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * ((1 : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) *
            ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * (harmonic m : ℝ) := by
          rw [← harmonic_cast_eq_sum_Icc]
      _ = (m : ℝ) * (n : ℝ) := div_mul_cancel₀ _ hh_pos.ne'
  exact_mod_cast hsum_real

/-- Split form $T_{1,n} + \sum_{a=2}^m a T_{a,n} \le m n$ of the area-weighted target-size bound
for $m \ge 1$. -/
theorem targetSize_one_add_weighted_sum_le {m n : ℕ} (hm : 1 ≤ m) :
    targetSize m n 1 + ∑ a ∈ Finset.Icc 2 m, a * targetSize m n a ≤ m * n := by
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsum := targetSize_weighted_sum_le (n := n) hm
  rw [hsplit, Finset.sum_insert (by simp), one_mul] at hsum
  exact hsum

/-- For fixed $m \ge 1$, $\sigma_{T_{1,n}} + m^2 \nu_{1,n} \le T_{1,n}$ holds for all sufficiently
large $n$. -/
theorem eventually_sigma_one_add_le_targetSize {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop,
      sigmaParam (m ^ 2) (targetSize m n 1) + m ^ 2 * colNu m n 1 ≤ targetSize m n 1 := by
  have hK : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hev := (tendsto_targetSize_atTop hm le_rfl).eventually (sigmaParam_add_mul_nuParam_le hK)
  filter_upwards [hev] with n hn
  rw [colNu_def]
  exact hn

/-! ### Asymptotics of Square-Root Sums and Restricted Partition Counts -/

private lemma sum_sqrt_exact_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 m,
      Real.sqrt ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) =
      Real.sqrt ((m : ℝ) * (harmonic m : ℝ) * (n : ℝ)) := by
  have hh_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm
  have hterm : ∀ a ∈ Finset.Icc 1 m,
      Real.sqrt ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)) =
        Real.sqrt ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    rw [← div_div, Real.sqrt_div (by positivity), Real.sqrt_sq ha_pos.le, div_eq_mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← harmonic_cast_eq_sum_Icc]
  have hnonneg : 0 ≤ Real.sqrt ((m : ℝ) * (n : ℝ) / (harmonic m : ℝ)) * (harmonic m : ℝ) := by
    positivity
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hh_pos.ne']

/-- For fixed $m \ge 1$,
$\sum_{a=1}^m \sqrt{T_{a,n}} = \sqrt{m H_m n} + O(n^{-1/2})$ as $n \to \infty$. -/
theorem sum_sqrt_targetSize_sub_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦
      (∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ)) -
        Real.sqrt ((m : ℝ) * (harmonic m : ℝ) * (n : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hper_a : ∀ a ∈ Finset.Icc 1 m,
      (fun n : ℕ ↦
        Real.sqrt (targetSize m n a : ℝ) -
          Real.sqrt ((m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2))) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hh_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    let c : ℝ := (m : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    refine Asymptotics.IsBigO.of_bound (1 / Real.sqrt c) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let x : ℝ := (m : ℝ) * (n : ℝ) / ((harmonic m : ℝ) * (a : ℝ) ^ 2)
    have hx_eq : x = c * (n : ℝ) := by dsimp only [x, c]; ring
    have hx_pos : 0 < x := by rw [hx_eq]; positivity
    have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have ht_le_x : (targetSize m n a : ℝ) ≤ x := targetSize_le_real m n a
    have hsqrt_le : Real.sqrt (targetSize m n a : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt ht_le_x
    have hdiff_nonneg : 0 ≤ Real.sqrt x - Real.sqrt (targetSize m n a : ℝ) :=
      sub_nonneg.mpr hsqrt_le
    have hx_sub_lt : x - (targetSize m n a : ℝ) < 1 := by
      dsimp only [x]
      linarith [lt_targetSize_add_one m n a]
    have hsq_diff :
        (Real.sqrt x - Real.sqrt (targetSize m n a : ℝ)) *
          (Real.sqrt x + Real.sqrt (targetSize m n a : ℝ)) =
          x - (targetSize m n a : ℝ) := by
      have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      have h2 : Real.sqrt (targetSize m n a : ℝ) ^ 2 = (targetSize m n a : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      linarith [show (Real.sqrt x - Real.sqrt (targetSize m n a : ℝ)) *
          (Real.sqrt x + Real.sqrt (targetSize m n a : ℝ)) =
          Real.sqrt x ^ 2 - Real.sqrt (targetSize m n a : ℝ) ^ 2 from by ring]
    have hdiff_le : Real.sqrt x - Real.sqrt (targetSize m n a : ℝ) ≤ 1 / Real.sqrt x := by
      rw [le_div_iff₀ hsqrt_x_pos]
      have hsum_ge : Real.sqrt x ≤ Real.sqrt x + Real.sqrt (targetSize m n a : ℝ) := by
        linarith [Real.sqrt_nonneg (targetSize m n a : ℝ)]
      calc (Real.sqrt x - Real.sqrt (targetSize m n a : ℝ)) * Real.sqrt x
          ≤ (Real.sqrt x - Real.sqrt (targetSize m n a : ℝ)) *
              (Real.sqrt x + Real.sqrt (targetSize m n a : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ge hdiff_nonneg
        _ = x - (targetSize m n a : ℝ) := hsq_diff
        _ ≤ 1 := hx_sub_lt.le
    have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
    have hinv_x : 1 / Real.sqrt x = (1 / Real.sqrt c) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [hx_eq, Real.sqrt_mul hc_pos.le, hrpow_eq]
      field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    change ‖Real.sqrt (targetSize m n a : ℝ) - Real.sqrt x‖ ≤
      (1 / Real.sqrt c) * ‖(n : ℝ) ^ (-(1 / 2 : ℝ))‖
    have hneg_eq : Real.sqrt (targetSize m n a : ℝ) - Real.sqrt x =
        -(Real.sqrt x - Real.sqrt (targetSize m n a : ℝ)) := by ring
    rw [hneg_eq, Real.norm_eq_abs, abs_neg, abs_of_nonneg hdiff_nonneg,
      Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, ← hinv_x]
    exact hdiff_le
  refine (Asymptotics.IsBigO.sum hper_a).congr_left fun n ↦ ?_
  rw [Finset.sum_apply, Finset.sum_sub_distrib, sum_sqrt_exact_eq hm n]

/-- For fixed $m \ge 1$, $a \ge 1$, and $A \ge 2$,
$\log |\mathcal{A}(A, T_{a,n})| = \pi\sqrt{2/3}\sqrt{T_{a,n}} + O(\log n)$ as $n \to \infty$
(with $K = m^2$). -/
theorem log_card_familyA_targetSize_sub_isBigO {m a A : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hA : 2 ≤ A) :
    (fun n : ℕ ↦
      Real.log ((familyA A (m ^ 2) (targetSize m n a)).card : ℝ) -
        Real.pi * Real.sqrt (2 / 3 : ℝ) * Real.sqrt (targetSize m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hK : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hcomp := (log_card_familyA_sub_isBigO hA hK).comp_tendsto (tendsto_targetSize_atTop hm ha)
  exact hcomp.trans (log_targetSize_isBigO_log hm ha)

private lemma rpow_neg_half_isBigO_log :
    (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)).eventually_ge_atTop 1
  filter_upwards [hlog1, Filter.eventually_ge_atTop 1] with n hlog_ge1 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
  have hrpow_le_one : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  linarith

/-- For fixed $m \ge 2$, the total logarithmic cardinality of the restricted partition families
$\mathcal{A}(2, T_{1,n})$ and $\mathcal{A}(a, T_{a,n})$ ($2 \le a \le m$, with $K = m^2$)
satisfies $\log |\mathcal{A}(2, T_{1,n})| + \sum_{a=2}^m \log |\mathcal{A}(a, T_{a,n})| =
\pi\sqrt{2 m H_m / 3}\sqrt{n} + O(\log n)$ as $n \to \infty$. -/
theorem sum_log_card_familyA_targetSize_sub_isBigO {m : ℕ} (hm : 2 ≤ m) :
    (fun n : ℕ ↦
      (Real.log ((familyA 2 (m ^ 2) (targetSize m n 1)).card : ℝ) +
        ∑ a ∈ Finset.Icc 2 m,
          Real.log ((familyA a (m ^ 2) (targetSize m n a)).card : ℝ)) -
        Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have h1 := log_card_familyA_targetSize_sub_isBigO hm1 le_rfl (le_rfl : 2 ≤ 2)
  have hrest : (fun n : ℕ ↦
      (∑ a ∈ Finset.Icc 2 m,
        Real.log ((familyA a (m ^ 2) (targetSize m n a)).card : ℝ)) -
        Real.pi * Real.sqrt (2 / 3 : ℝ) *
          ∑ a ∈ Finset.Icc 2 m, Real.sqrt (targetSize m n a : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
    have hsum := Asymptotics.IsBigO.sum fun a (ha : a ∈ Finset.Icc 2 m) ↦
      log_card_familyA_targetSize_sub_isBigO hm1
        (le_trans (by norm_num) (Finset.mem_Icc.mp ha).1) (Finset.mem_Icc.mp ha).1
    refine hsum.congr_left fun n ↦ ?_
    rw [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsqrt_sum : (fun n : ℕ ↦
      Real.pi * Real.sqrt (2 / 3 : ℝ) *
        (∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ)) -
      Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
    have hmul := ((sum_sqrt_targetSize_sub_isBigO hm1).const_mul_left
      (Real.pi * Real.sqrt (2 / 3 : ℝ))).trans rpow_neg_half_isBigO_log
    refine hmul.congr_left fun n ↦ ?_
    have hh_nonneg : (0 : ℝ) ≤ (harmonic m : ℝ) := harmonic_cast_nonneg m
    have hmh_nonneg : 0 ≤ (m : ℝ) * (harmonic m : ℝ) := mul_nonneg (Nat.cast_nonneg m) hh_nonneg
    have hmain : Real.sqrt (2 / 3 : ℝ) * Real.sqrt ((m : ℝ) * (harmonic m : ℝ) * (n : ℝ)) =
        Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul hmh_nonneg, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      congr 2
      ring
    calc Real.pi * Real.sqrt (2 / 3 : ℝ) *
          ((∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ)) -
            Real.sqrt ((m : ℝ) * (harmonic m : ℝ) * (n : ℝ)))
        = Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ)) -
          Real.pi * (Real.sqrt (2 / 3 : ℝ) *
            Real.sqrt ((m : ℝ) * (harmonic m : ℝ) * (n : ℝ))) := by ring
      _ = Real.pi * Real.sqrt (2 / 3 : ℝ) *
            (∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ)) -
          Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ) := by
            rw [hmain]; ring
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  refine ((h1.add hrest).add hsqrt_sum).congr_left fun n ↦ ?_
  have hsum_sqrt : ∑ a ∈ Finset.Icc 1 m, Real.sqrt (targetSize m n a : ℝ) =
      Real.sqrt (targetSize m n 1 : ℝ) +
        ∑ a ∈ Finset.Icc 2 m, Real.sqrt (targetSize m n a : ℝ) := by
    rw [hsplit, Finset.sum_insert (by simp)]
  rw [hsum_sqrt]
  ring

end Papers.arxiv_2608_22955
