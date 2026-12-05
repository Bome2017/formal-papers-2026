module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2610_33653.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity Along Rays, Power Means, and Completeness Limit

This module formalizes the power-mean log-convexity and Karamata majorization ingredients from
Section 2, the monotonicity of $N(a, b)$ along rays emanating from the line $a + b = 1$
(Section 5), and the completeness limit $A_n(a, b) \to 0$ as $a + b \to 1$ for fixed $n \ge 1$.

## Main declarations

- `Papers.«arxiv-2610.33653».powerMean`: the $t$-th power mean $\sigma_t = \frac{1}{n}\sum_i x_i^t$.
- `Papers.«arxiv-2610.33653».powerMean_rpow_inv_mono`: monotonicity of $t \mapsto \sigma_t^{1/t}$
  on $(0, \infty)$.
- `Papers.«arxiv-2610.33653».convexOn_log_powerMean`: convexity of $t \mapsto \log \sigma_t$ on
  $(0, \infty)$.
- `Papers.«arxiv-2610.33653».karamata_power_sum_three`,
  `Papers.«arxiv-2610.33653».majorizedBy_ray_of_one_le`,
  `Papers.«arxiv-2610.33653».majorizedBy_ray_of_le_one`: the three-term Karamata power-sum
  inequality and the majorization $(p, p, 1) \prec (q, q, r)$ in both ray regimes.
- `Papers.«arxiv-2610.33653».thresholdN_ray_le_of_one_le`,
  `Papers.«arxiv-2610.33653».thresholdN_ray_antitone`,
  `Papers.«arxiv-2610.33653».thresholdN_le_ray_of_le_one`,
  `Papers.«arxiv-2610.33653».thresholdN_ray_monotone`,
  `Papers.«arxiv-2610.33653».thresholdN_diag_antitone`,
  `Papers.«arxiv-2610.33653».thresholdN_diag_monotone`: monotonicity of $N(\lambda a, \lambda b)$
  along rays and along the diagonal $N(u, u)$.
- `Papers.«arxiv-2610.33653».unitMaxSet`, `Papers.«arxiv-2610.33653».excessSup`,
  `Papers.«arxiv-2610.33653».tendsto_excessSup_zero`: the completeness limit $A_n(a, b) \to 0$ as
  $(a, b) \to (a_0, b_0)$ with $a_0 + b_0 = 1$ inside $[0, \infty)^2$.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 2 (`Power means`, `Karamata's inequality`): `powerMean`, `powerMean_rpow_inv_mono`,
  `convexOn_log_powerMean`, `karamata_power_sum_three`.
- Section 1 (`\label{thm:rays}`) and Section 5 (`\label{sec:rays}`, `\label{eq:karamata}`):
  `majorizedBy_ray_of_one_le`, `majorizedBy_ray_of_le_one`, `thresholdN_ray_le_of_one_le`,
  `thresholdN_ray_antitone`, `thresholdN_le_ray_of_le_one`, `thresholdN_ray_monotone`,
  `thresholdN_diag_antitone`, `thresholdN_diag_monotone`.
- Section 5 (`arrangement_revised.tex:514-518`): `unitMaxSet`, `excessSup`,
  `tendsto_excessSup_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2610_33653

/-! ### 1. Power means and log-convexity -/

/-- The `t`-th power mean `(∑ i, x i ^ t) / n` of a tuple `x : Fin n → ℝ`. -/
noncomputable def powerMean {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, x i ^ t) / (n : ℝ)

lemma powerMean_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    powerMean x t = (∑ i : Fin n, x i ^ t) / (n : ℝ) := rfl

lemma powerMean_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (t : ℝ) :
    0 ≤ powerMean x t := by
  rw [powerMean_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) t) (Nat.cast_nonneg n)

lemma powerMean_pos {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxpos : ∃ i, 0 < x i) (t : ℝ) : 0 < powerMean x t := by
  obtain ⟨i₀, hi₀⟩ := hxpos
  rw [powerMean_def]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsum_pos : 0 < ∑ i : Fin n, x i ^ t := by
    have hi₀_pos : 0 < x i₀ ^ t := Real.rpow_pos_of_pos hi₀ t
    have hle : x i₀ ^ t ≤ ∑ i : Fin n, x i ^ t :=
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hx i) t) (Finset.mem_univ i₀)
    linarith
  exact div_pos hsum_pos hn_pos

lemma powerMean_one {n : ℕ} (x : Fin n → ℝ) :
    powerMean x 1 = (∑ i : Fin n, x i) / (n : ℝ) := by
  simp [powerMean_def]

/-- Monotonicity of power means `t ↦ (powerMean x t) ^ (1 / t)` on `(0, ∞)` for nonnegative
tuples `x` with `1 ≤ n`. -/
theorem powerMean_rpow_inv_mono {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    powerMean x s ^ (1 / s) ≤ powerMean x t ^ (1 / t) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hp : 1 ≤ t / s := (one_le_div hs).mpr hst
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ) / n) (fun i ↦ x i ^ s) (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
    (fun i _ ↦ Real.rpow_nonneg (hx i) s) hp
  have hlhs : ∑ i : Fin n, (1 : ℝ) / n * x i ^ s = powerMean x s := by
    rw [powerMean_def, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  have hrhs : ∑ i : Fin n, (1 : ℝ) / n * (x i ^ s) ^ (t / s) = powerMean x t := by
    rw [powerMean_def, ← Finset.mul_sum, one_div, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hx i), mul_div_cancel₀ t hs.ne']
  rw [hlhs, hrhs] at hmean
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (powerMean_nonneg hx s) (t / s))
    hmean (by positivity : 0 ≤ 1 / t)
  rwa [← Real.rpow_mul (powerMean_nonneg hx s),
    show t / s * (1 / t) = 1 / s by field_simp [ht.ne', hs.ne']] at hrpow

/-- Log-convexity of power means: `t ↦ Real.log (powerMean x t)` is convex on `(0, ∞)` when
`1 ≤ n`, `∀ i, 0 ≤ x i`, and `∃ i, 0 < x i`. -/
theorem convexOn_log_powerMean {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxpos : ∃ i, 0 < x i) : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (powerMean x t)) := by
  refine ⟨convex_Ioi (0 : ℝ), ?_⟩
  intro s hs t ht a b ha hb hab
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hpm_s : 0 < powerMean x s := powerMean_pos hn hx hxpos s
  have hpm_t : 0 < powerMean x t := powerMean_pos hn hx hxpos t
  have hpm_comb : 0 < powerMean x (a • s + b • t) := powerMean_pos hn hx hxpos _
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hconj : Real.HolderConjugate a⁻¹ b⁻¹ :=
    ⟨by simp [hab], inv_pos.mpr ha_pos, inv_pos.mpr hb_pos⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin n)) hconj
    (f := fun i ↦ x i ^ (a * s)) (g := fun i ↦ x i ^ (b * t))
    (fun i _ ↦ Real.rpow_nonneg (hx i) _) (fun i _ ↦ Real.rpow_nonneg (hx i) _)
  have hsum_lhs : ∑ i : Fin n, x i ^ (a * s) * x i ^ (b * t) =
      ∑ i : Fin n, x i ^ (a • s + b • t) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_add_of_nonneg (hx i) (mul_nonneg ha_pos.le hs_pos.le)
      (mul_nonneg hb_pos.le ht_pos.le), smul_eq_mul, smul_eq_mul]
  have hsum_f : ∑ i : Fin n, (x i ^ (a * s)) ^ a⁻¹ = ∑ i : Fin n, x i ^ s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hx i), mul_comm a s, mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
  have hsum_g : ∑ i : Fin n, (x i ^ (b * t)) ^ b⁻¹ = ∑ i : Fin n, x i ^ t := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hx i), mul_comm b t, mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one]
  rw [hsum_lhs, hsum_f, hsum_g] at hholder
  simp only [one_div, inv_inv] at hholder
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_split : (n : ℝ) = (n : ℝ) ^ a * (n : ℝ) ^ b := by
    rw [← Real.rpow_add hn_pos, hab, Real.rpow_one]
  have hpm_le : powerMean x (a • s + b • t) ≤ powerMean x s ^ a * powerMean x t ^ b := by
    have hsum_s_nonneg : 0 ≤ ∑ i : Fin n, x i ^ s :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) s
    have hsum_t_nonneg : 0 ≤ ∑ i : Fin n, x i ^ t :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) t
    rw [powerMean_def, powerMean_def, powerMean_def, Real.div_rpow hsum_s_nonneg hn_pos.le,
      Real.div_rpow hsum_t_nonneg hn_pos.le, div_mul_div_comm, ← hn_split]
    exact div_le_div_of_nonneg_right hholder hn_pos.le
  have hlog := Real.log_le_log hpm_comb hpm_le
  rw [Real.log_mul (Real.rpow_pos_of_pos hpm_s a).ne' (Real.rpow_pos_of_pos hpm_t b).ne',
    Real.log_rpow hpm_s a, Real.log_rpow hpm_t b] at hlog
  simpa [smul_eq_mul] using hlog

/-! ### 2. Karamata inequality for three exponents -/

private lemma prefixSum_three_one (u : Fin 3 → ℝ) : TauCeti.prefixSum 1 u = u 0 := by
  rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero, zero_add]
  rfl

private lemma prefixSum_three_two (u : Fin 3 → ℝ) : TauCeti.prefixSum 2 u = u 0 + u 1 := by
  rw [TauCeti.prefixSum_succ (by decide), prefixSum_three_one]
  rfl

/-- Three-term Karamata power-sum inequality: if `![p, p, 1]` is majorized by `![q, q, r]` with
`p, q, r > 0`, then `(∑ x_i^p)^2 (∑ x_i) ≤ (∑ x_i^q)^2 (∑ x_i^r)`. -/
theorem karamata_power_sum_three {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxpos : ∃ i, 0 < x i) {p q r : ℝ} (_hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hmaj : TauCeti.MajorizedBy ![p, p, 1] ![q, q, r]) :
    (∑ i : Fin n, x i ^ p) ^ 2 * (∑ i : Fin n, x i) ≤
      (∑ i : Fin n, x i ^ q) ^ 2 * (∑ i : Fin n, x i ^ r) := by
  have hy : ∀ i : Fin 3, ![q, q, r] i ∈ Set.Ioi (0 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [hq, hr]
  have hsum := hmaj.sum_comp_le_of_convexOn (convexOn_log_powerMean hn hx hxpos) hy
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsum
  have hexp := Real.exp_le_exp.mpr hsum
  have hp_pos : 0 < powerMean x p := powerMean_pos hn hx hxpos p
  have h1_pos : 0 < powerMean x 1 := powerMean_pos hn hx hxpos 1
  have hq_pos : 0 < powerMean x q := powerMean_pos hn hx hxpos q
  have hr_pos : 0 < powerMean x r := powerMean_pos hn hx hxpos r
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log hp_pos, Real.exp_log h1_pos, Real.exp_log hq_pos, Real.exp_log hr_pos] at hexp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hscale := mul_le_mul_of_nonneg_right hexp (pow_nonneg hn_pos.le 3)
  rw [powerMean_def, powerMean_one, powerMean_def, powerMean_def] at hscale
  have h_lhs :
      ((∑ i : Fin n, x i ^ p) / n * ((∑ i : Fin n, x i ^ p) / n) *
          ((∑ i : Fin n, x i) / n)) * (n : ℝ) ^ 3 =
        (∑ i : Fin n, x i ^ p) ^ 2 * (∑ i : Fin n, x i) := by
    field_simp [hn_pos.ne']
  have h_rhs :
      ((∑ i : Fin n, x i ^ q) / n * ((∑ i : Fin n, x i ^ q) / n) *
          ((∑ i : Fin n, x i ^ r) / n)) * (n : ℝ) ^ 3 =
        (∑ i : Fin n, x i ^ q) ^ 2 * (∑ i : Fin n, x i ^ r) := by
    field_simp [hn_pos.ne']
  rw [h_lhs, h_rhs] at hscale
  exact hscale

/-- Majorization `(p, p, 1) ≺ (q, q, r)` in the regime `1 ≤ a + b` and `1 ≤ l`. -/
theorem majorizedBy_ray_of_one_le {a b l : ℝ} (hab : 1 ≤ a + b) (hl : 1 ≤ l) :
    TauCeti.MajorizedBy
      ![exponentC (l * a) (l * b) / l, exponentC (l * a) (l * b) / l, 1]
      ![exponentC a b, exponentC a b, 1 / l] := by
  have hl0 : 0 < l := by linarith
  set q := exponentC a b
  set r := 1 / l
  set p := exponentC (l * a) (l * b) / l
  have hr1 : r ≤ 1 := div_le_one_of_le₀ hl hl0.le
  have h1q : 1 ≤ q := by simp only [q, exponentC_def]; linarith
  have hpq : p ≤ q := by
    simp only [p, q, exponentC_def]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsum : ∑ i : Fin 3, ![p, p, 1] i = ∑ i : Fin 3, ![q, q, r] i := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p, q, r, exponentC_def]
    field_simp [hl0.ne']
    ring
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨?_, hsum⟩
  rw [TauCeti.weaklySubmajorizedBy_def]
  have hq_anti : Antitone ![q, q, r] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hq_dec : TauCeti.decSort ![q, q, r] = ![q, q, r] :=
    TauCeti.decSort_eq_self_of_antitone hq_anti
  intro k
  rw [hq_dec]
  rcases le_total p 1 with hp1 | h1p
  · have hswap : ![p, p, 1] ∘ Equiv.swap (0 : Fin 3) 2 = ![1, p, p] := by
      ext i
      fin_cases i
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne]
      · simp
    have h1p_anti : Antitone ![1, p, p] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hp_dec : TauCeti.decSort ![p, p, 1] = ![1, p, p] := by
      rw [← TauCeti.decSort_comp_perm ![p, p, 1] (Equiv.swap (0 : Fin 3) 2), hswap]
      exact TauCeti.decSort_eq_self_of_antitone h1p_anti
    rw [hp_dec]
    rcases k with _ | _ | _ | k
    · simp
    · rw [prefixSum_three_one, prefixSum_three_one]; simpa using h1q
    · rw [prefixSum_three_two, prefixSum_three_two]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega)]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum
      linarith
  · have hp_anti : Antitone ![p, p, 1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [TauCeti.decSort_eq_self_of_antitone hp_anti]
    rcases k with _ | _ | _ | k
    · simp
    · rw [prefixSum_three_one, prefixSum_three_one]; simpa using hpq
    · rw [prefixSum_three_two, prefixSum_three_two]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega)]
      exact le_of_eq hsum

/-- Majorization `(p, p, 1) ≺ (q, q, r)` in the regime `a + b ≤ 1` and `0 < l ≤ 1`. -/
theorem majorizedBy_ray_of_le_one {a b l : ℝ} (hab : a + b ≤ 1)
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    TauCeti.MajorizedBy
      ![exponentC (l * a) (l * b) / l, exponentC (l * a) (l * b) / l, 1]
      ![exponentC a b, exponentC a b, 1 / l] := by
  set q := exponentC a b
  set r := 1 / l
  set p := exponentC (l * a) (l * b) / l
  have h1r : 1 ≤ r := (one_le_div hl0).mpr hl1
  have hq1 : q ≤ 1 := by simp only [q, exponentC_def]; linarith
  have hqp : q ≤ p := by
    simp only [p, q, exponentC_def]
    rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hsum : ∑ i : Fin 3, ![p, p, 1] i = ∑ i : Fin 3, ![q, q, r] i := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p, q, r, exponentC_def]
    field_simp [hl0.ne']
    ring
  rw [TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq]
  refine ⟨?_, hsum⟩
  rw [TauCeti.weaklySupermajorizedBy_def]
  have hq_mono : Monotone ![q, q, r] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hq_inc : TauCeti.incSort ![q, q, r] = ![q, q, r] :=
    TauCeti.incSort_eq_self_of_monotone hq_mono
  intro k
  rw [hq_inc]
  rcases le_total p 1 with hp1 | h1p
  · have hp_mono : Monotone ![p, p, 1] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [TauCeti.incSort_eq_self_of_monotone hp_mono]
    rcases k with _ | _ | _ | k
    · simp
    · rw [prefixSum_three_one, prefixSum_three_one]; simpa using hqp
    · rw [prefixSum_three_two, prefixSum_three_two]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega)]
      exact le_of_eq hsum.symm
  · have hswap : ![p, p, 1] ∘ Equiv.swap (0 : Fin 3) 2 = ![1, p, p] := by
      ext i
      fin_cases i
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne]
      · simp
    have h1p_mono : Monotone ![1, p, p] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hp_inc : TauCeti.incSort ![p, p, 1] = ![1, p, p] := by
      rw [← TauCeti.incSort_comp_perm ![p, p, 1] (Equiv.swap (0 : Fin 3) 2), hswap]
      exact TauCeti.incSort_eq_self_of_monotone h1p_mono
    rw [hp_inc]
    rcases k with _ | _ | _ | k
    · simp
    · rw [prefixSum_three_one, prefixSum_three_one]; simpa using hq1
    · rw [prefixSum_three_two, prefixSum_three_two]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega)]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum
      linarith

/-! ### 3. Monotonicity along rays -/

private lemma holdsFor_of_holdsFor_ray {a b l : ℝ} (hl0 : 0 < l)
    (hp : 0 < exponentC (l * a) (l * b) / l) (hq : 0 < exponentC a b) (hr : 0 < 1 / l)
    (hmaj : TauCeti.MajorizedBy
      ![exponentC (l * a) (l * b) / l, exponentC (l * a) (l * b) / l, 1]
      ![exponentC a b, exponentC a b, 1 / l])
    {n : ℕ} (hhold : HoldsFor (l * a) (l * b) n) : HoldsFor a b n := by
  rw [holdsFor_def] at hhold ⊢
  intro x hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cyclicSum_def]
  by_cases hxpos : ∃ i, 0 < x i
  · set q := exponentC a b
    set r := 1 / l
    set p := exponentC (l * a) (l * b) / l
    let y : Fin n → ℝ := fun i ↦ x i ^ (1 / l)
    have hy : ∀ i, 0 ≤ y i := fun i ↦ Real.rpow_nonneg (hx i) (1 / l)
    have hhold_y := hhold y hy
    have hcyc : cyclicSum (l * a) (l * b) y = cyclicSum a b x := by
      simp only [cyclicSum_def, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hx i), ← Real.rpow_mul (hx (cycNext i)),
        show 1 / l * (l * a) = a by field_simp [hl0.ne'],
        show 1 / l * (l * b) = b by field_simp [hl0.ne']]
    have hsum_y : ∑ i : Fin n, y i = ∑ i : Fin n, x i ^ r := rfl
    have hrhs_y : ∑ i : Fin n, y i ^ exponentC (l * a) (l * b) = ∑ i : Fin n, x i ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [y, p]
      rw [← Real.rpow_mul (hx i), mul_comm (1 / l), mul_one_div]
    rw [hcyc, hsum_y, hrhs_y] at hhold_y
    have hSx_nonneg : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
    have hSr_pos : 0 < ∑ i : Fin n, x i ^ r := by
      obtain ⟨i₀, hi₀⟩ := hxpos
      have hi₀_pos : 0 < x i₀ ^ r := Real.rpow_pos_of_pos hi₀ r
      have hle : x i₀ ^ r ≤ ∑ i : Fin n, x i ^ r :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hx i) r) (Finset.mem_univ i₀)
      linarith
    have hstep1 := mul_le_mul_of_nonneg_right hhold_y hSx_nonneg
    have hkara := karamata_power_sum_three hn hx hxpos hp hq hr hmaj
    have hstep2 : (∑ i : Fin n, x i ^ r) * ((∑ i : Fin n, x i) * cyclicSum a b x) ≤
        (∑ i : Fin n, x i ^ r) * (∑ i : Fin n, x i ^ q) ^ 2 := by
      calc (∑ i : Fin n, x i ^ r) * ((∑ i : Fin n, x i) * cyclicSum a b x)
          = ((∑ i : Fin n, x i ^ r) * cyclicSum a b x) * (∑ i : Fin n, x i) := by ring
        _ ≤ (∑ i : Fin n, x i ^ p) ^ 2 * (∑ i : Fin n, x i) := hstep1
        _ ≤ (∑ i : Fin n, x i ^ q) ^ 2 * (∑ i : Fin n, x i ^ r) := hkara
        _ = (∑ i : Fin n, x i ^ r) * (∑ i : Fin n, x i ^ q) ^ 2 := by ring
    exact le_of_mul_le_mul_left hstep2 hSr_pos
  · have hx0 : ∀ i, x i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hi ↦ hxpos ⟨i, hi⟩) (hx i)
    simp [hx0, sq_nonneg]

/-- If `a, b ≥ 0`, `a + b ≥ 1`, and `l ≥ 1`, then `N(l * a, l * b) ≤ N(a, b)`. -/
theorem thresholdN_ray_le_of_one_le {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a + b)
    (hl : 1 ≤ l) : thresholdN (l * a) (l * b) ≤ thresholdN a b := by
  have hl0 : 0 < l := by linarith
  have hq : 0 < exponentC a b := exponentC_pos ha hb
  have hp : 0 < exponentC (l * a) (l * b) / l :=
    div_pos (exponentC_pos (mul_nonneg hl0.le ha) (mul_nonneg hl0.le hb)) hl0
  have hr : 0 < 1 / l := one_div_pos.mpr hl0
  have hmaj := majorizedBy_ray_of_one_le hab hl
  rw [thresholdN_def, thresholdN_def]
  exact sSup_le_sSup (Set.image_mono fun _ hn ↦ holdsFor_of_holdsFor_ray hl0 hp hq hr hmaj hn)

/-- For `a, b ≥ 0` with `a + b ≥ 1`, the map `l ↦ N(l * a, l * b)` is nonincreasing on `[1, ∞)`. -/
theorem thresholdN_ray_antitone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a + b) :
    AntitoneOn (fun l ↦ thresholdN (l * a) (l * b)) (Set.Ici 1) := by
  intro l₁ hl₁ l₂ hl₂ hle
  have hl₁_pos : 0 < l₁ := lt_of_lt_of_le zero_lt_one hl₁
  have h1 : 1 ≤ l₁ * a + l₁ * b := by nlinarith [Set.mem_Ici.mp hl₁]
  have h2 : 1 ≤ l₂ / l₁ := (one_le_div hl₁_pos).mpr hle
  have hle' := thresholdN_ray_le_of_one_le (mul_nonneg hl₁_pos.le ha)
    (mul_nonneg hl₁_pos.le hb) h1 h2
  rwa [← mul_assoc, div_mul_cancel₀ _ hl₁_pos.ne', ← mul_assoc,
    div_mul_cancel₀ _ hl₁_pos.ne'] at hle'

/-- If `a, b ≥ 0`, `a + b ≤ 1`, and `0 < l ≤ 1`, then `N(l * a, l * b) ≤ N(a, b)`. -/
theorem thresholdN_le_ray_of_le_one {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hl0 : 0 < l) (hl1 : l ≤ 1) : thresholdN (l * a) (l * b) ≤ thresholdN a b := by
  have hq : 0 < exponentC a b := exponentC_pos ha hb
  have hp : 0 < exponentC (l * a) (l * b) / l :=
    div_pos (exponentC_pos (mul_nonneg hl0.le ha) (mul_nonneg hl0.le hb)) hl0
  have hr : 0 < 1 / l := one_div_pos.mpr hl0
  have hmaj := majorizedBy_ray_of_le_one hab hl0 hl1
  rw [thresholdN_def, thresholdN_def]
  exact sSup_le_sSup (Set.image_mono fun _ hn ↦ holdsFor_of_holdsFor_ray hl0 hp hq hr hmaj hn)

/-- For `a, b ≥ 0` with `a + b ≤ 1`, the map `l ↦ N(l * a, l * b)` is nondecreasing on `(0, 1]`. -/
theorem thresholdN_ray_monotone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    MonotoneOn (fun l ↦ thresholdN (l * a) (l * b)) (Set.Ioc 0 1) := by
  intro l₁ hl₁ l₂ hl₂ hle
  have hl₁_pos : 0 < l₁ := hl₁.1
  have hl₂_pos : 0 < l₂ := hl₂.1
  have hsum_nonneg : 0 ≤ a + b := add_nonneg ha hb
  have h1 : l₂ * a + l₂ * b ≤ 1 := by nlinarith [hl₂.2]
  have hdiv_pos : 0 < l₁ / l₂ := div_pos hl₁_pos hl₂_pos
  have hdiv_le : l₁ / l₂ ≤ 1 := (div_le_one hl₂_pos).mpr hle
  have hle' := thresholdN_le_ray_of_le_one (mul_nonneg hl₂_pos.le ha)
    (mul_nonneg hl₂_pos.le hb) h1 hdiv_pos hdiv_le
  rwa [← mul_assoc, div_mul_cancel₀ _ hl₂_pos.ne', ← mul_assoc,
    div_mul_cancel₀ _ hl₂_pos.ne'] at hle'

/-- Along the diagonal `a = b = u`, `u ↦ N(u, u)` is nonincreasing on `[1/2, ∞)`. -/
theorem thresholdN_diag_antitone :
    AntitoneOn (fun u ↦ thresholdN u u) (Set.Ici (1 / 2)) := by
  intro u hu v hv huv
  have hanti := thresholdN_ray_antitone (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hu2 : (2 * u) ∈ Set.Ici (1 : ℝ) := by simp only [Set.mem_Ici] at hu ⊢; linarith
  have hv2 : (2 * v) ∈ Set.Ici (1 : ℝ) := by simp only [Set.mem_Ici] at hv ⊢; linarith
  have hres := hanti hu2 hv2 (by linarith)
  dsimp only at hres ⊢
  rwa [show (2 * u) * (1 / 2) = u by ring, show (2 * v) * (1 / 2) = v by ring] at hres

/-- Along the diagonal `a = b = u`, `u ↦ N(u, u)` is nondecreasing on `(0, 1/2]`. -/
theorem thresholdN_diag_monotone :
    MonotoneOn (fun u ↦ thresholdN u u) (Set.Ioc 0 (1 / 2)) := by
  intro u hu v hv huv
  have hmono := thresholdN_ray_monotone (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hu2 : (2 * u) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv2 : (2 * v) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hres := hmono hu2 hv2 (by linarith)
  dsimp only at hres ⊢
  rwa [show (2 * u) * (1 / 2) = u by ring, show (2 * v) * (1 / 2) = v by ring] at hres

/-! ### 4. Completeness limit as `a + b → 1` -/

/-- The compact slice `{x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ ∃ i, x i = 1 ∧ ∀ i, x i ≤ 1}` of
nonnegative tuples with maximum coordinate `1`. -/
def unitMaxSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∃ i, x i = 1) ∧ (∀ i, x i ≤ 1)}

lemma unitMaxSet_def (n : ℕ) :
    unitMaxSet n = {x | (∀ i, 0 ≤ x i) ∧ (∃ i, x i = 1) ∧ (∀ i, x i ≤ 1)} := rfl

private lemma unitMaxSet_one_mem {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ unitMaxSet n :=
  ⟨fun _ ↦ zero_le_one, ⟨⟨0, hn⟩, rfl⟩, fun _ ↦ le_rfl⟩

/-- The supremum `A_n(a, b)` of the excess `(∑ x_i) * cyclicSum a b x - (∑ x_i^c)^2` over
`unitMaxSet n`. -/
noncomputable def excessSup (n : ℕ) (a b : ℝ) : ℝ :=
  sSup ((fun x ↦ (∑ i, x i) * cyclicSum a b x - (∑ i, x i ^ exponentC a b) ^ 2) '' unitMaxSet n)

lemma excessSup_def (n : ℕ) (a b : ℝ) :
    excessSup n a b =
      sSup ((fun x ↦ (∑ i, x i) * cyclicSum a b x - (∑ i, x i ^ exponentC a b) ^ 2) ''
        unitMaxSet n) := rfl

private lemma excessSup_nonneg {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ excessSup n a b := by
  rw [excessSup_def]
  have h0_mem : (0 : ℝ) ∈
      (fun x ↦ (∑ i, x i) * cyclicSum a b x - (∑ i, x i ^ exponentC a b) ^ 2) ''
        unitMaxSet n := by
    refine ⟨fun _ ↦ 1, unitMaxSet_one_mem hn, ?_⟩
    simp [cyclicSum_def, sq]
  have hbdd : BddAbove
      ((fun x ↦ (∑ i, x i) * cyclicSum a b x - (∑ i, x i ^ exponentC a b) ^ 2) ''
        unitMaxSet n) := by
    refine ⟨(n : ℝ) * (n : ℝ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨hx0, _, hx1⟩
    have hSx_nonneg : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx0 i
    have hSx_le : ∑ i : Fin n, x i ≤ (n : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hx1 i
    have hcyc_nonneg : 0 ≤ cyclicSum a b x := cyclicSum_nonneg a b hx0
    have hcyc_le : cyclicSum a b x ≤ (n : ℝ) := by
      rw [cyclicSum_def]
      calc ∑ i : Fin n, x i ^ a * x (cycNext i) ^ b
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            (mul_le_mul_of_nonneg_right (Real.rpow_le_one (hx0 i) (hx1 i) ha)
              (Real.rpow_nonneg (hx0 _) b)).trans
              (by simpa using Real.rpow_le_one (hx0 _) (hx1 _) hb)
        _ = (n : ℝ) := by simp
    have hprod_le : (∑ i : Fin n, x i) * cyclicSum a b x ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul hSx_le hcyc_le hcyc_nonneg (Nat.cast_nonneg n)
    linarith [sq_nonneg (∑ i : Fin n, x i ^ exponentC a b)]
  exact le_csSup hbdd h0_mem

private lemma eventually_rpow_dist_lt_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in nhds a₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t ^ a - t ^ a₀| < δ := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ p.1) (Set.Ioi 0 ×ˢ Set.Icc 0 1) :=
    fun p hp ↦ (Real.continuousAt_rpow_of_pos (p.2, p.1) hp.1).comp₂ continuousAt_snd
      continuousAt_fst |>.continuousWithinAt
  have hu : {q : ℝ × ℝ | dist q.1 q.2 < δ} ∈ uniformity ℝ :=
    Metric.dist_mem_uniformity hδ
  obtain ⟨v, hv, hvt⟩ := isCompact_Icc.mem_uniformity_of_prod (f := fun a t ↦ t ^ a)
    hcont ha₀ hu
  have hv' : v ∈ nhds a₀ := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ha₀)] at hv
  exact Filter.mem_of_superset hv' fun a ha t ht ↦ by
    simpa [Real.dist_eq] using hvt a ha t ht

private lemma eventually_rpow_le_add_of_nonneg {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in nhdsWithin a₀ (Set.Ici 0), ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ a ≤ t ^ a₀ + δ := by
  rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
  · exact eventually_mem_nhdsWithin.mono fun a ha t ht ↦ by
      have h1 : t ^ a ≤ 1 := Real.rpow_le_one ht.1 ht.2 ha
      rw [Real.rpow_zero]
      linarith
  · exact (eventually_rpow_dist_lt_of_pos ha₀_pos hδ).filter_mono nhdsWithin_le_nhds |>.mono
      fun a ha t ht ↦ by linarith [(abs_lt.mp (ha t ht)).2]

/-- Completeness limit: for fixed `n ≥ 1` and `(a₀, b₀)` with `a₀, b₀ ≥ 0` and `a₀ + b₀ = 1`,
`excessSup n a b → 0` as `(a, b) → (a₀, b₀)` within `{p | 0 ≤ p.1 ∧ 0 ≤ p.2}`. -/
theorem tendsto_excessSup_zero {n : ℕ} (hn : 1 ≤ n) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hab₀ : a₀ + b₀ = 1) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ excessSup n p.1 p.2)
      (nhdsWithin (a₀, b₀) {p | 0 ≤ p.1 ∧ 0 ≤ p.2}) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (8 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδ : 0 < δ := by positivity
  set F := nhdsWithin (a₀, b₀) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
  have hF_nonneg : ∀ᶠ p in F, 0 ≤ p.1 ∧ 0 ≤ p.2 := eventually_mem_nhdsWithin
  have hF_fst : Filter.Tendsto Prod.fst F (nhdsWithin a₀ (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hF_nonneg.mono fun _ hp ↦ hp.1)
  have hF_snd : Filter.Tendsto Prod.snd F (nhdsWithin b₀ (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hF_nonneg.mono fun _ hp ↦ hp.2)
  have hF_c : Filter.Tendsto (fun p : ℝ × ℝ ↦ exponentC p.1 p.2) F (nhds 1) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ exponentC p.1 p.2) := by
      simp_rw [exponentC_def]
      exact ((continuous_fst.add continuous_snd).add continuous_const).div_const 2
    have hc₀ : exponentC a₀ b₀ = 1 := by rw [exponentC_def, hab₀]; norm_num
    rw [← hc₀]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha_ev : ∀ᶠ p in F, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ p.1 ≤ t ^ a₀ + δ :=
    hF_fst.eventually (eventually_rpow_le_add_of_nonneg ha₀ hδ)
  have hb_ev : ∀ᶠ p in F, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ p.2 ≤ t ^ b₀ + δ :=
    hF_snd.eventually (eventually_rpow_le_add_of_nonneg hb₀ hδ)
  have hc_ev : ∀ᶠ p in F, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t ^ exponentC p.1 p.2 - t ^ (1 : ℝ)| < δ :=
    hF_c.eventually (eventually_rpow_dist_lt_of_pos one_pos hδ)
  filter_upwards [hF_nonneg, ha_ev, hb_ev, hc_ev] with p ⟨ha, hb⟩ hpa hpb hpc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (excessSup_nonneg hn ha hb)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [excessSup_def]
  refine csSup_le ⟨0, ⟨fun _ ↦ 1, unitMaxSet_one_mem hn, by simp [cyclicSum_def, sq]⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨hx0, _, hx1⟩
  have hxI : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨hx0 i, hx1 i⟩
  have hcyc_diff : cyclicSum p.1 p.2 x - cyclicSum a₀ b₀ x ≤ 2 * (n : ℝ) * δ := by
    rw [cyclicSum_def, cyclicSum_def, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, (x i ^ p.1 * x (cycNext i) ^ p.2 - x i ^ a₀ * x (cycNext i) ^ b₀)
        ≤ ∑ _ : Fin n, (2 * δ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set u := x i ^ p.1
          set u₀ := x i ^ a₀
          set v := x (cycNext i) ^ p.2
          set v₀ := x (cycNext i) ^ b₀
          have hu_le : u ≤ u₀ + δ := hpa (x i) (hxI i)
          have hv_le : v ≤ v₀ + δ := hpb (x (cycNext i)) (hxI (cycNext i))
          have hv0 : 0 ≤ v := Real.rpow_nonneg (hx0 _) _
          have hv1 : v ≤ 1 := Real.rpow_le_one (hx0 _) (hx1 _) hb
          have hu₀0 : 0 ≤ u₀ := Real.rpow_nonneg (hx0 _) _
          have hu₀1 : u₀ ≤ 1 := Real.rpow_le_one (hx0 _) (hx1 _) ha₀
          have hterm : u * v - u₀ * v₀ = (u - u₀) * v + u₀ * (v - v₀) := by ring
          rw [hterm]
          have h1 : (u - u₀) * v ≤ δ :=
            (mul_le_mul_of_nonneg_right (by linarith) hv0).trans (mul_le_of_le_one_right hδ.le hv1)
          have h2 : u₀ * (v - v₀) ≤ δ :=
            (mul_le_mul_of_nonneg_left (by linarith) hu₀0).trans
              (mul_le_of_le_one_left hδ.le hu₀1)
          linarith
      _ = 2 * (n : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  set S : ℝ := ∑ i : Fin n, x i
  set C : ℝ := ∑ i : Fin n, x i ^ exponentC p.1 p.2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hx0 i
  have hS_le : S ≤ (n : ℝ) := by
    simpa [S] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hx1 i
  have hc_nonneg : 0 ≤ exponentC p.1 p.2 := (exponentC_pos ha hb).le
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx0 i) _
  have hC_le : C ≤ (n : ℝ) := by
    simpa [C] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Real.rpow_le_one (hx0 i) (hx1 i) hc_nonneg
  have hS_sub_C : S - C ≤ (n : ℝ) * δ := by
    rw [show S - C = ∑ i : Fin n, (x i - x i ^ exponentC p.1 p.2) by
      simp [S, C, Finset.sum_sub_distrib]]
    calc ∑ i : Fin n, (x i - x i ^ exponentC p.1 p.2)
        ≤ ∑ _ : Fin n, δ := Finset.sum_le_sum fun i _ ↦ by
          have := (abs_lt.mp (hpc (x i) (hxI i))).1
          rw [Real.rpow_one] at this
          linarith
      _ = (n : ℝ) * δ := by simp
  have hsq_diff : S ^ 2 - C ^ 2 ≤ 2 * (n : ℝ) ^ 2 * δ := by
    rw [show S ^ 2 - C ^ 2 = (S - C) * (S + C) by ring]
    calc (S - C) * (S + C)
        ≤ ((n : ℝ) * δ) * (S + C) :=
          mul_le_mul_of_nonneg_right hS_sub_C (add_nonneg hS_nonneg hC_nonneg)
      _ ≤ ((n : ℝ) * δ) * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn_pos.le hδ.le)
      _ = 2 * (n : ℝ) ^ 2 * δ := by ring
  have h0 : S * cyclicSum a₀ b₀ x ≤ S ^ 2 := by
    have hh := holdsFor_of_add_eq_one ha₀ hb₀ hab₀ n x hx0
    have hc₀ : exponentC a₀ b₀ = 1 := by rw [exponentC_def, hab₀]; norm_num
    simpa [S, hc₀] using hh
  have hprod_diff : S * cyclicSum p.1 p.2 x - S * cyclicSum a₀ b₀ x ≤ 2 * (n : ℝ) ^ 2 * δ := by
    rw [← mul_sub]
    calc S * (cyclicSum p.1 p.2 x - cyclicSum a₀ b₀ x)
        ≤ S * (2 * (n : ℝ) * δ) := mul_le_mul_of_nonneg_left hcyc_diff hS_nonneg
      _ ≤ (n : ℝ) * (2 * (n : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hS_le (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * δ := by ring
  have hval_le : S * cyclicSum p.1 p.2 x - C ^ 2 ≤ 4 * (n : ℝ) ^ 2 * δ := by linarith
  have h4 : 4 * (n : ℝ) ^ 2 * δ = ε / 2 := by
    simp only [δ]
    field_simp [hn_pos.ne']
    ring
  linarith

end Papers.arxiv_2610_33653
