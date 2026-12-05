module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa,
   "$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality", arXiv:2609.33573,
   https://arxiv.org/abs/2609.33573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MeanInequalities

/-!
# General Power-Sum Inequalities of Dujella, Jakšetić, and Pečarić

This module formalizes the power-sum functional $S_n^{[\alpha]}(x) = \sum_{i=1}^n x_i^\alpha$,
endpoint extrema lemmas for strictly increasing positive sequences, and complete proofs under
standard Lean axioms of the general power-sum inequalities of Dujella, Jakšetić, and Pečarić
used in Herbert Batte and Prosper Kaggwa, *"$k$-Fibonacci and $k$-Lucas numbers with the Hölder
inequality"* (`arXiv:2609.33573`).

## Main declarations

* `Papers.arxiv_2609_33573.powerSum`: power-sum functional $S_n^{[\alpha]}(x)$ over
  `Finset.Icc 1 n`, with `powerSum_def`, `@[simp]` specializations at exponents `0`, `1`, `2`,
  positivity `powerSum_pos`, and lower bound `natCast_le_powerSum_of_one_le`.
* `Papers.arxiv_2609_33573.inf'_Icc_rpow_eq_min`,
  `Papers.arxiv_2609_33573.sup'_Icc_rpow_eq_max`,
  `Papers.arxiv_2609_33573.min_rpow_lt_max_rpow_of_strictMonoOn`: endpoint extrema and strict
  separation for $i \mapsto x_i^r$ when $x$ is positive and strictly increasing on $\{i \ge 1\}$.
* `Papers.arxiv_2609_33573.djp_holder_sandwich_of_le`,
  `Papers.arxiv_2609_33573.djp_holder_sandwich_of_lt`: Hölder/Jensen/power-mean inequality chains
  for $p > 1$.
* `Papers.arxiv_2609_33573.djp_reverse_holder_sandwich_of_le`,
  `Papers.arxiv_2609_33573.djp_reverse_holder_sandwich_of_lt`,
  `Papers.arxiv_2609_33573.djp_reverse_holder_zero_exp`: reverse Hölder/Jensen/power-mean
  inequality chains for $0 < p < 1$, including the $\alpha = 0$ remark.
* `Papers.arxiv_2609_33573.djp_converse_holder_of_one_lt`,
  `Papers.arxiv_2609_33573.djp_converse_holder_of_lt_one`: converse Hölder linear and
  $\lambda$-inequalities for $p > 1$ and $0 < p < 1$.
* `Papers.arxiv_2609_33573.djp_cauchy_conversion`: all five Cauchy-conversion inequalities
  (Cauchy–Schwarz, Pólya–Szegő, Shisha–Mond, Ozeki on power curves, and Díaz–Metcalf).

## Source correspondence

* Section 1.1: `powerSum`, `powerSum_def`, `powerSum_zero_exp`, `powerSum_one_exp`,
  `powerSum_two_exp`.
* Section 2.2: `djp_holder_sandwich_of_le`, `djp_holder_sandwich_of_lt`.
* Section 2.2 and Section 1.2 ($\alpha = 0$ remark):
  `djp_reverse_holder_sandwich_of_le`, `djp_reverse_holder_sandwich_of_lt`,
  `djp_reverse_holder_zero_exp`.
* Section 2.2 and Section 3.3 (derivation of the $\lambda$-inequality):
  `djp_converse_holder_of_one_lt`, `djp_converse_holder_of_lt_one`.
* Section 2.2: `djp_cauchy_conversion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33573

/-! ### 1. Power-sum functional and endpoint extrema -/

/-- The power sum $S_n^{[\alpha]}(x) = \sum_{i=1}^n x_i^{\alpha}$ over `Finset.Icc 1 n`. -/
noncomputable def powerSum (n : ℕ) (α : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, x i ^ α

/-- Defining formula for `powerSum`. -/
theorem powerSum_def (n : ℕ) (α : ℝ) (x : ℕ → ℝ) :
    powerSum n α x = ∑ i ∈ Finset.Icc 1 n, x i ^ α := by rfl

/-- At exponent `0`, `powerSum n 0 x` evaluates to `(n : ℝ)`. -/
@[simp, grind =]
theorem powerSum_zero_exp (n : ℕ) (x : ℕ → ℝ) : powerSum n 0 x = (n : ℝ) := by
  simp [powerSum, Nat.card_Icc]

/-- At exponent `1`, `powerSum n 1 x` equals $\sum_{i=1}^n x_i$. -/
@[simp, grind =]
theorem powerSum_one_exp (n : ℕ) (x : ℕ → ℝ) :
    powerSum n 1 x = ∑ i ∈ Finset.Icc 1 n, x i := by
  simp [powerSum]

/-- At exponent `2`, `powerSum n 2 x` equals $\sum_{i=1}^n x_i^2$. -/
@[simp, grind =]
theorem powerSum_two_exp (n : ℕ) (x : ℕ → ℝ) :
    powerSum n 2 x = ∑ i ∈ Finset.Icc 1 n, x i ^ 2 := by
  simp [powerSum]

/-- Positivity of `powerSum n α x` when $n \ge 1$ and $x_i > 0$ for all $1 \le i \le n$. -/
theorem powerSum_pos {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) (α : ℝ) : 0 < powerSum n α x := by
  rw [powerSum_def]
  exact Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) α)
    (Finset.nonempty_Icc.mpr hn)

/-- Lower bound $(n : \mathbb{R}) \le S_n^{[\beta]}(x)$ when $x_i \ge 1$ for $1 \le i \le n$ and
$\beta \ge 0$. -/
theorem natCast_le_powerSum_of_one_le {n : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 1 ≤ x i) {β : ℝ} (hβ : 0 ≤ β) :
    (n : ℝ) ≤ powerSum n β x := by
  rw [powerSum_def]
  calc
    (n : ℝ) = ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := by simp [Nat.card_Icc]
    _ ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ β :=
      Finset.sum_le_sum fun i hi ↦ Real.one_le_rpow (hx i hi) hβ

private lemma mem_Icc_bounds {n i : ℕ} (hi : i ∈ Finset.Icc 1 n) : 1 ≤ i ∧ i ≤ n :=
  Finset.mem_Icc.mp hi

/-- On `Finset.Icc 1 n` ($n \ge 1$), if $x$ is positive on $[1, n]$ and strictly increasing on
$[1, \infty)$, then $\inf_{1 \le i \le n} x_i^r = \min(x_1^r, x_n^r)$. -/
theorem inf'_Icc_rpow_eq_min {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i) (hx_mono : StrictMonoOn x (Set.Ici 1)) (r : ℝ) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) =
      min (x 1 ^ r) (x n ^ r) := by
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hx1_pos : 0 < x 1 := hx_pos 1 h1_mem
  have hle : (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) ≤
      min (x 1 ^ r) (x n ^ r) :=
    le_min (Finset.inf'_le (fun i ↦ x i ^ r) h1_mem) (Finset.inf'_le (fun i ↦ x i ^ r) hn_mem)
  refine le_antisymm hle (Finset.le_inf' _ _ fun i hi ↦ ?_)
  rcases mem_Icc_bounds hi with ⟨hi1, hin⟩
  rcases le_total 0 r with hr | hr
  · have hx1i : x 1 ≤ x i := hx_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi1) hi1
    exact (min_le_left _ _).trans (Real.rpow_le_rpow hx1_pos.le hx1i hr)
  · have hxi_pos : 0 < x i := hx_pos i hi
    have hxin : x i ≤ x n := hx_mono.monotoneOn (Set.mem_Ici.mpr hi1) (Set.mem_Ici.mpr hn) hin
    exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hxi_pos hxin hr)

/-- On `Finset.Icc 1 n` ($n \ge 1$), if $x$ is positive on $[1, n]$ and strictly increasing on
$[1, \infty)$, then $\sup_{1 \le i \le n} x_i^r = \max(x_1^r, x_n^r)$. -/
theorem sup'_Icc_rpow_eq_max {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i) (hx_mono : StrictMonoOn x (Set.Ici 1)) (r : ℝ) :
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) =
      max (x 1 ^ r) (x n ^ r) := by
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hx1_pos : 0 < x 1 := hx_pos 1 h1_mem
  have hge : max (x 1 ^ r) (x n ^ r) ≤
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) :=
    max_le (Finset.le_sup' (fun i ↦ x i ^ r) h1_mem) (Finset.le_sup' (fun i ↦ x i ^ r) hn_mem)
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) hge
  rcases mem_Icc_bounds hi with ⟨hi1, hin⟩
  rcases le_total 0 r with hr | hr
  · have hxi_pos : 0 < x i := hx_pos i hi
    have hxin : x i ≤ x n := hx_mono.monotoneOn (Set.mem_Ici.mpr hi1) (Set.mem_Ici.mpr hn) hin
    exact (Real.rpow_le_rpow hxi_pos.le hxin hr).trans (le_max_right _ _)
  · have hx1i : x 1 ≤ x i := hx_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi1) hi1
    exact (Real.rpow_le_rpow_of_nonpos hx1_pos hx1i hr).trans (le_max_left _ _)

/-- For $n \ge 2$, positive $x$ strictly increasing on $[1, \infty)$, and $r \ne 0$, the endpoint
extrema satisfy $0 < \min(x_1^r, x_n^r) < \max(x_1^r, x_n^r)$. -/
theorem min_rpow_lt_max_rpow_of_strictMonoOn {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℝ}
    (hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i) (hx_mono : StrictMonoOn x (Set.Ici 1))
    {r : ℝ} (hr : r ≠ 0) :
    0 < min (x 1 ^ r) (x n ^ r) ∧ min (x 1 ^ r) (x n ^ r) < max (x 1 ^ r) (x n ^ r) := by
  have hx1_pos : 0 < x 1 := hx_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hxn_pos : 0 < x n := hx_pos n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hpos_min : 0 < min (x 1 ^ r) (x n ^ r) :=
    lt_min (Real.rpow_pos_of_pos hx1_pos r) (Real.rpow_pos_of_pos hxn_pos r)
  have hlt_x : x 1 < x n := hx_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega)) (by omega)
  refine ⟨hpos_min, min_lt_max.mpr ?_⟩
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · exact (Real.rpow_lt_rpow_of_neg hx1_pos hlt_x hr_neg).ne'
  · exact (Real.rpow_lt_rpow hx1_pos.le hlt_x hr_pos).ne

/-! ### 2. Hölder and power-mean chains for $p > 1$ -/

private lemma holder_powerSum_le {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i)
    {p q u v α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) (hα : α = u / p + v / q) :
    powerSum n α x ≤ (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) := by
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr hq
  have hp_ne : p ≠ 0 := hpq.ne_zero
  have hq_ne : q ≠ 0 := hpq.symm.ne_zero
  let f : ℕ → ℝ := fun i ↦ x i ^ (u / p)
  let g : ℕ → ℝ := fun i ↦ x i ^ (v / q)
  have hf_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ f i := fun i hi ↦ Real.rpow_nonneg (hx i hi).le _
  have hg_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ g i := fun i hi ↦ Real.rpow_nonneg (hx i hi).le _
  have hinner : powerSum n α x = ∑ i ∈ Finset.Icc 1 n, f i * g i := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hα, Real.rpow_add (hx i hi)]
  have hf_pow : ∑ i ∈ Finset.Icc 1 n, f i ^ p = powerSum n u x := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [f]
    rw [← Real.rpow_mul (hx i hi).le, div_mul_cancel₀ _ hp_ne]
  have hg_pow : ∑ i ∈ Finset.Icc 1 n, g i ^ q = powerSum n v x := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [g]
    rw [← Real.rpow_mul (hx i hi).le, div_mul_cancel₀ _ hq_ne]
  rw [hinner, ← hf_pow, ← hg_pow]
  exact Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc 1 n) hpq hf_nn hg_nn

private lemma powerSum_le_rpow_div_of_le {n : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (powerSum n b x) ^ (a / b) ≤ powerSum n a x := by
  have hb : 0 < b := ha.trans_le hab
  have hq := Real.Lq_le_Lp_of_nonneg (Finset.Icc 1 n) (fun i hi ↦ (hx i hi).le) ha hab
  have hsum_b : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ b :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le b
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_b _) hq ha.le
  rw [← Real.rpow_mul hsum_b, one_div_mul_eq_div, ← powerSum_def] at hpow
  have hsum_a : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ a :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le a
  rw [← Real.rpow_mul hsum_a, one_div_mul_cancel ha.ne', Real.rpow_one, ← powerSum_def] at hpow
  exact hpow

/-- Power-sum Hölder/Jensen/power-mean inequality chain for $p > 1$, $x_i \ge 1$, and
$0 < \beta \le \alpha = u / p + v / q$. -/
theorem djp_holder_sandwich_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 1 ≤ x i) {p q u v α β : ℝ} (hp : 1 < p)
    (hq : q = p / (p - 1)) (hβ : 0 < β) (hα : α = u / p + v / q) (hβα : β ≤ α) :
    powerSum n α x ≤ (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ∧
      (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ≤ powerSum n α x ∧
      powerSum n β x ≤ (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ∧
      (powerSum n α x) ^ (β / α) ≤ powerSum n β x := by
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i hi ↦ zero_lt_one.trans_le (hx i hi)
  have h1 : powerSum n α x ≤ (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) :=
    holder_powerSum_le hx_pos hp hq hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_ge_one : 1 ≤ α / β := (one_le_div hβ).mpr hβα
  have hnr_pos : 0 < (n : ℝ) ^ (α / β - 1) := Real.rpow_pos_of_pos hn_pos _
  have h2 : (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ≤ powerSum n α x := by
    have hjen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.Icc 1 n)
      (f := fun i ↦ x i ^ β) hr_ge_one (fun i hi ↦ Real.rpow_nonneg (hx_pos i hi).le β)
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      simp [Nat.card_Icc]
    have hsum_α : ∑ i ∈ Finset.Icc 1 n, (x i ^ β) ^ (α / β) = powerSum n α x := by
      rw [powerSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Real.rpow_mul (hx_pos i hi).le, mul_div_cancel₀ _ hβ.ne']
    rw [hcard, hsum_α, ← powerSum_def] at hjen
    rw [one_div, inv_mul_eq_div, div_le_iff₀' hnr_pos]
    exact hjen
  have h3 : powerSum n β x ≤ (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) := by
    have hn_le_S : (n : ℝ) ≤ powerSum n β x := natCast_le_powerSum_of_one_le hx hβ.le
    have hS_pos : 0 < powerSum n β x := hn_pos.trans_le hn_le_S
    have hpow_le : (n : ℝ) ^ (α / β - 1) ≤ (powerSum n β x) ^ (α / β - 1) :=
      Real.rpow_le_rpow hn_pos.le hn_le_S (sub_nonneg.mpr hr_ge_one)
    have hsplit : (powerSum n β x) ^ (α / β) =
        (powerSum n β x) ^ (α / β - 1) * powerSum n β x := by
      rw [← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hnr_pos, hsplit]
    exact mul_le_mul_of_nonneg_right hpow_le hS_pos.le
  have h4 : (powerSum n α x) ^ (β / α) ≤ powerSum n β x :=
    powerSum_le_rpow_div_of_le hx_pos hβ hβα
  exact ⟨h1, h2, h3, h4⟩

/-- Power-sum Hölder/power-mean inequality chain for $p > 1$, positive $x$, and
$0 \le \alpha = u / p + v / q < \beta$. -/
theorem djp_holder_sandwich_of_lt {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {p q u v α β : ℝ} (hp : 1 < p)
    (hq : q = p / (p - 1)) (hα : α = u / p + v / q) (hα0 : 0 ≤ α) (hαβ : α < β) :
    powerSum n α x ≤ (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ∧
      (powerSum n β x) ^ (α / β) ≤ powerSum n α x := by
  refine ⟨holder_powerSum_le hx hp hq hα, ?_⟩
  rcases hα0.eq_or_lt with rfl | hα_pos
  · simp only [zero_div, Real.rpow_zero, powerSum_zero_exp]
    exact_mod_cast hn
  · exact powerSum_le_rpow_div_of_le hx hα_pos hαβ.le

/-! ### 3. Reverse Hölder and power-mean chains for $0 < p < 1$ -/

private lemma reverse_holder_powerSum_le {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {p q u v α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) (hα : α = u / p + v / q) :
    (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n α x := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : (1 / p).HolderConjugate (1 / (1 - p)) :=
    Real.holderConjugate_one_div hp0 h1p_pos (add_sub_cancel p 1)
  have hu_eq : u = α * p + v * (1 - p) := by
    have hq_inv : v / q = v * ((p - 1) / p) := by
      rw [hq, div_div_eq_mul_div, mul_div_assoc]
    rw [hα, hq_inv]
    field_simp [hp_ne]
    ring
  let f : ℕ → ℝ := fun i ↦ x i ^ (α * p)
  let g : ℕ → ℝ := fun i ↦ x i ^ (v * (1 - p))
  have hf_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ f i := fun i hi ↦ Real.rpow_nonneg (hx i hi).le _
  have hg_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ g i := fun i hi ↦ Real.rpow_nonneg (hx i hi).le _
  have hinner : powerSum n u x = ∑ i ∈ Finset.Icc 1 n, f i * g i := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hu_eq, Real.rpow_add (hx i hi)]
  have hf_pow : ∑ i ∈ Finset.Icc 1 n, f i ^ (1 / p) = powerSum n α x := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [f]
    rw [← Real.rpow_mul (hx i hi).le, mul_assoc, mul_one_div_cancel hp_ne, mul_one]
  have hg_pow : ∑ i ∈ Finset.Icc 1 n, g i ^ (1 / (1 - p)) = powerSum n v x := by
    rw [powerSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [g]
    rw [← Real.rpow_mul (hx i hi).le, mul_assoc, mul_one_div_cancel h1p_pos.ne', mul_one]
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Icc 1 n) hpq hf_nn hg_nn
  rw [← hinner, hf_pow, hg_pow, one_div_one_div, one_div_one_div] at hhold
  have hSu_nn : 0 ≤ powerSum n u x := (powerSum_pos hn hx u).le
  have hSa_nn : 0 ≤ powerSum n α x := (powerSum_pos hn hx α).le
  have hSv_pos : 0 < powerSum n v x := powerSum_pos hn hx v
  have hpow := Real.rpow_le_rpow hSu_nn hhold (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hSa_nn p) (Real.rpow_nonneg hSv_pos.le (1 - p)),
    ← Real.rpow_mul hSa_nn, mul_one_div_cancel hp_ne, Real.rpow_one,
    ← Real.rpow_mul hSv_pos.le] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hSv_pos.le (1 / q))
  have hexp_zero : (1 - p) * (1 / p) + 1 / q = 0 := by
    rw [hq, one_div_div]
    field_simp [hp_ne]
    ring
  rw [mul_assoc, ← Real.rpow_add hSv_pos, hexp_zero, Real.rpow_zero, mul_one] at hmul
  exact hmul

/-- Reverse power-sum Hölder/power-mean inequality chain for $0 < p < 1$, positive $x$, and
$\alpha = u / p + v / q \ge \beta > 0$. -/
theorem djp_reverse_holder_sandwich_of_le {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {p q u v α β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) (hβ : 0 < β) (hα : α = u / p + v / q) (hβα : β ≤ α) :
    (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n α x ∧
      powerSum n α x ≤ (powerSum n β x) ^ (α / β) := by
  refine ⟨reverse_holder_powerSum_le hn hx hp0 hp1 hq hα, ?_⟩
  have hα_pos : 0 < α := hβ.trans_le hβα
  have hq_lp := Real.Lq_le_Lp_of_nonneg (Finset.Icc 1 n) (fun i hi ↦ (hx i hi).le) hβ hβα
  have hSa_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ α :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le α
  have hSb_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ β :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le β
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSa_nn _) hq_lp hα_pos.le
  rw [← Real.rpow_mul hSa_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hSb_nn, one_div_mul_eq_div, ← powerSum_def, ← powerSum_def] at hpow
  exact hpow

/-- Reverse power-sum Hölder/Jensen/power-mean inequality chain for $0 < p < 1$, $x_i \ge 1$, and
$0 < \alpha = u / p + v / q < \beta$. -/
theorem djp_reverse_holder_sandwich_of_lt {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 1 ≤ x i) {p q u v α β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) (hα : α = u / p + v / q) (hα0 : 0 < α) (hαβ : α < β) :
    (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n α x ∧
      powerSum n α x ≤ (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ∧
      (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ≤ powerSum n β x ∧
      powerSum n β x ≤ (powerSum n α x) ^ (β / α) := by
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i hi ↦ zero_lt_one.trans_le (hx i hi)
  have h1 : (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n α x :=
    reverse_holder_powerSum_le hn hx_pos hp0 hp1 hq hα
  have hβ : 0 < β := hα0.trans hαβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_nonneg : 0 ≤ α / β := (div_pos hα0 hβ).le
  have hr_le_one : α / β ≤ 1 := (div_le_one hβ).mpr hαβ.le
  have h2 : powerSum n α x ≤ (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) := by
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (α / β)) :=
      Real.concaveOn_rpow hr_nonneg hr_le_one
    have hcard : ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) / (n : ℝ) = 1 := by
      simp [Nat.card_Icc, hn_pos.ne']
    have hjen := hconc.le_map_sum (t := Finset.Icc 1 n) (w := fun _ ↦ (1 : ℝ) / (n : ℝ))
      (p := fun i ↦ x i ^ β) (fun _ _ ↦ by positivity) hcard
      (fun i hi ↦ Set.mem_Ici.mpr (Real.rpow_nonneg (hx_pos i hi).le β))
    simp only [smul_eq_mul] at hjen
    have hsum_lhs : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (n : ℝ) * (x i ^ β) ^ (α / β) =
        (n : ℝ)⁻¹ * powerSum n α x := by
      rw [powerSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [one_div, ← Real.rpow_mul (hx_pos i hi).le, mul_div_cancel₀ _ hβ.ne']
    have hsum_rhs : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (n : ℝ) * x i ^ β) ^ (α / β) =
        (n : ℝ) ^ (-(α / β)) * (powerSum n β x) ^ (α / β) := by
      rw [← Finset.mul_sum, ← powerSum_def, one_div,
        Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (powerSum_pos hn hx_pos β).le,
        ← Real.rpow_neg_eq_inv_rpow]
    rw [hsum_lhs, hsum_rhs] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, ← mul_assoc] at hmul
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (-(α / β)) = 1 / (n : ℝ) ^ (α / β - 1) := by
      rw [one_div, ← Real.rpow_neg hn_pos.le]
      have hne0 : 1 + -(α / β) ≠ 0 := by
        have hlt1 : α / β < 1 := (div_lt_one hβ).mpr hαβ
        linarith
      rw [← Real.rpow_one_add' hn_pos.le hne0]
      congr 1
      ring
    rwa [hpow_n] at hmul
  have h3 : (1 / (n : ℝ) ^ (α / β - 1)) * (powerSum n β x) ^ (α / β) ≤ powerSum n β x := by
    have hn_le_S : (n : ℝ) ≤ powerSum n β x := natCast_le_powerSum_of_one_le hx hβ.le
    have hS_pos : 0 < powerSum n β x := hn_pos.trans_le hn_le_S
    have hpow_le : (n : ℝ) ^ (1 - α / β) ≤ (powerSum n β x) ^ (1 - α / β) :=
      Real.rpow_le_rpow hn_pos.le hn_le_S (sub_nonneg.mpr hr_le_one)
    have hpow_n : 1 / (n : ℝ) ^ (α / β - 1) = (n : ℝ) ^ (1 - α / β) := by
      rw [one_div, ← Real.rpow_neg hn_pos.le, neg_sub]
    have hsplit : (powerSum n β x) ^ (1 - α / β) * (powerSum n β x) ^ (α / β) =
        powerSum n β x := by
      rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
    rw [hpow_n]
    exact (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hS_pos.le _)).trans_eq hsplit
  have h4 : powerSum n β x ≤ (powerSum n α x) ^ (β / α) := by
    have hq_lp := Real.Lq_le_Lp_of_nonneg (Finset.Icc 1 n) (fun i hi ↦ (hx_pos i hi).le) hα0 hαβ.le
    have hSb_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ β :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx_pos i hi).le β
    have hSa_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, x i ^ α :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx_pos i hi).le α
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSb_nn _) hq_lp hβ.le
    rw [← Real.rpow_mul hSb_nn, one_div_mul_cancel hβ.ne', Real.rpow_one,
      ← Real.rpow_mul hSa_nn, one_div_mul_eq_div, ← powerSum_def, ← powerSum_def] at hpow
    exact hpow
  exact ⟨h1, h2, h3, h4⟩

/-- Endpoint $\alpha = 0$ version of the reverse Hölder chain for $0 < p < 1$, $x_i \ge 1$, and
$\beta > 0$, omitting the undefined $\beta / \alpha$ terminal exponent. -/
theorem djp_reverse_holder_zero_exp {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 1 ≤ x i) {p q u v β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) (hβ : 0 < β) (hα : (0 : ℝ) = u / p + v / q) :
    (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n 0 x ∧
      powerSum n 0 x ≤ (1 / (n : ℝ) ^ ((0 : ℝ) / β - 1)) * (powerSum n β x) ^ ((0 : ℝ) / β) ∧
      (1 / (n : ℝ) ^ ((0 : ℝ) / β - 1)) * (powerSum n β x) ^ ((0 : ℝ) / β) ≤ powerSum n β x := by
  have hx_pos : ∀ i ∈ Finset.Icc 1 n, 0 < x i := fun i hi ↦ zero_lt_one.trans_le (hx i hi)
  have h1 : (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ powerSum n 0 x :=
    reverse_holder_powerSum_le hn hx_pos hp0 hp1 hq hα
  have hmid : (1 / (n : ℝ) ^ ((0 : ℝ) / β - 1)) * (powerSum n β x) ^ ((0 : ℝ) / β) = (n : ℝ) := by
    simp [Real.rpow_neg_one]
  refine ⟨h1, ?_, ?_⟩
  · rw [hmid, powerSum_zero_exp]
  · rw [hmid]
    exact natCast_le_powerSum_of_one_le hx hβ.le

/-! ### 4. Converse Hölder inequalities -/

private lemma converse_holder_secant_one_lt {m M t p : ℝ} (hm_nn : 0 ≤ m) (hmt : m ≤ t)
    (htM : t ≤ M) (hmM : m < M) (hp : 1 < p) :
    (M - m) * t ^ p + (m * M ^ p - M * m ^ p) ≤ (M ^ p - m ^ p) * t := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun y : ℝ ↦ y ^ p) := convexOn_rpow hp.le
  have ht_nn : 0 ≤ t := hm_nn.trans hmt
  have hM_nn : 0 ≤ M := ht_nn.trans htM
  have hMsub : 0 < M - m := sub_pos.mpr hmM
  have ha : 0 ≤ (M - t) / (M - m) := div_nonneg (sub_nonneg.mpr htM) hMsub.le
  have hb : 0 ≤ (t - m) / (M - m) := div_nonneg (sub_nonneg.mpr hmt) hMsub.le
  have hab : (M - t) / (M - m) + (t - m) / (M - m) = 1 := by
    field_simp [hMsub.ne']
    ring
  have hpt : (M - t) / (M - m) * m + (t - m) / (M - m) * M = t := by
    field_simp [hMsub.ne']
    ring
  have hcv := hconv.2 (Set.mem_Ici.mpr hm_nn) (Set.mem_Ici.mpr hM_nn) ha hb hab
  simp only [smul_eq_mul] at hcv
  rw [hpt] at hcv
  have hmul := mul_le_mul_of_nonneg_left hcv hMsub.le
  have hlhs : (M - m) * ((M - t) / (M - m) * m ^ p + (t - m) / (M - m) * M ^ p) =
      (M - t) * m ^ p + (t - m) * M ^ p := by
    field_simp [hMsub.ne']
  rw [hlhs] at hmul
  linarith

private lemma converse_holder_secant_lt_one {m M t p : ℝ} (hm_nn : 0 ≤ m) (hmt : m ≤ t)
    (htM : t ≤ M) (hmM : m < M) (hp0 : 0 < p) (hp1 : p < 1) :
    (M ^ p - m ^ p) * t ≤ (M - m) * t ^ p + (m * M ^ p - M * m ^ p) := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun y : ℝ ↦ y ^ p) := Real.concaveOn_rpow hp0.le hp1.le
  have ht_nn : 0 ≤ t := hm_nn.trans hmt
  have hM_nn : 0 ≤ M := ht_nn.trans htM
  have hMsub : 0 < M - m := sub_pos.mpr hmM
  have ha : 0 ≤ (M - t) / (M - m) := div_nonneg (sub_nonneg.mpr htM) hMsub.le
  have hb : 0 ≤ (t - m) / (M - m) := div_nonneg (sub_nonneg.mpr hmt) hMsub.le
  have hab : (M - t) / (M - m) + (t - m) / (M - m) = 1 := by
    field_simp [hMsub.ne']
    ring
  have hpt : (M - t) / (M - m) * m + (t - m) / (M - m) * M = t := by
    field_simp [hMsub.ne']
    ring
  have hcc := hconc.2 (Set.mem_Ici.mpr hm_nn) (Set.mem_Ici.mpr hM_nn) ha hb hab
  simp only [smul_eq_mul] at hcc
  rw [hpt] at hcc
  have hmul := mul_le_mul_of_nonneg_left hcc hMsub.le
  have hlhs : (M - m) * ((M - t) / (M - m) * m ^ p + (t - m) / (M - m) * M ^ p) =
      (M - t) * m ^ p + (t - m) * M ^ p := by
    field_simp [hMsub.ne']
  rw [hlhs] at hmul
  linarith

/-- Converse Hölder inequalities for $p > 1$, $q = p / (p - 1)$, $\alpha = u / p + v / q$,
and positive $x_1, \dots, x_n$ with $m < M$ for $m = \min_i x_i^{(u - v) / p}$ and
$M = \max_i x_i^{(u - v) / p}$. -/
theorem djp_converse_holder_of_one_lt {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {p q u v α : ℝ} (hp : 1 < p) (hq : q = p / (p - 1))
    (hα : α = u / p + v / q)
    (hmM : (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p)) <
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))) :
    let m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
    let M := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    (M - m) * powerSum n u x + (m * M ^ p - M * m ^ p) * powerSum n v x ≤
        (M ^ p - m ^ p) * powerSum n α x ∧
      (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) ≤ lam * powerSum n α x := by
  dsimp only
  set m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
  set M := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
  set lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
    |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr hq
  have hq_pos : 0 < q := hpq.symm.pos
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) _
  have hlin : (M - m) * powerSum n u x + (m * M ^ p - M * m ^ p) * powerSum n v x ≤
      (M ^ p - m ^ p) * powerSum n α x := by
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        (M - m) * x i ^ u + (m * M ^ p - M * m ^ p) * x i ^ v ≤ (M ^ p - m ^ p) * x i ^ α := by
      intro i hi
      let t : ℝ := x i ^ ((u - v) / p)
      have hmt : m ≤ t := Finset.inf'_le (fun i ↦ x i ^ ((u - v) / p)) hi
      have htM : t ≤ M := Finset.le_sup' (fun i ↦ x i ^ ((u - v) / p)) hi
      have hsec := converse_holder_secant_one_lt hm_pos.le hmt htM hmM hp
      have htp : t ^ p * x i ^ v = x i ^ u := by
        dsimp [t]
        rw [← Real.rpow_mul (hx i hi).le, div_mul_cancel₀ _ hp_ne,
          ← Real.rpow_add (hx i hi), sub_add_cancel]
      have ht1 : t * x i ^ v = x i ^ α := by
        dsimp [t]
        rw [← Real.rpow_add (hx i hi)]
        congr 1
        have hq_inv : v / q = v * (1 - 1 / p) := by
          rw [div_eq_mul_inv, one_div, hpq.one_sub_inv.symm]
        rw [hα, hq_inv]
        ring
      have hmul := mul_le_mul_of_nonneg_right hsec (Real.rpow_pos_of_pos (hx i hi) v).le
      calc
        (M - m) * x i ^ u + (m * M ^ p - M * m ^ p) * x i ^ v
            = ((M - m) * t ^ p + (m * M ^ p - M * m ^ p)) * x i ^ v := by
              rw [add_mul, mul_assoc, htp]
        _ ≤ (M ^ p - m ^ p) * t * x i ^ v := hmul
        _ = (M ^ p - m ^ p) * x i ^ α := by rw [mul_assoc, ht1]
    have hsum := Finset.sum_le_sum hterm
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← powerSum_def] using hsum
  refine ⟨hlin, ?_⟩
  set A : ℝ := M - m
  set B : ℝ := m * M ^ p - M * m ^ p
  set C : ℝ := M ^ p - m ^ p
  have hA_pos : 0 < A := sub_pos.mpr hmM
  have hM_pos : 0 < M := hm_pos.trans hmM
  have hC_pos : 0 < C := sub_pos.mpr (Real.rpow_lt_rpow hm_pos.le hmM hp_pos)
  have hB_eq : B = m * M * (M ^ (p - 1) - m ^ (p - 1)) := by
    have hMp : M ^ p = M * M ^ (p - 1) := by
      rw [← Real.rpow_one_add' hM_pos.le (by linarith), add_sub_cancel]
    have hmp : m ^ p = m * m ^ (p - 1) := by
      rw [← Real.rpow_one_add' hm_pos.le (by linarith), add_sub_cancel]
    dsimp [B]
    rw [hMp, hmp]
    ring
  have hB_pos : 0 < B := by
    rw [hB_eq]
    exact mul_pos (mul_pos hm_pos hM_pos)
      (sub_pos.mpr (Real.rpow_lt_rpow hm_pos.le hmM (sub_pos.mpr hp)))
  have hSu_pos : 0 < powerSum n u x := powerSum_pos hn hx u
  have hSv_pos : 0 < powerSum n v x := powerSum_pos hn hx v
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / p) (w₂ := 1 / q) (p₁ := p * A * powerSum n u x) (p₂ := q * B * powerSum n v x)
    (one_div_nonneg.mpr hp_pos.le) (one_div_nonneg.mpr hq_pos.le)
    (mul_nonneg (mul_nonneg hp_pos.le hA_pos.le) hSu_pos.le)
    (mul_nonneg (mul_nonneg hq_pos.le hB_pos.le) hSv_pos.le)
    (by simpa [one_div] using hpq.inv_add_inv_eq_one)
  have harith : 1 / p * (p * A * powerSum n u x) + 1 / q * (q * B * powerSum n v x) =
      A * powerSum n u x + B * powerSum n v x := by
    field_simp [hp_pos.ne', hq_pos.ne']
  have hgeom : (p * A * powerSum n u x) ^ (1 / p) * (q * B * powerSum n v x) ^ (1 / q) =
      (p * A) ^ (1 / p) * (q * B) ^ (1 / q) *
        ((powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q)) := by
    rw [Real.mul_rpow (mul_nonneg hp_pos.le hA_pos.le) hSu_pos.le,
      Real.mul_rpow (mul_nonneg hq_pos.le hB_pos.le) hSv_pos.le]
    ring
  rw [harith, hgeom] at hamgm
  have hcomb : (p * A) ^ (1 / p) * (q * B) ^ (1 / q) *
      ((powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q)) ≤ C * powerSum n α x :=
    hamgm.trans hlin
  have hpA_pos : 0 < p * A := mul_pos hp_pos hA_pos
  have hqB_pos : 0 < q * B := mul_pos hq_pos hB_pos
  have hden_pos : 0 < (p * A) ^ (1 / p) * (q * B) ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos hpA_pos _) (Real.rpow_pos_of_pos hqB_pos _)
  have hdiv := (le_div_iff₀' hden_pos).mpr hcomb
  have hlam_eq : C * powerSum n α x / ((p * A) ^ (1 / p) * (q * B) ^ (1 / q)) =
      lam * powerSum n α x := by
    have hCabs : |C| = C := abs_of_pos hC_pos
    have hpAabs : |p * A| = p * A := abs_of_pos hpA_pos
    have hqBabs : |q * B| = q * B := abs_of_pos hqB_pos
    dsimp [lam, A, B, C] at hCabs hpAabs hqBabs ⊢
    rw [hCabs, hpAabs, hqBabs, Real.rpow_neg hpA_pos.le, Real.rpow_neg hqB_pos.le]
    ring
  rwa [hlam_eq] at hdiv

/-- Converse Hölder inequalities for $0 < p < 1$, $q = p / (p - 1) < 0$, $\alpha = u / p + v / q$,
and positive $x_1, \dots, x_n$ with $m < M$ for $m = \min_i x_i^{(u - v) / p}$ and
$M = \max_i x_i^{(u - v) / p}$. -/
theorem djp_converse_holder_of_lt_one {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) {p q u v α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) (hα : α = u / p + v / q)
    (hmM : (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p)) <
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))) :
    let m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
    let M := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
    let lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
      |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
    (M ^ p - m ^ p) * powerSum n α x ≤
        (M - m) * powerSum n u x + (m * M ^ p - M * m ^ p) * powerSum n v x ∧
      lam * powerSum n α x ≤ (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) := by
  dsimp only
  set m := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
  set M := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ ((u - v) / p))
  set lam := |M ^ p - m ^ p| * |p * (M - m)| ^ (-(1 / p)) *
    |q * (m * M ^ p - M * m ^ p)| ^ (-(1 / q))
  have hp_ne : p ≠ 0 := hp0.ne'
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) _
  have hp_sub : p - 1 < 0 := sub_neg.mpr hp1
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq_neg : q < 0 := by
    rw [hq]
    exact div_neg_of_pos_of_neg hp0 hp_sub
  have hlin : (M ^ p - m ^ p) * powerSum n α x ≤
      (M - m) * powerSum n u x + (m * M ^ p - M * m ^ p) * powerSum n v x := by
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        (M ^ p - m ^ p) * x i ^ α ≤ (M - m) * x i ^ u + (m * M ^ p - M * m ^ p) * x i ^ v := by
      intro i hi
      let t : ℝ := x i ^ ((u - v) / p)
      have hmt : m ≤ t := Finset.inf'_le (fun i ↦ x i ^ ((u - v) / p)) hi
      have htM : t ≤ M := Finset.le_sup' (fun i ↦ x i ^ ((u - v) / p)) hi
      have hsec := converse_holder_secant_lt_one hm_pos.le hmt htM hmM hp0 hp1
      have htp : t ^ p * x i ^ v = x i ^ u := by
        dsimp [t]
        rw [← Real.rpow_mul (hx i hi).le, div_mul_cancel₀ _ hp_ne,
          ← Real.rpow_add (hx i hi), sub_add_cancel]
      have ht1 : t * x i ^ v = x i ^ α := by
        dsimp [t]
        rw [← Real.rpow_add (hx i hi)]
        congr 1
        have hq_inv : v / q = v * ((p - 1) / p) := by
          rw [hq, div_div_eq_mul_div, mul_div_assoc]
        rw [hα, hq_inv]
        field_simp [hp_ne]
        ring
      have hmul := mul_le_mul_of_nonneg_right hsec (Real.rpow_pos_of_pos (hx i hi) v).le
      calc
        (M ^ p - m ^ p) * x i ^ α = (M ^ p - m ^ p) * t * x i ^ v := by rw [mul_assoc, ht1]
        _ ≤ ((M - m) * t ^ p + (m * M ^ p - M * m ^ p)) * x i ^ v := hmul
        _ = (M - m) * x i ^ u + (m * M ^ p - M * m ^ p) * x i ^ v := by
              rw [add_mul, mul_assoc, htp]
    have hsum := Finset.sum_le_sum hterm
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← powerSum_def] using hsum
  refine ⟨hlin, ?_⟩
  set A : ℝ := M - m
  set B' : ℝ := M * m ^ p - m * M ^ p
  set C : ℝ := M ^ p - m ^ p
  have hA_pos : 0 < A := sub_pos.mpr hmM
  have hM_pos : 0 < M := hm_pos.trans hmM
  have hC_pos : 0 < C := sub_pos.mpr (Real.rpow_lt_rpow hm_pos.le hmM hp0)
  have hB'_eq : B' = m * M * (m ^ (p - 1) - M ^ (p - 1)) := by
    have hMp : M ^ p = M * M ^ (p - 1) := by
      rw [← Real.rpow_one_add' hM_pos.le (by linarith), add_sub_cancel]
    have hmp : m ^ p = m * m ^ (p - 1) := by
      rw [← Real.rpow_one_add' hm_pos.le (by linarith), add_sub_cancel]
    dsimp [B']
    rw [hMp, hmp]
    ring
  have hB'_pos : 0 < B' := by
    rw [hB'_eq]
    exact mul_pos (mul_pos hm_pos hM_pos)
      (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hm_pos hmM hp_sub))
  have hSu_pos : 0 < powerSum n u x := powerSum_pos hn hx u
  have hSv_pos : 0 < powerSum n v x := powerSum_pos hn hx v
  have hSa_pos : 0 < powerSum n α x := powerSum_pos hn hx α
  have hlin' : C * powerSum n α x + B' * powerSum n v x ≤ A * powerSum n u x := by
    dsimp [A, B', C] at hlin ⊢
    linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := p) (w₂ := 1 - p)
    (p₁ := C * powerSum n α x / p) (p₂ := B' * powerSum n v x / (1 - p))
    hp0.le h1p_pos.le
    (div_nonneg (mul_nonneg hC_pos.le hSa_pos.le) hp0.le)
    (div_nonneg (mul_nonneg hB'_pos.le hSv_pos.le) h1p_pos.le)
    (add_sub_cancel p 1)
  have harith : p * (C * powerSum n α x / p) + (1 - p) * (B' * powerSum n v x / (1 - p)) =
      C * powerSum n α x + B' * powerSum n v x := by
    field_simp [hp_ne, h1p_pos.ne']
  rw [harith] at hamgm
  have hstep : (C * powerSum n α x / p) ^ p * (B' * powerSum n v x / (1 - p)) ^ (1 - p) ≤
      A * powerSum n u x :=
    hamgm.trans hlin'
  have hlhs_nn : 0 ≤ (C * powerSum n α x / p) ^ p * (B' * powerSum n v x / (1 - p)) ^ (1 - p) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg hC_pos.le hSa_pos.le) hp0.le) p)
      (Real.rpow_nonneg (div_nonneg (mul_nonneg hB'_pos.le hSv_pos.le) h1p_pos.le) (1 - p))
  have hpow := Real.rpow_le_rpow hlhs_nn hstep (one_div_nonneg.mpr hp0.le)
  have h1p_q : (1 - p) * (1 / p) = -(1 / q) := by
    rw [hq, one_div_div]
    field_simp [hp_ne, hp_sub.ne']
    ring
  have hneg_q : (-q) * B' / p = B' / (1 - p) := by
    rw [hq]
    have h1mp : 1 - p = -(p - 1) := by ring
    rw [h1mp]
    field_simp [hp_ne, hp_sub.ne']
  have hp_pos1 : 0 < C * powerSum n α x / p :=
    div_pos (mul_pos hC_pos hSa_pos) hp0
  have hp_pos2 : 0 < B' * powerSum n v x / (1 - p) :=
    div_pos (mul_pos hB'_pos hSv_pos) h1p_pos
  rw [Real.mul_rpow (Real.rpow_nonneg hp_pos1.le p) (Real.rpow_nonneg hp_pos2.le (1 - p)),
    ← Real.rpow_mul hp_pos1.le, mul_one_div_cancel hp_ne, Real.rpow_one,
    ← Real.rpow_mul hp_pos2.le, h1p_q] at hpow
  have hqB'_pos : 0 < (-q) * B' / p := by
    rw [hneg_q]
    exact div_pos hB'_pos h1p_pos
  have hsplit2 : (B' * powerSum n v x / (1 - p)) ^ (-(1 / q)) =
      ((-q) * B' / p) ^ (-(1 / q)) * (powerSum n v x) ^ (-(1 / q)) := by
    rw [show B' * powerSum n v x / (1 - p) = (B' / (1 - p)) * powerSum n v x by ring,
      ← hneg_q, Real.mul_rpow hqB'_pos.le hSv_pos.le]
  have hsplitA : (A * powerSum n u x) ^ (1 / p) = A ^ (1 / p) * (powerSum n u x) ^ (1 / p) :=
    Real.mul_rpow hA_pos.le hSu_pos.le
  rw [hsplit2, hsplitA] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hSv_pos (1 / q)).le
  have hSv_cancel : (powerSum n v x) ^ (-(1 / q)) * (powerSum n v x) ^ (1 / q) = 1 := by
    rw [← Real.rpow_add hSv_pos, neg_add_cancel, Real.rpow_zero]
  have hrhs_reorg : A ^ (1 / p) * (powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q) =
      A ^ (1 / p) * ((powerSum n u x) ^ (1 / p) * (powerSum n v x) ^ (1 / q)) := by ring
  have hlhs_reorg :
      (C * powerSum n α x / p) * (((-q) * B' / p) ^ (-(1 / q)) * (powerSum n v x) ^ (-(1 / q))) *
          (powerSum n v x) ^ (1 / q) =
        (C / p * ((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x := by
    calc
      (C * powerSum n α x / p) * (((-q) * B' / p) ^ (-(1 / q)) * (powerSum n v x) ^ (-(1 / q))) *
          (powerSum n v x) ^ (1 / q)
          = (C / p * ((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x *
              ((powerSum n v x) ^ (-(1 / q)) * (powerSum n v x) ^ (1 / q)) := by ring
      _ = (C / p * ((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x := by
            rw [hSv_cancel, mul_one]
  rw [hlhs_reorg, hrhs_reorg] at hmul
  have hdiv := (div_le_iff₀' (Real.rpow_pos_of_pos hA_pos (1 / p))).mpr hmul
  have hlam_eq : (C / p * ((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x / A ^ (1 / p) =
      lam * powerSum n α x := by
    have hCabs : |C| = C := abs_of_pos hC_pos
    have hpAabs : |p * A| = p * A := abs_of_pos (mul_pos hp0 hA_pos)
    have hqBabs : |q * (m * M ^ p - M * m ^ p)| = (-q) * B' := by
      have hneg_prod : q * (m * M ^ p - M * m ^ p) = (-q) * B' := by
        dsimp [B']
        ring
      rw [hneg_prod, abs_of_pos (mul_pos (neg_pos.mpr hq_neg) hB'_pos)]
    have hsplit_pA : (p * A) ^ (-(1 / p)) = p ^ (-(1 / p)) * A ^ (-(1 / p)) :=
      Real.mul_rpow hp0.le hA_pos.le
    have hsplit_qB : ((-q) * B') ^ (-(1 / q)) = ((-q) * B' / p) ^ (-(1 / q)) * p ^ (-(1 / q)) := by
      rw [← Real.mul_rpow hqB'_pos.le hp0.le]
      congr 1
      field_simp [hp_ne]
    dsimp [lam, A, B', C] at hCabs hpAabs hqBabs hsplit_pA hsplit_qB ⊢
    rw [hCabs, hpAabs, hqBabs, hsplit_pA, hsplit_qB, Real.rpow_neg hA_pos.le,
      Real.rpow_neg hp0.le]
    have hp_rpow' : p⁻¹ ^ (1 / p) * p ^ (-(1 / q)) = p⁻¹ := by
      rw [Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
      have hexp : -(1 / p) + -(1 / q) = -1 := by
        rw [hq, one_div_div]
        field_simp [hp_ne, hp_sub.ne']
        ring
      rw [hexp, Real.rpow_neg_one]
    have hp1_inv : (p ^ (1 / p))⁻¹ = p⁻¹ ^ (1 / p) := by
      rw [← Real.inv_rpow hp0.le]
    calc
      C / p * ((-q) * B' / p) ^ (-(1 / q)) * powerSum n α x / A ^ (1 / p)
          = C * (p⁻¹ * (A ^ (1 / p))⁻¹) * (((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x := by
            ring
      _ = C * ((p ^ (1 / p))⁻¹ * p ^ (-(1 / q)) * (A ^ (1 / p))⁻¹) *
            (((-q) * B' / p) ^ (-(1 / q))) * powerSum n α x := by
            rw [hp1_inv, hp_rpow']
      _ = C * ((p ^ (1 / p))⁻¹ * (A ^ (1 / p))⁻¹) *
            (((-q) * B' / p) ^ (-(1 / q)) * p ^ (-(1 / q))) * powerSum n α x := by
            ring
  exact hdiv.trans_eq' hlam_eq

/-! ### 5. Cauchy-conversion inequalities -/

private lemma lagrange_sum_sq_sub {n : ℕ} (f g : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 n, f i ^ 2) * (∑ i ∈ Finset.Icc 1 n, g i ^ 2) -
        (∑ i ∈ Finset.Icc 1 n, f i * g i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, (f i * g j - f j * g i) ^ 2 := by
  let I := Finset.Icc 1 n
  have hid1 : ∑ i ∈ I, ∑ j ∈ I, f i ^ 2 * g j ^ 2 =
      (∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, g i ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm
  have hid2 : ∑ i ∈ I, ∑ j ∈ I, f j ^ 2 * g i ^ 2 =
      (∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, g i ^ 2) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_mul_sum _ _ _ _).symm
  have hid3 : ∑ i ∈ I, ∑ j ∈ I, (f i * g i) * (f j * g j) =
      (∑ i ∈ I, f i * g i) ^ 2 := by
    rw [sq]
    exact (Finset.sum_mul_sum _ _ _ _).symm
  have hcalc : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (f i * g j - f j * g i) ^ 2 =
      (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, f i ^ 2 * g j ^ 2) +
      (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, f j ^ 2 * g i ^ 2) -
      (∑ i ∈ I, ∑ j ∈ I, (f i * g i) * (f j * g j)) := by
    calc
      (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (f i * g j - f j * g i) ^ 2
          = (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
              (f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j))) := by
            refine congrArg ((1 / 2 : ℝ) * ·)
              (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      _ = (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, f i ^ 2 * g j ^ 2) +
          (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, f j ^ 2 * g i ^ 2) -
          (∑ i ∈ I, ∑ j ∈ I, (f i * g i) * (f j * g j)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
  linarith [hcalc, hid1, hid2, hid3]

private lemma sum_sq_diff_le_popoviciu {n : ℕ} (z : ℕ → ℝ) (zmin zmax : ℝ)
    (hz : ∀ i ∈ Finset.Icc 1 n, zmin ≤ z i ∧ z i ≤ zmax) :
    (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, (z i - z j) ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (zmax - zmin) ^ 2 := by
  let I := Finset.Icc 1 n
  have hcard_I : (I.card : ℝ) = (n : ℝ) := by simp [I, Nat.card_Icc]
  have hpop : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (z i - z j) ^ 2 =
      (n : ℝ) * (∑ i ∈ I, z i ^ 2) - (∑ i ∈ I, z i) ^ 2 := by
    have h1 : ∑ i ∈ I, ∑ j ∈ I, z i ^ 2 = (n : ℝ) * ∑ i ∈ I, z i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard_I, Finset.mul_sum]
    have h2 : ∑ i ∈ I, ∑ j ∈ I, z j ^ 2 = (n : ℝ) * ∑ i ∈ I, z i ^ 2 := by
      rw [Finset.sum_comm]
      simp [Finset.sum_const, nsmul_eq_mul, hcard_I, Finset.mul_sum]
    have h3 : ∑ i ∈ I, ∑ j ∈ I, z i * z j = (∑ i ∈ I, z i) ^ 2 := by
      rw [sq]
      exact (Finset.sum_mul_sum _ _ _ _).symm
    have hcalc : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (z i - z j) ^ 2 =
        (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, z i ^ 2) +
        (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, z j ^ 2) -
        (∑ i ∈ I, ∑ j ∈ I, z i * z j) := by
      calc
        (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (z i - z j) ^ 2
            = (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (z i ^ 2 + z j ^ 2 - 2 * (z i * z j)) := by
              refine congrArg ((1 / 2 : ℝ) * ·)
                (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
        _ = (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, z i ^ 2) +
            (1 / 2 : ℝ) * (∑ i ∈ I, ∑ j ∈ I, z j ^ 2) -
            (∑ i ∈ I, ∑ j ∈ I, z i * z j) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
    linarith [hcalc, h1, h2, h3]
  have hprod_nn : 0 ≤ ∑ i ∈ I, (zmax - z i) * (z i - zmin) :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (sub_nonneg.mpr (hz i hi).2) (sub_nonneg.mpr (hz i hi).1)
  have hprod_id : ∑ i ∈ I, (zmax - z i) * (z i - zmin) =
      (zmax + zmin) * (∑ i ∈ I, z i) - (∑ i ∈ I, z i ^ 2) - (n : ℝ) * zmin * zmax := by
    have hid : ∑ i ∈ I, (zmax - z i) * (z i - zmin) =
        ∑ i ∈ I, ((zmax + zmin) * z i - z i ^ 2 - zmax * zmin) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hid]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_I]
    ring
  have hS1 : ∑ i ∈ I, z i ^ 2 ≤ (zmax + zmin) * (∑ i ∈ I, z i) - (n : ℝ) * zmin * zmax := by
    linarith [hprod_nn, hprod_id]
  let S : ℝ := ∑ i ∈ I, z i
  have hquad : (n : ℝ) * ((zmax + zmin) * S - (n : ℝ) * zmin * zmax) - S ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (zmax - zmin) ^ 2 := by
    have hdiff : ((n : ℝ) ^ 2 / 4) * (zmax - zmin) ^ 2 -
        ((n : ℝ) * ((zmax + zmin) * S - (n : ℝ) * zmin * zmax) - S ^ 2) =
        (S - (n : ℝ) * (zmax + zmin) / 2) ^ 2 := by ring
    linarith [sq_nonneg (S - (n : ℝ) * (zmax + zmin) / 2)]
  rw [hpop]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [hS1, hquad]

private lemma rpow_det_sq_same_sign {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (X ^ r * Y ^ s - X ^ s * Y ^ r) ^ 2 ≤ (X ^ (r + s) - Y ^ (r + s)) ^ 2 := by
  wlog hXY : X ≤ Y generalizing X Y
  · have hYX : Y ≤ X := (not_le.mp hXY).le
    have h1 := this hY hX hYX
    rw [sub_sq_comm (X ^ (r + s)) (Y ^ (r + s))]
    calc
      (X ^ r * Y ^ s - X ^ s * Y ^ r) ^ 2
          = (Y ^ r * X ^ s - Y ^ s * X ^ r) ^ 2 := by
            rw [sub_sq_comm, mul_comm (X ^ s) (Y ^ r), mul_comm (X ^ r) (Y ^ s)]
      _ ≤ (Y ^ (r + s) - X ^ (r + s)) ^ 2 := h1
  · have hXr1 : 1 ≤ X ^ r := Real.one_le_rpow hX hr
    have hXs1 : 1 ≤ X ^ s := Real.one_le_rpow hX hs
    have hYr1 : 1 ≤ Y ^ r := Real.one_le_rpow hY hr
    have hYs1 : 1 ≤ Y ^ s := Real.one_le_rpow hY hs
    have hXr_pos : 0 < X ^ r := zero_lt_one.trans_le hXr1
    have hXs_pos : 0 < X ^ s := zero_lt_one.trans_le hXs1
    have hYr_pos : 0 < Y ^ r := zero_lt_one.trans_le hYr1
    have hYs_pos : 0 < Y ^ s := zero_lt_one.trans_le hYs1
    have hXrY : X ^ r ≤ Y ^ r := Real.rpow_le_rpow (zero_le_one.trans hX) hXY hr
    have hXsY : X ^ s ≤ Y ^ s := Real.rpow_le_rpow (zero_le_one.trans hX) hXY hs
    have hXrs : X ^ (r + s) = X ^ r * X ^ s := Real.rpow_add (zero_lt_one.trans_le hX) r s
    have hYrs : Y ^ (r + s) = Y ^ r * Y ^ s := Real.rpow_add (zero_lt_one.trans_le hY) r s
    have hlo : X ^ r * X ^ s ≤ X ^ r * Y ^ s := mul_le_mul_of_nonneg_left hXsY hXr_pos.le
    have hhi : X ^ r * Y ^ s ≤ Y ^ r * Y ^ s := mul_le_mul_of_nonneg_right hXrY hYs_pos.le
    have hlo2 : X ^ r * X ^ s ≤ X ^ s * Y ^ r := by
      rw [mul_comm (X ^ s) (Y ^ r)]
      exact mul_le_mul_of_nonneg_right hXrY hXs_pos.le
    have hhi2 : X ^ s * Y ^ r ≤ Y ^ r * Y ^ s := by
      rw [mul_comm (X ^ s) (Y ^ r)]
      exact mul_le_mul_of_nonneg_left hXsY hYr_pos.le
    rw [hXrs, hYrs]
    have habs : |X ^ r * Y ^ s - X ^ s * Y ^ r| ≤ Y ^ r * Y ^ s - X ^ r * X ^ s :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : |X ^ r * Y ^ s - X ^ s * Y ^ r| ^ 2 ≤ (Y ^ r * Y ^ s - X ^ r * X ^ s) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (X ^ r * Y ^ s - X ^ s * Y ^ r)]) habs
    rw [sq_abs] at hsq
    exact hsq.trans_eq (sub_sq_comm _ _)

private lemma rpow_det_sq_opp_sign {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {X Y : ℝ}
    (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (X ^ r * Y ^ (-s) - X ^ (-s) * Y ^ r) ^ 2 ≤
      ((X ^ r - X ^ (-s)) - (Y ^ r - Y ^ (-s))) ^ 2 := by
  wlog hXY : X ≤ Y generalizing X Y
  · have hYX : Y ≤ X := (not_le.mp hXY).le
    have h1 := this hY hX hYX
    rw [sub_sq_comm (X ^ r - X ^ (-s)) (Y ^ r - Y ^ (-s))]
    calc
      (X ^ r * Y ^ (-s) - X ^ (-s) * Y ^ r) ^ 2
          = (Y ^ r * X ^ (-s) - Y ^ (-s) * X ^ r) ^ 2 := by
            rw [sub_sq_comm, mul_comm (X ^ (-s)) (Y ^ r), mul_comm (X ^ r) (Y ^ (-s))]
      _ ≤ ((Y ^ r - Y ^ (-s)) - (X ^ r - X ^ (-s))) ^ 2 := h1
  · have hX_pos : 0 < X := zero_lt_one.trans_le hX
    have hY_pos : 0 < Y := zero_lt_one.trans_le hY
    have hXr1 : 1 ≤ X ^ r := Real.one_le_rpow hX hr
    have hXs1 : 1 ≤ X ^ s := Real.one_le_rpow hX hs
    have hXrY : X ^ r ≤ Y ^ r := Real.rpow_le_rpow hX_pos.le hXY hr
    have hXsY : X ^ s ≤ Y ^ s := Real.rpow_le_rpow hX_pos.le hXY hs
    have hXms : X ^ (-s) = (X ^ s)⁻¹ := Real.rpow_neg hX_pos.le s
    have hYms : Y ^ (-s) = (Y ^ s)⁻¹ := Real.rpow_neg hY_pos.le s
    have hYms_le_Xms : Y ^ (-s) ≤ X ^ (-s) := by
      rw [hXms, hYms]
      exact inv_anti₀ (zero_lt_one.trans_le hXs1) hXsY
    have hYms_pos : 0 < Y ^ (-s) := Real.rpow_pos_of_pos hY_pos _
    have h_nonneg1 : 0 ≤ Y ^ r * X ^ (-s) - X ^ r * Y ^ (-s) := by
      have h1 : X ^ r * Y ^ (-s) ≤ Y ^ r * Y ^ (-s) :=
        mul_le_mul_of_nonneg_right hXrY hYms_pos.le
      have h2 : Y ^ r * Y ^ (-s) ≤ Y ^ r * X ^ (-s) :=
        mul_le_mul_of_nonneg_left hYms_le_Xms (zero_lt_one.trans_le (Real.one_le_rpow hY hr)).le
      linarith
    have h_le : Y ^ r * X ^ (-s) - X ^ r * Y ^ (-s) ≤
        (Y ^ r - Y ^ (-s)) - (X ^ r - X ^ (-s)) := by
      rcases hr.eq_or_lt with rfl | hr_pos
      · simp
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp
      let Z : ℝ := Y / X
      have hZ1 : 1 ≤ Z := (one_le_div hX_pos).mpr hXY
      have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ1
      have hY_eq : Y = X * Z := (mul_div_cancel₀ Y hX_pos.ne').symm
      have hYr_eq : Y ^ r = X ^ r * Z ^ r := by
        rw [hY_eq, Real.mul_rpow hX_pos.le hZ_pos.le]
      have hYms_eq : Y ^ (-s) = X ^ (-s) * Z ^ (-s) := by
        rw [hY_eq, Real.mul_rpow hX_pos.le hZ_pos.le]
      have hrpow_lb : ∀ (W : ℝ), 1 ≤ W → ∀ (a : ℝ), a * Real.log W ≤ W ^ a - 1 := fun W hW a ↦ by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hW), mul_comm (Real.log W) a]
        linarith [Real.add_one_le_exp (a * Real.log W)]
      have hrpow_ub : ∀ (W : ℝ), 1 ≤ W → ∀ (a : ℝ), 1 - W ^ (-a) ≤ a * Real.log W := fun W hW a ↦ by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hW), mul_comm (Real.log W) (-a), neg_mul]
        linarith [Real.add_one_le_exp (-(a * Real.log W))]
      have hXZ_A : s * (1 - X ^ (-r)) ≤ r * (X ^ s - 1) := by
        nlinarith [hrpow_lb X hX s, hrpow_ub X hX r]
      have hXZ_B : r * (1 - Z ^ (-s)) ≤ s * (Z ^ r - 1) := by
        nlinarith [hrpow_lb Z hZ1 r, hrpow_ub Z hZ1 s]
      have hZ_lb_nn : 0 ≤ 1 - Z ^ (-s) := sub_nonneg.mpr (by
        rw [Real.rpow_neg hZ_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hZ1 hs))
      have hprod_rs : (r * s) * ((1 - X ^ (-r)) * (1 - Z ^ (-s))) ≤
          (r * s) * ((X ^ s - 1) * (Z ^ r - 1)) := by
        calc
          (r * s) * ((1 - X ^ (-r)) * (1 - Z ^ (-s)))
              = (s * (1 - X ^ (-r))) * (r * (1 - Z ^ (-s))) := by ring
          _ ≤ (r * (X ^ s - 1)) * (s * (Z ^ r - 1)) :=
            mul_le_mul hXZ_A hXZ_B (mul_nonneg hr_pos.le hZ_lb_nn)
              (mul_nonneg hr_pos.le (sub_nonneg.mpr (by linarith [hXs1])))
          _ = (r * s) * ((X ^ s - 1) * (Z ^ r - 1)) := by ring
      have hprod_main : (1 - X ^ (-r)) * (1 - Z ^ (-s)) ≤ (X ^ s - 1) * (Z ^ r - 1) :=
        le_of_mul_le_mul_left hprod_rs (mul_pos hr_pos hs_pos)
      have hX_comb : X ^ (r - s) * ((X ^ s - 1) * (Z ^ r - 1) - (1 - X ^ (-r)) * (1 - Z ^ (-s))) =
          ((Y ^ r - Y ^ (-s)) - (X ^ r - X ^ (-s))) - (Y ^ r * X ^ (-s) - X ^ r * Y ^ (-s)) := by
        have hx1 : X ^ (r - s) = X ^ r * X ^ (-s) := Real.rpow_add hX_pos r (-s)
        have hx2 : X ^ r * X ^ (-r) = 1 := by
          rw [Real.rpow_neg hX_pos.le]; exact mul_inv_cancel₀ (zero_lt_one.trans_le hXr1).ne'
        have hx3 : X ^ (-s) * X ^ s = 1 := by
          rw [Real.rpow_neg hX_pos.le]; exact inv_mul_cancel₀ (zero_lt_one.trans_le hXs1).ne'
        rw [hYr_eq, hYms_eq, hx1]
        calc
          X ^ r * X ^ (-s) * ((X ^ s - 1) * (Z ^ r - 1) - (1 - X ^ (-r)) * (1 - Z ^ (-s)))
              = (X ^ r * (X ^ (-s) * X ^ s) - X ^ r * X ^ (-s)) * (Z ^ r - 1) -
                  (X ^ r * X ^ (-s) - (X ^ r * X ^ (-r)) * X ^ (-s)) * (1 - Z ^ (-s)) := by ring
          _ = (X ^ r * 1 - X ^ r * X ^ (-s)) * (Z ^ r - 1) -
                  (X ^ r * X ^ (-s) - 1 * X ^ (-s)) * (1 - Z ^ (-s)) := by rw [hx2, hx3]
          _ = (X ^ r * Z ^ r - X ^ (-s) * Z ^ (-s)) - (X ^ r - X ^ (-s)) -
                  (X ^ r * Z ^ r * X ^ (-s) - X ^ r * (X ^ (-s) * Z ^ (-s))) := by ring
      have h_diff_nn : 0 ≤
          ((Y ^ r - Y ^ (-s)) - (X ^ r - X ^ (-s))) - (Y ^ r * X ^ (-s) - X ^ r * Y ^ (-s)) := by
        rw [← hX_comb]
        exact mul_nonneg (Real.rpow_nonneg hX_pos.le _) (sub_nonneg.mpr hprod_main)
      linarith
    have h_abs : |X ^ r * Y ^ (-s) - X ^ (-s) * Y ^ r| ≤
        (Y ^ r - Y ^ (-s)) - (X ^ r - X ^ (-s)) := by
      rw [abs_sub_comm, mul_comm (X ^ (-s)) (Y ^ r), abs_of_nonneg h_nonneg1]
      exact h_le
    have hsq := sq_le_sq' (by linarith [abs_nonneg (X ^ r * Y ^ (-s) - X ^ (-s) * Y ^ r)]) h_abs
    rw [sq_abs] at hsq
    exact hsq.trans_eq (sub_sq_comm _ _)

private lemma ozeki_nonneg_nonneg {n : ℕ} {y : ℕ → ℝ} {M r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hy_lo : ∀ i ∈ Finset.Icc 1 n, 1 ≤ y i) (hy_hi : ∀ i ∈ Finset.Icc 1 n, y i ≤ M) :
    (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (y i ^ r * y j ^ s - y j ^ r * y i ^ s) ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (M ^ (r + s) - 1) ^ 2 := by
  have hsum_le : (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      (y i ^ r * y j ^ s - y j ^ r * y i ^ s) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (y i ^ (r + s) - y j ^ (r + s)) ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    rw [mul_comm (y j ^ r) (y i ^ s)]
    exact rpow_det_sq_same_sign hr hs (hy_lo i hi) (hy_lo j hj)
  have hz_bd : ∀ i ∈ Finset.Icc 1 n, 1 ≤ y i ^ (r + s) ∧ y i ^ (r + s) ≤ M ^ (r + s) :=
    fun i hi ↦ ⟨Real.one_le_rpow (hy_lo i hi) (add_nonneg hr hs),
      Real.rpow_le_rpow (zero_le_one.trans (hy_lo i hi)) (hy_hi i hi) (add_nonneg hr hs)⟩
  exact hsum_le.trans (sum_sq_diff_le_popoviciu (fun i ↦ y i ^ (r + s)) 1 (M ^ (r + s)) hz_bd)

private lemma ozeki_nonneg_nonpos {n : ℕ} {y : ℕ → ℝ} {M r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hy_lo : ∀ i ∈ Finset.Icc 1 n, 1 ≤ y i) (hy_hi : ∀ i ∈ Finset.Icc 1 n, y i ≤ M) :
    (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (y i ^ r * y j ^ (-s) - y j ^ r * y i ^ (-s)) ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (M ^ r - M ^ (-s)) ^ 2 := by
  have hsum_le : (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      (y i ^ r * y j ^ (-s) - y j ^ r * y i ^ (-s)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        ((y i ^ r - y i ^ (-s)) - (y j ^ r - y j ^ (-s))) ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
    rw [mul_comm (y j ^ r) (y i ^ (-s))]
    exact rpow_det_sq_opp_sign hr hs (hy_lo i hi) (hy_lo j hj)
  have hz_bd : ∀ i ∈ Finset.Icc 1 n,
      0 ≤ y i ^ r - y i ^ (-s) ∧ y i ^ r - y i ^ (-s) ≤ M ^ r - M ^ (-s) := fun i hi ↦ by
    have h1 : 1 ≤ y i ^ r := Real.one_le_rpow (hy_lo i hi) hr
    have h2 : y i ^ (-s) ≤ 1 := by
      rw [Real.rpow_neg (zero_le_one.trans (hy_lo i hi))]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hy_lo i hi) hs)
    have h3 : y i ^ r ≤ M ^ r :=
      Real.rpow_le_rpow (zero_le_one.trans (hy_lo i hi)) (hy_hi i hi) hr
    have h4 : M ^ (-s) ≤ y i ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hy_lo i hi)) (hy_hi i hi)
        (neg_nonpos.mpr hs)
    exact ⟨by linarith, by linarith⟩
  have hvar := sum_sq_diff_le_popoviciu (fun i ↦ y i ^ r - y i ^ (-s)) 0 (M ^ r - M ^ (-s)) hz_bd
  simpa only [sub_zero] using hsum_le.trans hvar

/-- Cauchy-conversion inequalities (`\label{thm:djp9}`: Pólya–Szegő, Shisha–Mond, Ozeki, and
Díaz–Metcalf) for positive $x_1, \dots, x_n$, $u, v \in \mathbb{R}$, $\alpha = (u + v) / 2$,
$m_1 = \min_i x_i^{u / 2}$, $M_1 = \max_i x_i^{u / 2}$,
$m_2 = \min_i x_i^{v / 2}$, and $M_2 = \max_i x_i^{v / 2}$. -/
theorem djp_cauchy_conversion {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Finset.Icc 1 n, 0 < x i) (u v : ℝ) :
    let m₁ := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2))
    let M₁ := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2))
    let m₂ := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2))
    let M₂ := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2))
    let α := (u + v) / 2
    (1 ≤ (powerSum n u x * powerSum n v x) / (powerSum n α x) ^ 2 ∧
        (powerSum n u x * powerSum n v x) / (powerSum n α x) ^ 2 ≤
          (1 / 4 : ℝ) *
            (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) + Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2) ∧
      (powerSum n u x / powerSum n α x - powerSum n α x / powerSum n v x ≤
        (Real.sqrt (M₁ / m₂) - Real.sqrt (m₁ / M₂)) ^ 2) ∧
      (powerSum n u x * powerSum n v x - (powerSum n α x) ^ 2 ≤
        ((n : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2) ∧
      (powerSum n v x + (m₂ * M₂ / (M₁ * m₁)) * powerSum n u x ≤
        (M₂ / m₁ + m₂ / M₁) * powerSum n α x) := by
  dsimp only
  set m₁ := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2))
  set M₁ := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2))
  set m₂ := (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2))
  set M₂ := (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2))
  set α := (u + v) / 2
  have hm₁_pos : 0 < m₁ := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) _
  have hm₂_pos : 0 < m₂ := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) _
  have hm₁_le_M₁ : m₁ ≤ M₁ := by
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_Icc.mpr hn
    exact (Finset.inf'_le (fun i ↦ x i ^ (u / 2)) hi₀).trans
      (Finset.le_sup' (fun i ↦ x i ^ (u / 2)) hi₀)
  have hm₂_le_M₂ : m₂ ≤ M₂ := by
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_Icc.mpr hn
    exact (Finset.inf'_le (fun i ↦ x i ^ (v / 2)) hi₀).trans
      (Finset.le_sup' (fun i ↦ x i ^ (v / 2)) hi₀)
  have hM₁_pos : 0 < M₁ := hm₁_pos.trans_le hm₁_le_M₁
  have hM₂_pos : 0 < M₂ := hm₂_pos.trans_le hm₂_le_M₂
  have hSu_pos : 0 < powerSum n u x := powerSum_pos hn hx u
  have hSv_pos : 0 < powerSum n v x := powerSum_pos hn hx v
  have hSa_pos : 0 < powerSum n α x := powerSum_pos hn hx α
  let a : ℕ → ℝ := fun i ↦ x i ^ (u / 2)
  let b : ℕ → ℝ := fun i ↦ x i ^ (v / 2)
  have ha_sq : ∀ i ∈ Finset.Icc 1 n, (a i) ^ 2 = x i ^ u := fun i hi ↦ by
    dsimp [a]
    rw [← Real.rpow_two, ← Real.rpow_mul (hx i hi).le]
    congr 1
    ring
  have hb_sq : ∀ i ∈ Finset.Icc 1 n, (b i) ^ 2 = x i ^ v := fun i hi ↦ by
    dsimp [b]
    rw [← Real.rpow_two, ← Real.rpow_mul (hx i hi).le]
    congr 1
    ring
  have hab : ∀ i ∈ Finset.Icc 1 n, a i * b i = x i ^ α := fun i hi ↦ by
    dsimp [a, b, α]
    rw [← Real.rpow_add (hx i hi)]
    congr 1
    ring
  have hSu_eq : powerSum n u x = ∑ i ∈ Finset.Icc 1 n, (a i) ^ 2 := by
    rw [powerSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ (ha_sq i hi).symm
  have hSv_eq : powerSum n v x = ∑ i ∈ Finset.Icc 1 n, (b i) ^ 2 := by
    rw [powerSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ (hb_sq i hi).symm
  have hSa_eq : powerSum n α x = ∑ i ∈ Finset.Icc 1 n, a i * b i := by
    rw [powerSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ (hab i hi).symm
  have hcs : (powerSum n α x) ^ 2 ≤ powerSum n u x * powerSum n v x := by
    rw [hSa_eq, hSu_eq, hSv_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n) a b
  have hcs_ratio : 1 ≤ (powerSum n u x * powerSum n v x) / (powerSum n α x) ^ 2 :=
    (one_le_div (sq_pos_of_pos hSa_pos)).mpr hcs
  have hdm : powerSum n v x + (m₂ * M₂ / (M₁ * m₁)) * powerSum n u x ≤
      (M₂ / m₁ + m₂ / M₁) * powerSum n α x := by
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        (b i) ^ 2 + (m₂ * M₂ / (M₁ * m₁)) * (a i) ^ 2 ≤ (M₂ / m₁ + m₂ / M₁) * (a i * b i) := by
      intro i hi
      have h1 : m₁ ≤ a i := Finset.inf'_le (fun i ↦ x i ^ (u / 2)) hi
      have h2 : a i ≤ M₁ := Finset.le_sup' (fun i ↦ x i ^ (u / 2)) hi
      have h3 : m₂ ≤ b i := Finset.inf'_le (fun i ↦ x i ^ (v / 2)) hi
      have h4 : b i ≤ M₂ := Finset.le_sup' (fun i ↦ x i ^ (v / 2)) hi
      have ha_pos : 0 < a i := Real.rpow_pos_of_pos (hx i hi) _
      have hlo : m₂ / M₁ ≤ b i / a i := by
        rw [div_le_div_iff₀ hM₁_pos ha_pos]
        exact mul_le_mul h3 h2 ha_pos.le (Real.rpow_nonneg (hx i hi).le _)
      have hhi : b i / a i ≤ M₂ / m₁ := by
        rw [div_le_div_iff₀ ha_pos hm₁_pos]
        exact mul_le_mul h4 h1 hm₁_pos.le hM₂_pos.le
      have hquad : (M₂ / m₁ - b i / a i) * (b i / a i - m₂ / M₁) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
      have hdiv_ineq : (b i / a i) ^ 2 + (m₂ * M₂) / (M₁ * m₁) ≤
          (M₂ / m₁ + m₂ / M₁) * (b i / a i) := by
        have hid : (M₂ / m₁ - b i / a i) * (b i / a i - m₂ / M₁) =
            (M₂ / m₁ + m₂ / M₁) * (b i / a i) - ((b i / a i) ^ 2 + (m₂ * M₂) / (M₁ * m₁)) := by
          field_simp [hm₁_pos.ne', hM₁_pos.ne']
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv_ineq (sq_pos_of_pos ha_pos).le
      have hlhs : ((b i / a i) ^ 2 + (m₂ * M₂) / (M₁ * m₁)) * (a i) ^ 2 =
          (b i) ^ 2 + (m₂ * M₂ / (M₁ * m₁)) * (a i) ^ 2 := by
        field_simp [ha_pos.ne']
      have hrhs : ((M₂ / m₁ + m₂ / M₁) * (b i / a i)) * (a i) ^ 2 =
          (M₂ / m₁ + m₂ / M₁) * (a i * b i) := by
        field_simp [ha_pos.ne']
      rwa [hlhs, hrhs] at hmul
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    rwa [hSv_eq, hSu_eq, hSa_eq]
  have hps : (powerSum n u x * powerSum n v x) / (powerSum n α x) ^ 2 ≤
      (1 / 4 : ℝ) *
        (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) + Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2 := by
    set c : ℝ := m₂ * M₂ / (M₁ * m₁)
    set d : ℝ := M₂ / m₁ + m₂ / M₁
    have hc_pos : 0 < c := by positivity
    have hsq_step : 4 * c * (powerSum n u x * powerSum n v x) ≤ (d * powerSum n α x) ^ 2 := by
      have h1 : 4 * (powerSum n v x * (c * powerSum n u x)) ≤
          (powerSum n v x + c * powerSum n u x) ^ 2 := by
        nlinarith [sq_nonneg (powerSum n v x - c * powerSum n u x)]
      have h2 : (powerSum n v x + c * powerSum n u x) ^ 2 ≤ (d * powerSum n α x) ^ 2 := by
        have hlhs_nn : 0 ≤ powerSum n v x + c * powerSum n u x := by positivity
        exact sq_le_sq' (by linarith) hdm
      nlinarith [h1, h2]
    have h4c_pos : 0 < 4 * c * (powerSum n α x) ^ 2 := by positivity
    have hdiv : (powerSum n u x * powerSum n v x) / (powerSum n α x) ^ 2 ≤ d ^ 2 / (4 * c) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hSa_pos) (by positivity : 0 < 4 * c)]
      linarith
    have hrhs_eq : d ^ 2 / (4 * c) = (1 / 4 : ℝ) *
        (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) + Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2 := by
      have hr1 : 0 ≤ M₁ * M₂ / (m₁ * m₂) := by positivity
      have hr2 : 0 ≤ m₁ * m₂ / (M₁ * M₂) := by positivity
      have hmul_rt : Real.sqrt (M₁ * M₂ / (m₁ * m₂)) * Real.sqrt (m₁ * m₂ / (M₁ * M₂)) = 1 := by
        rw [← Real.sqrt_mul hr1]
        have hprod1 : (M₁ * M₂ / (m₁ * m₂)) * (m₁ * m₂ / (M₁ * M₂)) = 1 := by
          field_simp [hm₁_pos.ne', hm₂_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
        rw [hprod1, Real.sqrt_one]
      have hsq_rt :
          (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) + Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2 =
            M₁ * M₂ / (m₁ * m₂) + m₁ * m₂ / (M₁ * M₂) + 2 := by
        calc
          (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) + Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2
              = (Real.sqrt (M₁ * M₂ / (m₁ * m₂))) ^ 2 + (Real.sqrt (m₁ * m₂ / (M₁ * M₂))) ^ 2 +
                  2 * (Real.sqrt (M₁ * M₂ / (m₁ * m₂)) * Real.sqrt (m₁ * m₂ / (M₁ * M₂))) := by
                    ring
          _ = M₁ * M₂ / (m₁ * m₂) + m₁ * m₂ / (M₁ * M₂) + 2 := by
                rw [Real.sq_sqrt hr1, Real.sq_sqrt hr2, hmul_rt]
                ring
      rw [hsq_rt]
      dsimp [c, d]
      field_simp [hm₁_pos.ne', hm₂_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      ring
    exact hdiv.trans_eq hrhs_eq
  have hsm : powerSum n u x / powerSum n α x - powerSum n α x / powerSum n v x ≤
      (Real.sqrt (M₁ / m₂) - Real.sqrt (m₁ / M₂)) ^ 2 := by
    have hratio : Real.sqrt (M₁ / m₂) * Real.sqrt (m₁ / M₂) =
        Real.sqrt (M₁ * m₁ / (m₂ * M₂)) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ M₁ / m₂), div_mul_div_comm]
    have hdm_div : powerSum n u x / powerSum n α x - powerSum n α x / powerSum n v x ≤
        M₁ / m₂ + m₁ / M₂ - 2 * Real.sqrt (M₁ * m₁ / (m₂ * M₂)) := by
      have hK_nn : 0 ≤ Real.sqrt (M₁ * m₁ / (m₂ * M₂)) := Real.sqrt_nonneg _
      have hdm2 : powerSum n u x + (M₁ * m₁ / (m₂ * M₂)) * powerSum n v x ≤
          (M₁ / m₂ + m₁ / M₂) * powerSum n α x := by
        have hdm_inv := mul_le_mul_of_nonneg_left hdm (by positivity : 0 ≤ M₁ * m₁ / (m₂ * M₂))
        have hc1 : (M₁ * m₁ / (m₂ * M₂)) * (m₂ * M₂ / (M₁ * m₁)) = 1 := by
          field_simp [hm₁_pos.ne', hm₂_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
        have hc2 : (M₁ * m₁ / (m₂ * M₂)) * (M₂ / m₁ + m₂ / M₁) = M₁ / m₂ + m₁ / M₂ := by
          field_simp [hm₁_pos.ne', hm₂_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
        have hc0 : (M₁ * m₁ / (m₂ * M₂)) * (powerSum n v x + m₂ * M₂ / (M₁ * m₁) * powerSum n u x) =
            powerSum n u x + (M₁ * m₁ / (m₂ * M₂)) * powerSum n v x := by
          calc
            (M₁ * m₁ / (m₂ * M₂)) * (powerSum n v x + m₂ * M₂ / (M₁ * m₁) * powerSum n u x)
                = (M₁ * m₁ / (m₂ * M₂)) * (m₂ * M₂ / (M₁ * m₁)) * powerSum n u x +
                    (M₁ * m₁ / (m₂ * M₂)) * powerSum n v x := by ring
            _ = powerSum n u x + (M₁ * m₁ / (m₂ * M₂)) * powerSum n v x := by rw [hc1, one_mul]
        have hcr : (M₁ * m₁ / (m₂ * M₂)) * ((M₂ / m₁ + m₂ / M₁) * powerSum n α x) =
            (M₁ / m₂ + m₁ / M₂) * powerSum n α x := by
          rw [← mul_assoc, hc2]
        linarith [hdm_inv, hc0, hcr]
      have hdiv_a : powerSum n u x / powerSum n α x +
          (M₁ * m₁ / (m₂ * M₂)) * (powerSum n v x / powerSum n α x) ≤ M₁ / m₂ + m₁ / M₂ := by
        rw [← mul_div_assoc, ← add_div, div_le_iff₀ hSa_pos]
        exact hdm2
      have hsq_diff : 0 ≤ (Real.sqrt (M₁ * m₁ / (m₂ * M₂)) *
          Real.sqrt (powerSum n v x / powerSum n α x) -
          Real.sqrt (powerSum n α x / powerSum n v x)) ^ 2 := sq_nonneg _
      have hprod_rt : Real.sqrt (powerSum n v x / powerSum n α x) *
          Real.sqrt (powerSum n α x / powerSum n v x) = 1 := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ powerSum n v x / powerSum n α x)]
        have h1 : (powerSum n v x / powerSum n α x) * (powerSum n α x / powerSum n v x) = 1 := by
          field_simp [hSa_pos.ne', hSv_pos.ne']
        rw [h1, Real.sqrt_one]
      have hrt1 : (Real.sqrt (M₁ * m₁ / (m₂ * M₂)) *
          Real.sqrt (powerSum n v x / powerSum n α x)) ^ 2 =
          (M₁ * m₁ / (m₂ * M₂)) * (powerSum n v x / powerSum n α x) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hrt2 : (Real.sqrt (powerSum n α x / powerSum n v x)) ^ 2 =
          powerSum n α x / powerSum n v x := Real.sq_sqrt (by positivity)
      have hamgm : 2 * Real.sqrt (M₁ * m₁ / (m₂ * M₂)) ≤
          (M₁ * m₁ / (m₂ * M₂)) * (powerSum n v x / powerSum n α x) +
            powerSum n α x / powerSum n v x := by
        nlinarith [hsq_diff, hprod_rt, hrt1, hrt2]
      linarith
    have hsq_expand : (Real.sqrt (M₁ / m₂) - Real.sqrt (m₁ / M₂)) ^ 2 =
        M₁ / m₂ + m₁ / M₂ - 2 * Real.sqrt (M₁ * m₁ / (m₂ * M₂)) := by
      calc
        (Real.sqrt (M₁ / m₂) - Real.sqrt (m₁ / M₂)) ^ 2
            = (Real.sqrt (M₁ / m₂)) ^ 2 + (Real.sqrt (m₁ / M₂)) ^ 2 -
                2 * (Real.sqrt (M₁ / m₂) * Real.sqrt (m₁ / M₂)) := by ring
        _ = M₁ / m₂ + m₁ / M₂ - 2 * Real.sqrt (M₁ * m₁ / (m₂ * M₂)) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hratio]
    exact hdm_div.trans_eq hsq_expand.symm
  have hozeki : powerSum n u x * powerSum n v x - (powerSum n α x) ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2 := by
    let I := Finset.Icc 1 n
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_Icc.mpr hn
    set xmin : ℝ := I.inf' (Finset.nonempty_Icc.mpr hn) x
    set xmax : ℝ := I.sup' (Finset.nonempty_Icc.mpr hn) x
    have hxmin_pos : 0 < xmin := by
      rw [Finset.lt_inf'_iff]
      exact fun i hi ↦ hx i hi
    have hxmin_le : ∀ i ∈ I, xmin ≤ x i := fun i hi ↦ Finset.inf'_le x hi
    have hxmax_ge : ∀ i ∈ I, x i ≤ xmax := fun i hi ↦ Finset.le_sup' x hi
    have hxmin_le_xmax : xmin ≤ xmax := (hxmin_le i₀ hi₀).trans (hxmax_ge i₀ hi₀)
    let y : ℕ → ℝ := fun i ↦ x i / xmin
    have hy_ge1 : ∀ i ∈ I, 1 ≤ y i := fun i hi ↦ (one_le_div hxmin_pos).mpr (hxmin_le i hi)
    have hy_le : ∀ i ∈ I, y i ≤ xmax / xmin := fun i hi ↦
      div_le_div_of_nonneg_right (hxmax_ge i hi) hxmin_pos.le
    have h_m1_M1 : ∀ (r : ℝ), 0 ≤ r →
        (I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) = xmin ^ r ∧
          I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) = xmax ^ r) := by
      intro r hr
      constructor
      · refine le_antisymm ?_ ?_
        · obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn) x
          calc
            I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) ≤ x k ^ r := Finset.inf'_le _ hk
            _ = xmin ^ r := by change x k ^ r = I.inf' _ x ^ r; rw [hkx]
        · rw [Finset.le_inf'_iff]
          exact fun i hi ↦ Real.rpow_le_rpow hxmin_pos.le (hxmin_le i hi) hr
      · refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          exact fun i hi ↦ Real.rpow_le_rpow (hx i hi).le (hxmax_ge i hi) hr
        · obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn) x
          calc
            xmax ^ r = x k ^ r := by change I.sup' _ x ^ r = x k ^ r; rw [hkx]
            _ ≤ I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ r) :=
              Finset.le_sup' (fun i ↦ x i ^ r) hk
    have h_m1_M1_neg : ∀ (r : ℝ), 0 ≤ r →
        (I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (-r)) = xmax ^ (-r) ∧
          I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (-r)) = xmin ^ (-r)) := by
      intro r hr
      rcases hr.eq_or_lt with rfl | hr_pos
      · simp [xmin, xmax]
      · constructor
        · refine le_antisymm ?_ ?_
          · obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn) x
            calc
              I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (-r)) ≤ x k ^ (-r) :=
                Finset.inf'_le (fun i ↦ x i ^ (-r)) hk
              _ = xmax ^ (-r) := by change x k ^ (-r) = I.sup' _ x ^ (-r); rw [hkx]
          · rw [Finset.le_inf'_iff]
            exact fun i hi ↦ Real.rpow_le_rpow_of_nonpos (hx i hi) (hxmax_ge i hi)
              (neg_nonpos.mpr hr)
        · refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]
            exact fun i hi ↦ Real.rpow_le_rpow_of_nonpos hxmin_pos (hxmin_le i hi)
              (neg_nonpos.mpr hr)
          · obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn) x
            calc
              xmin ^ (-r) = x k ^ (-r) := by change I.inf' _ x ^ (-r) = x k ^ (-r); rw [hkx]
              _ ≤ I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (-r)) :=
                Finset.le_sup' (fun i ↦ x i ^ (-r)) hk
    have hscale : ∀ (r s : ℝ),
        (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (x i ^ r * x j ^ s - x j ^ r * x i ^ s) ^ 2 =
          (xmin ^ r * xmin ^ s) ^ 2 *
            ((1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, (y i ^ r * y j ^ s - y j ^ r * y i ^ s) ^ 2) := by
      intro r s
      have hinner : ∑ i ∈ I, ∑ j ∈ I, (x i ^ r * x j ^ s - x j ^ r * x i ^ s) ^ 2 =
          (xmin ^ r * xmin ^ s) ^ 2 *
            ∑ i ∈ I, ∑ j ∈ I, (y i ^ r * y j ^ s - y j ^ r * y i ^ s) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hxi : x i = xmin * y i := (mul_div_cancel₀ (x i) hxmin_pos.ne').symm
        have hxj : x j = xmin * y j := (mul_div_cancel₀ (x j) hxmin_pos.ne').symm
        rw [hxi, hxj, Real.mul_rpow hxmin_pos.le (zero_le_one.trans (hy_ge1 i hi)),
          Real.mul_rpow hxmin_pos.le (zero_le_one.trans (hy_ge1 j hj)),
          Real.mul_rpow hxmin_pos.le (zero_le_one.trans (hy_ge1 j hj)),
          Real.mul_rpow hxmin_pos.le (zero_le_one.trans (hy_ge1 i hi))]
        ring
      rw [hinner]
      ring
    rw [hSu_eq, hSv_eq, hSa_eq, lagrange_sum_sq_sub a b]
    change (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
        (x i ^ (u / 2) * x j ^ (v / 2) - x j ^ (u / 2) * x i ^ (v / 2)) ^ 2 ≤
      ((n : ℝ) ^ 2 / 4) * (M₁ * M₂ - m₁ * m₂) ^ 2
    rw [hscale (u / 2) (v / 2)]
    set K := (xmin ^ (u / 2) * xmin ^ (v / 2)) ^ 2
    have hK_nn : 0 ≤ K := sq_nonneg _
    have hxn1 : xmin ^ (u / 2) ≠ 0 := (Real.rpow_pos_of_pos hxmin_pos _).ne'
    have hxn2 : xmin ^ (v / 2) ≠ 0 := (Real.rpow_pos_of_pos hxmin_pos _).ne'
    have hxmax_pos : 0 < xmax := hxmin_pos.trans_le hxmin_le_xmax
    have hM_eq : M₁ = I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2)) ∧
        m₁ = I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (u / 2)) ∧
        M₂ = I.sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2)) ∧
        m₂ = I.inf' (Finset.nonempty_Icc.mpr hn) (fun i ↦ x i ^ (v / 2)) := ⟨rfl, rfl, rfl, rfl⟩
    rcases le_total 0 (u / 2) with hu0 | hu0 <;> rcases le_total 0 (v / 2) with hv0 | hv0
    · obtain ⟨hm1, hM1⟩ := h_m1_M1 (u / 2) hu0
      obtain ⟨hm2, hM2⟩ := h_m1_M1 (v / 2) hv0
      have hmul := mul_le_mul_of_nonneg_left (ozeki_nonneg_nonneg hu0 hv0 hy_ge1 hy_le) hK_nn
      have hM_prod : xmin ^ (u / 2) * xmin ^ (v / 2) * ((xmax / xmin) ^ (u / 2 + v / 2) - 1) =
          M₁ * M₂ - m₁ * m₂ := by
        rw [hM_eq.1, hM_eq.2.1, hM_eq.2.2.1, hM_eq.2.2.2, hm1, hM1, hm2, hM2,
          Real.div_rpow hxmax_pos.le hxmin_pos.le, Real.rpow_add hxmin_pos, Real.rpow_add hxmax_pos]
        field_simp [hxn1, hxn2]
      refine hmul.trans_eq ?_
      rw [← hM_prod]; dsimp [K]; ring
    · obtain ⟨hm1, hM1⟩ := h_m1_M1 (u / 2) hu0
      have hv_pos : 0 ≤ -(v / 2) := neg_nonneg.mpr hv0
      obtain ⟨hm2, hM2⟩ := h_m1_M1_neg (-(v / 2)) hv_pos
      simp only [neg_neg] at hm2 hM2
      have hcore := ozeki_nonneg_nonpos hu0 hv_pos hy_ge1 hy_le
      simp only [neg_neg] at hcore
      have hmul := mul_le_mul_of_nonneg_left hcore hK_nn
      have hM_prod : xmin ^ (u / 2) * xmin ^ (v / 2) *
          ((xmax / xmin) ^ (u / 2) - (xmax / xmin) ^ (v / 2)) = M₁ * M₂ - m₁ * m₂ := by
        rw [hM_eq.1, hM_eq.2.1, hM_eq.2.2.1, hM_eq.2.2.2, hm1, hM1, hm2, hM2,
          Real.div_rpow hxmax_pos.le hxmin_pos.le, Real.div_rpow hxmax_pos.le hxmin_pos.le]
        field_simp [hxn1, hxn2]
      refine hmul.trans_eq ?_
      rw [← hM_prod]; dsimp [K]; ring
    · have hu_pos : 0 ≤ -(u / 2) := neg_nonneg.mpr hu0
      obtain ⟨hm1, hM1⟩ := h_m1_M1_neg (-(u / 2)) hu_pos
      obtain ⟨hm2, hM2⟩ := h_m1_M1 (v / 2) hv0
      simp only [neg_neg] at hm1 hM1
      have hswap : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
          (y i ^ (u / 2) * y j ^ (v / 2) - y j ^ (u / 2) * y i ^ (v / 2)) ^ 2 =
          (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
            (y i ^ (v / 2) * y j ^ (u / 2) - y j ^ (v / 2) * y i ^ (u / 2)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_sq_comm, mul_comm (y j ^ (u / 2)) (y i ^ (v / 2)),
          mul_comm (y i ^ (u / 2)) (y j ^ (v / 2))]
      have hcore := ozeki_nonneg_nonpos hv0 hu_pos hy_ge1 hy_le
      simp only [neg_neg] at hcore
      have hmul := mul_le_mul_of_nonneg_left (hswap.le.trans hcore) hK_nn
      have hM_prod : xmin ^ (u / 2) * xmin ^ (v / 2) *
          ((xmax / xmin) ^ (v / 2) - (xmax / xmin) ^ (u / 2)) = M₁ * M₂ - m₁ * m₂ := by
        rw [hM_eq.1, hM_eq.2.1, hM_eq.2.2.1, hM_eq.2.2.2, hm1, hM1, hm2, hM2,
          Real.div_rpow hxmax_pos.le hxmin_pos.le, Real.div_rpow hxmax_pos.le hxmin_pos.le]
        field_simp [hxn1, hxn2]
      refine hmul.trans_eq ?_
      rw [← hM_prod]; dsimp [K]; ring
    · have hu_pos : 0 ≤ -(u / 2) := neg_nonneg.mpr hu0
      have hv_pos : 0 ≤ -(v / 2) := neg_nonneg.mpr hv0
      obtain ⟨hm1, hM1⟩ := h_m1_M1_neg (-(u / 2)) hu_pos
      obtain ⟨hm2, hM2⟩ := h_m1_M1_neg (-(v / 2)) hv_pos
      simp only [neg_neg] at hm1 hM1 hm2 hM2
      have hsum_le : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
          (y i ^ (u / 2) * y j ^ (v / 2) - y j ^ (u / 2) * y i ^ (v / 2)) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I,
            (y i ^ (u / 2 + v / 2) - y j ^ (u / 2 + v / 2)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        have hyi : 0 < y i := zero_lt_one.trans_le (hy_ge1 i hi)
        have hyj : 0 < y j := zero_lt_one.trans_le (hy_ge1 j hj)
        have h1 : y i ^ (u / 2 + v / 2) ≠ 0 := (Real.rpow_pos_of_pos hyi _).ne'
        have h2 : y j ^ (u / 2 + v / 2) ≠ 0 := (Real.rpow_pos_of_pos hyj _).ne'
        have a1 : y i ^ (u / 2) ≠ 0 := (Real.rpow_pos_of_pos hyi _).ne'
        have a2 : y j ^ (u / 2) ≠ 0 := (Real.rpow_pos_of_pos hyj _).ne'
        have a3 : y i ^ (v / 2) ≠ 0 := (Real.rpow_pos_of_pos hyi _).ne'
        have a4 : y j ^ (v / 2) ≠ 0 := (Real.rpow_pos_of_pos hyj _).ne'
        have hsgn := mul_le_mul_of_nonneg_right
          (rpow_det_sq_same_sign hu_pos hv_pos (hy_ge1 i hi) (hy_ge1 j hj))
          (sq_nonneg (y i ^ (u / 2 + v / 2) * y j ^ (u / 2 + v / 2)))
        have hl : (y i ^ (-(u / 2)) * y j ^ (-(v / 2)) - y i ^ (-(v / 2)) * y j ^ (-(u / 2))) ^ 2 *
            (y i ^ (u / 2 + v / 2) * y j ^ (u / 2 + v / 2)) ^ 2 =
            (y i ^ (u / 2) * y j ^ (v / 2) - y j ^ (u / 2) * y i ^ (v / 2)) ^ 2 := by
          rw [Real.rpow_neg hyi.le (u / 2), Real.rpow_neg hyj.le (v / 2),
            Real.rpow_neg hyi.le (v / 2), Real.rpow_neg hyj.le (u / 2),
            Real.rpow_add hyi, Real.rpow_add hyj]
          field_simp [a1, a2, a3, a4]; ring
        have hr : (y i ^ (-(u / 2) + -(v / 2)) - y j ^ (-(u / 2) + -(v / 2))) ^ 2 *
            (y i ^ (u / 2 + v / 2) * y j ^ (u / 2 + v / 2)) ^ 2 =
            (y i ^ (u / 2 + v / 2) - y j ^ (u / 2 + v / 2)) ^ 2 := by
          rw [show -(u / 2) + -(v / 2) = -(u / 2 + v / 2) by ring,
            Real.rpow_neg hyi.le, Real.rpow_neg hyj.le]
          field_simp [h1, h2]; rw [sub_sq_comm]
        linarith [hsgn, hl, hr]
      have hz_bd : ∀ i ∈ I, (xmax / xmin) ^ (u / 2 + v / 2) ≤ y i ^ (u / 2 + v / 2) ∧
          y i ^ (u / 2 + v / 2) ≤ 1 := fun i hi ↦
        ⟨Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hy_ge1 i hi)) (hy_le i hi)
          (add_nonpos hu0 hv0), by
            rw [show u / 2 + v / 2 = -(-(u / 2 + v / 2)) by ring,
              Real.rpow_neg (zero_le_one.trans (hy_ge1 i hi))]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hy_ge1 i hi) (by linarith))⟩
      have hvar := sum_sq_diff_le_popoviciu (fun i ↦ y i ^ (u / 2 + v / 2))
        ((xmax / xmin) ^ (u / 2 + v / 2)) 1 hz_bd
      have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hvar) hK_nn
      have hM_prod : xmin ^ (u / 2) * xmin ^ (v / 2) * (1 - (xmax / xmin) ^ (u / 2 + v / 2)) =
          M₁ * M₂ - m₁ * m₂ := by
        rw [hM_eq.1, hM_eq.2.1, hM_eq.2.2.1, hM_eq.2.2.2, hm1, hM1, hm2, hM2,
          Real.div_rpow hxmax_pos.le hxmin_pos.le, Real.rpow_add hxmin_pos, Real.rpow_add hxmax_pos]
        field_simp [hxn1, hxn2]
      refine hmul.trans_eq ?_
      rw [← hM_prod]; dsimp [K]; ring
  exact ⟨⟨hcs_ratio, hps⟩, hsm, hozeki, hdm⟩

end Papers.arxiv_2609_33573
