module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import Papers.arxiv_2606_20043.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Papers.arxiv_2606_20043.Estimates
import Papers.arxiv_2606_20043.LogRangeLem3
import Papers.arxiv_2606_20043.Tools

/-!
# Symmetric-Difference Upper Bound in the Logarithmic Range (Lemma 4.2 and Theorem 1.2)

Formalization of Lemma 4.2 (`\ref{lem4}`, `wqf1.tex:552-560, 803-980`) and the logarithmic-range
case (`100 k ln k ≤ n < 60 k^(3/2)`) of Theorem 1.2 (`\ref{M1}`, `wqf1.tex:562-566`) of
L. Feng, Z. Huang, Q. Wang, and Y. Wu, *Improved bound on symmetric differences of intersecting
families* (`arXiv:2606.20043`).

## Main declarations

- `lemma_lem4`: strict symmetric-difference bound `|𝒮𝒟(ℱ)| < ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)` whenever
  `1 ≤ γ(∇^(2k-1) ℱ) ≤ C(n - ⌊n / (30k)⌋, n - 2k)`.
- `theorem_M1_log`: main theorem in the logarithmic range `100 k ln k ≤ n < 60 k^(3/2)` for
  non-star intersecting `k`-uniform families (`k ≥ 50`).
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Elementary Numerical, Product, and Binomial Ratio Helpers -/

/-- For `k ≥ 50`, `3 < log k`. -/
private lemma log_k_gt_three' {k : ℕ} (hk : 50 ≤ k) : (3 : ℝ) < Real.log (k : ℝ) := by
  have hk50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog50 : (3 : ℝ) < Real.log (50 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 50 by norm_num]
  exact hlog50.trans_le (Real.log_le_log (by norm_num) hk50)

/-- In the logarithmic range, `C = n / k > 300`. -/
private lemma C_gt_300' {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ)) :
    (300 : ℝ) < (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog := log_k_gt_three' hk
  rw [lt_div_iff₀ hk_pos]
  nlinarith

/-- Finite product distributes over real powers for nonnegative factors. -/
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    rw [Real.mul_rpow hfa hprod_nn, ih hfs]

/-- Bernoulli inequality for real exponent `δ ≥ 1`: `1 - δ u ≤ (1 - u)^δ` for `0 ≤ u < 1`. -/
private lemma one_sub_mul_le_rpow {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ : 1 ≤ δ) :
    1 - δ * u ≤ (1 - u) ^ δ := by
  by_cases hu : u = 0
  · subst hu; simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
  let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ δ - (1 - δ * t)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt φ ((-1) * δ * (1 - t) ^ (δ - 1) - (-δ)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ δ) ((-1) * δ * (1 - t) ^ (δ - 1)) t := by
      simpa [mul_assoc] using h1.rpow_const (p := δ) (Or.inl h1t.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - δ * x) (-δ) t := by
      simpa using ((hasDerivAt_id t).const_mul δ).const_sub (1 : ℝ)
    exact h2.sub h3
  have hcont : ContinuousOn φ (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
      intro t ht
      exact Or.inl (by linarith [ht.2])
    · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) u)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) u), 0 ≤ deriv φ t := by
    rw [interior_Icc]
    intro t ht
    rw [(hderiv t ht).deriv]
    have h1t_pos : 0 ≤ 1 - t := by linarith [ht.2]
    have h1t_le1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hrpow : (1 - t) ^ (δ - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow h1t_pos h1t_le1 (by linarith : 0 ≤ δ - 1)
    nlinarith
  have hmono : MonotoneOn φ (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff hnonneg
  have h0u := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hφ0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at h0u
  linarith

/-- Telescoping product `∏_{i=a}^b (i - 1) / i = (a - 1) / b` for `1 ≤ a ≤ b`. -/
private lemma prod_Icc_pred_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ i ∈ Finset.Icc a b, ((i - 1 : ℕ) : ℝ) / (i : ℝ) = ((a - 1 : ℕ) : ℝ) / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hnot : m + 1 ∉ Finset.Icc a m := by simp
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hm_pos : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm1_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    simp only [Nat.add_sub_cancel]
    field_simp

/-- Step-wise upper bound on `C(N, a) / C(N, b)` for `a ≤ b ≤ N`. -/
private lemma choose_div_choose_le_pow {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ s, a ≤ s → s < b → ((s + 1 : ℕ) : ℝ) / ((N - s : ℕ) : ℝ) ≤ q) :
    (N.choose a : ℝ) / (N.choose b : ℝ) ≤ q ^ (b - a) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hpos : (0 : ℝ) < (N.choose a : ℝ) := by exact_mod_cast Nat.choose_pos hbN
    simp [div_self hpos.ne']
  | succ m hm ih =>
    have hmN : m ≤ N := by omega
    have hih := ih hmN (fun s hs1 hs2 ↦ hstep s hs1 (by omega))
    have hpos_m : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    have hpos_m1 : (0 : ℝ) < (N.choose (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hbN
    have hrel_nat : (m + 1) * N.choose (m + 1) = (N - m) * N.choose m := by
      have := Nat.choose_succ_right_eq N m
      linarith
    have hrel : ((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) =
        ((N - m : ℕ) : ℝ) * (N.choose m : ℝ) := by exact_mod_cast hrel_nat
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
    have hratio : (N.choose m : ℝ) / (N.choose (m + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) := by
      rw [div_eq_div_iff hpos_m1.ne' hNm_pos.ne']
      linarith
    have hsplit : (N.choose a : ℝ) / (N.choose (m + 1) : ℝ) =
        ((N.choose a : ℝ) / (N.choose m : ℝ)) * ((N.choose m : ℝ) / (N.choose (m + 1) : ℝ)) := by
      field_simp
    have hsub : m + 1 - a = (m - a) + 1 := by omega
    rw [hsplit, hsub, pow_succ, hratio]
    exact mul_le_mul hih (hstep m hm (by omega))
      (div_nonneg (Nat.cast_nonneg _) hNm_pos.le) (pow_nonneg hq _)

/-- Ratio of `Ring.choose x b` to `Ring.choose x (a - 1)` as a product over `Icc a b`. -/
private lemma ring_choose_div_ring_choose_eq_prod {x : ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hx : ((a - 1 : ℕ) : ℝ) < x) :
    Ring.choose x b / Ring.choose x (a - 1) =
      (∏ i ∈ Finset.Icc a b, (x - (i : ℝ) + 1)) / (∏ i ∈ Finset.Icc a b, (i : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hpos : 0 < Ring.choose x (a - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le (a - 1)) with h0 | hpos'
      · rw [← h0, Ring.choose_zero_right]; norm_num
      · exact Ring.choose_real_pos_of_sub_one_lt hpos' (by
          have : ((a - 1 - 1 : ℕ) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          linarith)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hrec := Ring.choose_real_sub_one_add_one x (a - 1)
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1] at hrec
    have ha1R : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast ha1
    rw [ha1R] at hrec
    simp only [Finset.Icc_self, Finset.prod_singleton]
    rw [div_eq_div_iff hpos.ne' ha_pos.ne']
    have hsub : x - ((a - 1 : ℕ) : ℝ) = x - (a : ℝ) + 1 := by linarith
    rw [hsub] at hrec
    linarith
  | succ m hm ih =>
    have hnot : m + 1 ∉ Finset.Icc a m := by simp
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
    have hrec := Ring.choose_real_sub_one_add_one x m
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hstep : Ring.choose x (m + 1) = ((x - (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) * Ring.choose x m := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hm1_pos.ne']
      push_cast at hrec ⊢
      linarith
    have hden_ne : (∏ i ∈ Finset.Icc a m, (i : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      exact_mod_cast (show i ≠ 0 by omega)
    rw [hstep, mul_div_assoc, ih]
    have hxm : x - ((m + 1 : ℕ) : ℝ) + 1 = x - (m : ℝ) := by push_cast; ring
    rw [hxm]
    field_simp

/-- Common parameter inequalities in the logarithmic regime `100 k ln k ≤ n`, `k ≥ 50`. -/
private lemma log_range_params {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ)) :
    let C : ℝ := (n : ℝ) / (k : ℝ)
    (300 : ℝ) < C ∧ 0 < C ∧ C * (k : ℝ) = (n : ℝ) ∧ 300 * k < n ∧
      10 ≤ Nat.floor ((n : ℝ) / (30 * (k : ℝ))) := by
  intro C
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_gt : (300 : ℝ) < C := C_gt_300' hk hn_lo
  have hC_pos : 0 < C := by linarith
  have hCk : C * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  have hn_gt : 300 * k < n := by
    have : 300 * (k : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hr_ge : 10 ≤ Nat.floor ((n : ℝ) / (30 * (k : ℝ))) := by
    rw [Nat.le_floor_iff (by positivity)]
    have hdiv : (n : ℝ) / (30 * (k : ℝ)) = C / 30 := by dsimp [C]; ring
    linarith
  exact ⟨hC_gt, hC_pos, hCk, hn_gt, hr_ge⟩

/-- Real-binomial ratio bound via integer-index product reindexing:
`Ring.choose (n - h) (n - 2k + j) / Ring.choose (n - h) (2k - 2) ≤ (3 / C)^(h + j - 2)`
for `r ≤ h ≤ k + 1` and `0 ≤ j ≤ k - 1`. -/
private lemma ring_choose_ratio_bound {n k j : ℕ} {h : ℝ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    (hh_lo : (Nat.floor ((n : ℝ) / (30 * (k : ℝ))) : ℝ) ≤ h)
    (hh_hi : h ≤ (k : ℝ) + 1) (hj : j ≤ k - 1) :
    Ring.choose ((n : ℝ) - h) (n - 2 * k + j) / Ring.choose ((n : ℝ) - h) (2 * k - 2) ≤
      (3 / ((n : ℝ) / (k : ℝ))) ^ (h + (j : ℝ) - 2) := by
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set x : ℝ := (n : ℝ) - h
  set a : ℕ := 2 * k - 1
  set b : ℕ := n - 2 * k + j
  set δ : ℝ := h + (j : ℝ) - 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hC_gt, hC_pos, hCk, hn_gt, hr_ge⟩ := log_range_params hk hn_lo
  have hh_ge10 : (10 : ℝ) ≤ h := by
    have : (10 : ℝ) ≤ (Nat.floor ((n : ℝ) / (30 * (k : ℝ))) : ℝ) := by exact_mod_cast hr_ge
    linarith
  have hδ_ge1 : 1 ≤ δ := by
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    dsimp [δ]; linarith
  have hδ_le : δ ≤ (2 * k - 2 : ℕ) := by
    have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
      have : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_sub (by omega)] at this
      simpa using this
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [δ]; linarith
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have ha_sub : a - 1 = 2 * k - 2 := by dsimp [a]; omega
  have hx_gt : ((a - 1 : ℕ) : ℝ) < x := by
    rw [ha_sub, Nat.cast_sub (by omega)]
    push_cast
    have hn_r : 300 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
    dsimp [x]; linarith
  rw [← ha_sub, ring_choose_div_ring_choose_eq_prod ha1 hab hx_gt]
  have hnum_eq : ∏ i ∈ Finset.Icc a b, (x - (i : ℝ) + 1) =
      ∏ i ∈ Finset.Icc a b, ((i : ℝ) - δ) := by
    refine Finset.prod_bij (fun i _ ↦ a + b - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro i hi
      refine ⟨a + b - i, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_Icc] at hi; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hab_sum : a + b = n + j - 1 := by dsimp [a, b]; omega
      have hcast : ((a + b - i : ℕ) : ℝ) = (n : ℝ) + (j : ℝ) - 1 - (i : ℝ) := by
        rw [hab_sum, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hcast]; dsimp [x, δ]; ring
  rw [hnum_eq, ← Finset.prod_div_distrib]
  have hterm_le : ∀ i ∈ Finset.Icc a b,
      ((i : ℝ) - δ) / (i : ℝ) ≤ (((i - 1 : ℕ) : ℝ) / (i : ℝ)) ^ δ := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hi_gt1 : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (show 1 < i by dsimp [a] at hi; omega)
    have h1 : ((i : ℝ) - δ) / (i : ℝ) = 1 - δ * (1 / (i : ℝ)) := by field_simp
    have h2 : ((i - 1 : ℕ) : ℝ) / (i : ℝ) = 1 - 1 / (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp
    rw [h1, h2]
    exact one_sub_mul_le_rpow (by positivity) (by rw [div_lt_one hi_pos]; exact hi_gt1) hδ_ge1
  have hterm_nn : ∀ i ∈ Finset.Icc a b, 0 ≤ ((i : ℝ) - δ) / (i : ℝ) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hi_ge : ((2 * k - 2 : ℕ) : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast (show 2 * k - 2 ≤ i by dsimp [a] at hi; omega)
    exact div_nonneg (by linarith) hi_pos.le
  have hprod_le : ∏ i ∈ Finset.Icc a b, ((i : ℝ) - δ) / (i : ℝ) ≤
      ∏ i ∈ Finset.Icc a b, (((i - 1 : ℕ) : ℝ) / (i : ℝ)) ^ δ :=
    Finset.prod_le_prod₀ hterm_nn hterm_le
  have htel : ∏ i ∈ Finset.Icc a b, (((i - 1 : ℕ) : ℝ) / (i : ℝ)) ^ δ =
      (((a - 1 : ℕ) : ℝ) / (b : ℝ)) ^ δ := by
    rw [← finset_prod_rpow (Finset.Icc a b) _ (fun i _ ↦ by positivity) δ,
      prod_Icc_pred_div ha1 hab]
  have hbase_le : ((a - 1 : ℕ) : ℝ) / (b : ℝ) ≤ 3 / C := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by dsimp [b]; omega)
    rw [div_le_div_iff₀ hb_pos hC_pos]
    have ha_le : ((a - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      rw [ha_sub, Nat.cast_sub (by omega)]; push_cast; linarith
    have hb_ge : (n : ℝ) - 2 * (k : ℝ) ≤ (b : ℝ) := by
      dsimp [b]; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep1 : ((a - 1 : ℕ) : ℝ) * C ≤ 2 * (k : ℝ) * C :=
      mul_le_mul_of_nonneg_right ha_le hC_pos.le
    have hstep2 : 2 * (k : ℝ) * C ≤ 3 * ((n : ℝ) - 2 * (k : ℝ)) := by nlinarith
    linarith
  calc
    ∏ i ∈ Finset.Icc a b, ((i : ℝ) - δ) / (i : ℝ)
      ≤ (((a - 1 : ℕ) : ℝ) / (b : ℝ)) ^ δ := hprod_le.trans_eq htel
    _ ≤ (3 / C) ^ δ := Real.rpow_le_rpow (by positivity) hbase_le (by linarith)

/-- Upper bound on `C(n - 1, 2k - 2j - 1) / Ring.choose (n - h) (2k - 2)` by
`exp(4h / C) * (3 / C)^(2j - 1)` for `r ≤ h ≤ k + 1` and `1 ≤ j ≤ k - 1`. -/
private lemma choose_div_ring_choose_bound {n k j : ℕ} {h : ℝ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    (hh_lo : (Nat.floor ((n : ℝ) / (30 * (k : ℝ))) : ℝ) ≤ h)
    (hh_hi : h ≤ (k : ℝ) + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    ((n - 1).choose (2 * k - 2 * j - 1) : ℝ) / Ring.choose ((n : ℝ) - h) (2 * k - 2) ≤
      Real.exp (4 * h / ((n : ℝ) / (k : ℝ))) * (3 / ((n : ℝ) / (k : ℝ))) ^ (2 * j - 1) := by
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set x : ℝ := (n : ℝ) - h
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hC_gt, hC_pos, hCk, hn_gt, hr_ge⟩ := log_range_params hk hn_lo
  have hh_ge10 : (10 : ℝ) ≤ h := by
    have : (10 : ℝ) ≤ (Nat.floor ((n : ℝ) / (30 * (k : ℝ))) : ℝ) := by exact_mod_cast hr_ge
    linarith
  have hCh_pos : (0 : ℝ) < ((n - 1).choose (2 * k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hsplit : ((n - 1).choose (2 * k - 2 * j - 1) : ℝ) / Ring.choose x (2 * k - 2) =
      (((n - 1).choose (2 * k - 2) : ℝ) / Ring.choose x (2 * k - 2)) *
        (((n - 1).choose (2 * k - 2 * j - 1) : ℝ) / ((n - 1).choose (2 * k - 2) : ℝ)) := by
    field_simp
  rw [hsplit]
  -- Factor 1: C(n - 1, 2k - 2) / Ring.choose x (2k - 2) ≤ exp(4h / C)
  have hfac1 : ((n - 1).choose (2 * k - 2) : ℝ) / Ring.choose x (2 * k - 2) ≤
      Real.exp (4 * h / C) := by
    have hfac_pos : (0 : ℝ) < ((2 * k - 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * k - 2)
    have hnum_eq : ((n - 1).choose (2 * k - 2) : ℝ) =
        Ring.choose ((n - 1 : ℕ) : ℝ) (2 * k - 2) := (Ring.choose_natCast (n - 1) (2 * k - 2)).symm
    rw [hnum_eq, Ring.choose_real_eq_prod, Ring.choose_real_eq_prod,
      div_div_div_cancel_right₀ hfac_pos.ne', ← Finset.prod_div_distrib]
    have hC3k_pos : 0 < (C - 3) * (k : ℝ) := by nlinarith
    have hterm : ∀ s ∈ range (2 * k - 2),
        (((n - 1 : ℕ) : ℝ) - (s : ℝ)) / (x - (s : ℝ)) ≤
          Real.exp (h / ((C - 3) * (k : ℝ))) := by
      intro s hs
      have hs_lt : s < 2 * k - 2 := mem_range.mp hs
      have hs_le : (s : ℝ) ≤ 2 * (k : ℝ) - 2 := by
        have : (s : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by exact_mod_cast hs_lt.le
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      have hxs_ge : (C - 3) * (k : ℝ) ≤ x - (s : ℝ) := by dsimp [x]; nlinarith
      have hxs_pos : 0 < x - (s : ℝ) := lt_of_lt_of_le hC3k_pos hxs_ge
      have hrew : (((n - 1 : ℕ) : ℝ) - (s : ℝ)) / (x - (s : ℝ)) =
          1 + (h - 1) / (x - (s : ℝ)) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        have hxs_ne : x - (s : ℝ) ≠ 0 := hxs_pos.ne'
        rw [one_add_div hxs_ne]
        congr 1; dsimp [x]; ring
      rw [hrew]
      have hfrac : (h - 1) / (x - (s : ℝ)) ≤ h / ((C - 3) * (k : ℝ)) := by
        calc
          (h - 1) / (x - (s : ℝ)) ≤ h / (x - (s : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hxs_pos.le
          _ ≤ h / ((C - 3) * (k : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) hC3k_pos hxs_ge
      have hadd1 : 1 + (h - 1) / (x - (s : ℝ)) ≤ Real.exp ((h - 1) / (x - (s : ℝ))) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      exact hadd1.trans (Real.exp_le_exp.mpr hfrac)
    have hnn : ∀ s ∈ range (2 * k - 2), 0 ≤ (((n - 1 : ℕ) : ℝ) - (s : ℝ)) / (x - (s : ℝ)) := by
      intro s hs
      have hs_lt : s < 2 * k - 2 := mem_range.mp hs
      have hs_le : (s : ℝ) ≤ 2 * (k : ℝ) - 2 := by
        have : (s : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by exact_mod_cast hs_lt.le
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      have hxs_pos : 0 < x - (s : ℝ) := by dsimp [x]; nlinarith
      have hns_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) - (s : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
      exact div_nonneg hns_nn hxs_pos.le
    calc
      ∏ s ∈ range (2 * k - 2), (((n - 1 : ℕ) : ℝ) - (s : ℝ)) / (x - (s : ℝ))
        ≤ ∏ _s ∈ range (2 * k - 2), Real.exp (h / ((C - 3) * (k : ℝ))) :=
          Finset.prod_le_prod₀ hnn hterm
      _ = (Real.exp (h / ((C - 3) * (k : ℝ)))) ^ (2 * k - 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ = Real.exp (((2 * k - 2 : ℕ) : ℝ) * (h / ((C - 3) * (k : ℝ)))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (4 * h / C) := by
          apply Real.exp_le_exp.mpr
          have h2k : ((2 * k - 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; linarith
          have h1 : ((2 * k - 2 : ℕ) : ℝ) * (h / ((C - 3) * (k : ℝ))) ≤
              (2 * (k : ℝ)) * (h / ((C - 3) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right h2k (by positivity)
          have h2 : (2 * (k : ℝ)) * (h / ((C - 3) * (k : ℝ))) = 2 * h / (C - 3) := by
            field_simp
          have h3 : 2 * h / (C - 3) ≤ 4 * h / C := by
            rw [div_le_div_iff₀ (by linarith) hC_pos]
            nlinarith
          linarith
  -- Factor 2: C(n - 1, 2k - 2j - 1) / C(n - 1, 2k - 2) ≤ (3 / C)^(2j - 1)
  have hfac2 : ((n - 1).choose (2 * k - 2 * j - 1) : ℝ) / ((n - 1).choose (2 * k - 2) : ℝ) ≤
      (3 / C) ^ (2 * j - 1) := by
    have hdiff : (2 * k - 2) - (2 * k - 2 * j - 1) = 2 * j - 1 := by omega
    rw [← hdiff]
    refine choose_div_choose_le_pow (by omega) (by omega) (by positivity) fun s hs1 hs2 ↦ ?_
    have hden_pos : (0 : ℝ) < ((n - 1 - s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 - s by omega)
    rw [div_le_div_iff₀ hden_pos hC_pos]
    have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show s + 1 ≤ 2 * k by omega)
    have hns_ge : (n : ℝ) - 2 * (k : ℝ) ≤ ((n - 1 - s : ℕ) : ℝ) := by
      have hR : ((n - 2 * k : ℕ) : ℝ) ≤ ((n - 1 - s : ℕ) : ℝ) := by
        exact_mod_cast (show n - 2 * k ≤ n - 1 - s by omega)
      rw [Nat.cast_sub (by omega)] at hR
      push_cast at hR; exact hR
    nlinarith
  exact mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le

/-- Symmetric difference identity: `#(F₁ ∆ F₂) + 2 * #(F₁ ∩ F₂) = #F₁ + #F₂`. -/
private lemma card_symmDiff_add_two_mul_inter' {α : Type*} [DecidableEq α] (F₁ F₂ : Finset α) :
    #(symmDiff F₁ F₂) + 2 * #(F₁ ∩ F₂) = #F₁ + #F₂ := by
  have h1 : #(F₁ \ F₂) + #(F₁ ∩ F₂) = #F₁ := Finset.card_sdiff_add_card_inter F₁ F₂
  have h2 : #(F₂ \ F₁) + #(F₂ ∩ F₁) = #F₂ := Finset.card_sdiff_add_card_inter F₂ F₁
  have h3 : #(symmDiff F₁ F₂) = #(F₁ \ F₂) + #(F₂ \ F₁) := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm] at h2
  omega

/-- If `F₁, F₂` have size `k` and `#(F₁ ∆ F₂) = 2k - 2`, there is a unique `z ∈ F₁ ∩ F₂`, and
`F₁ ⊆ insert z (F₁ ∆ F₂)` with `z ∉ F₁ ∆ F₂`. -/
private lemma exists_insert_mem_of_card_symmDiff_top' {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {F₁ F₂ : Finset α} (h1 : #F₁ = k) (h2 : #F₂ = k)
    (hD : #(symmDiff F₁ F₂) = 2 * k - 2) :
    ∃ z ∈ F₁ ∩ F₂, z ∉ symmDiff F₁ F₂ ∧ F₁ ⊆ insert z (symmDiff F₁ F₂) := by
  have hcard := card_symmDiff_add_two_mul_inter' F₁ F₂
  have hinter : #(F₁ ∩ F₂) = 1 := by omega
  rcases Finset.card_eq_one.mp hinter with ⟨z, hz⟩
  refine ⟨z, by rw [hz]; exact mem_singleton_self z, ?_, ?_⟩
  · intro hmem
    have hz12 : z ∈ F₁ ∧ z ∈ F₂ := mem_inter.mp (by rw [hz]; exact mem_singleton_self z)
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
  · intro y hy
    by_cases hy2 : y ∈ F₂
    · have hyz : y ∈ F₁ ∩ F₂ := mem_inter.mpr ⟨hy, hy2⟩
      rw [hz, mem_singleton] at hyz
      rw [hyz]
      exact mem_insert_self z _
    · exact mem_insert_of_mem (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hy2⟩))

/-! ### Lemma 4.2 (`\ref{lem4}`, `wqf1.tex:552-560, 803-980`) -/

/-- Strict symmetric-difference upper bound under small positive shade diversity: for `k ≥ 50`
and `100 k ln k ≤ n`, if `1 ≤ γ(∇^(2k-1) ℱ) ≤ C(n - ⌊n / (30k)⌋, n - 2k)` then
`|𝒮𝒟(ℱ)| < ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)`. -/
theorem lemma_lem4 {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity)
    (hdiv2 : (shade (2 * k - 1) ℱ).diversity ≤
      (n - Nat.floor ((n : ℝ) / (30 * (k : ℝ)))).choose (n - 2 * k)) :
    #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  classical
  set C : ℝ := (n : ℝ) / (k : ℝ)
  set r : ℕ := Nat.floor ((n : ℝ) / (30 * (k : ℝ)))
  set ℱ' : Finset (Finset (Fin n)) := shade (2 * k - 1) ℱ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_lo : 100 * Real.log k ≤ C := by rw [le_div_iff₀ hk_pos]; linarith
  obtain ⟨hC_gt, hC_pos, hCk, hn_gt, hr_ge10⟩ := log_range_params hk hn_lo
  have hr_eq : r = Nat.floor (C / 30) := by dsimp [r, C]; congr 1; ring
  -- Pick x₀ achieving diversity of ℱ'
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases Finset.exists_card_filter_notMem_eq_diversity ℱ' with ⟨x₀, hx₀_div⟩
  have hcard_avoid : #(avoidElem ℱ' x₀) = ℱ'.diversity := by
    rw [avoidElem_def]; exact hx₀_div
  -- Lower bound on diversity of ℱ'
  have hdivℱ_pos : 1 ≤ ℱ.diversity := by
    have hne : ℱ'.diversity ≠ 0 := by omega
    have hneℱ : ℱ.diversity ≠ 0 := by
      intro h0
      exact hne ((diversity_shade_eq_zero_iff (by omega)
        (by rw [Fintype.card_fin]; omega) hℱ).mpr h0)
    omega
  have hdiv_low : (n - k - 1).choose (n - 2 * k) ≤ #(avoidElem ℱ' x₀) := by
    have h1 := diversity_shade_ge_of_diversity_pos (q := 2 * k - 1) (by omega) hℱ hdivℱ_pos
    rw [Fintype.card_fin] at h1
    have hsym : (n - k - 1).choose (n - 2 * k) = (n - k - 1).choose (2 * k - 1 - k) := by
      rw [← Nat.choose_symm (show 2 * k - 1 - k ≤ n - k - 1 by omega)]
      congr 1; omega
    rw [hsym, hcard_avoid]
    exact h1
  -- Parameterize |ℱ'(overline{x₀})| = Ring.choose x (n - 2k) with n - k - 1 ≤ x ≤ n - r
  rcases Ring.exists_choose_real_eq (r := n - 2 * k) (by omega)
    (Nat.cast_nonneg (#(avoidElem ℱ' x₀))) with ⟨x, hx_dom, hx_eq⟩
  have hx_lo : ((n - k - 1 : ℕ) : ℝ) ≤ x := by
    by_contra hlt
    push Not at hlt
    have hmem1 : x ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := hx_dom
    have hmem2 : ((n - k - 1 : ℕ) : ℝ) ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hstrict := Ring.strictMonoOn_choose_real (r := n - 2 * k) (by omega) hmem1 hmem2 hlt
    dsimp only at hstrict
    rw [hx_eq, Ring.choose_natCast] at hstrict
    have hge : ((n - k - 1).choose (n - 2 * k) : ℝ) ≤ (#(avoidElem ℱ' x₀) : ℝ) := by
      exact_mod_cast hdiv_low
    linarith
  have hr_le_k1 : r ≤ k + 1 := by
    have hch_le : (n - k - 1).choose (n - 2 * k) ≤ (n - r).choose (n - 2 * k) :=
      hdiv_low.trans (hcard_avoid ▸ hdiv2)
    by_contra hr_gt
    push Not at hr_gt
    by_cases h0 : n - r < n - 2 * k
    · rw [Nat.choose_eq_zero_of_lt h0] at hch_le
      have hpos : 0 < (n - k - 1).choose (n - 2 * k) := Nat.choose_pos (by omega)
      omega
    · have hltR : ((n - r : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n - r < n - k - 1 by omega)
      have hstrict := Ring.strictMonoOn_choose_real (r := n - 2 * k) (by omega)
        (Nat.cast_le.mpr (show n - 2 * k - 1 ≤ n - r by omega))
        (Nat.cast_le.mpr (show n - 2 * k - 1 ≤ n - k - 1 by omega)) hltR
      dsimp only at hstrict
      rw [Ring.choose_natCast, Ring.choose_natCast] at hstrict
      have hleR : ((n - k - 1).choose (n - 2 * k) : ℝ) ≤ ((n - r).choose (n - 2 * k) : ℝ) := by
        exact_mod_cast hch_le
      linarith
  have hx_hi : x ≤ ((n - r : ℕ) : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hmem1 : ((n - r : ℕ) : ℝ) ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hmem2 : x ∈ Set.Ici ((n - 2 * k - 1 : ℕ) : ℝ) := hx_dom
    have hstrict := Ring.strictMonoOn_choose_real (r := n - 2 * k) (by omega) hmem1 hmem2 hgt
    dsimp only at hstrict
    rw [hx_eq, Ring.choose_natCast] at hstrict
    have hle : (#(avoidElem ℱ' x₀) : ℝ) ≤ ((n - r).choose (n - 2 * k) : ℝ) := by
      rw [hcard_avoid]; exact_mod_cast hdiv2
    linarith
  set h : ℝ := (n : ℝ) - x
  have hx_eq_nh : x = (n : ℝ) - h := by dsimp [h]; ring
  have hh_lo : (r : ℝ) ≤ h := by
    have hnr : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
    dsimp [h]; linarith
  have hh_lo' : (Nat.floor (C / 30) : ℝ) ≤ h := by rwa [← hr_eq]
  have hh_hi : h ≤ (k : ℝ) + 1 := by
    have hnk : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    dsimp [h]; linarith
  -- Define complementary families 𝒢fam t on U = univ.erase x₀
  set U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase x₀
  have hU_card : #U = n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ x₀), Finset.card_univ, Fintype.card_fin]
  let 𝒢fam : ℕ → Finset (Finset (Fin n)) := fun t ↦
    (avoidElem (shade (k + t) ℱ) x₀).image (fun T ↦ U \ T)
  have h𝒢_card : ∀ t, #(𝒢fam t) = #(avoidElem (shade (k + t) ℱ) x₀) := by
    intro t
    rw [Finset.card_image_of_injOn]
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 : T₁ ⊆ U := fun u hu ↦
      mem_erase.mpr ⟨fun hux ↦ (mem_avoidElem.mp hT₁).2 (hux ▸ hu), mem_univ u⟩
    have h2 : T₂ ⊆ U := fun u hu ↦
      mem_erase.mpr ⟨fun hux ↦ (mem_avoidElem.mp hT₂).2 (hux ▸ hu), mem_univ u⟩
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
  have h𝒢_subU : ∀ t, ∀ G ∈ 𝒢fam t, G ⊆ U := by
    intro t G hG
    rcases mem_image.mp hG with ⟨T, _, rfl⟩
    exact sdiff_subset
  have h𝒢_sz : ∀ t ≤ k - 1, (𝒢fam t : Set (Finset (Fin n))).Sized (n - 1 - k - t) := by
    intro t ht G hG
    rcases mem_image.mp hG with ⟨T, hT, rfl⟩
    have hTU : T ⊆ U := fun u hu ↦
      mem_erase.mpr ⟨fun hux ↦ (mem_avoidElem.mp hT).2 (hux ▸ hu), mem_univ u⟩
    have hTcard : #T = k + t := (mem_shade.mp (mem_avoidElem.mp hT).1).1
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTU, hU_card, hTcard]
    omega
  have h𝒢_top_eq : 𝒢fam (k - 1) = (avoidElem ℱ' x₀).image (fun T ↦ U \ T) := by
    dsimp [𝒢fam, ℱ']
    rw [show k + (k - 1) = 2 * k - 1 by omega]
  have h𝒢_top_card : (#(𝒢fam (k - 1)) : ℝ) = Ring.choose x (n - 2 * k) := by
    rw [h𝒢_card (k - 1), show k + (k - 1) = 2 * k - 1 by omega, hx_eq]
  have h𝒢_shad : ∀ t ≤ k - 1, shadowLevel (n - 2 * k) (𝒢fam t) = 𝒢fam (k - 1) := by
    intro t ht
    rw [h𝒢_top_eq]
    ext P
    dsimp only [𝒢fam]
    simp only [mem_shadowLevel, mem_image, mem_avoidElem]
    constructor
    · rintro ⟨hPcard, G, ⟨T, ⟨hTsh, hx₀T⟩, rfl⟩, hPG⟩
      rcases mem_shade.mp hTsh with ⟨_, F, hF, hFT⟩
      have hPU : P ⊆ U := hPG.trans sdiff_subset
      refine ⟨U \ P, ⟨?_, ?_⟩, Finset.sdiff_sdiff_eq_self hPU⟩
      · rw [mem_shade]
        refine ⟨?_, F, hF, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPU, hU_card, hPcard]; omega
        · intro u hu
          have huT : u ∈ T := hFT hu
          have huU : u ∈ U := mem_erase.mpr ⟨fun hux ↦ hx₀T (hux ▸ huT), mem_univ u⟩
          have huP : u ∉ P := fun huP' ↦ (mem_sdiff.mp (hPG huP')).2 huT
          exact mem_sdiff.mpr ⟨huU, huP⟩
      · intro hx₀
        exact (mem_erase.mp (sdiff_subset hx₀)).1 rfl
    · rintro ⟨Q, ⟨hQsh, hx₀Q⟩, rfl⟩
      rcases mem_shade.mp hQsh with ⟨hQcard, F, hF, hFQ⟩
      have hQU : Q ⊆ U := fun u hu ↦
        mem_erase.mpr ⟨fun hux ↦ hx₀Q (hux ▸ hu), mem_univ u⟩
      refine ⟨by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQU, hU_card, hQcard]; omega, ?_⟩
      have hFcard : #F = k := hℱ hF
      have hQF_card : t ≤ #(Q \ F) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFQ, hQcard, hFcard]; omega
      rcases Finset.exists_subset_card_eq hQF_card with ⟨E, hEsub, hEcard⟩
      refine ⟨U \ (F ∪ E), ⟨F ∪ E, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_shade]
        refine ⟨?_, F, hF, subset_union_left⟩
        have hdisjFE : Disjoint F E := disjoint_sdiff_self_right.mono_right hEsub
        rw [Finset.card_union_of_disjoint hdisjFE, hFcard, hEcard]
      · intro hx₀
        have hFEsub : F ∪ E ⊆ Q := union_subset hFQ (hEsub.trans sdiff_subset)
        exact hx₀Q (hFEsub hx₀)
      · exact Finset.sdiff_subset_sdiff subset_rfl (union_subset hFQ (hEsub.trans sdiff_subset))
  -- Upper bound on |𝒢fam t| via Lovász Kruskal–Katona
  have h𝒢_le : ∀ t ≤ k - 1, (#(𝒢fam t) : ℝ) ≤ Ring.choose x (n - 1 - k - t) := by
    intro t ht
    by_contra hgt
    push Not at hgt
    rcases Ring.exists_choose_real_eq (r := n - 1 - k - t) (by omega)
      (Nat.cast_nonneg (#(𝒢fam t))) with ⟨y, hy_dom, hy_eq⟩
    have hx_ge_r : ((n - 1 - k - t : ℕ) : ℝ) ≤ x := by
      have : ((n - 1 - k - t : ℕ) : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hxy : x < y := by
      by_contra hyx
      push Not at hyx
      have hmemx : x ∈ Set.Ici ((n - 1 - k - t - 1 : ℕ) : ℝ) := by
        have : ((n - 1 - k - t - 1 : ℕ) : ℝ) ≤ ((n - 1 - k - t : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        exact this.trans hx_ge_r
      have hmono := (Ring.strictMonoOn_choose_real (r := n - 1 - k - t) (by omega)).monotoneOn
        hy_dom hmemx hyx
      linarith
    have hL79 := theorem_L79 (k := n - 1 - k - t) (p := n - 2 * k) (by omega)
      (x := y) (by linarith) (h𝒢_sz t ht) (by rw [hy_eq])
    rw [h𝒢_shad t ht, h𝒢_top_card] at hL79
    have hstrict := Ring.strictMonoOn_choose_real (r := n - 2 * k) (by omega)
      hx_dom (hx_dom.trans hxy.le) hxy
    linarith
  -- Lower bound on Δ₀ = |shadowLevel (2k - 2) (𝒢fam (k - 1))|
  set Δ₀ : ℕ := #(shadowLevel (2 * k - 2) (𝒢fam (k - 1)))
  have hΔ₀_ge : Ring.choose x (2 * k - 2) ≤ (Δ₀ : ℝ) := by
    have hx_ge : ((n - 2 * k : ℕ) : ℝ) ≤ x := by
      have : ((n - 2 * k : ℕ) : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hsz_top : (𝒢fam (k - 1) : Set (Finset (Fin n))).Sized (n - 2 * k) := by
      simpa [show n - 1 - k - (k - 1) = n - 2 * k by omega] using h𝒢_sz (k - 1) le_rfl
    exact theorem_L79 (k := n - 2 * k) (p := 2 * k - 2) (by omega) hx_ge hsz_top
      (by rw [h𝒢_top_card])
  have hch_x_pos : 0 < Ring.choose x (2 * k - 2) := by
    refine Ring.choose_real_pos_of_sub_one_lt (by omega) ?_
    have : ((2 * k - 2 - 1 : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hΔ₀_pos : (0 : ℝ) < (Δ₀ : ℝ) := lt_of_lt_of_le hch_x_pos hΔ₀_ge
  -- Part A: Bounding |𝒮𝒟(overline{x₀})| (eq. (4.5))
  have hPartA : (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) ≤
      (∑ i ∈ range k, ((n - 1).choose (2 * i) : ℝ)) - (7 / 8 : ℝ) * (Δ₀ : ℝ) := by
    have havoid_decomp : #(avoidElem (symmDiffSet ℱ) x₀) =
        ∑ i ∈ range k, #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun D ↦ #D / 2)
        (s := avoidElem (symmDiffSet ℱ) x₀) (t := range k) (by
          intro D hD
          rcases card_symmDiff_of_intersecting hℱ hInt (mem_avoidElem.mp hD).1 with ⟨i, hi, hcard⟩
          simp only [Finset.mem_coe, mem_range, hcard, show 2 * i / 2 = i by omega]
          exact hi)
      rw [hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ext D
      simp only [mem_filter, mem_levelSlice]
      constructor
      · rintro ⟨hD, hdiv⟩
        refine ⟨hD, ?_⟩
        rcases card_symmDiff_of_intersecting hℱ hInt (mem_avoidElem.mp hD).1 with ⟨j, _, hcard⟩
        rw [hcard, Nat.mul_div_right j (by norm_num)] at hdiv
        rw [hcard, hdiv]
      · rintro ⟨hD, hcard⟩
        exact ⟨hD, by rw [hcard, Nat.mul_div_right i (by norm_num)]⟩
    have hsplit : #(avoidElem (symmDiffSet ℱ) x₀) =
        (∑ i ∈ range (k - 1), #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i))) +
          #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)) := by
      rw [havoid_decomp]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Finset.sum_range_succ]
      rw [show 2 * (k - 1) = 2 * k - 2 by omega]
    have hlow_le : ∑ i ∈ range (k - 1), #(levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i)) ≤
        ∑ i ∈ range (k - 1), (n - 1).choose (2 * i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsub : levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * i) ⊆ U.powersetCard (2 * i) := by
        intro D hD
        rcases mem_levelSlice.mp hD with ⟨hDav, hDcard⟩
        refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hDcard⟩
        exact mem_erase.mpr ⟨fun hux ↦ (mem_avoidElem.mp hDav).2 (hux ▸ hu), mem_univ u⟩
      exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_powersetCard, hU_card])
    set topSlice := levelSlice (avoidElem (symmDiffSet ℱ) x₀) (2 * k - 2)
    set shTop := shadowLevel (2 * k - 2) (𝒢fam (k - 1))
    have hshTop_sub : shTop ⊆ U.powersetCard (2 * k - 2) := by
      intro H hH
      rcases mem_shadowLevel.mp hH with ⟨hHcard, G, hG, hHG⟩
      exact mem_powersetCard.mpr ⟨hHG.trans (h𝒢_subU (k - 1) G hG), hHcard⟩
    have hΔ₀_le : Δ₀ ≤ (n - 1).choose (2 * k - 2) :=
      (Finset.card_le_card hshTop_sub).trans_eq (by rw [Finset.card_powersetCard, hU_card])
    set part1 := U.powersetCard (2 * k - 2) \ shTop
    set part2 := (avoidElem ℱ' x₀).biUnion (fun Q ↦ Q.powersetCard (2 * k - 2))
    have htop_sub : topSlice ⊆ part1 ∪ part2 := by
      intro D hD
      rcases mem_levelSlice.mp hD with ⟨hDav, hDcard⟩
      rcases mem_avoidElem.mp hDav with ⟨hDSD, hx₀D⟩
      rcases mem_symmDiffSet.mp hDSD with ⟨F₁, hF₁, F₂, hF₂, rfl⟩
      have hDU : symmDiff F₁ F₂ ⊆ U := fun u hu ↦
        mem_erase.mpr ⟨fun hux ↦ hx₀D (hux ▸ hu), mem_univ u⟩
      have hx_iff : x₀ ∈ F₁ ↔ x₀ ∈ F₂ := by
        by_contra hne
        exact hx₀D (Finset.mem_symmDiff.mpr (by tauto))
      rcases exists_insert_mem_of_card_symmDiff_top' (by omega) (hℱ hF₁) (hℱ hF₂) hDcard with
        ⟨z, hz12, hznot, hF₁sub⟩
      by_cases hx1 : x₀ ∈ F₁
      · refine mem_union_left part2 (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDcard⟩, ?_⟩)
        intro hmem_sh
        rcases mem_shadowLevel.mp hmem_sh with ⟨_, G, hG, hDG⟩
        rw [h𝒢_top_eq] at hG
        rcases mem_image.mp hG with ⟨Q, hQ, rfl⟩
        have hx₀_eq_z : x₀ = z := by
          have hcard := card_symmDiff_add_two_mul_inter' F₁ F₂
          have h1 : #(F₁ ∩ F₂) = 1 := by rw [hℱ hF₁, hℱ hF₂, hDcard] at hcard; omega
          rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
          have hx0w : x₀ = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hx1, hx_iff.mp hx1⟩)
          have hzw : z = w := mem_singleton.mp (hw ▸ hz12)
          exact hx0w.trans hzw.symm
        have hins_mem : insert x₀ (symmDiff F₁ F₂) ∈ ℱ' := by
          rw [mem_shade]
          refine ⟨?_, F₁, hF₁, hx₀_eq_z ▸ hF₁sub⟩
          rw [Finset.card_insert_of_notMem hx₀D, hDcard]; omega
        have hdisj : Disjoint (insert x₀ (symmDiff F₁ F₂)) Q := by
          rw [Finset.disjoint_insert_left]
          refine ⟨(mem_avoidElem.mp hQ).2, ?_⟩
          rw [Finset.disjoint_left]
          intro u huD huQ
          exact (mem_sdiff.mp (hDG huD)).2 huQ
        exact intersecting_shade (2 * k - 1) hInt hins_mem (mem_avoidElem.mp hQ).1 hdisj
      · refine mem_union_right part1 (mem_biUnion.mpr ⟨insert z (symmDiff F₁ F₂), ?_, ?_⟩)
        · rw [mem_avoidElem, mem_shade]
          refine ⟨⟨?_, F₁, hF₁, hF₁sub⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem hznot, hDcard]; omega
          · intro hx₀_ins
            rcases mem_insert.mp hx₀_ins with rfl | hx₀_in
            · exact hx1 (mem_inter.mp hz12).1
            · exact hx₀D hx₀_in
        · exact mem_powersetCard.mpr ⟨subset_insert z _, hDcard⟩
    have hpart1_card : #part1 = (n - 1).choose (2 * k - 2) - Δ₀ := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hshTop_sub, Finset.card_powersetCard, hU_card]
    have hpart2_card : #part2 ≤ (2 * k - 1) * #(𝒢fam (k - 1)) := by
      calc
        #part2 ≤ ∑ Q ∈ avoidElem ℱ' x₀, #(Q.powersetCard (2 * k - 2)) := Finset.card_biUnion_le
        _ = ∑ _Q ∈ avoidElem ℱ' x₀, (2 * k - 1) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          rw [Finset.card_powersetCard, (mem_shade.mp (mem_avoidElem.mp hQ).1).1]
          have h1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
          conv_lhs => rw [h1, Nat.choose_succ_self_right]
          omega
        _ = #(avoidElem ℱ' x₀) * (2 * k - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (2 * k - 1) * #(𝒢fam (k - 1)) := by
          rw [mul_comm, h𝒢_card (k - 1), show k + (k - 1) = 2 * k - 1 by omega]
    have htop_le : #topSlice ≤ ((n - 1).choose (2 * k - 2) - Δ₀) +
        (2 * k - 1) * #(𝒢fam (k - 1)) := by
      calc
        #topSlice ≤ #(part1 ∪ part2) := Finset.card_le_card htop_sub
        _ ≤ #part1 + #part2 := Finset.card_union_le part1 part2
        _ ≤ ((n - 1).choose (2 * k - 2) - Δ₀) + (2 * k - 1) * #(𝒢fam (k - 1)) := by
          rw [hpart1_card]; omega
    -- Bound (2k - 1) * |𝒢'| < (1/8) * Δ₀ using ratio bound (j = 0) and lemma_le5_part2
    have hG'_ratio := ring_choose_ratio_bound (j := 0) hk hn_lo hh_lo hh_hi (by omega)
    simp only [add_zero, Nat.cast_zero] at hG'_ratio
    rw [← hx_eq_nh] at hG'_ratio
    have hG'_le : (#(𝒢fam (k - 1)) : ℝ) ≤ (3 / C) ^ (h - 2) * (Δ₀ : ℝ) := by
      rw [h𝒢_top_card]
      have h1 : Ring.choose x (n - 2 * k) ≤ (3 / C) ^ (h - 2) * Ring.choose x (2 * k - 2) :=
        (div_le_iff₀ hch_x_pos).mp hG'_ratio
      exact h1.trans (mul_le_mul_of_nonneg_left hΔ₀_ge (Real.rpow_nonneg (by positivity) _))
    have h2k_bound : ((2 * k - 1 : ℕ) : ℝ) * (#(𝒢fam (k - 1)) : ℝ) < (1 / 8 : ℝ) * (Δ₀ : ℝ) := by
      have hle5 := lemma_le5_part2 hk hC_lo hh_lo'
      have h2k_le : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      calc
        ((2 * k - 1 : ℕ) : ℝ) * (#(𝒢fam (k - 1)) : ℝ)
          ≤ (2 * (k : ℝ)) * ((3 / C) ^ (h - 2) * (Δ₀ : ℝ)) :=
            mul_le_mul h2k_le hG'_le (Nat.cast_nonneg _) (by positivity)
        _ = (2 * (k : ℝ) * (3 / C) ^ (h - 2)) * (Δ₀ : ℝ) := by ring
        _ < (1 / 8 : ℝ) * (Δ₀ : ℝ) := mul_lt_mul_of_pos_right hle5 hΔ₀_pos
    have hsum_split : ∑ i ∈ range k, ((n - 1).choose (2 * i) : ℝ) =
        (∑ i ∈ range (k - 1), ((n - 1).choose (2 * i) : ℝ)) +
          ((n - 1).choose (2 * k - 2) : ℝ) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Finset.sum_range_succ]
      rw [show 2 * (k - 1) = 2 * k - 2 by omega]
    have hnat_total : #(avoidElem (symmDiffSet ℱ) x₀) + Δ₀ ≤
        (∑ i ∈ range (k - 1), (n - 1).choose (2 * i)) + (n - 1).choose (2 * k - 2) +
          (2 * k - 1) * #(𝒢fam (k - 1)) := by
      omega
    have hR_total : (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) + (Δ₀ : ℝ) ≤
        (∑ i ∈ range (k - 1), ((n - 1).choose (2 * i) : ℝ)) + ((n - 1).choose (2 * k - 2) : ℝ) +
          ((2 * k - 1 : ℕ) : ℝ) * (#(𝒢fam (k - 1)) : ℝ) := by
      exact_mod_cast hnat_total
    linarith
  -- Part B: Bounding |𝒮𝒟(x₀)| (eqs. (4.6)-(4.9))
  have hPartB : (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) < (1 / 8 : ℝ) * (Δ₀ : ℝ) := by
    have hlink_card : ∀ D ∈ linkElem (symmDiffSet ℱ) x₀,
        ∃ j ∈ Finset.Icc 1 (k - 1), #D = 2 * k - 2 * j - 1 := by
      intro D hD
      rcases mem_linkElem.mp hD with ⟨hx₀D, hins⟩
      rcases mem_symmDiffSet.mp hins with ⟨A, hA, B, hB, hAB⟩
      have hcard := card_symmDiff_add_two_mul_inter' A B
      rw [hAB, Finset.card_insert_of_notMem hx₀D, hℱ hA, hℱ hB] at hcard
      set j := #(A ∩ B)
      have hj1 : 1 ≤ j := by
        have hne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp (hInt hA hB)
        exact Finset.card_pos.mpr hne
      have hj2 : j ≤ k - 1 := by
        have hAB_ne : A ≠ B := by
          intro heq
          rw [heq, symmDiff_self] at hAB
          exact Finset.insert_ne_empty x₀ D hAB.symm
        have hlt : #(A ∩ B) < k := by
          by_contra hge
          push Not at hge
          have heq1 : A ∩ B = A :=
            Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hℱ hA]; omega)
          have heq2 : A ∩ B = B :=
            Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hℱ hB]; omega)
          exact hAB_ne (heq1.symm.trans heq2)
        omega
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, by omega⟩
    have hlink_decomp : #(linkElem (symmDiffSet ℱ) x₀) =
        ∑ j ∈ Finset.Icc 1 (k - 1),
          #(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * k - 2 * j - 1)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun D ↦ (2 * k - 1 - #D) / 2)
        (s := linkElem (symmDiffSet ℱ) x₀) (t := Finset.Icc 1 (k - 1)) (by
          intro D hD
          rcases hlink_card D hD with ⟨j, hj, hDcard⟩
          have hjI := Finset.mem_Icc.mp hj
          simp only [Finset.mem_coe, hDcard,
            show 2 * k - 1 - (2 * k - 2 * j - 1) = 2 * j by omega,
            show 2 * j / 2 = j by omega]
          exact hj)
      rw [hfib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI := Finset.mem_Icc.mp hj
      congr 1
      ext D
      simp only [mem_filter, mem_levelSlice]
      constructor
      · rintro ⟨hD, hdiv⟩
        refine ⟨hD, ?_⟩
        rcases hlink_card D hD with ⟨j', hj', hDcard⟩
        have hj'I := Finset.mem_Icc.mp hj'
        rw [hDcard, show 2 * k - 1 - (2 * k - 2 * j' - 1) = 2 * j' by omega,
          Nat.mul_div_right j' (by norm_num)] at hdiv
        rw [hDcard, hdiv]
      · rintro ⟨hD, hDcard⟩
        refine ⟨hD, ?_⟩
        rw [hDcard, show 2 * k - 1 - (2 * k - 2 * j - 1) = 2 * j by omega,
          Nat.mul_div_right j (by norm_num)]
    have hslice_bound : ∀ j ∈ Finset.Icc 1 (k - 1),
        (#(levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * k - 2 * j - 1)) : ℝ) ≤
          Ring.choose x (2 * k - 2) *
            min (Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1))
              (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      set 𝒮j := levelSlice (linkElem (symmDiffSet ℱ) x₀) (2 * k - 2 * j - 1)
      -- Bound 1: trivial bound (4.7) + (4.8)
      have hb1 : (#𝒮j : ℝ) ≤ Ring.choose x (2 * k - 2) *
          (Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1)) := by
        have hsub : 𝒮j ⊆ U.powersetCard (2 * k - 2 * j - 1) := by
          intro D hD
          rcases mem_levelSlice.mp hD with ⟨hDlink, hDcard⟩
          refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hDcard⟩
          exact mem_erase.mpr ⟨fun hux ↦ (mem_linkElem.mp hDlink).1 (hux ▸ hu), mem_univ u⟩
        have htriv : (#𝒮j : ℝ) ≤ ((n - 1).choose (2 * k - 2 * j - 1) : ℝ) := by
          exact_mod_cast
            (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_powersetCard, hU_card])
        have h48 := choose_div_ring_choose_bound hk hn_lo hh_lo hh_hi hj1 hj2
        rw [← hx_eq_nh] at h48
        have h48' : ((n - 1).choose (2 * k - 2 * j - 1) : ℝ) ≤
            Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1) * Ring.choose x (2 * k - 2) :=
          (div_le_iff₀ hch_x_pos).mp h48
        linarith
      -- Bound 2: shade bound (4.6) + (4.9)
      have hb2 : (#𝒮j : ℝ) ≤ Ring.choose x (2 * k - 2) *
          (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) := by
        have hsub : 𝒮j ⊆ (avoidElem (shade (2 * k - j - 1) ℱ) x₀).biUnion
            (fun Q ↦ Q.powersetCard (2 * k - 2 * j - 1)) := by
          intro D hD
          rcases mem_levelSlice.mp hD with ⟨hDlink, hDcard⟩
          rcases mem_linkElem.mp hDlink with ⟨hx₀D, hins⟩
          rcases mem_symmDiffSet.mp hins with ⟨A, hA, B, hB, hAB⟩
          have hx₀_symm : x₀ ∈ symmDiff A B := hAB.symm ▸ mem_insert_self x₀ D
          have hex_ord : ∃ A' ∈ ℱ, ∃ B' ∈ ℱ, symmDiff A' B' = insert x₀ D ∧ x₀ ∈ A' ∧ x₀ ∉ B' := by
            rcases Finset.mem_symmDiff.mp hx₀_symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨A, hA, B, hB, hAB, h1, h2⟩
            · exact ⟨B, hB, A, hA, by rw [symmDiff_comm, hAB], h1, h2⟩
          rcases hex_ord with ⟨A', hA', B', hB', hA'B', hx₀A', hx₀B'⟩
          have hcard_inter : #(A' ∩ B') = j := by
            have h1 := card_symmDiff_add_two_mul_inter' A' B'
            rw [hA'B', Finset.card_insert_of_notMem hx₀D, hDcard, hℱ hA', hℱ hB'] at h1
            omega
          set Q := (A' ∪ B').erase x₀
          refine mem_biUnion.mpr ⟨Q, ?_, ?_⟩
          · rw [mem_avoidElem, mem_shade]
            refine ⟨⟨?_, B', hB', ?_⟩, notMem_erase x₀ _⟩
            · rw [Finset.card_erase_of_mem (mem_union_left B' hx₀A')]
              have hun := Finset.card_union_add_card_inter A' B'
              rw [hℱ hA', hℱ hB', hcard_inter] at hun
              omega
            · intro u hu
              exact mem_erase.mpr ⟨fun hux ↦ hx₀B' (hux ▸ hu), mem_union_right A' hu⟩
          · refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hDcard⟩
            have hu_ne : u ≠ x₀ := fun hux ↦ hx₀D (hux ▸ hu)
            have hu_symm : u ∈ symmDiff A' B' := hA'B'.symm ▸ mem_insert_of_mem hu
            refine mem_erase.mpr ⟨hu_ne, ?_⟩
            rcases Finset.mem_symmDiff.mp hu_symm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact mem_union_left B' h1
            · exact mem_union_right A' h1
        have h46_nat : #𝒮j ≤ (2 * k - j - 1).choose j * #(𝒢fam (k - 1 - j)) := by
          calc
            #𝒮j ≤ ∑ Q ∈ avoidElem (shade (2 * k - j - 1) ℱ) x₀,
                #(Q.powersetCard (2 * k - 2 * j - 1)) :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ = ∑ _Q ∈ avoidElem (shade (2 * k - j - 1) ℱ) x₀, (2 * k - j - 1).choose j := by
              refine Finset.sum_congr rfl fun Q hQ ↦ ?_
              rw [Finset.card_powersetCard, (mem_shade.mp (mem_avoidElem.mp hQ).1).1,
                ← Nat.choose_symm (show j ≤ 2 * k - j - 1 by omega)]
              congr 1; omega
            _ = #(avoidElem (shade (2 * k - j - 1) ℱ) x₀) * (2 * k - j - 1).choose j := by
              rw [Finset.sum_const, smul_eq_mul]
            _ = (2 * k - j - 1).choose j * #(𝒢fam (k - 1 - j)) := by
              rw [mul_comm, h𝒢_card (k - 1 - j), show k + (k - 1 - j) = 2 * k - j - 1 by omega]
        have h𝒢_j := h𝒢_le (k - 1 - j) (by omega)
        rw [show n - 1 - k - (k - 1 - j) = n - 2 * k + j by omega] at h𝒢_j
        have hch_mono : ((2 * k - j - 1).choose j : ℝ) ≤ ((2 * k).choose j : ℝ) := by
          exact_mod_cast Nat.choose_le_choose j (by omega)
        have h46 : (#𝒮j : ℝ) ≤ ((2 * k).choose j : ℝ) * Ring.choose x (n - 2 * k + j) := by
          have h1 : (#𝒮j : ℝ) ≤ ((2 * k - j - 1).choose j : ℝ) * (#(𝒢fam (k - 1 - j)) : ℝ) := by
            exact_mod_cast h46_nat
          exact h1.trans (mul_le_mul hch_mono h𝒢_j (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have h49 := ring_choose_ratio_bound (j := j) hk hn_lo hh_lo hh_hi hj2
        rw [← hx_eq_nh] at h49
        have h49' : Ring.choose x (n - 2 * k + j) ≤
            (3 / C) ^ (h + (j : ℝ) - 2) * Ring.choose x (2 * k - 2) :=
          (div_le_iff₀ hch_x_pos).mp h49
        calc
          (#𝒮j : ℝ) ≤ ((2 * k).choose j : ℝ) *
              ((3 / C) ^ (h + (j : ℝ) - 2) * Ring.choose x (2 * k - 2)) :=
            h46.trans (mul_le_mul_of_nonneg_left h49' (Nat.cast_nonneg _))
          _ = Ring.choose x (2 * k - 2) *
              (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) := by ring
      rw [mul_min_of_nonneg _ _ hch_x_pos.le]
      exact le_min hb1 hb2
    have hsumB : (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) ≤
        Ring.choose x (2 * k - 2) *
          ∑ j ∈ Finset.Icc 1 (k - 1),
            min (Real.exp (4 * h / C) * (3 / C) ^ (2 * j - 1))
              (((2 * k).choose j : ℝ) * (3 / C) ^ (h + (j : ℝ) - 2)) := by
      rw [hlink_decomp, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hslice_bound
    have hle5_3 := lemma_le5_part3 hk hC_lo hh_lo'
    calc
      (#(linkElem (symmDiffSet ℱ) x₀) : ℝ)
        < Ring.choose x (2 * k - 2) * (1 / 8 : ℝ) :=
          hsumB.trans_lt (mul_lt_mul_of_pos_left hle5_3 hch_x_pos)
      _ ≤ (1 / 8 : ℝ) * (Δ₀ : ℝ) := by linarith
  -- Combine Part A and Part B
  have htotal : (#(symmDiffSet ℱ) : ℝ) < ∑ i ∈ range k, ((n - 1).choose (2 * i) : ℝ) := by
    have hadd : (#(linkElem (symmDiffSet ℱ) x₀) : ℝ) + (#(avoidElem (symmDiffSet ℱ) x₀) : ℝ) =
        (#(symmDiffSet ℱ) : ℝ) := by
      exact_mod_cast card_linkElem_add_card_avoidElem (symmDiffSet ℱ) x₀
    linarith
  exact_mod_cast htotal

/-! ### Main Theorem in the Logarithmic Range (`wqf1.tex:562-566`) -/

/-- Strict symmetric-difference upper bound in the logarithmic range: for `k ≥ 50` and
`100 k ln k ≤ n < 60 k √k`, every non-star intersecting `k`-uniform family `ℱ ⊆ ([n] choose k)`
satisfies `|𝒮𝒟(ℱ)| < ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)`. -/
theorem theorem_M1_log {n k : ℕ} (hk : 50 ≤ k)
    (hn_lo : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    (hn_hi : (n : ℝ) < 60 * (k : ℝ) * Real.sqrt k)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv : 1 ≤ ℱ.diversity) :
    #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  by_contra hge
  push Not at hge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_gt : (300 : ℝ) < (n : ℝ) / (k : ℝ) := C_gt_300' hk hn_lo
  have hn_gt : 300 * k < n := by
    have : 300 * (k : ℝ) < (n : ℝ) := by
      have h1 : 300 * (k : ℝ) < ((n : ℝ) / (k : ℝ)) * (k : ℝ) := by nlinarith
      rw [div_mul_cancel₀ _ hk_pos.ne'] at h1
      exact h1
    exact_mod_cast this
  have hdiv1 : 1 ≤ (shade (2 * k - 1) ℱ).diversity := by
    have h1 := diversity_shade_ge_of_diversity_pos (q := 2 * k - 1) (by omega) hℱ hdiv
    rw [Fintype.card_fin] at h1
    have hpos : 1 ≤ (n - k - 1).choose (2 * k - 1 - k) := Nat.choose_pos (by omega)
    omega
  have hdiv2 : (shade (2 * k - 1) ℱ).diversity ≤
      (n - Nat.floor ((n : ℝ) / (30 * (k : ℝ)))).choose (n - 2 * k) :=
    (lemma_lem3 hk hn_lo hn_hi hℱ hInt hge).trans (Nat.choose_le_choose _ (by omega))
  exact not_lt_of_ge hge (lemma_lem4 hk hn_lo hℱ hInt hdiv1 hdiv2)

end

end Papers.arxiv_2606_20043
