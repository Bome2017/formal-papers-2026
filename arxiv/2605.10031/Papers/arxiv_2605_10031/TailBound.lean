module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.HoeffdingBound
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail Bounds for Sums of Independent Bernoulli Random Variables (Theorem 2.2 & Section 4)

This module formalizes the Poisson lower-tail comparison lemma (Section 4, Bansal–Batra–Farhadi–
Tetali 2021 Lemma 29 / Anderson–Samuels 1967), the exponential Poisson lower-tail claim (Section 4),
and **Theorem 2.2** from Amey Bhangale and Yezhou Zhang, *"A
4.509-Approximation Algorithm for Generalized Min Sum Set Cover"* (`arXiv:2605.10031`).

## Main definitions

- `poissonTail`: the Poisson lower-tail CDF `e^{-λ} ∑_{i=0}^{k-1} λ^i / i!`.
- `tailBoundSmooth`: the smooth exponential branch `exp(-√k (x - (k - 1) / k))`.
- `tailBoundFn`: the paper's piecewise bound `P^k(x)` equal to `tailBoundSmooth k x` for `x > 1`
  and `1` for `x ≤ 1`.

## Main results

- `binomTail_le_poissonTail`: Binomial-to-Poisson lower-tail comparison for `k ≤ λ = n p`.
- `binomTail_gt_poissonTail_counterexample`: concrete witness showing `k ≤ λ` is necessary when
  `n = 2, p = 1/2, k = 2`.
- `poissonTail_le_exp_sqrt`: Section 4 Claim (`k ≥ 2`, `x ≥ 1`).
- `thm_newtailbound`: **Theorem 2.2**.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal unitInterval

/-- The Poisson lower-tail CDF `e^{-λ} ∑_{i=0}^{k-1} λ^i / i!`. -/
@[expose]
noncomputable def poissonTail (k : ℕ) (lam : ℝ) : ℝ :=
  Real.exp (-lam) * ∑ i ∈ Finset.range k, lam ^ i / (i.factorial : ℝ)

/-- The smooth exponential tail bound `exp(-√k (x - (k - 1) / k))` appearing for `x > 1` in
Theorem 2.2. -/
@[expose]
noncomputable def tailBoundSmooth (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (k : ℝ) * (x - ((k : ℝ) - 1) / (k : ℝ)))

/-- Exponential formula for `tailBoundSmooth k x`. -/
theorem tailBoundSmooth_eq_exp (k : ℕ) (x : ℝ) :
    tailBoundSmooth k x = Real.exp (-Real.sqrt (k : ℝ) * (x - ((k : ℝ) - 1) / (k : ℝ))) := rfl

/-- At `k = 1`, `tailBoundSmooth 1 x = exp (-x)`. -/
theorem tailBoundSmooth_one (x : ℝ) : tailBoundSmooth 1 x = Real.exp (-x) := by
  simp [tailBoundSmooth]

/-- The paper's piecewise tail bound `P^k(x)` from Theorem 2.2:
`exp(-√k (x - (k - 1) / k))` for `x > 1` and `1` for `x ≤ 1`. -/
@[expose]
noncomputable def tailBoundFn (k : ℕ) (x : ℝ) : ℝ :=
  if 1 < x then tailBoundSmooth k x else 1

/-! ### Anderson–Samuels Binomial-to-Poisson Bound (Section 4 Lemma, BansalBFT21 Lemma 29) -/

private lemma tendsto_range_sum {ι : Type*} {l : Filter ι} {f : ℕ → ι → ℝ} {a : ℕ → ℝ} (m : ℕ)
    (h : ∀ i ∈ Finset.range m, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ Finset.range m, f i x) l (𝓝 (∑ i ∈ Finset.range m, a i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun i hi ↦ h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hi)))).add (h m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma tendsto_range_prod {ι : Type*} {l : Filter ι} {f : ℕ → ι → ℝ} {a : ℕ → ℝ} (m : ℕ)
    (h : ∀ i ∈ Finset.range m, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ Finset.range m, f i x) l (𝓝 (∏ i ∈ Finset.range m, a i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    refine (ih fun i hi ↦ h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hi)))).mul (h m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma binomTail_mono_n {k n : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hkl : (k : ℝ) ≤ lam)
    (hln : lam ≤ (n : ℝ)) :
    binomTail n (k - 1) (lam / (n : ℝ)) ≤ binomTail (n + 1) (k - 1) (lam / ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let p₀ : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ lam / (n : ℝ)) 0
  have hsum : ∑ i : Fin (n + 1), p₀ i = lam := by
    simp only [p₀, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ lam (ne_of_gt hn_pos)
  have hp0 : ∀ i, 0 ≤ p₀ i := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [p₀]
    · intro j; simp only [p₀, Fin.snoc_castSucc]
      exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_of_lt hn_pos)
  have hp1 : ∀ i, p₀ i ≤ 1 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [p₀]
    · intro j; simp only [p₀, Fin.snoc_castSucc]
      exact (div_le_one hn_pos).mpr hln
  have hkc : ((k - 1 : ℕ) : ℝ) + 1 ≤ ∑ i, p₀ i := by
    rw [hsum, Nat.cast_sub hk, Nat.cast_one]
    linarith
  have h := hoeffding_lower_tail hp0 hp1 hkc
  rw [hsum] at h
  rw [pbLowerTail_snoc_zero, pbLowerTail_const] at h
  exact h

private lemma tendsto_one_sub_div_pow_exp (lam : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - lam / (N : ℝ)) ^ N) atTop (𝓝 (Real.exp (-lam))) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ)) using 1
      · rfl
      · ring
    have h2 := h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
    convert h2 using 1
    norm_num
  have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
    have := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  by_cases hlam : lam = 0
  · subst hlam
    simp only [zero_div, sub_zero, one_pow, neg_zero, Real.exp_zero]
    exact tendsto_const_nhds
  · have hdiv_tendsto : Tendsto (fun N : ℕ ↦ lam / (N : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_ne_zero hlam (by exact_mod_cast (by omega : N ≠ 0))
    have hlog : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (1 - lam / (N : ℝ))) atTop (𝓝 (-lam)) := by
      have h1 := (hslope.comp hdiv_tendsto).mul_const lam
      have heq : (fun N : ℕ ↦ (Real.log (1 - lam / (N : ℝ)) / (lam / (N : ℝ))) * lam) =ᶠ[atTop]
          fun N : ℕ ↦ (N : ℝ) * Real.log (1 - lam / (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        field_simp [hlam, hN0]
      simpa using h1.congr' heq
    have hexp := (Real.continuous_exp.tendsto _).comp hlog
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil |lam| + 1)] with N hN
    have hpos : 0 < 1 - lam / (N : ℝ) := by
      have hN1 : |lam| < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega))
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [sub_pos, div_lt_one hNpos]
      exact lt_of_le_of_lt (le_abs_self lam) hN1
    change Real.exp ((N : ℝ) * Real.log (1 - lam / (N : ℝ))) = (1 - lam / (N : ℝ)) ^ N
    rw [← Real.log_pow, Real.exp_log (pow_pos hpos N)]

/-- **Section 4 Lemma** (Bansal–Batra–Farhadi–Tetali 2021, Lemma 29 / Anderson–Samuels 1967):
for `k ≥ 1`, `0 ≤ p ≤ 1`, and `k ≤ λ = n p`,
`∑_{i=0}^{k-1} C(n, i) p^i (1 - p)^{n-i} ≤ e^{-λ} ∑_{i=0}^{k-1} λ^i / i!`. -/
theorem binomTail_le_poissonTail {n k : ℕ} {p : ℝ} (hk : 1 ≤ k)
    (hp1 : p ≤ 1) (hkl : (k : ℝ) ≤ (n : ℝ) * p) :
    binomTail n (k - 1) p ≤ poissonTail k ((n : ℝ) * p) := by
  set lam := (n : ℝ) * p with hlam_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlam_pos : 0 < lam := by linarith
    by_contra hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := not_lt.mp hle
      have : n ≤ 0 := by exact_mod_cast this
      omega
    rw [hlam_def, hn0, Nat.cast_zero, zero_mul] at hlam_pos
    linarith
  have hln : lam ≤ (n : ℝ) := by
    calc lam = (n : ℝ) * p := rfl
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hp1 (le_of_lt hn_pos)
      _ = (n : ℝ) := mul_one _
  have hmono : ∀ m : ℕ, n ≤ m →
      binomTail n (k - 1) (lam / (n : ℝ)) ≤ binomTail m (k - 1) (lam / (m : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ d hd ih =>
      have hld : lam ≤ (d : ℝ) := le_trans hln (by exact_mod_cast hd)
      exact le_trans ih (binomTail_mono_n hk hkl hld)
  have htend : Tendsto (fun N : ℕ ↦ binomTail N (k - 1) (lam / (N : ℝ))) atTop
      (𝓝 (poissonTail k lam)) := by
    have hrange : k - 1 + 1 = k := by omega
    simp only [binomTail_eq_sum, poissonTail, hrange, Finset.mul_sum]
    refine tendsto_range_sum k fun i _ ↦ ?_
    have hfall : Tendsto (fun N : ℕ ↦ (N.choose i : ℝ) / (N : ℝ) ^ i) atTop
        (𝓝 (1 / (i.factorial : ℝ))) := by
      have heq : (fun N : ℕ ↦ (N.choose i : ℝ) / (N : ℝ) ^ i) =ᶠ[atTop]
          fun N : ℕ ↦ (∏ j ∈ Finset.range i, (1 - (j : ℝ) / (N : ℝ))) / (i.factorial : ℝ) := by
        filter_upwards [eventually_ge_atTop (max i 1)] with N hN
        have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        have hch : (N.choose i : ℝ) * (i.factorial : ℝ) = (N.descFactorial i : ℝ) := by
          have := Nat.descFactorial_eq_factorial_mul_choose N i
          exact_mod_cast (by linarith : N.choose i * i.factorial = N.descFactorial i)
        have hdesc : ∀ m ≤ N, (N.descFactorial m : ℝ) =
            ∏ j ∈ Finset.range m, ((N : ℝ) - (j : ℝ)) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
              Nat.cast_sub (by omega : m ≤ N), mul_comm]
        have hdesc_i := hdesc i (by omega)
        have hprod : ∏ j ∈ Finset.range i, ((N : ℝ) - (j : ℝ)) =
            (N : ℝ) ^ i * ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (N : ℝ)) := by
          have hNpow : (N : ℝ) ^ i = ∏ _j ∈ Finset.range i, (N : ℝ) := by simp
          rw [hNpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          field_simp [hNpos]
        have hfac : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
        rw [div_eq_div_iff (pow_ne_zero i hNpos) hfac]
        calc (N.choose i : ℝ) * (i.factorial : ℝ) = (N.descFactorial i : ℝ) := hch
          _ = (N : ℝ) ^ i * ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (N : ℝ)) := by
              rw [hdesc_i, hprod]
          _ = (∏ j ∈ Finset.range i, (1 - (j : ℝ) / (N : ℝ))) * (N : ℝ) ^ i := mul_comm _ _
      refine Tendsto.congr' heq.symm ?_
      have hprod : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (N : ℝ))) atTop
          (𝓝 (∏ _j ∈ Finset.range i, (1 : ℝ))) := by
        refine tendsto_range_prod i fun j _ ↦ ?_
        have h0 : Tendsto (fun N : ℕ ↦ (j : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h0
      rw [Finset.prod_const_one] at hprod
      exact hprod.div_const _
    have hpow_rem : Tendsto (fun N : ℕ ↦ (1 - lam / (N : ℝ)) ^ (N - i)) atTop
        (𝓝 (Real.exp (-lam))) := by
      have hbase : Tendsto (fun N : ℕ ↦ (1 - lam / (N : ℝ)) ^ i) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ ↦ lam / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun N : ℕ ↦ 1 - lam / (N : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa using h1.pow i
      have hdiv := (tendsto_one_sub_div_pow_exp lam).div hbase one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (max i (Nat.ceil |lam| + 1))] with N hN
      have hpos : 1 - lam / (N : ℝ) ≠ 0 := by
        have hN1 : |lam| < (N : ℝ) :=
          lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil |lam| < N))
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have : 0 < 1 - lam / (N : ℝ) := by
          rw [sub_pos, div_lt_one hNpos]; exact lt_of_le_of_lt (le_abs_self lam) hN1
        exact ne_of_gt this
      have hsplit : (1 - lam / (N : ℝ)) ^ N =
          (1 - lam / (N : ℝ)) ^ (N - i) * (1 - lam / (N : ℝ)) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ N)]
      dsimp only [Pi.div_apply]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero i hpos)]
    have hcomb := ((hfall.mul_const (lam ^ i)).mul hpow_rem)
    have htarget : 1 / (i.factorial : ℝ) * lam ^ i * Real.exp (-lam) =
        Real.exp (-lam) * (lam ^ i / (i.factorial : ℝ)) := by ring
    rw [htarget] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [div_pow]; field_simp [hN0]
  have hle := ge_of_tendsto htend (eventually_atTop.mpr ⟨n, hmono⟩)
  rwa [show lam / (n : ℝ) = p from mul_div_cancel_left₀ p (ne_of_gt hn_pos)] at hle

/-- Counterexample showing that the threshold condition `k ≤ λ = n p` (from the surrounding context
`x ≥ 1` at `main.tex:724`) is necessary in the Section 4 Binomial-to-Poisson lemma (`main.tex:726`):
for `n = 2`, `p = 1 / 2`, `k = 2` (`λ = 1 < 2`),
`poissonTail 2 1 = 2 e⁻¹ < 3 / 4 = binomTail 2 1 (1 / 2)`. -/
theorem binomTail_gt_poissonTail_counterexample :
    poissonTail 2 ((2 : ℕ) * (1 / 2 : ℝ)) < binomTail 2 (2 - 1) (1 / 2 : ℝ) := by
  simp only [poissonTail, binomTail_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg]
  have hinv : (Real.exp 1)⁻¹ < 3 / 8 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith
  linarith

/-! ### Section 4 Claim: Exponential Upper Bound on the Poisson Lower Tail -/

private lemma log_stirling_factor_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -(1 / r ^ 2 - 1) * Real.log (1 - r) ≤ 1 / r + 1 / 2 - 2 / 3 * r := by
  let g : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2 - 2 / 3 * t ^ 3 + (1 - t ^ 2) * Real.log (1 - t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (2 * t * (-Real.log (1 - t) - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hpoly : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2 - 2 / 3 * x ^ 3)
        (1 + t - 2 * t ^ 2) t := by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      convert (h1.fun_add h2).fun_sub h3 using 1
      · rfl
      · norm_num; ring
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t) using 1
        · rfl
        · ring
      exact hsub.log h1t
    have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      convert this using 1
      norm_num
    have hprod := hsq.fun_mul hlog
    convert hpoly.fun_add hprod using 1
    field_simp [h1t]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
    · refine ContinuousOn.add ?_ (ContinuousOn.mul ?_ ?_)
      · fun_prop
      · fun_prop
      · refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
        linarith [hx.2]
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨le_of_lt hx.1, lt_trans hx.2 hr1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := (hderiv x ⟨le_of_lt hx.1, lt_trans hx.2 hr1⟩).deriv
      rw [hd]
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hlog_le : Real.log (1 - x) ≤ -x := by
        have := Real.log_le_sub_one_of_pos h1x; linarith
      have hnonneg : 0 ≤ -Real.log (1 - x) - x := by linarith
      exact mul_nonneg (by linarith [hx.1]) hnonneg
  have hgr : 0 ≤ g r := by
    rw [← hg0]
    exact hmono (Set.left_mem_Icc.mpr (le_of_lt hr0)) (Set.right_mem_Icc.mpr (le_of_lt hr0))
      (le_of_lt hr0)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hmul : -(1 - r ^ 2) * Real.log (1 - r) ≤ r + r ^ 2 / 2 - 2 / 3 * r ^ 3 := by
    dsimp [g] at hgr; linarith
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hr2)
  have hlhs : -(1 - r ^ 2) * Real.log (1 - r) / r ^ 2 = -(1 / r ^ 2 - 1) * Real.log (1 - r) := by
    field_simp [ne_of_gt hr0]
  have hrhs : (r + r ^ 2 / 2 - 2 / 3 * r ^ 3) / r ^ 2 = 1 / r + 1 / 2 - 2 / 3 * r := by
    field_simp [ne_of_gt hr0]
  rwa [hlhs, hrhs] at hdiv

private lemma peak_S_le_one {k : ℕ} (hk : 2 ≤ k) :
    let sk := Real.sqrt (k : ℝ)
    sk ^ k * (sk + 1) ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-((k : ℝ) - 1) / sk - (k : ℝ) + 1) ≤ 1 := by
  intro sk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hk_pos
  have hsk_sq : sk ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  by_cases hk2 : k = 2
  · subst hk2
    have hsk_val : sk ^ 2 = 2 := by simp [sk]
    have hsk_lt : sk < 1.42 := by
      have : sk ^ 2 < (1.42 : ℝ) ^ 2 := by rw [hsk_val]; norm_num
      nlinarith
    have hsk_gt : (1.41 : ℝ) < sk := by
      have : (1.41 : ℝ) ^ 2 < sk ^ 2 := by rw [hsk_val]; norm_num
      nlinarith
    have hexp_arg : (1.7 : ℝ) ≤ 1 / sk + 1 := by
      have : (0.7 : ℝ) ≤ 1 / sk := by
        rw [le_div_iff₀ hsk_pos]; linarith
      linarith
    have hexp_ge : (5.3 : ℝ) ≤ Real.exp (1 / sk + 1) := by
      have h1 := Real.sum_le_exp_of_nonneg (x := (1.7 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      norm_num at h1
      exact le_trans (by linarith) (Real.exp_le_exp.mpr hexp_arg)
    have hlhs : sk ^ 2 * (sk + 1) ^ (2 - 1) / ((2 - 1).factorial : ℝ) *
        Real.exp (-((2 : ℕ) - 1) / sk - (2 : ℕ) + 1) =
        2 * (sk + 1) * (Real.exp (1 / sk + 1))⁻¹ := by
      rw [hsk_val, ← Real.exp_neg]
      congr 1
      · norm_num
      · congr 1; ring
    rw [hlhs, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  · have hk3 : 3 ≤ k := by omega
    have hsk_gt1 : 1 < sk := by
      have : (1 : ℝ) ^ 2 < sk ^ 2 := by rw [hsk_sq]; exact_mod_cast (by omega : 1 < k)
      nlinarith
    have hsk_sub_pos : 0 < sk - 1 := sub_pos.mpr hsk_gt1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hfac_stirl := Stirling.le_factorial_stirling (k - 1)
    have hstirl_pos : 0 < Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) *
        (((k - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k - 1) := by positivity
    have hnum_eq : sk ^ k * (sk + 1) ^ (k - 1) =
        sk * (sk / (sk - 1)) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hprod : (sk / (sk - 1)) * ((k - 1 : ℕ) : ℝ) = sk * (sk + 1) := by
        rw [hkm1_cast, ← hsk_sq]
        field_simp [ne_of_gt hsk_sub_pos]; ring
      calc sk ^ k * (sk + 1) ^ (k - 1)
          = sk * (sk * (sk + 1)) ^ (k - 1) := by
              rw [mul_pow, ← mul_assoc, ← pow_succ', ← hk1]
        _ = sk * ((sk / (sk - 1)) * ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by rw [hprod]
        _ = sk * (sk / (sk - 1)) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) := by rw [mul_pow]; ring
    have hstep1 : sk ^ k * (sk + 1) ^ (k - 1) / ((k - 1).factorial : ℝ) *
        Real.exp (-((k : ℝ) - 1) / sk - (k : ℝ) + 1) ≤
        (sk / (sk - 1)) ^ (k - 1) * Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) *
          Real.exp (-sk + 1 / sk) := by
      have hdiv_le : sk ^ k * (sk + 1) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
          sk ^ k * (sk + 1) ^ (k - 1) / (Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) *
            (((k - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hstirl_pos hfac_stirl
      refine le_trans (mul_le_mul_of_nonneg_right hdiv_le (le_of_lt (Real.exp_pos _))) ?_
      have hdp : (((k - 1 : ℕ) : ℝ) / Real.exp 1) ^ (k - 1) =
          ((k - 1 : ℕ) : ℝ) ^ (k - 1) / (Real.exp 1) ^ (k - 1) := div_pow _ _ _
      rw [hnum_eq, hdp]
      have hexp_pow : (Real.exp 1) ^ (k - 1) *
          Real.exp (-((k : ℝ) - 1) / sk - (k : ℝ) + 1) = Real.exp (-sk + 1 / sk) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, mul_one, hkm1_cast]
        congr 1
        have hdiv_sk : ((k : ℝ) - 1) / sk = sk - 1 / sk := by
          rw [← hsk_sq]; field_simp [ne_of_gt hsk_pos]
        rw [neg_div, hdiv_sk]
        ring
      have hsqrt_eq : sk / Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) =
          Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) := by
        rw [Real.sqrt_div (le_of_lt hk_pos)]
      have hkm1_pow_ne : (((k - 1 : ℕ) : ℝ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (ne_of_gt hkm1_pos)
      have hpi_ne : Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hexp_ne : (Real.exp 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.exp_pos 1))
      have halg : sk * (sk / (sk - 1)) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) /
          (Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) *
            (((k - 1 : ℕ) : ℝ) ^ (k - 1) / (Real.exp 1) ^ (k - 1))) *
          Real.exp (-((k : ℝ) - 1) / sk - (k : ℝ) + 1) =
          (sk / (sk - 1)) ^ (k - 1) * (sk / Real.sqrt (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) *
          ((Real.exp 1) ^ (k - 1) * Real.exp (-((k : ℝ) - 1) / sk - (k : ℝ) + 1)) := by
        field_simp [hkm1_pow_ne, hpi_ne, hexp_ne]
      rw [halg, hsqrt_eq, hexp_pow]
    have hpow_le : (sk / (sk - 1)) ^ (k - 1) ≤ Real.exp (sk + 1 / 2 - 2 / (3 * sk)) := by
      let r := 1 / sk
      have hr0 : 0 < r := div_pos one_pos hsk_pos
      have hr1 : r < 1 := (div_lt_one hsk_pos).mpr hsk_gt1
      have hlog := log_stirling_factor_bound hr0 hr1
      have hr_sq : 1 / r ^ 2 - 1 = ((k - 1 : ℕ) : ℝ) := by
        rw [hkm1_cast, ← hsk_sq]; dsimp [r]; field_simp [ne_of_gt hsk_pos]
      have h1r : 1 - r = (sk - 1) / sk := by
        dsimp [r]; field_simp [ne_of_gt hsk_pos]
      have hlog_eq : -((k - 1 : ℕ) : ℝ) * Real.log ((sk - 1) / sk) =
          Real.log ((sk / (sk - 1)) ^ (k - 1)) := by
        rw [Real.log_pow, Real.log_div (ne_of_gt hsk_sub_pos) (ne_of_gt hsk_pos),
          Real.log_div (ne_of_gt hsk_pos) (ne_of_gt hsk_sub_pos)]
        ring
      have h1r_eq : 1 / r = sk := by dsimp [r]; field_simp [ne_of_gt hsk_pos]
      have h2r_eq : 2 / 3 * r = 2 / (3 * sk) := by dsimp [r]; ring
      rw [hr_sq, h1r, hlog_eq, h1r_eq, h2r_eq] at hlog
      rw [← Real.exp_log (pow_pos (div_pos hsk_pos hsk_sub_pos) (k - 1))]
      exact Real.exp_le_exp.mpr hlog
    have hstep2 : (sk / (sk - 1)) ^ (k - 1) *
        Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) *
        Real.exp (-sk + 1 / sk) ≤
        Real.exp (1 / 2 + 1 / (3 * sk)) *
          Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) := by
      calc (sk / (sk - 1)) ^ (k - 1) *
            Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) *
            Real.exp (-sk + 1 / sk)
          ≤ Real.exp (sk + 1 / 2 - 2 / (3 * sk)) *
            Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) *
            Real.exp (-sk + 1 / sk) := by
              gcongr
        _ = (Real.exp (sk + 1 / 2 - 2 / (3 * sk)) * Real.exp (-sk + 1 / sk)) *
            Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) := by ring
        _ = Real.exp (1 / 2 + 1 / (3 * sk)) *
            Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) := by
              rw [← Real.exp_add]; congr 2; field_simp [ne_of_gt hsk_pos]; ring
    have hsk3 : (1.73 : ℝ) < sk := by
      have : (1.73 : ℝ) ^ 2 < sk ^ 2 := by
        rw [hsk_sq]
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      nlinarith
    have hexp_bound : Real.exp (1 / 2 + 1 / (3 * sk)) ≤ 2.02 := by
      have harg : 1 / 2 + 1 / (3 * sk) ≤ 0.7 := by
        have : 1 / (3 * sk) ≤ 0.2 := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      have h7 : Real.exp (7 / 10 : ℝ) ≤ (2.02 : ℝ) := by
        have hpow : (Real.exp (7 / 10 : ℝ)) ^ 10 ≤ (2.02 : ℝ) ^ 10 := by
          rw [← Real.exp_nat_mul]
          have h10 : (10 : ℕ) * (7 / 10 : ℝ) = (7 : ℕ) * (1 : ℝ) := by norm_num
          rw [h10, Real.exp_nat_mul]
          have hlt := Real.exp_one_lt_d9
          have hpow7 : (Real.exp 1) ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt hlt) 7
          exact le_trans hpow7 (by norm_num)
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 10 ≠ 0)
        linarith
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) h7
    have hfrac_bound : (k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ)) ≤ 0.24 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hk_ratio : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 3 / 2 := by
        rw [div_le_iff₀ hkm1_pos, hkm1_cast]
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      calc (k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))
          = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) / (2 * Real.pi) := by ring
        _ ≤ (3 / 2) / (2 * 3.1415) :=
            div_le_div₀ (by norm_num) hk_ratio (by norm_num) (by linarith)
        _ ≤ 0.24 := by norm_num
    have hsqrt_bound : Real.sqrt ((k : ℝ) / (2 * Real.pi * ((k - 1 : ℕ) : ℝ))) ≤ 0.49 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    exact le_trans hstep1 (le_trans hstep2
      (le_trans (mul_le_mul hexp_bound hsqrt_bound (Real.sqrt_nonneg _) (by norm_num))
        (by norm_num)))

/-- **Section 4 Claim** (`main.tex:731–787`): for all `k ≥ 2` and `x ≥ 1`,
`e^{-kx} ∑_{i=0}^{k-1} (kx)^i / i! ≤ exp(-√k (x - (k - 1)/k))`. -/
theorem poissonTail_le_exp_sqrt {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    poissonTail k ((k : ℝ) * x) ≤ tailBoundSmooth k x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
  have hsk_lt_k : Real.sqrt (k : ℝ) < (k : ℝ) := by
    have : Real.sqrt (k : ℝ) ^ 2 < (k : ℝ) ^ 2 := by
      rw [hsk_sq]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    nlinarith
  let η : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  let R : ℝ → ℝ := fun t ↦
    Real.exp (-(k : ℝ) * t + Real.sqrt (k : ℝ) * (t - η)) *
      ∑ i ∈ Finset.range k, ((k : ℝ) * t) ^ i / (i.factorial : ℝ)
  suffices hR : R x ≤ 1 by
    simp only [poissonTail, tailBoundSmooth]
    have hpos : 0 < Real.exp (-Real.sqrt (k : ℝ) * (x - η)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hR (le_of_lt hpos)
    rw [one_mul] at hmul
    convert hmul using 1
    dsimp [R]
    rw [mul_assoc, mul_comm (∑ i ∈ Finset.range k, _), ← mul_assoc, ← Real.exp_add]
    congr 1; congr 1; ring
  have hη_le_x : η ≤ x := by
    have : η ≤ 1 := by
      dsimp [η]; rw [div_le_one hk_pos]; linarith
    linarith
  have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hR_eta : R η ≤ 1 := by
    dsimp [R]
    have hke : (k : ℝ) * η = (k : ℝ) - 1 := by dsimp [η]; field_simp [ne_of_gt hk_pos]
    rw [sub_self, mul_zero, add_zero, neg_mul, hke]
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ) - 1) (by linarith) k
    have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos (-((k : ℝ) - 1))))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hR_zero : Tendsto R atTop (𝓝 0) := by
    let c : ℝ := (k : ℝ) - Real.sqrt (k : ℝ)
    have hc : 0 < c := sub_pos.mpr hsk_lt_k
    have hrew : ∀ t, R t = Real.exp (-Real.sqrt (k : ℝ) * η) *
        ∑ i ∈ Finset.range k, ((k : ℝ) ^ i / ((i.factorial : ℝ) * c ^ i)) *
          ((c * t) ^ i * Real.exp (-(c * t))) := by
      intro t
      dsimp [R]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : Real.exp (-(k : ℝ) * t + Real.sqrt (k : ℝ) * (t - η)) =
          Real.exp (-Real.sqrt (k : ℝ) * η) * Real.exp (-(c * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      rw [hexp, mul_pow, mul_pow]
      have hc0 : c ^ i ≠ 0 := pow_ne_zero i (ne_of_gt hc)
      field_simp [hc0]
    have hrew' : R = fun t ↦ Real.exp (-Real.sqrt (k : ℝ) * η) *
        ∑ i ∈ Finset.range k, ((k : ℝ) ^ i / ((i.factorial : ℝ) * c ^ i)) *
          ((c * t) ^ i * Real.exp (-(c * t))) := funext hrew
    rw [hrew']
    have hsum : Tendsto (fun t ↦ ∑ i ∈ Finset.range k,
        ((k : ℝ) ^ i / ((i.factorial : ℝ) * c ^ i)) *
          ((c * t) ^ i * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i ∈ Finset.range k, (0 : ℝ) := (Finset.sum_const_zero).symm
      rw [h0]
      refine tendsto_range_sum k fun i _ ↦ ?_
      have hmul_t : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_id
      have hi := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hmul_t
      simpa using hi.const_mul ((k : ℝ) ^ i / ((i.factorial : ℝ) * c ^ i))
    simpa using hsum.const_mul (Real.exp (-Real.sqrt (k : ℝ) * η))
  have hR_deriv : ∀ t : ℝ, HasDerivAt R
      (Real.sqrt (k : ℝ) * Real.exp (-(k : ℝ) * t + Real.sqrt (k : ℝ) * (t - η)) *
        ((∑ i ∈ Finset.range k, ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) -
          Real.sqrt (k : ℝ) * ((k : ℝ) * t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(k : ℝ) * s + Real.sqrt (k : ℝ) * (s - η)))
        (Real.exp (-(k : ℝ) * t + Real.sqrt (k : ℝ) * (t - η)) *
          (-(k : ℝ) + Real.sqrt (k : ℝ))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ -(k : ℝ) * s + Real.sqrt (k : ℝ) * (s - η))
          (-(k : ℝ) + Real.sqrt (k : ℝ)) t := by
        have h1' := (hasDerivAt_id t).const_mul (-(k : ℝ))
        have h2' := ((hasDerivAt_id t).sub_const η).const_mul (Real.sqrt (k : ℝ))
        convert h1'.fun_add h2' using 1
        · rfl
        · ring
      exact ha.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ ∑ i ∈ Finset.range k, ((k : ℝ) * s) ^ i / (i.factorial : ℝ))
        ((k : ℝ) * ∑ i ∈ Finset.range (k - 1), ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) t := by
      have hterm : ∀ i : ℕ, HasDerivAt (fun s : ℝ ↦ ((k : ℝ) * s) ^ i / (i.factorial : ℝ))
          (if i = 0 then 0 else (k : ℝ) * ((k : ℝ) * t) ^ (i - 1) / ((i - 1).factorial : ℝ)) t := by
        intro i
        rcases i with _ | m
        · simp [hasDerivAt_const]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hd : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) * s) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * ((k : ℝ) * t) ^ m * (k : ℝ)) t := by
            have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
              simpa using (hasDerivAt_id t).const_mul (k : ℝ)
            simpa using hlin.fun_pow (m + 1)
          convert hd.div_const (((m + 1).factorial : ℕ) : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm1]
      have hsum := HasDerivAt.fun_sum (u := Finset.range k) fun i _ ↦ hterm i
      convert hsum using 1
      have hshift : k = (k - 1) + 1 := by omega
      rw [hshift, Finset.sum_range_succ', Finset.mul_sum]
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hprod := h1.fun_mul h2
    convert hprod using 1
    have hsplit : ∑ i ∈ Finset.range k, ((k : ℝ) * t) ^ i / (i.factorial : ℝ) =
        (∑ i ∈ Finset.range (k - 1), ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) +
          ((k : ℝ) * t) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      rw [← Finset.sum_range_succ (fun i ↦ ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) (k - 1),
        Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [hsplit]
    ring_nf
    rw [hsk_sq]
  by_contra hgt
  push Not at hgt
  have hev : ∀ᶠ t in atTop, R t < 1 := hR_zero.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let M := max (x + 1) (max M₀ (η + 1))
  have hηM : η ≤ M := le_trans (by linarith) (le_max_right _ _ |>.trans (le_max_right _ _))
  have hxM : x ∈ Set.Icc η M := ⟨hη_le_x, le_trans (by linarith) (le_max_left _ _)⟩
  have hR_cont : Continuous R := by
    have h1 : Continuous fun t : ℝ ↦ Real.exp (-(k : ℝ) * t + Real.sqrt (k : ℝ) * (t - η)) := by
      fun_prop
    have h2 : ∀ m : ℕ, Continuous fun t : ℝ ↦
        ∑ i ∈ Finset.range m, ((k : ℝ) * t) ^ i / (i.factorial : ℝ) := by
      intro m
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
      | succ m ih =>
        have : (fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1), ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) =
            fun t ↦ (∑ i ∈ Finset.range m, ((k : ℝ) * t) ^ i / (i.factorial : ℝ)) +
              ((k : ℝ) * t) ^ m / (m.factorial : ℝ) := by ext t; exact Finset.sum_range_succ _ m
        rw [this]; exact ih.add (by fun_prop)
    exact h1.mul (h2 k)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x, hxM⟩ hR_cont.continuousOn
  have hRx₀_gt1 : 1 < R x₀ := lt_of_lt_of_le hgt (hx₀_max hxM)
  have hx₀_gt_η : η < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq ↦ by
    subst heq; linarith
  have hx₀_lt_M : x₀ < M := lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by
    have hRM : R M < 1 := hM₀ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [heq] at hRx₀_gt1; linarith
  have hloc : IsLocalMax R x₀ :=
    hx₀_max.isLocalMax (Icc_mem_nhds hx₀_gt_η hx₀_lt_M)
  have hd0 : deriv R x₀ = 0 := hloc.deriv_eq_zero
  rw [(hR_deriv x₀).deriv] at hd0
  have hfac_pos : 0 < Real.sqrt (k : ℝ) * Real.exp (-(k : ℝ) * x₀ + Real.sqrt (k : ℝ) * (x₀ - η)) :=
    mul_pos hsk_pos (Real.exp_pos _)
  have hsum_eq : ∑ i ∈ Finset.range k, ((k : ℝ) * x₀) ^ i / (i.factorial : ℝ) =
      Real.sqrt (k : ℝ) * ((k : ℝ) * x₀) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
    rcases mul_eq_zero.mp hd0 with h0 | h0
    · exact absurd h0 (ne_of_gt hfac_pos)
    · linarith
  have hx₀_pos : 0 < x₀ := lt_of_le_of_lt (by
    dsimp [η]; exact div_nonneg (by linarith) (le_of_lt hk_pos)) hx₀_gt_η
  let t₀ : ℝ := ((k : ℝ) - 1) / ((k : ℝ) - Real.sqrt (k : ℝ))
  have ht₀_pos : 0 < t₀ :=
    div_pos (by linarith) (sub_pos.mpr hsk_lt_k)
  have hu_le : (x₀ / t₀) * Real.exp (1 - x₀ / t₀) ≤ 1 := by
    have h1 := Real.add_one_le_exp (x₀ / t₀ - 1)
    have hpos : 0 < Real.exp (1 - x₀ / t₀) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right (by linarith : x₀ / t₀ ≤ Real.exp (x₀ / t₀ - 1))
      (le_of_lt hpos)
    rwa [← Real.exp_add, show x₀ / t₀ - 1 + (1 - x₀ / t₀) = 0 by ring, Real.exp_zero] at hmul
  have hpow_le : ((x₀ / t₀) * Real.exp (1 - x₀ / t₀)) ^ (k - 1) ≤ 1 := by
    have hnn : 0 ≤ (x₀ / t₀) * Real.exp (1 - x₀ / t₀) := by positivity
    simpa using pow_le_pow_left₀ hnn hu_le (k - 1)
  have hkt₀ : (k : ℝ) * t₀ = Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + 1) := by
    dsimp [t₀]
    have hden : (k : ℝ) - Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hsk_lt_k)
    rw [mul_div_assoc', div_eq_iff hden]
    nlinarith [hsk_sq]
  have hSt₀_eq : Real.sqrt (k : ℝ) * ((k : ℝ) * t₀) ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η)) =
      Real.sqrt (k : ℝ) ^ k * (Real.sqrt (k : ℝ) + 1) ^ (k - 1) / ((k - 1).factorial : ℝ) *
        Real.exp (-((k : ℝ) - 1) / Real.sqrt (k : ℝ) - (k : ℝ) + 1) := by
    rw [hkt₀, mul_pow, ← mul_assoc, ← pow_succ', show (k - 1) + 1 = k by omega]
    congr 2
    have h1 : (-(k : ℝ) + Real.sqrt (k : ℝ)) * t₀ = -((k : ℝ) - 1) := by
      dsimp [t₀]
      have hden : (k : ℝ) - Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hsk_lt_k)
      field_simp [hden]; ring
    have h2 : Real.sqrt (k : ℝ) * η = ((k : ℝ) - 1) / Real.sqrt (k : ℝ) := by
      dsimp [η]
      field_simp [ne_of_gt hk_pos, ne_of_gt hsk_pos]
      rw [hsk_sq]
    rw [neg_div]
    linarith
  have hRx₀_eq : R x₀ =
      Real.sqrt (k : ℝ) * ((k : ℝ) * t₀) ^ (k - 1) / ((k - 1).factorial : ℝ) *
        Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η)) *
        ((x₀ / t₀) * Real.exp (1 - x₀ / t₀)) ^ (k - 1) := by
    dsimp [R]
    rw [hsum_eq]
    conv_rhs => arg 2; rw [mul_pow, ← Real.exp_nat_mul]
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hexp_eq : Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η)) *
        Real.exp (((k - 1 : ℕ) : ℝ) * (1 - x₀ / t₀)) =
        Real.exp (-(k : ℝ) * x₀ + Real.sqrt (k : ℝ) * (x₀ - η)) := by
      rw [← Real.exp_add, hkm1_cast]
      congr 1
      have h1 : ((k : ℝ) - 1) * (1 - x₀ / t₀) = ((k : ℝ) - Real.sqrt (k : ℝ)) * (t₀ - x₀) := by
        dsimp [t₀]
        have hden : (k : ℝ) - Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hsk_lt_k)
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hden, hkm1]
      linarith
    have hxpow : ((k : ℝ) * x₀) ^ (k - 1) = ((k : ℝ) * t₀) ^ (k - 1) * (x₀ / t₀) ^ (k - 1) := by
      rw [← mul_pow]; congr 1; field_simp [ne_of_gt ht₀_pos]
    rw [hxpow, ← hexp_eq]; ring
  have hSt₀_le1 : Real.sqrt (k : ℝ) * ((k : ℝ) * t₀) ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η)) ≤ 1 := by
    rw [hSt₀_eq]
    exact peak_S_le_one hk
  have hSt₀_nn : 0 ≤ Real.sqrt (k : ℝ) * ((k : ℝ) * t₀) ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η)) := by positivity
  have hRx₀_le1 : R x₀ ≤ 1 := by
    rw [hRx₀_eq]
    calc _ ≤ (Real.sqrt (k : ℝ) * ((k : ℝ) * t₀) ^ (k - 1) / ((k - 1).factorial : ℝ) *
            Real.exp (-(k : ℝ) * t₀ + Real.sqrt (k : ℝ) * (t₀ - η))) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le hSt₀_nn
      _ ≤ 1 := by linarith
  linarith

/-! ### Theorem 2.2: Properties and Bernoulli Sum Bound -/

/-- `P^k_{\mathrm{smooth}}(x) ≤ 1` for all `k ≥ 1` and `x ≥ 1`. -/
theorem tailBoundSmooth_le_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    tailBoundSmooth k x ≤ 1 := by
  simp only [tailBoundSmooth]
  rw [Real.exp_le_one_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have harg : 0 ≤ x - ((k : ℝ) - 1) / (k : ℝ) := by
    have : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
    linarith
  nlinarith

/-- `0 ≤ P^k(x)` for all `k` and `x`. -/
theorem tailBoundFn_nonneg (k : ℕ) (x : ℝ) : 0 ≤ tailBoundFn k x := by
  simp only [tailBoundFn]
  split_ifs
  · exact le_of_lt (Real.exp_pos _)
  · exact zero_le_one

/-- `P^k(x) ≤ 1` for all `k ≥ 1` and `x` (Section 2.3 property 3). -/
theorem tailBoundFn_le_one {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : tailBoundFn k x ≤ 1 := by
  simp only [tailBoundFn]
  split_ifs with h
  · exact tailBoundSmooth_le_one hk (le_of_lt h)
  · exact le_rfl

/-- `P^k_{\mathrm{smooth}}` is antitone on `ℝ`. -/
theorem tailBoundSmooth_antitone (k : ℕ) : Antitone (tailBoundSmooth k) := by
  intro x y hxy
  simp only [tailBoundSmooth]
  apply Real.exp_le_exp.mpr
  have hsk : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- `P^k` is non-increasing on `ℝ` (Section 2.3 property 1). -/
theorem tailBoundFn_antitone {k : ℕ} (hk : 1 ≤ k) : Antitone (tailBoundFn k) := by
  intro x y hxy
  simp only [tailBoundFn]
  split_ifs with hy hx hx
  · exact tailBoundSmooth_antitone k hxy
  · exact tailBoundSmooth_le_one hk (le_of_lt hy)
  · exfalso; linarith
  · exact le_rfl

/-- `P^k_{\mathrm{smooth}}` is convex on `ℝ`. -/
theorem tailBoundSmooth_convexOn (k : ℕ) : ConvexOn ℝ Set.univ (tailBoundSmooth k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [tailBoundSmooth, smul_eq_mul]
  have hlin : -Real.sqrt (k : ℝ) * ((a * x + b * y) - ((k : ℝ) - 1) / (k : ℝ)) =
      a * (-Real.sqrt (k : ℝ) * (x - ((k : ℝ) - 1) / (k : ℝ))) +
      b * (-Real.sqrt (k : ℝ) * (y - ((k : ℝ) - 1) / (k : ℝ))) := by
    calc -Real.sqrt (k : ℝ) * ((a * x + b * y) - ((k : ℝ) - 1) / (k : ℝ))
        = -Real.sqrt (k : ℝ) * ((a * x + b * y) - (a + b) * (((k : ℝ) - 1) / (k : ℝ))) := by
            rw [hab, one_mul]
      _ = _ := by ring
  rw [hlin]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- `P^k` is convex on `[1, ∞)` for all `k ≥ 1` (Section 2.3 property 1). -/
theorem tailBoundFn_convexOn {k : ℕ} (hk : 1 ≤ k) : ConvexOn ℝ (Set.Ici 1) (tailBoundFn k) := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hle : ∀ z ∈ Set.Ici (1 : ℝ), tailBoundSmooth k z ≤ tailBoundFn k z := by
    intro z hz
    simp only [tailBoundFn]
    split_ifs
    · exact le_rfl
    · exact tailBoundSmooth_le_one hk hz
  by_cases hxy : 1 < a * x + b * y
  · have h1 : tailBoundFn k (a * x + b * y) = tailBoundSmooth k (a * x + b * y) := by
      simp [tailBoundFn, hxy]
    rw [h1]
    have hconv := (tailBoundSmooth_convexOn k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact le_trans hconv (add_le_add (mul_le_mul_of_nonneg_left (hle x hx) ha)
      (mul_le_mul_of_nonneg_left (hle y hy) hb))
  · have heq : a * x + b * y = 1 := le_antisymm (not_lt.mp hxy) (by
      have hx1 : (1 : ℝ) ≤ x := hx
      have hy1 : (1 : ℝ) ≤ y := hy
      nlinarith)
    have hax : a * (x - 1) = 0 := by nlinarith [show (1 : ℝ) ≤ x from hx, show (1 : ℝ) ≤ y from hy]
    have hby : b * (y - 1) = 0 := by nlinarith [show (1 : ℝ) ≤ x from hx, show (1 : ℝ) ≤ y from hy]
    have hA : a * tailBoundFn k x = a := by
      rcases mul_eq_zero.mp hax with rfl | hx1
      · simp
      · have : x = 1 := by linarith
        simp [this, tailBoundFn]
    have hB : b * tailBoundFn k y = b := by
      rcases mul_eq_zero.mp hby with rfl | hy1
      · simp
      · have : y = 1 := by linarith
        simp [this, tailBoundFn]
    rw [heq, hA, hB, hab]
    simp [tailBoundFn]

/-- Section 2.3 property 2 (at `x = 1`): `P^1(1) < P^2(1) < P^3(1) < …` for the smooth branch. -/
theorem tailBoundSmooth_strictMono_at_one {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    tailBoundSmooth k₁ 1 < tailBoundSmooth k₂ 1 := by
  simp only [tailBoundSmooth]
  apply Real.exp_lt_exp.mpr
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have h1 : -Real.sqrt (k₁ : ℝ) * (1 - ((k₁ : ℝ) - 1) / (k₁ : ℝ)) =
      -(1 / Real.sqrt (k₁ : ℝ)) := by
    have hsq := Real.sq_sqrt (le_of_lt hk₁_pos)
    field_simp [ne_of_gt hk₁_pos, ne_of_gt (Real.sqrt_pos.mpr hk₁_pos)]
    nlinarith
  have h2 : -Real.sqrt (k₂ : ℝ) * (1 - ((k₂ : ℝ) - 1) / (k₂ : ℝ)) =
      -(1 / Real.sqrt (k₂ : ℝ)) := by
    have hsq := Real.sq_sqrt (le_of_lt hk₂_pos)
    field_simp [ne_of_gt hk₂_pos, ne_of_gt (Real.sqrt_pos.mpr hk₂_pos)]
    nlinarith
  rw [h1, h2]
  have hsq_lt : Real.sqrt (k₁ : ℝ) < Real.sqrt (k₂ : ℝ) :=
    Real.sqrt_lt_sqrt (le_of_lt hk₁_pos) (by exact_mod_cast hlt)
  have hinv : 1 / Real.sqrt (k₂ : ℝ) < 1 / Real.sqrt (k₁ : ℝ) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hk₁_pos) hsq_lt
  linarith

/-- Section 2.3 property 2 (at `x = 2`): `P^1(2) > P^2(2) > P^3(2) > …` for the smooth branch. -/
theorem tailBoundSmooth_strictAnti_at_two {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    tailBoundSmooth k₂ 2 < tailBoundSmooth k₁ 2 := by
  simp only [tailBoundSmooth]
  apply Real.exp_lt_exp.mpr
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have h1 : -Real.sqrt (k₁ : ℝ) * (2 - ((k₁ : ℝ) - 1) / (k₁ : ℝ)) =
      -(Real.sqrt (k₁ : ℝ) + 1 / Real.sqrt (k₁ : ℝ)) := by
    have hsq := Real.sq_sqrt (le_of_lt hk₁_pos)
    field_simp [ne_of_gt hk₁_pos, ne_of_gt (Real.sqrt_pos.mpr hk₁_pos)]
    nlinarith
  have h2 : -Real.sqrt (k₂ : ℝ) * (2 - ((k₂ : ℝ) - 1) / (k₂ : ℝ)) =
      -(Real.sqrt (k₂ : ℝ) + 1 / Real.sqrt (k₂ : ℝ)) := by
    have hsq := Real.sq_sqrt (le_of_lt hk₂_pos)
    field_simp [ne_of_gt hk₂_pos, ne_of_gt (Real.sqrt_pos.mpr hk₂_pos)]
    nlinarith
  rw [h1, h2]
  have hs1 : 1 ≤ Real.sqrt (k₁ : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hk₁_pos)]; norm_num; exact_mod_cast hk₁
  have hs_lt : Real.sqrt (k₁ : ℝ) < Real.sqrt (k₂ : ℝ) :=
    Real.sqrt_lt_sqrt (le_of_lt hk₁_pos) (by exact_mod_cast hlt)
  have hdiff : (Real.sqrt (k₂ : ℝ) + 1 / Real.sqrt (k₂ : ℝ)) -
      (Real.sqrt (k₁ : ℝ) + 1 / Real.sqrt (k₁ : ℝ)) =
      (Real.sqrt (k₂ : ℝ) - Real.sqrt (k₁ : ℝ)) *
        (1 - 1 / (Real.sqrt (k₁ : ℝ) * Real.sqrt (k₂ : ℝ))) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hk₁_pos), ne_of_gt (Real.sqrt_pos.mpr hk₂_pos)]
    ring
  have hprod_gt1 : 1 < Real.sqrt (k₁ : ℝ) * Real.sqrt (k₂ : ℝ) := by nlinarith
  have hpos : 0 < (Real.sqrt (k₂ : ℝ) - Real.sqrt (k₁ : ℝ)) *
      (1 - 1 / (Real.sqrt (k₁ : ℝ) * Real.sqrt (k₂ : ℝ))) :=
    mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr ((div_lt_one (by linarith)).mpr hprod_gt1))
  linarith

/-- Smooth tail bound for `poissonBinomialMeasure` whenever `k * x ≤ ∑ p_i` and `x ≥ 1`. -/
theorem poissonBinomialMeasure_real_Iic_le_tailBoundSmooth {ι : Type*} [Fintype ι]
    (q : ι → unitInterval) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (hmean : (k : ℝ) * x ≤ ∑ v : ι, (q v : ℝ)) :
    (TauCeti.Probability.poissonBinomialMeasure q).real (Set.Iic (k - 1)) ≤
      tailBoundSmooth k x := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let q' : Fin (Fintype.card ι) → unitInterval := q ∘ e
  have hsum : ∑ i : Fin (Fintype.card ι), (q' i : ℝ) = ∑ v : ι, (q v : ℝ) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hmeas_eq : (TauCeti.Probability.poissonBinomialMeasure q).real (Set.Iic (k - 1)) =
      (TauCeti.Probability.poissonBinomialMeasure q').real (Set.Iic (k - 1)) := by
    rw [Measure.real, Measure.real,
      TauCeti.Probability.poissonBinomialMeasure_apply,
      TauCeti.Probability.poissonBinomialMeasure_apply]
    congr 1
    refine (Finset.sum_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_ ?_).symm
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic,
        Finset.card_map] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ h; exact Finset.map_injective e.toEmbedding h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic] at ht
      refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic, Finset.card_map]
        exact ht
      · ext v; simp
    · intro s _
      congr 1
      classical
      rw [TauCeti.Probability.poissonBinomialWeight_def,
        TauCeti.Probability.poissonBinomialWeight_def]
      congr 1
      · exact (Finset.prod_map s e.toEmbedding (fun v ↦ unitInterval.toNNReal (q v))).symm
      · have hcompl : (s.map e.toEmbedding)ᶜ = sᶜ.map e.toEmbedding := by
          ext v; simp
        rw [hcompl]
        exact (Finset.prod_map sᶜ e.toEmbedding
          (fun v ↦ unitInterval.toNNReal (unitInterval.symm (q v)))).symm
  rw [hmeas_eq, poissonBinomialMeasure_real_Iic_eq_pbLowerTail]
  set μ := ∑ i : Fin (Fintype.card ι), (q' i : ℝ)
  have hk_le_μ : (k : ℝ) ≤ μ := by
    have hk1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_left hx hk1
      _ ≤ μ := by rwa [hsum]
  have hcμ : ((k - 1 : ℕ) : ℝ) + 1 ≤ μ := by
    rw [Nat.cast_sub hk, Nat.cast_one]; linarith
  have h1 := hoeffding_lower_tail (fun i ↦ (q' i).2.1) (fun i ↦ (q' i).2.2) hcμ
  have hμn : μ ≤ (Fintype.card ι : ℝ) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ (q' i).2.2
    simpa using this
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2 := binomTail_le_poissonTail hk
    ((div_le_one hn_pos).mpr hμn)
    (by rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)])
  rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at h2
  have hx' : x ≤ μ / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [le_div_iff₀ hk_pos, mul_comm]; rwa [← hsum] at hmean
  have h3 : poissonTail k μ ≤ tailBoundSmooth k (μ / (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkx : (k : ℝ) * (μ / (k : ℝ)) = μ := mul_div_cancel₀ μ (ne_of_gt hk_pos)
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [poissonTail, tailBoundSmooth, Finset.sum_range_one, Nat.cast_one, pow_zero,
        Nat.factorial_zero, div_one, mul_one, Real.sqrt_one, sub_self, sub_zero,
        neg_mul, one_mul]
      exact le_rfl
    · conv_lhs => rw [← hkx]
      exact poissonTail_le_exp_sqrt hk2 (le_trans hx hx')
  exact le_trans (le_trans (le_trans h1 h2) h3) (tailBoundSmooth_antitone k hx')

/-- **Theorem 2.2**: for any finite sum `S = ∑_{v ∈ ι} Y_v` of
independent Bernoulli random variables with `E[S] = k x` (and in fact whenever `k x ≤ E[S]`),
`P^k(x)` is a non-increasing (on `ℝ`) and convex (on `[1, ∞)`) upper bound on `Pr[S ≤ k - 1]`. -/
theorem thm_newtailbound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℕ} {q : ι → unitInterval}
    (hindep : iIndepFun Y P) (hY : ∀ v, HasLaw (Y v) Ber((1 : ℕ), 0, q v) P)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hmean : (k : ℝ) * x ≤ ∑ v : ι, (q v : ℝ)) :
    Antitone (tailBoundFn k) ∧ ConvexOn ℝ (Set.Ici 1) (tailBoundFn k) ∧
      P.real {ω | ∑ v, Y v ω ≤ k - 1} ≤ tailBoundFn k x := by
  refine ⟨tailBoundFn_antitone hk, tailBoundFn_convexOn hk, ?_⟩
  simp only [tailBoundFn]
  split_ifs with hx
  · have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hY
    have hprob : P.real {ω | ∑ v, Y v ω ≤ k - 1} =
        (TauCeti.Probability.poissonBinomialMeasure q).real (Set.Iic (k - 1)) := by
      have hpre : {ω | ∑ v, Y v ω ≤ k - 1} = (fun ω ↦ ∑ v, Y v ω) ⁻¹' Set.Iic (k - 1) := rfl
      rw [hpre, ← hlaw.map_eq, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
    rw [hprob]
    exact poissonBinomialMeasure_real_Iic_le_tailBoundSmooth q hk (le_of_lt hx) hmean
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))

end Papers.arxiv_2605_10031
