module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "A generalization of
   the Erdős-Sierpiński conjecture", arXiv:2605.21524v1, https://arxiv.org/abs/2605.21524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21524.PeriodicModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantitative Upper Bound and Natural Density Zero (`Main Theorem` / `Theorem 3.1`)

This module formalizes the parameter optimization, asymptotic dominance analysis, main quantitative
upper bound $A_k(x) \ll_k \frac{x}{\sqrt{\log \log \log x}}$ (`Main Theorem` / `Theorem 3.1`),
and zero natural density corollary from Sections 1 and 3 of `arXiv:2605.21524`, proved under
standard Lean axioms:

1. **Optimal truncation and error parameters**:
   `paramR x := ⌊log (log (log x))⌋₊`, `paramY x := log x / (3 * log (log x))`, and
   `paramEps x := 1 / (13 * paramY x)`.
2. **Asymptotic evaluation of the effective prime set and error terms**:
   - `tendsto_paramY_atTop` and `tendsto_paramR_atTop`.
   - `eventually_effectivePrimes_eq`: $\mathcal{P}^* = \{5 \le p \le y\}$ for large $x$.
   - Eventual dominance of $(\log \log \log x)^{-1/2}$ over the Petrov concentration term,
     $E_0$, $E_1$, $E_2$, and the periodic remainder $\exp(1.02 r y) / x$.
3. **Main quantitative bound and natural density zero**:
   - `exists_erdosSierpinskiGenCount_le_div_sqrt_log_log_log`: explicit eventual bound
     $A_k(x) \le C \frac{x}{\sqrt{\log \log \log x}}$ for all integers $k \ge 2$.
   - `isBigO_erdosSierpinskiGenCount`: asymptotic $O(x / \sqrt{\log \log \log x})$ bound.
   - `tendsto_erdosSierpinskiGenCount_div_zero`,
     `hasAsymptoticDensity_erdosSierpinskiGenSet_zero`, and
     `upperAsymptoticDensity_erdosSierpinskiGenSet_eq_zero`: zero asymptotic natural density
     $\bar{d}(A_k) = d(A_k) = 0$ for all integers $k \ge 2$.

## Main declarations

- `paramR`, `paramY`, `paramEps`, `tendsto_paramY_atTop`, `tendsto_paramR_atTop`,
  `eventually_effectivePrimes_eq`
- `mainTheoremConst`, `mainTheoremConst_pos`,
  `eventually_erdosSierpinskiGenCount_le_div_sqrt_log_log_log`,
  `exists_erdosSierpinskiGenCount_le_div_sqrt_log_log_log`, `isBigO_erdosSierpinskiGenCount`
- `tendsto_erdosSierpinskiGenCount_div_zero`,
  `hasAsymptoticDensity_erdosSierpinskiGenSet_zero`,
  `upperAsymptoticDensity_erdosSierpinskiGenSet_eq_zero`

## Source correspondence

- `arXiv:2605.21524`, Section 1 (`Main Theorem` and zero natural density consequence).
- `arXiv:2605.21524`, Section 3 (`Theorem 3.1`, choices of $r(x)$, $y(x)$, $\varepsilon(x)$,
  asymptotic evaluation of all five terms, and $\bar{d}(A_k) = 0$).
-/

@[expose] public section

open Asymptotics Filter Finset ProbabilityTheory Real
open scoped Topology

namespace Papers.arxiv_2605_21524

/-! ### 1. Parameter Choices $r(x)$, $y(x)$, $\varepsilon(x)$ and Growth Estimates -/

section ParameterAsymptotics

/-- Prime-exponent truncation parameter $r(x) := \lfloor \log \log \log x \rfloor$. -/
noncomputable def paramR (x : ℝ) : ℕ :=
  ⌊Real.log (Real.log (Real.log x))⌋₊

/-- Prime cutoff parameter $y(x) := \frac{\log x}{3 \log \log x}$. -/
noncomputable def paramY (x : ℝ) : ℝ :=
  Real.log x / (3 * Real.log (Real.log x))

/-- Error tolerance parameter $\varepsilon(x) := \frac{1}{13 y(x)}$. -/
noncomputable def paramEps (x : ℝ) : ℝ :=
  1 / (13 * paramY x)

private lemma tendsto_log_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma log_le_rpow_half_of_le {u : ℝ} (hu : 256 ≤ u) :
    Real.log u ≤ u ^ ((1 / 2 : ℝ)) := by
  have hu_pos : 0 < u := by linarith
  set q := u ^ ((1 / 4 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hu_pos _
  have h4_le_q : (4 : ℝ) ≤ q := by
    have h256 : (256 : ℝ) ^ ((1 / 4 : ℝ)) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h256]
    exact Real.rpow_le_rpow (by norm_num) hu (by norm_num)
  have hlog_u : Real.log u = 4 * Real.log q := by
    have hu_eq : u = q ^ (4 : ℝ) := by
      dsimp only [q]
      rw [← Real.rpow_mul hu_pos.le]
      norm_num
    conv_lhs => rw [hu_eq, Real.log_rpow hq_pos]
  have hlog_q : Real.log q ≤ q := (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
  have hq_sq : q * q = u ^ ((1 / 2 : ℝ)) := by
    dsimp only [q]
    rw [← Real.rpow_add hu_pos]
    norm_num
  calc Real.log u = 4 * Real.log q := hlog_u
    _ ≤ 4 * q := by linarith
    _ ≤ q * q := by nlinarith
    _ = u ^ ((1 / 2 : ℝ)) := hq_sq

private lemma eventually_log_le_rpow_half :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((1 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (256 : ℝ)] with x hx
  exact log_le_rpow_half_of_le hx

private lemma eventually_log_log_le_rpow_half :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ (Real.log x) ^ ((1 / 2 : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 256] with x hx
  exact log_le_rpow_half_of_le hx

private lemma eventually_third_rpow_half_le_paramY :
    ∀ᶠ x : ℝ in atTop, (1 / 3 : ℝ) * (Real.log x) ^ ((1 / 2 : ℝ)) ≤ paramY x := by
  filter_upwards [eventually_log_log_le_rpow_half,
    tendsto_log_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hll hll_pos hl_pos
  have hden_pos : 0 < 3 * Real.log (Real.log x) := by linarith
  rw [paramY, le_div_iff₀ hden_pos]
  have hsplit : Real.log x = (Real.log x) ^ ((1 / 2 : ℝ)) * (Real.log x) ^ ((1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hl_pos]
    norm_num
  have hrpow_nonneg : 0 ≤ (Real.log x) ^ ((1 / 2 : ℝ)) := Real.rpow_nonneg hl_pos.le _
  have h1 : (1 / 3 : ℝ) * (Real.log x) ^ ((1 / 2 : ℝ)) * (3 * Real.log (Real.log x)) =
      (Real.log x) ^ ((1 / 2 : ℝ)) * Real.log (Real.log x) := by ring
  rw [h1]
  conv_rhs => rw [hsplit]
  exact mul_le_mul_of_nonneg_left hll hrpow_nonneg

/-- `paramY x → ∞` as `x → ∞`. -/
theorem tendsto_paramY_atTop : Tendsto paramY atTop atTop := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 3 : ℝ) * (Real.log x) ^ ((1 / 2 : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop)
  exact tendsto_atTop_mono' atTop eventually_third_rpow_half_le_paramY hlim

/-- `paramR x → ∞` as `x → ∞`. -/
theorem tendsto_paramR_atTop : Tendsto paramR atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_log_log_log_atTop

/-- With $\varepsilon(x) = \frac{1}{13 y(x)}$, for sufficiently large $x$ the effective prime set
$\mathcal{P}^*$ coincides with $\{p \in [5, \lfloor y(x) \rfloor] : p.\mathrm{Prime}\}$. -/
theorem eventually_effectivePrimes_eq :
    ∀ᶠ x : ℝ in atTop,
      effectivePrimes (paramY x) (paramEps x) = (Icc 5 ⌊paramY x⌋₊).filter Nat.Prime := by
  filter_upwards [tendsto_paramY_atTop.eventually_gt_atTop 0] with x hy
  have heps : 1 / (13 * paramEps x) = paramY x := by
    rw [paramEps]
    field_simp [hy.ne']
  ext p
  simp only [mem_effectivePrimes, heps, mem_filter, mem_Icc]
  refine ⟨fun ⟨hple, hp, hp5, _⟩ ↦ ⟨⟨hp5, hple⟩, hp⟩, fun ⟨⟨hp5, hple⟩, hp⟩ ↦ ?_⟩
  refine ⟨hple, hp, hp5, ?_⟩
  exact (Nat.cast_le.mpr hple).trans (Nat.floor_le hy.le)

end ParameterAsymptotics

/-! ### 2. Asymptotic Dominance and Main Quantitative Theorem (`Theorem 3.1`) -/

section MainQuantitativeBound

/-- Explicit universal constant in the asymptotic bound
$A_k(x) \le C \frac{x}{\sqrt{\log \log \log x}}$. -/
noncomputable def mainTheoremConst : ℝ :=
  Real.sqrt 2 * kolmogorovRogozinConst + 13 + 6656 * Real.log 4 + 13

/-- `mainTheoremConst` is strictly positive. -/
theorem mainTheoremConst_pos : 0 < mainTheoremConst := by
  have hKR : 0 < kolmogorovRogozinConst := kolmogorovRogozinConst_pos
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  dsimp only [mainTheoremConst]
  positivity

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : 1 < Real.log 4 := by
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma eventually_log_paramY_ge :
    ∀ᶠ x : ℝ in atTop, (1 / 4 : ℝ) * Real.log (Real.log x) ≤ Real.log (paramY x) := by
  filter_upwards [eventually_third_rpow_half_le_paramY,
    tendsto_log_log_atTop.eventually_ge_atTop (4 * Real.log 3),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hy hll hl_pos
  have hrpow_pos : 0 < (Real.log x) ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos hl_pos _
  have hlog_le : Real.log ((1 / 3 : ℝ) * (Real.log x) ^ ((1 / 2 : ℝ))) ≤ Real.log (paramY x) :=
    Real.log_le_log (by positivity) hy
  have hlog_eq : Real.log ((1 / 3 : ℝ) * (Real.log x) ^ ((1 / 2 : ℝ))) =
      (1 / 2 : ℝ) * Real.log (Real.log x) - Real.log 3 := by
    rw [Real.log_mul (by norm_num) hrpow_pos.ne', Real.log_rpow hl_pos, one_div, Real.log_inv]
    ring
  linarith

private lemma eventually_log_log_paramY_ge :
    ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log (paramY x)) := by
  filter_upwards [eventually_log_paramY_ge,
    tendsto_log_log_atTop.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop.eventually_ge_atTop (2 * Real.log 4)] with x hly hll_pos hlll
  have hlog_le : Real.log ((1 / 4 : ℝ) * Real.log (Real.log x)) ≤
      Real.log (Real.log (paramY x)) :=
    Real.log_le_log (by positivity) hly
  have hlog_eq : Real.log ((1 / 4 : ℝ) * Real.log (Real.log x)) =
      Real.log (Real.log (Real.log x)) - Real.log 4 := by
    rw [Real.log_mul (by norm_num) hll_pos.ne', one_div, Real.log_inv]
    ring
  linarith

/-- Eventual quantitative bound (`Theorem 3.1` / `Main Theorem` of `arXiv:2605.21524v1`): for any
integer `2 ≤ k`, eventually as `x → ∞`,
`erdosSierpinskiGenCount k x ≤
  mainTheoremConst * (x / Real.sqrt (Real.log (Real.log (Real.log x))))`. -/
theorem eventually_erdosSierpinskiGenCount_le_div_sqrt_log_log_log {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ x : ℝ in atTop,
      (erdosSierpinskiGenCount k x : ℝ) ≤
        mainTheoremConst * (x / Real.sqrt (Real.log (Real.log (Real.log x)))) := by
  have hY_gt_e : ∀ᶠ x : ℝ in atTop, Real.exp 1 < paramY x :=
    tendsto_paramY_atTop.eventually_gt_atTop (Real.exp 1)
  have hR_ge1 : ∀ᶠ x : ℝ in atTop, 1 ≤ paramR x :=
    tendsto_paramR_atTop.eventually_ge_atTop 1
  have htheta : ∀ᶠ x : ℝ in atTop, Chebyshev.theta (paramY x) < (102 / 100 : ℝ) * paramY x :=
    tendsto_paramY_atTop.eventually eventually_theta_lt_102
  have hmert : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log (paramY x)) ≤
        ∑ p ∈ (Icc 5 ⌊paramY x⌋₊).filter Nat.Prime, (2 / (p : ℝ)) :=
    tendsto_paramY_atTop.eventually eventually_log_log_le_sum_prime_Icc_five_two_div
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_log_atTop.eventually_gt_atTop 1,
    tendsto_log_log_log_atTop.eventually_gt_atTop 1,
    eventually_log_le_rpow_half,
    hY_gt_e, hR_ge1, htheta, hmert,
    eventually_effectivePrimes_eq,
    eventually_log_paramY_ge,
    eventually_log_log_paramY_ge] with
      x hx1 hl1 hll1 hlll1 hlog_half hy_gt_e hr1 htheta_y hmert_y heff_eq hly hll_y
  set L1 := Real.log x
  set L2 := Real.log L1
  set L3 := Real.log L2
  set y := paramY x
  set r := paramR x
  set ε := paramEps x
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := (Real.exp_pos 1).trans hy_gt_e
  have hε_pos : 0 < ε := by dsimp only [ε, paramEps]; positivity
  have hL3_pos : 0 < L3 := by linarith
  have hsqrtL3_pos : 0 < Real.sqrt L3 := Real.sqrt_pos.mpr hL3_pos
  have hL3_le_L2 : L3 ≤ L2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL2_le_L1 : L2 ≤ L1 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsqrtL3_le_L3 : Real.sqrt L3 ≤ L3 := by
    calc Real.sqrt L3 ≤ Real.sqrt (L3 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = L3 := Real.sqrt_sq hL3_pos.le
  have hsqrtL3_le_rpow_x : Real.sqrt L3 ≤ x ^ ((1 / 2 : ℝ)) :=
    hsqrtL3_le_L3.trans (hL3_le_L2.trans (hL2_le_L1.trans hlog_half))
  have hdiv_rpow_le : x ^ (-(1 / 2 : ℝ)) ≤ L3 ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hL3_pos.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
    refine inv_anti₀ hsqrtL3_pos ?_
    simpa [Real.sqrt_eq_rpow] using hsqrtL3_le_rpow_x
  -- 1. Decomposition Eq. (1)
  have heq1 : (erdosSierpinskiGenCount k x : ℝ) ≤
      ((errorSetE0 x ε).card : ℝ) + ((errorSetE1 x y ε).card : ℝ) +
        ((errorSetE2 x y r).card : ℝ) + ((mainSetS k x y r ε).card : ℝ) := by
    exact_mod_cast erdosSierpinskiGenCount_le_card_errorSets (by omega : 1 ≤ k) x y r hε_pos.le
  -- 2. `E_0` term bound: `1 / ε = 13 y ≤ 13 L1 ≤ 13 x ^ (1 / 2)`
  have hy_le_L1 : y ≤ L1 := by
    dsimp only [y, paramY]
    exact div_le_self (by linarith) (by linarith)
  have hE0 : ((errorSetE0 x ε).card : ℝ) ≤ 13 * x * L3 ^ (-(1 / 2 : ℝ)) := by
    have h1 : 1 / ε = 13 * y := by dsimp only [ε, paramEps, y]; field_simp [hy_pos.ne']
    have h2 : 13 * y ≤ 13 * x ^ ((1 / 2 : ℝ)) := by linarith
    have h3 : x ^ ((1 / 2 : ℝ)) = x * x ^ (-(1 / 2 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) := by norm_num
      conv_lhs => rw [hhalf, Real.rpow_add hx_pos, Real.rpow_one]
    calc ((errorSetE0 x ε).card : ℝ)
        ≤ 1 / ε := card_errorSetE0_le x hε_pos
      _ = 13 * y := h1
      _ ≤ 13 * (x * x ^ (-(1 / 2 : ℝ))) := by linarith
      _ ≤ 13 * (x * L3 ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 13 * x * L3 ^ (-(1 / 2 : ℝ)) := by ring
  -- 3. `E_1` term bound: `≤ 6656 * log 4 * x * L3 ^ (-1 / 2)`
  have hE1 : ((errorSetE1 x y ε).card : ℝ) ≤
      (6656 * Real.log 4) * x * L3 ^ (-(1 / 2 : ℝ)) := by
    have hlogy_pos : 0 < Real.log y := by linarith
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hprod_eq : ε * y * Real.log y = Real.log y / 13 := by
      calc (1 / (13 * y)) * y * Real.log y
          = (y / (13 * y)) * Real.log y := by ring
        _ = (1 / 13) * Real.log y := by
            congr 1
            rw [mul_comm 13 y, div_mul_cancel_left₀ hy_pos.ne', one_div]
        _ = Real.log y / 13 := by ring
    have hx1_le : x + 1 ≤ 2 * x := by linarith
    have hE1_raw := card_errorSetE1_le hx_pos.le hy_gt_e hε_pos
    rw [hprod_eq] at hE1_raw
    have hdiv_L2 : (64 * Real.log 4 * (x + 1)) / (Real.log y / 13) ≤
        (6656 * Real.log 4) * (x / L2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith)]
      have h1 : 64 * Real.log 4 * (x + 1) * L2 ≤
          64 * Real.log 4 * (2 * x) * (4 * Real.log y) := by
        calc 64 * Real.log 4 * (x + 1) * L2
            ≤ 64 * Real.log 4 * (2 * x) * L2 := by gcongr
          _ ≤ 64 * Real.log 4 * (2 * x) * (4 * Real.log y) := by gcongr; linarith
      linarith
    have hinv_L2 : x / L2 ≤ x * L3 ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.rpow_neg hL3_pos.le, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqrtL3_pos (hsqrtL3_le_L3.trans hL3_le_L2))
        hx_pos.le
    calc ((errorSetE1 x y ε).card : ℝ)
        ≤ (64 * Real.log 4 * (x + 1)) / (Real.log y / 13) := hE1_raw
      _ ≤ (6656 * Real.log 4) * (x / L2) := hdiv_L2
      _ ≤ (6656 * Real.log 4) * (x * L3 ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_L2 (by positivity)
      _ = (6656 * Real.log 4) * x * L3 ^ (-(1 / 2 : ℝ)) := by ring
  -- 4. `E_2` term bound: `6 * x * (1 / 2 ^ r) ≤ 12 * x * L3 ^ (-1 / 2)`
  have hE2 : ((errorSetE2 x y r).card : ℝ) ≤ 12 * x * L3 ^ (-(1 / 2 : ℝ)) := by
    have hr_gt : L3 - 1 < (r : ℝ) := Nat.sub_one_lt_floor L3
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hexp_bound : 1 / (2 : ℝ) ^ r ≤ 2 * L3 ^ (-(1 / 2 : ℝ)) := by
      have hpow_eq : (1 / (2 : ℝ) ^ r) = Real.exp (-(r : ℝ) * Real.log 2) := by
        rw [one_div, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_neg]
        ring_nf
      have hL3_eq : L3 ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * Real.log L3) := by
        rw [Real.rpow_def_of_pos hL3_pos]; ring_nf
      have hlogL3_le : Real.log L3 ≤ L3 :=
        (Real.log_le_sub_one_of_pos hL3_pos).trans (by linarith)
      have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      have hexp_ineq : -L3 * Real.log 2 ≤ -(1 / 2 : ℝ) * Real.log L3 := by
        have h1 : (1 / 2 : ℝ) * Real.log L3 ≤ L3 * Real.log 2 := by nlinarith
        linarith
      rw [hpow_eq, hL3_eq]
      calc Real.exp (-(r : ℝ) * Real.log 2)
          ≤ Real.exp (-(L3 - 1) * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (Real.log 2 + (-L3 * Real.log 2)) := by ring_nf
        _ = 2 * Real.exp (-L3 * Real.log 2) := by rw [Real.exp_add, ← h2_eq]
        _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log L3) := by
            gcongr
    calc ((errorSetE2 x y r).card : ℝ)
        ≤ 6 * x * (1 / (2 : ℝ) ^ r) := card_errorSetE2_le hx_pos.le hr1
      _ ≤ 6 * x * (2 * L3 ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = 12 * x * L3 ^ (-(1 / 2 : ℝ)) := by ring
  -- 5. Periodic remainder + Petrov concentration bound (Eq. (2) + Eq. (3))
  have hD_ge : (1 / 2 : ℝ) * L3 ≤ ∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ)) := by
    rw [heff_eq]; exact hll_y.trans hmert_y
  have hD_pos : 0 < ∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ)) := by linarith
  have hPetrov : (uniformZModMeasure (periodModulus y r)).real
      {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} ≤
      (Real.sqrt 2 * kolmogorovRogozinConst) * L3 ^ (-(1 / 2 : ℝ)) := by
    have hKR := prob_abs_periodicModelSum_sub_log_le k y hr1 hε_pos hD_pos
    have hrpow_mono : (∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ))) ^ (-(1 / 2 : ℝ)) ≤
        ((1 / 2 : ℝ) * L3) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hD_ge (by norm_num)
    have hhalf_eq : ((1 / 2 : ℝ) * L3) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt 2 * L3 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hL3_pos.le,
        show ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) = (2 : ℝ) ^ ((1 / 2 : ℝ)) by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
        ← Real.sqrt_eq_rpow]
    have hKR_pos : 0 < kolmogorovRogozinConst := kolmogorovRogozinConst_pos
    calc (uniformZModMeasure (periodModulus y r)).real
          {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε}
        ≤ kolmogorovRogozinConst *
            (∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ))) ^ (-(1 / 2 : ℝ)) := hKR
      _ ≤ kolmogorovRogozinConst * (((1 / 2 : ℝ) * L3) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_mono hKR_pos.le
      _ = (Real.sqrt 2 * kolmogorovRogozinConst) * L3 ^ (-(1 / 2 : ℝ)) := by
          rw [hhalf_eq]; ring
  have hrem : Real.exp ((102 / 100 : ℝ) * (r : ℝ) * y) ≤ x * L3 ^ (-(1 / 2 : ℝ)) := by
    have hr_le : (r : ℝ) ≤ L3 := Nat.floor_le (by linarith)
    have hprod_le : (102 / 100 : ℝ) * (r : ℝ) * y ≤ (1 / 2 : ℝ) * L1 := by
      have h1 : (r : ℝ) * y ≤ (1 / 3 : ℝ) * L1 := by
        dsimp only [y, paramY]
        have hdiv_le : L3 / L2 ≤ 1 := (div_le_one (by linarith)).mpr hL3_le_L2
        calc (r : ℝ) * (L1 / (3 * L2))
            ≤ L3 * (L1 / (3 * L2)) := mul_le_mul_of_nonneg_right hr_le (by positivity)
          _ = (1 / 3 : ℝ) * L1 * (L3 / L2) := by ring
          _ ≤ (1 / 3 : ℝ) * L1 * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
          _ = (1 / 3 : ℝ) * L1 := by ring
      linarith
    have hx_half : Real.exp ((1 / 2 : ℝ) * L1) = x ^ ((1 / 2 : ℝ)) := by
      change Real.exp ((1 / 2 : ℝ) * Real.log x) = x ^ ((1 / 2 : ℝ))
      rw [Real.rpow_def_of_pos hx_pos]; ring_nf
    have hx_split : x ^ ((1 / 2 : ℝ)) = x * x ^ (-(1 / 2 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) := by norm_num
      conv_lhs => rw [hhalf, Real.rpow_add hx_pos, Real.rpow_one]
    calc Real.exp ((102 / 100 : ℝ) * (r : ℝ) * y)
        ≤ Real.exp ((1 / 2 : ℝ) * L1) := Real.exp_le_exp.mpr hprod_le
      _ = x * x ^ (-(1 / 2 : ℝ)) := by rw [hx_half, hx_split]
      _ ≤ x * L3 ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hdiv_rpow_le hx_pos.le
  have hS : ((mainSetS k x y r ε).card : ℝ) ≤
      (Real.sqrt 2 * kolmogorovRogozinConst + 1) * x * L3 ^ (-(1 / 2 : ℝ)) := by
    have hS_raw := card_mainSetS_le_mul_prob_add_exp k hx_pos.le htheta_y.le r ε
    have hmul_p := mul_le_mul_of_nonneg_left hPetrov hx_pos.le
    linarith [show x * ((Real.sqrt 2 * kolmogorovRogozinConst) * L3 ^ (-(1 / 2 : ℝ))) +
      x * L3 ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt 2 * kolmogorovRogozinConst + 1) * x * L3 ^ (-(1 / 2 : ℝ)) by ring]
  have hrhs_eq : mainTheoremConst * (x / Real.sqrt L3) =
      (Real.sqrt 2 * kolmogorovRogozinConst + 13 + 6656 * Real.log 4 + 13) * x *
        L3 ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hL3_pos.le, mainTheoremConst]
    ring
  rw [hrhs_eq]
  linarith

/-- **Main Theorem / Theorem 3.1 (`arXiv:2605.21524`)**: For any integer `k ≥ 2`, there exist
constants `C > 0` and `X₀` such that for all `x ≥ X₀`,
`erdosSierpinskiGenCount k x ≤ C * (x / Real.sqrt (Real.log (Real.log (Real.log x))))`. -/
theorem exists_erdosSierpinskiGenCount_le_div_sqrt_log_log_log {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (erdosSierpinskiGenCount k x : ℝ) ≤
        C * (x / Real.sqrt (Real.log (Real.log (Real.log x)))) := by
  obtain ⟨X₀, hX₀⟩ :=
    eventually_atTop.mp (eventually_erdosSierpinskiGenCount_le_div_sqrt_log_log_log hk)
  exact ⟨mainTheoremConst, mainTheoremConst_pos, X₀, hX₀⟩

/-- Asymptotic `BigO` form of **Main Theorem / Theorem 3.1**: for any integer `k ≥ 2`,
$A_k(x) = O\bigl(\frac{x}{\sqrt{\log \log \log x}}\bigr)$ as $x \to \infty$. -/
theorem isBigO_erdosSierpinskiGenCount {k : ℕ} (hk : 2 ≤ k) :
    (fun x : ℝ ↦ (erdosSierpinskiGenCount k x : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x / Real.sqrt (Real.log (Real.log (Real.log x)))) := by
  refine IsBigO.of_bound mainTheoremConst ?_
  filter_upwards [eventually_erdosSierpinskiGenCount_le_div_sqrt_log_log_log hk,
    eventually_ge_atTop (0 : ℝ),
    tendsto_log_log_log_atTop.eventually_gt_atTop 0] with x hbound hx0 hlll
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hx0 (Real.sqrt_nonneg _))]
  exact hbound

end MainQuantitativeBound

/-! ### 3. Zero Natural Density Corollary (`Section 1` & `Section 3`) -/

section NaturalDensityZero

/-- For every integer `k ≥ 2`, $A_k(x) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_erdosSierpinskiGenCount_div_zero {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ (erdosSierpinskiGenCount k x : ℝ) / x) atTop (𝓝 0) := by
  have hC : 0 ≤ mainTheoremConst := mainTheoremConst_pos.le
  have hlim_rhs : Tendsto (fun x : ℝ ↦
      mainTheoremConst / Real.sqrt (Real.log (Real.log (Real.log x)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_log_log_log_atTop)
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ by positivity) ?_ hlim_rhs
  filter_upwards [eventually_erdosSierpinskiGenCount_le_div_sqrt_log_log_log hk,
    eventually_gt_atTop (0 : ℝ)] with x hbound hx_pos
  rw [div_le_iff₀ hx_pos]
  calc (erdosSierpinskiGenCount k x : ℝ)
      ≤ mainTheoremConst * (x / Real.sqrt (Real.log (Real.log (Real.log x)))) := hbound
    _ = mainTheoremConst / Real.sqrt (Real.log (Real.log (Real.log x))) * x := by ring

/-- **Zero Asymptotic Density Corollary (`arXiv:2605.21524v1`, Sections 1 & 3)**: for every integer
`k ≥ 2`, the solution set $\{n \ge 1 : \sigma(n + 1) = k \sigma(n)\}$ has asymptotic natural
density `0`. -/
theorem hasAsymptoticDensity_erdosSierpinskiGenSet_zero {k : ℕ} (hk : 2 ≤ k) :
    ProbabilityTheory.HasAsymptoticDensity (erdosSierpinskiGenSet k) 0 :=
  hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div
    (tendsto_erdosSierpinskiGenCount_div_zero hk)

/-- **Zero Upper Asymptotic Density Corollary (`arXiv:2605.21524v1`, Section 3)**: for every
integer `k ≥ 2`, $\bar{d}(A_k) = \limsup_{x \to \infty} A_k(x) / x = 0$. -/
theorem upperAsymptoticDensity_erdosSierpinskiGenSet_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    Dynamics.upperAsymptoticDensity (erdosSierpinskiGenSet k) = 0 :=
  upperAsymptoticDensity_eq_zero_of_tendsto_erdosSierpinskiGenCount_div
    (tendsto_erdosSierpinskiGenCount_div_zero hk)

end NaturalDensityZero

end Papers.arxiv_2605_21524
