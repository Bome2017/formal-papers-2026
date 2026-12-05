module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Examples

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.GCD.Basic

/-!
# Certified Closed-Form Table 1 Values (`PD(0.1, 0.9)`, `Beta(0.2, 1)`, `Beta(0.5, 1)`)

Certifies all 27 closed-form cells in the upper half of Table 1 (`ArXiv.tex` L464–474) of
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`) under standard Lean axioms, together with
row/column monotonicity on the Table 1 grid for those three distributions.

## Main declarations

- `crie_betaMeasure_half_eq_sub`, `checkBetaHalf`, `crie_betaMeasure_half_bounds_of_check`:
  closed-form radical formula and rational checker for `Beta(1 / 2, 1)`.
- `betaInvLcm`, `betaInvSums`, `checkBetaInv`, `crie_betaMeasure_one_inv_bounds_of_check`:
  pure-`Nat` alternating-sum verifier for `Beta(1 / n, 1)` (`n = 5, 10`).
- `table1_beta_half`, `table1_beta_one_fifth`, `table1_power_one_tenth`,
  `table1_closedForm_grid_monotonicity`: certified enclosures, exact 5-decimal Table 1 agreement,
  and grid monotonicity for all 27 closed-form entries.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section ClosedFormCheckers

/-- Radical closed form `(5 * τ₂ - √(τ₁ * τ₂) - 4 * τ₁) / 18` for `crie (betaMeasure (1 / 2) 1)`
on `0 ≤ τ₁ ≤ τ₂ ≤ 1`. -/
theorem crie_betaMeasure_half_eq_sub {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    crie (betaMeasure (1 / 2) 1) τ₁ τ₂ = (5 * τ₂ - Real.sqrt (τ₁ * τ₂) - 4 * τ₁) / 18 := by
  rw [crie_betaMeasure_half hτ₁ hτ hτ₂, Real.sqrt_mul hτ₁]
  have h1 : Real.sqrt τ₁ ^ 2 = τ₁ := Real.sq_sqrt hτ₁
  have h2 : Real.sqrt τ₂ ^ 2 = τ₂ := Real.sq_sqrt (hτ₁.trans hτ)
  linarith [show Real.sqrt τ₂ * (Real.sqrt τ₂ - Real.sqrt τ₁) / 2 -
      2 * (Real.sqrt τ₂ - Real.sqrt τ₁) ^ 2 / 9 =
    (5 * Real.sqrt τ₂ ^ 2 - Real.sqrt τ₁ * Real.sqrt τ₂ - 4 * Real.sqrt τ₁ ^ 2) / 18 by ring]

/-- Pure-`Nat` verifier for `crie (betaMeasure (1 / 2) 1) (p1 / 10) (p2 / 10)` via 8-digit
integer `sqrt` bounds `rLo ≤ 10^8 * √(p1 * p2) ≤ rHi`. -/
@[expose] def checkBetaHalf (p1 p2 rLo rHi loNum hiNum targetDen : ℕ) : Bool :=
  0 < p1 && p1 ≤ p2 && p2 ≤ 10 && 0 < targetDen && rLo ≤ rHi &&
    rLo ^ 2 ≤ p1 * p2 * 10 ^ 16 && p1 * p2 * 10 ^ 16 ≤ rHi ^ 2 &&
    rHi + 4 * p1 * 10 ^ 8 ≤ 5 * p2 * 10 ^ 8 &&
    loNum * (180 * 10 ^ 8) ≤ targetDen * (5 * p2 * 10 ^ 8 - rHi - 4 * p1 * 10 ^ 8) &&
    targetDen * (5 * p2 * 10 ^ 8 - rLo - 4 * p1 * 10 ^ 8) ≤ hiNum * (180 * 10 ^ 8)

/-- Soundness theorem for `checkBetaHalf`. -/
theorem crie_betaMeasure_half_bounds_of_check {p1 p2 rLo rHi loNum hiNum targetDen : ℕ}
    (hchk : checkBetaHalf p1 p2 rLo rHi loNum hiNum targetDen = true) :
    (loNum : ℝ) / targetDen ≤ crie (betaMeasure (1 / 2) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ∧
      crie (betaMeasure (1 / 2) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤ (hiNum : ℝ) / targetDen := by
  simp only [checkBetaHalf, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp12⟩, hp2⟩, htDen⟩, hr⟩, hrLo⟩, hrHi⟩, hsub⟩, hlo⟩, hhi⟩ := hchk
  have h1 : (0 : ℝ) ≤ (p1 : ℝ) / 10 := by positivity
  have h12 : (p1 : ℝ) / 10 ≤ (p2 : ℝ) / 10 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp12) (by norm_num)
  have h2 : (p2 : ℝ) / 10 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hp2)
  rw [crie_betaMeasure_half_eq_sub h1 h12 h2]
  have hk_sqrt : Real.sqrt (((p1 : ℝ) / 10) * ((p2 : ℝ) / 10)) =
      Real.sqrt ((p1 * p2 : ℕ) : ℝ) / 10 := by
    rw [show ((p1 : ℝ) / 10) * ((p2 : ℝ) / 10) = ((p1 * p2 : ℕ) : ℝ) / 10 ^ 2 by
        push_cast; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  have h108 : (100000000 : ℕ) ^ 2 = 10 ^ 16 := by decide
  have h108R : (10 ^ 8 : ℝ) = 100000000 := by norm_num
  have hsq_lo : (rLo : ℝ) / 100000000 ≤ Real.sqrt ((p1 * p2 : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show rLo ^ 2 ≤ p1 * p2 * 100000000 ^ 2 by rw [h108]; exact hrLo)
  have hsq_hi : Real.sqrt ((p1 * p2 : ℕ) : ℝ) ≤ (rHi : ℝ) / 100000000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (show p1 * p2 * 100000000 ^ 2 ≤ rHi ^ 2 by rw [h108]; exact hrHi)
  have hsub1 : rHi ≤ 5 * p2 * 10 ^ 8 := le_trans (Nat.le_add_right _ _) hsub
  have hsub2 : 4 * p1 * 10 ^ 8 ≤ 5 * p2 * 10 ^ 8 - rHi := Nat.le_sub_of_add_le' hsub
  have hsub_lo1 : rLo ≤ 5 * p2 * 10 ^ 8 := hr.trans hsub1
  have hsub_lo2 : 4 * p1 * 10 ^ 8 ≤ 5 * p2 * 10 ^ 8 - rLo :=
    Nat.le_sub_of_add_le' (le_trans (Nat.add_le_add_right hr _) hsub)
  have hmid_lo : ((5 * p2 * 10 ^ 8 - rHi - 4 * p1 * 10 ^ 8 : ℕ) : ℝ) / (180 * 10 ^ 8) ≤
      (5 * ((p2 : ℝ) / 10) - Real.sqrt (((p1 : ℝ) / 10) * ((p2 : ℝ) / 10)) -
        4 * ((p1 : ℝ) / 10)) / 18 := by
    rw [hk_sqrt, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    push_cast at hsq_hi ⊢
    rw [h108R]
    linarith [hsq_hi]
  have hmid_hi : (5 * ((p2 : ℝ) / 10) - Real.sqrt (((p1 : ℝ) / 10) * ((p2 : ℝ) / 10)) -
        4 * ((p1 : ℝ) / 10)) / 18 ≤
      ((5 * p2 * 10 ^ 8 - rLo - 4 * p1 * 10 ^ 8 : ℕ) : ℝ) / (180 * 10 ^ 8) := by
    rw [hk_sqrt, Nat.cast_sub hsub_lo2, Nat.cast_sub hsub_lo1]
    push_cast at hsq_lo ⊢
    rw [h108R]
    linarith [hsq_lo]
  have htDenR : (0 : ℝ) < targetDen := Nat.cast_pos.mpr htDen
  refine ⟨le_trans ?_ hmid_lo, hmid_hi.trans ?_⟩
  · rw [div_le_div_iff₀ htDenR (by positivity)]
    exact_mod_cast (show loNum * (180 * 10 ^ 8) ≤
        (5 * p2 * 10 ^ 8 - rHi - 4 * p1 * 10 ^ 8) * targetDen by
      rw [mul_comm _ targetDen]; exact hlo)
  · rw [div_le_div_iff₀ (by positivity) htDenR]
    exact_mod_cast (show (5 * p2 * 10 ^ 8 - rLo - 4 * p1 * 10 ^ 8) * targetDen ≤
        hiNum * (180 * 10 ^ 8) by
      rw [mul_comm _ targetDen]; exact hhi)

/-- Common denominator `lcm_{k < n} (k + 2)^2` for `crie_betaMeasure_one_inv`. -/
@[expose] def betaInvLcm : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (betaInvLcm n) ((n + 2) ^ 2)

private lemma betaInvLcm_pos (n : ℕ) : 0 < betaInvLcm n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by positivity)

private lemma dvd_betaInvLcm {k n : ℕ} (hk : k < n) : (k + 2) ^ 2 ∣ betaInvLcm n := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [betaInvLcm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (ih hlt).trans (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

/-- Even and odd partial-sum bounds `(evenLo, evenHi, oddLo, oddHi)` scaled by
`L * scale^(n - 1)` for `∑ k < m, C(n - 1, k) * r₂^(n - 1 - k) * (-D)^k / (k + 2)^2`. -/
@[expose] def betaInvSums (n L l2 u2 dLo dHi : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | m + 1 =>
    let prev := betaInvSums n L l2 u2 dLo dHi m
    let c := Nat.choose (n - 1) m * (L / (m + 2) ^ 2)
    let lo := c * l2 ^ (n - 1 - m) * dLo ^ m
    let hi := c * u2 ^ (n - 1 - m) * dHi ^ m
    if m % 2 == 0 then (prev.1 + lo, prev.2.1 + hi, prev.2.2.1, prev.2.2.2)
    else (prev.1, prev.2.1, prev.2.2.1 + lo, prev.2.2.2 + hi)

/-- Pure-`Nat` verifier for `crie (betaMeasure (1 / n) 1) (p1 / q1) (p2 / q2)` via `n`-th root
bounds `[l1, u1] / scale` and `[l2, u2] / scale`. -/
@[expose] def checkBetaInv (n p1 q1 p2 q2 l1 u1 l2 u2 scale loNum hiNum targetDen : ℕ) : Bool :=
  if 0 < n && 0 < q1 && 0 < q2 && 0 < scale && 0 < targetDen &&
      p1 * q2 ≤ p2 * q1 && p2 ≤ q2 && l1 ≤ u1 && l2 ≤ u2 && u1 ≤ l2 &&
      l1 ^ n * q1 ≤ p1 * scale ^ n && p1 * scale ^ n ≤ u1 ^ n * q1 &&
      l2 ^ n * q2 ≤ p2 * scale ^ n && p2 * scale ^ n ≤ u2 ^ n * q2 then
    let L := betaInvLcm n
    let dLo := l2 - u1
    let dHi := u2 - l1
    let sums := betaInvSums n L l2 u2 dLo dHi n
    if sums.2.2.2 ≤ sums.1 && sums.2.2.1 ≤ sums.2.1 then
      let den := L * scale ^ n
      let totLo := n * dLo * (sums.1 - sums.2.2.2)
      let totHi := n * dHi * (sums.2.1 - sums.2.2.1)
      loNum * den ≤ targetDen * totLo && targetDen * totHi ≤ hiNum * den
    else false
  else false

private lemma betaInvSums_spec {n scale : ℕ} (hn : 0 < n) (hscale : 0 < scale)
    {l2 u2 dLo dHi : ℕ} {r2 D : ℝ}
    (hr2 : (l2 : ℝ) / scale ≤ r2 ∧ r2 ≤ (u2 : ℝ) / scale)
    (hD : (dLo : ℝ) / scale ≤ D ∧ D ≤ (dHi : ℝ) / scale) :
    ∀ m ≤ n,
      let L := betaInvLcm n
      let s := betaInvSums n L l2 u2 dLo dHi m
      let sum := ∑ k ∈ Finset.range m, (Nat.choose (n - 1) k : ℝ) * r2 ^ (n - 1 - k) *
        (-D) ^ k / ((k : ℝ) + 2) ^ 2
      ((s.1 : ℝ) - s.2.2.2) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) ≤ sum ∧
        sum ≤ ((s.2.1 : ℝ) - s.2.2.1) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) := by
  intro m hm
  have hsc : (0 : ℝ) < scale := Nat.cast_pos.mpr hscale
  have hL : (0 : ℝ) < betaInvLcm n := Nat.cast_pos.mpr (betaInvLcm_pos n)
  have hden : (0 : ℝ) < (betaInvLcm n : ℝ) * (scale : ℝ) ^ (n - 1) := by positivity
  have hr2_nn : 0 ≤ r2 := le_trans (by positivity) hr2.1
  have hD_nn : 0 ≤ D := le_trans (by positivity) hD.1
  induction m with
  | zero =>
    dsimp only [betaInvSums]
    simp
  | succ m ih =>
    have hm_lt : m < n := hm
    have ih' := ih hm_lt.le
    dsimp only at ih' ⊢
    rw [Finset.sum_range_succ]
    set L := betaInvLcm n
    set c : ℕ := Nat.choose (n - 1) m * (L / (m + 2) ^ 2)
    set lo : ℕ := c * l2 ^ (n - 1 - m) * dLo ^ m
    set hi : ℕ := c * u2 ^ (n - 1 - m) * dHi ^ m
    have hc_real : (c : ℝ) / L = (Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2 := by
      dsimp only [c, L]
      rw [Nat.cast_mul, Nat.cast_div (dvd_betaInvLcm hm_lt) (by positivity)]
      push_cast
      have hLn : (betaInvLcm n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (betaInvLcm_pos n).ne'
      field_simp [hLn, (show ((m : ℝ) + 2) ^ 2 ≠ 0 by positivity)]
    have hpow_sc : (scale : ℝ) ^ (n - 1 - m) * (scale : ℝ) ^ m = (scale : ℝ) ^ (n - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ n - 1)]
    have hlo_term : (lo : ℝ) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) ≤
        (Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * D ^ m / ((m : ℝ) + 2) ^ 2 := by
      have h1 : (lo : ℝ) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) =
          ((c : ℝ) / L) * ((l2 : ℝ) / scale) ^ (n - 1 - m) * ((dLo : ℝ) / scale) ^ m := by
        dsimp only [lo]
        push_cast
        rw [div_pow, div_pow, ← hpow_sc]
        ring
      rw [h1, hc_real]
      have hpow1 := pow_le_pow_left₀ (by positivity) hr2.1 (n - 1 - m)
      have hpow2 := pow_le_pow_left₀ (by positivity) hD.1 m
      have hmul := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      have hcmul := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ (Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2)
      calc ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
            ((l2 : ℝ) / scale) ^ (n - 1 - m) * ((dLo : ℝ) / scale) ^ m
          = ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
              (((l2 : ℝ) / scale) ^ (n - 1 - m) * ((dLo : ℝ) / scale) ^ m) := by ring
        _ ≤ ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
              (r2 ^ (n - 1 - m) * D ^ m) := hcmul
        _ = (Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * D ^ m / ((m : ℝ) + 2) ^ 2 := by ring
    have hhi_term :
        (Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * D ^ m / ((m : ℝ) + 2) ^ 2 ≤
          (hi : ℝ) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) := by
      have h1 : (hi : ℝ) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) =
          ((c : ℝ) / L) * ((u2 : ℝ) / scale) ^ (n - 1 - m) * ((dHi : ℝ) / scale) ^ m := by
        dsimp only [hi]
        push_cast
        rw [div_pow, div_pow, ← hpow_sc]
        ring
      rw [h1, hc_real]
      have hpow1 := pow_le_pow_left₀ hr2_nn hr2.2 (n - 1 - m)
      have hpow2 := pow_le_pow_left₀ hD_nn hD.2 m
      have hmul := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      have hcmul := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ (Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2)
      calc (Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * D ^ m / ((m : ℝ) + 2) ^ 2
          = ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
              (r2 ^ (n - 1 - m) * D ^ m) := by ring
        _ ≤ ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
              (((u2 : ℝ) / scale) ^ (n - 1 - m) * ((dHi : ℝ) / scale) ^ m) := hcmul
        _ = ((Nat.choose (n - 1) m : ℝ) / ((m : ℝ) + 2) ^ 2) *
              ((u2 : ℝ) / scale) ^ (n - 1 - m) * ((dHi : ℝ) / scale) ^ m := by ring
    by_cases hev : m % 2 = 0
    · have hbeq : (m % 2 == 0) = true := beq_iff_eq.mpr hev
      have hneg : (-D) ^ m = D ^ m := (Nat.even_iff.mpr hev).neg_pow D
      have hsum_eq :
          betaInvSums n L l2 u2 dLo dHi (m + 1) =
            ((betaInvSums n L l2 u2 dLo dHi m).1 + lo,
             (betaInvSums n L l2 u2 dLo dHi m).2.1 + hi,
             (betaInvSums n L l2 u2 dLo dHi m).2.2.1,
             (betaInvSums n L l2 u2 dLo dHi m).2.2.2) := by
        dsimp only [betaInvSums]; rw [ite_eq_left hbeq]
      rw [hsum_eq, hneg]
      have ih1 := ih'.1; have ih2 := ih'.2
      rw [sub_div] at ih1 ih2
      push_cast
      rw [sub_div, add_div, sub_div, add_div]
      exact ⟨by linarith, by linarith⟩
    · have hbeq : (m % 2 == 0) = false := beq_false_of_ne hev
      have hodd : Odd m := Nat.odd_iff.mpr (by omega)
      have hneg : (-D) ^ m = -D ^ m := hodd.neg_pow D
      have hsum_eq :
          betaInvSums n L l2 u2 dLo dHi (m + 1) =
            ((betaInvSums n L l2 u2 dLo dHi m).1,
             (betaInvSums n L l2 u2 dLo dHi m).2.1,
             (betaInvSums n L l2 u2 dLo dHi m).2.2.1 + lo,
             (betaInvSums n L l2 u2 dLo dHi m).2.2.2 + hi) := by
        dsimp only [betaInvSums]; rw [ite_eq_right (Bool.eq_false_iff.mp hbeq)]
      rw [hsum_eq, hneg]
      have hneg_div : (Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * (-D ^ m) /
            ((m : ℝ) + 2) ^ 2 =
          -((Nat.choose (n - 1) m : ℝ) * r2 ^ (n - 1 - m) * D ^ m / ((m : ℝ) + 2) ^ 2) := by
        ring
      rw [hneg_div]
      have ih1 := ih'.1; have ih2 := ih'.2
      rw [sub_div] at ih1 ih2
      push_cast
      rw [sub_div, add_div, sub_div, add_div]
      exact ⟨by linarith, by linarith⟩

/-- Soundness theorem for `checkBetaInv`. -/
theorem crie_betaMeasure_one_inv_bounds_of_check
    {n p1 q1 p2 q2 l1 u1 l2 u2 scale loNum hiNum targetDen : ℕ}
    (hchk : checkBetaInv n p1 q1 p2 q2 l1 u1 l2 u2 scale loNum hiNum targetDen = true) :
    (loNum : ℝ) / targetDen ≤
        crie (betaMeasure (1 / (n : ℝ)) 1) ((p1 : ℝ) / q1) ((p2 : ℝ) / q2) ∧
      crie (betaMeasure (1 / (n : ℝ)) 1) ((p1 : ℝ) / q1) ((p2 : ℝ) / q2) ≤
        (hiNum : ℝ) / targetDen := by
  have hcond : (0 < n && 0 < q1 && 0 < q2 && 0 < scale && 0 < targetDen &&
      p1 * q2 ≤ p2 * q1 && p2 ≤ q2 && l1 ≤ u1 && l2 ≤ u2 && u1 ≤ l2 &&
      l1 ^ n * q1 ≤ p1 * scale ^ n && p1 * scale ^ n ≤ u1 ^ n * q1 &&
      l2 ^ n * q2 ≤ p2 * scale ^ n && p2 * scale ^ n ≤ u2 ^ n * q2) = true := by
    by_cases h : (0 < n && 0 < q1 && 0 < q2 && 0 < scale && 0 < targetDen &&
        p1 * q2 ≤ p2 * q1 && p2 ≤ q2 && l1 ≤ u1 && l2 ≤ u2 && u1 ≤ l2 &&
        l1 ^ n * q1 ≤ p1 * scale ^ n && p1 * scale ^ n ≤ u1 ^ n * q1 &&
        l2 ^ n * q2 ≤ p2 * scale ^ n && p2 * scale ^ n ≤ u2 ^ n * q2) = true
    · exact h
    · dsimp only [checkBetaInv] at hchk
      rw [ite_eq_right h] at hchk
      exact absurd hchk Bool.false_ne_true
  have hchk1 := hchk
  dsimp only [checkBetaInv] at hchk1
  rw [ite_eq_left hcond] at hchk1
  set L := betaInvLcm n
  set dLo := l2 - u1
  set dHi := u2 - l1
  set sums := betaInvSums n L l2 u2 dLo dHi n
  have hsub_cond : (sums.2.2.2 ≤ sums.1 && sums.2.2.1 ≤ sums.2.1) = true := by
    by_cases h : (sums.2.2.2 ≤ sums.1 && sums.2.2.1 ≤ sums.2.1) = true
    · exact h
    · change (if (sums.2.2.2 ≤ sums.1 && sums.2.2.1 ≤ sums.2.1) = true then _ else false) =
        true at hchk1
      rw [ite_eq_right h] at hchk1
      exact absurd hchk1 Bool.false_ne_true
  have hchk2 := hchk1
  change (if (sums.2.2.2 ≤ sums.1 && sums.2.2.1 ≤ sums.2.1) = true then _ else false) =
    true at hchk2
  rw [ite_eq_left hsub_cond, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk2
  obtain ⟨hlo_chk, hhi_chk⟩ := hchk2
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hsub_cond
  obtain ⟨hsum_nn1, hsum_nn2⟩ := hsub_cond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hq1⟩, hq2⟩, hscale⟩, htDen⟩, hp12⟩, hp2q⟩, _⟩, _⟩,
    hu1l2⟩, hl1⟩, hu1⟩, hl2⟩, hu2⟩ := hcond
  have hq1R : (0 : ℝ) < q1 := Nat.cast_pos.mpr hq1
  have hq2R : (0 : ℝ) < q2 := Nat.cast_pos.mpr hq2
  have hscR : (0 : ℝ) < scale := Nat.cast_pos.mpr hscale
  have hL_pos : 0 < L := betaInvLcm_pos n
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hτ₁ : (0 : ℝ) ≤ (p1 : ℝ) / q1 := by positivity
  have hτ₁₂ : (p1 : ℝ) / q1 ≤ (p2 : ℝ) / q2 := by
    rw [div_le_div_iff₀ hq1R hq2R]; exact_mod_cast hp12
  have hτ₂ : (p2 : ℝ) / q2 ≤ 1 := (div_le_one hq2R).mpr (by exact_mod_cast hp2q)
  rw [crie_betaMeasure_one_inv hn hτ₁ hτ₁₂ hτ₂]
  have hrpow_b : ∀ {p q lo hi : ℕ}, 0 < q → lo ^ n * q ≤ p * scale ^ n →
      p * scale ^ n ≤ hi ^ n * q →
      (lo : ℝ) / scale ≤ ((p : ℝ) / q) ^ (1 / (n : ℝ)) ∧
        ((p : ℝ) / q) ^ (1 / (n : ℝ)) ≤ (hi : ℝ) / scale := by
    intro p q lo hi hq hlo_b hhi_b
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_div]
    refine ⟨?_, ?_⟩
    · rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hnp,
        Real.rpow_natCast, div_pow, div_le_div_iff₀ (pow_pos hscR n) hqR]
      exact_mod_cast hlo_b
    · rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hnp,
        Real.rpow_natCast, div_pow, div_le_div_iff₀ hqR (pow_pos hscR n)]
      exact_mod_cast hhi_b
  have hr1 := hrpow_b hq1 hl1 hu1
  have hr2 := hrpow_b hq2 hl2 hu2
  set r1 : ℝ := ((p1 : ℝ) / q1) ^ (1 / (n : ℝ))
  set r2 : ℝ := ((p2 : ℝ) / q2) ^ (1 / (n : ℝ))
  set D : ℝ := r2 - r1
  have hD_b : (dLo : ℝ) / scale ≤ D ∧ D ≤ (dHi : ℝ) / scale := by
    have hdHi_le : l1 ≤ u2 := by omega
    dsimp only [dLo, dHi, D]
    push_cast [Nat.cast_sub hu1l2, Nat.cast_sub hdHi_le]
    rw [sub_div, sub_div]
    constructor <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2]
  have hsums := betaInvSums_spec hn hscale hr2 hD_b n le_rfl
  change ((sums.1 : ℝ) - sums.2.2.2) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) ≤ _ ∧ _ ≤
      ((sums.2.1 : ℝ) - sums.2.2.1) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) at hsums
  have hD_nn : 0 ≤ D := le_trans (by positivity) hD_b.1
  have hsum_lo_nn : 0 ≤ ((sums.1 : ℝ) - sums.2.2.2) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hsum_nn1)) (by positivity)
  have hmul_lo := mul_le_mul (mul_le_mul_of_nonneg_left hD_b.1 (by positivity : (0 : ℝ) ≤ n))
    hsums.1 hsum_lo_nn (by positivity)
  have hsum_le_hi : ((sums.1 : ℝ) - sums.2.2.2) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) ≤
      ((sums.2.1 : ℝ) - sums.2.2.1) / ((L : ℝ) * (scale : ℝ) ^ (n - 1)) :=
    hsums.1.trans hsums.2
  have hmul_hi := mul_le_mul (mul_le_mul_of_nonneg_left hD_b.2 (by positivity : (0 : ℝ) ≤ n))
    hsums.2 (hsum_lo_nn.trans hsums.1) (by positivity)
  have hden_pow : (scale : ℝ) * (scale : ℝ) ^ (n - 1) = (scale : ℝ) ^ n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have htotLo_eq :
      ((n : ℝ) * ((dLo : ℝ) / scale)) *
          (((sums.1 : ℝ) - sums.2.2.2) / ((L : ℝ) * (scale : ℝ) ^ (n - 1))) =
        ((n * dLo * (sums.1 - sums.2.2.2) : ℕ) : ℝ) / ((L * scale ^ n : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hsum_nn1]
    rw [← hden_pow]
    ring
  have htotHi_eq :
      ((n : ℝ) * ((dHi : ℝ) / scale)) *
          (((sums.2.1 : ℝ) - sums.2.2.1) / ((L : ℝ) * (scale : ℝ) ^ (n - 1))) =
        ((n * dHi * (sums.2.1 - sums.2.2.1) : ℕ) : ℝ) / ((L * scale ^ n : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hsum_nn2]
    rw [← hden_pow]
    ring
  have htDenR : (0 : ℝ) < targetDen := Nat.cast_pos.mpr htDen
  have hdenR : (0 : ℝ) < ((L * scale ^ n : ℕ) : ℝ) := by positivity
  refine ⟨le_trans ?_ (hmul_lo.trans_eq (by rw [mul_assoc])),
      (hmul_hi.trans_eq' (by rw [mul_assoc])).trans ?_⟩
  · rw [htotLo_eq, div_le_div_iff₀ htDenR hdenR]
    exact_mod_cast (show loNum * (L * scale ^ n) ≤
        (n * dLo * (sums.1 - sums.2.2.2)) * targetDen by
      rw [mul_comm _ targetDen]; exact hlo_chk)
  · rw [htotHi_eq, div_le_div_iff₀ hdenR htDenR]
    exact_mod_cast (show (n * dHi * (sums.2.1 - sums.2.2.1)) * targetDen ≤
        hiNum * (L * scale ^ n) by
      rw [mul_comm _ targetDen]; exact hhi_chk)

end ClosedFormCheckers

section Table1ClosedFormResults

private lemma betaHalf_cell {p1 p2 rLo rHi lo8 hi8 pr5 : ℕ}
    (hchk : checkBetaHalf p1 p2 rLo rHi lo8 hi8 100000000 = true)
    (hpr : pr5 * 1000 ≤ lo8 + 500 ∧ hi8 ≤ pr5 * 1000 + 500) :
    (lo8 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ∧
      crie (betaMeasure (1 / 2) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤ (hi8 : ℝ) / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) - (pr5 : ℝ) / 100000| ≤
        1 / 200000 := by
  have hb := crie_betaMeasure_half_bounds_of_check hchk
  refine ⟨hb.1, hb.2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : (pr5 : ℝ) / 100000 - 1 / 200000 ≤ (lo8 : ℝ) / 100000000 := by
      have : ((pr5 * 1000 : ℕ) : ℝ) ≤ ((lo8 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.1
      push_cast at this; linarith
    linarith [hb.1]
  · have h2 : (hi8 : ℝ) / 100000000 ≤ (pr5 : ℝ) / 100000 + 1 / 200000 := by
      have : ((hi8 : ℕ) : ℝ) ≤ ((pr5 * 1000 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.2
      push_cast at this; linarith
    linarith [hb.2]

/-- Certified bounds (`10⁻⁸` resolution and exact 5-decimal Table 1 agreement) for all 9
`Beta(0.5, 1)` entries (`ArXiv.tex` L464–474), plus exact rational value `19 / 90` at
`(0.1, 0.9)`. -/
theorem table1_beta_half :
    (13083616 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (1 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (1 / 10) (6 / 10) ≤ 13083617 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (1 / 10) (6 / 10) - 13084 / 100000| ≤ 1 / 200000 ∧
    (7642977 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (3 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (3 / 10) (6 / 10) ≤ 7642978 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (3 / 10) (6 / 10) - 7643 / 100000| ≤ 1 / 200000 ∧
    (2512652 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (5 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (5 / 10) (6 / 10) ≤ 2512653 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (5 / 10) (6 / 10) - 2513 / 100000| ≤ 1 / 200000 ∧
    (15752360 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (1 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (1 / 10) (7 / 10) ≤ 15752361 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (1 / 10) (7 / 10) - 15752 / 100000| ≤ 1 / 200000 ∧
    (10231902 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (3 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (3 / 10) (7 / 10) ≤ 10231903 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (3 / 10) (7 / 10) - 10232 / 100000| ≤ 1 / 200000 ∧
    (5046622 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (5 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (5 / 10) (7 / 10) ≤ 5046623 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (5 / 10) (7 / 10) - 5047 / 100000| ≤ 1 / 200000 ∧
    crie (betaMeasure (1 / 2) 1) (1 / 10) (9 / 10) = 19 / 90 ∧
      |crie (betaMeasure (1 / 2) 1) (1 / 10) (9 / 10) - 21111 / 100000| ≤ 1 / 200000 ∧
    (15446581 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (3 / 10) (9 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (3 / 10) (9 / 10) ≤ 15446582 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (3 / 10) (9 / 10) - 15447 / 100000| ≤ 1 / 200000 ∧
    (10162108 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 2) 1) (5 / 10) (9 / 10) ∧
      crie (betaMeasure (1 / 2) 1) (5 / 10) (9 / 10) ≤ 10162109 / 100000000 ∧
      |crie (betaMeasure (1 / 2) 1) (5 / 10) (9 / 10) - 10162 / 100000| ≤ 1 / 200000 := by
  have c16 := betaHalf_cell (p1 := 1) (p2 := 6) (rLo := 244948974) (rHi := 244948975)
    (lo8 := 13083616) (hi8 := 13083617) (pr5 := 13084) (by decide) ⟨by decide, by decide⟩
  have c36 := betaHalf_cell (p1 := 3) (p2 := 6) (rLo := 424264068) (rHi := 424264069)
    (lo8 := 7642977) (hi8 := 7642978) (pr5 := 7643) (by decide) ⟨by decide, by decide⟩
  have c56 := betaHalf_cell (p1 := 5) (p2 := 6) (rLo := 547722557) (rHi := 547722558)
    (lo8 := 2512652) (hi8 := 2512653) (pr5 := 2513) (by decide) ⟨by decide, by decide⟩
  have c17 := betaHalf_cell (p1 := 1) (p2 := 7) (rLo := 264575131) (rHi := 264575132)
    (lo8 := 15752360) (hi8 := 15752361) (pr5 := 15752) (by decide) ⟨by decide, by decide⟩
  have c37 := betaHalf_cell (p1 := 3) (p2 := 7) (rLo := 458257569) (rHi := 458257570)
    (lo8 := 10231902) (hi8 := 10231903) (pr5 := 10232) (by decide) ⟨by decide, by decide⟩
  have c57 := betaHalf_cell (p1 := 5) (p2 := 7) (rLo := 591607978) (rHi := 591607979)
    (lo8 := 5046622) (hi8 := 5046623) (pr5 := 5047) (by decide) ⟨by decide, by decide⟩
  have c19_eq : crie (betaMeasure (1 / 2) 1) (1 / 10) (9 / 10) = 19 / 90 := by
    rw [crie_betaMeasure_half_eq_sub (by norm_num) (by norm_num) (by norm_num),
      show ((1 / 10 : ℝ) * (9 / 10)) = (3 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have c19_abs :
      |crie (betaMeasure (1 / 2) 1) (1 / 10) (9 / 10) - 21111 / 100000| ≤ 1 / 200000 := by
    rw [c19_eq, abs_le]; norm_num
  have c39 := betaHalf_cell (p1 := 3) (p2 := 9) (rLo := 519615242) (rHi := 519615243)
    (lo8 := 15446581) (hi8 := 15446582) (pr5 := 15447) (by decide) ⟨by decide, by decide⟩
  have c59 := betaHalf_cell (p1 := 5) (p2 := 9) (rLo := 670820393) (rHi := 670820394)
    (lo8 := 10162108) (hi8 := 10162109) (pr5 := 10162) (by decide) ⟨by decide, by decide⟩
  norm_num at c16 c36 c56 c17 c37 c57 c39 c59 ⊢
  exact ⟨c16.1, c16.2.1, c16.2.2, c36.1, c36.2.1, c36.2.2, c56.1, c56.2.1, c56.2.2,
    c17.1, c17.2.1, c17.2.2, c37.1, c37.2.1, c37.2.2, c57.1, c57.2.1, c57.2.2,
    c19_eq, c19_abs, c39.1, c39.2.1, c39.2.2, c59.1, c59.2.1, c59.2.2⟩

private lemma betaInv5_cell {p1 p2 l1 u1 l2 u2 lo8 hi8 pr5 : ℕ}
    (hchk : checkBetaInv 5 p1 10 p2 10 l1 u1 l2 u2 100000000 lo8 hi8 100000000 = true)
    (hpr : pr5 * 1000 ≤ lo8 + 500 ∧ hi8 ≤ pr5 * 1000 + 500) :
    (lo8 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ∧
      crie (betaMeasure (1 / 5) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤ (hi8 : ℝ) / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) - (pr5 : ℝ) / 100000| ≤
        1 / 200000 := by
  have hb := crie_betaMeasure_one_inv_bounds_of_check hchk
  rw [Nat.cast_ofNat] at hb
  refine ⟨hb.1, hb.2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : (pr5 : ℝ) / 100000 - 1 / 200000 ≤ (lo8 : ℝ) / 100000000 := by
      have : ((pr5 * 1000 : ℕ) : ℝ) ≤ ((lo8 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.1
      push_cast at this; linarith
    linarith [hb.1]
  · have h2 : (hi8 : ℝ) / 100000000 ≤ (pr5 : ℝ) / 100000 + 1 / 200000 := by
      have : ((hi8 : ℕ) : ℝ) ≤ ((pr5 * 1000 + 500 : ℕ) : ℝ) := by exact_mod_cast hpr.2
      push_cast at this; linarith
    linarith [hb.2]

/-- Certified bounds (`10⁻⁸` resolution and exact 5-decimal Table 1 agreement) for all 9
`Beta(0.2, 1)` entries (`ArXiv.tex` L464–474). -/
theorem table1_beta_one_fifth :
    (13192949 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (1 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (1 / 10) (6 / 10) ≤ 13192954 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (1 / 10) (6 / 10) - 13193 / 100000| ≤ 1 / 200000 ∧
    (7705279 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (3 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (3 / 10) (6 / 10) ≤ 7705282 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (3 / 10) (6 / 10) - 7705 / 100000| ≤ 1 / 200000 ∧
    (2519691 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (5 / 10) (6 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (5 / 10) (6 / 10) ≤ 2519693 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (5 / 10) (6 / 10) - 2520 / 100000| ≤ 1 / 200000 ∧
    (15868190 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (1 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (1 / 10) (7 / 10) ≤ 15868196 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (1 / 10) (7 / 10) - 15868 / 100000| ≤ 1 / 200000 ∧
    (10324640 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (3 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (3 / 10) (7 / 10) ≤ 10324644 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (3 / 10) (7 / 10) - 10325 / 100000| ≤ 1 / 200000 ∧
    (5070850 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (5 / 10) (7 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (5 / 10) (7 / 10) ≤ 5070854 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (5 / 10) (7 / 10) - 5071 / 100000| ≤ 1 / 200000 ∧
    (21222687 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (1 / 10) (9 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (1 / 10) (9 / 10) ≤ 21222695 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (1 / 10) (9 / 10) - 21223 / 100000| ≤ 1 / 200000 ∧
    (15599356 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (3 / 10) (9 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (3 / 10) (9 / 10) ≤ 15599361 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (3 / 10) (9 / 10) - 15599 / 100000| ≤ 1 / 200000 ∧
    (10236744 : ℝ) / 100000000 ≤ crie (betaMeasure (1 / 5) 1) (5 / 10) (9 / 10) ∧
      crie (betaMeasure (1 / 5) 1) (5 / 10) (9 / 10) ≤ 10236748 / 100000000 ∧
      |crie (betaMeasure (1 / 5) 1) (5 / 10) (9 / 10) - 10237 / 100000| ≤ 1 / 200000 := by
  have c16 := betaInv5_cell (p1 := 1) (p2 := 6) (l1 := 63095734) (u1 := 63095735)
    (l2 := 90288045) (u2 := 90288046) (lo8 := 13192949) (hi8 := 13192954) (pr5 := 13193)
    (by decide) ⟨by decide, by decide⟩
  have c36 := betaInv5_cell (p1 := 3) (p2 := 6) (l1 := 78600308) (u1 := 78600309)
    (l2 := 90288045) (u2 := 90288046) (lo8 := 7705279) (hi8 := 7705282) (pr5 := 7705)
    (by decide) ⟨by decide, by decide⟩
  have c56 := betaInv5_cell (p1 := 5) (p2 := 6) (l1 := 87055056) (u1 := 87055057)
    (l2 := 90288045) (u2 := 90288046) (lo8 := 2519691) (hi8 := 2519693) (pr5 := 2520)
    (by decide) ⟨by decide, by decide⟩
  have c17 := betaInv5_cell (p1 := 1) (p2 := 7) (l1 := 63095734) (u1 := 63095735)
    (l2 := 93114991) (u2 := 93114992) (lo8 := 15868190) (hi8 := 15868196) (pr5 := 15868)
    (by decide) ⟨by decide, by decide⟩
  have c37 := betaInv5_cell (p1 := 3) (p2 := 7) (l1 := 78600308) (u1 := 78600309)
    (l2 := 93114991) (u2 := 93114992) (lo8 := 10324640) (hi8 := 10324644) (pr5 := 10325)
    (by decide) ⟨by decide, by decide⟩
  have c57 := betaInv5_cell (p1 := 5) (p2 := 7) (l1 := 87055056) (u1 := 87055057)
    (l2 := 93114991) (u2 := 93114992) (lo8 := 5070850) (hi8 := 5070854) (pr5 := 5071)
    (by decide) ⟨by decide, by decide⟩
  have c19 := betaInv5_cell (p1 := 1) (p2 := 9) (l1 := 63095734) (u1 := 63095735)
    (l2 := 97914836) (u2 := 97914837) (lo8 := 21222687) (hi8 := 21222695) (pr5 := 21223)
    (by decide) ⟨by decide, by decide⟩
  have c39 := betaInv5_cell (p1 := 3) (p2 := 9) (l1 := 78600308) (u1 := 78600309)
    (l2 := 97914836) (u2 := 97914837) (lo8 := 15599356) (hi8 := 15599361) (pr5 := 15599)
    (by decide) ⟨by decide, by decide⟩
  have c59 := betaInv5_cell (p1 := 5) (p2 := 9) (l1 := 87055056) (u1 := 87055057)
    (l2 := 97914836) (u2 := 97914837) (lo8 := 10236744) (hi8 := 10236748) (pr5 := 10237)
    (by decide) ⟨by decide, by decide⟩
  norm_num at c16 c36 c56 c17 c37 c57 c19 c39 c59 ⊢
  exact ⟨c16.1, c16.2.1, c16.2.2, c36.1, c36.2.1, c36.2.2, c56.1, c56.2.1, c56.2.2,
    c17.1, c17.2.1, c17.2.2, c37.1, c37.2.1, c37.2.2, c57.1, c57.2.1, c57.2.2,
    c19.1, c19.2.1, c19.2.2, c39.1, c39.2.1, c39.2.2, c59.1, c59.2.1, c59.2.2⟩

private lemma pd01_cell {p1 p2 l1 u1 l2 u2 lo8 hi8 pr5 : ℕ}
    (hchk : checkBetaInv 10 p1 9 p2 9 l1 u1 l2 u2 100000000 lo8 hi8 100000000 = true)
    (hpr : pr5 * 10000 ≤ 9 * lo8 + 5000 ∧ 9 * hi8 ≤ pr5 * 10000 + 5000) :
    (9 * lo8 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) ≤
        (9 * hi8 : ℝ) / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) -
          (pr5 : ℝ) / 100000| ≤
        1 / 200000 := by
  have hb := crie_betaMeasure_one_inv_bounds_of_check hchk
  rw [Nat.cast_ofNat] at hb
  have hsc : crie (powerMeasure (1 / 10) (9 / 10)) ((p1 : ℝ) / 10) ((p2 : ℝ) / 10) =
      (9 / 10 : ℝ) * crie (betaMeasure (1 / 10) 1) ((p1 : ℝ) / 9) ((p2 : ℝ) / 9) := by
    rw [crie_powerMeasure (by norm_num) (by norm_num)]
    ring_nf
  rw [hsc]
  have hlo : (9 * lo8 : ℝ) / 1000000000 ≤
      (9 / 10 : ℝ) * crie (betaMeasure (1 / 10) 1) ((p1 : ℝ) / 9) ((p2 : ℝ) / 9) := by
    linarith [hb.1]
  have hhi : (9 / 10 : ℝ) * crie (betaMeasure (1 / 10) 1) ((p1 : ℝ) / 9) ((p2 : ℝ) / 9) ≤
      (9 * hi8 : ℝ) / 1000000000 := by
    linarith [hb.2]
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : (pr5 : ℝ) / 100000 ≤ (9 * lo8 : ℝ) / 1000000000 + 1 / 200000 := by
      have : ((pr5 * 10000 : ℕ) : ℝ) ≤ ((9 * lo8 + 5000 : ℕ) : ℝ) := by exact_mod_cast hpr.1
      push_cast at this; linarith
    linarith
  · have h2 : (9 * hi8 : ℝ) / 1000000000 ≤ (pr5 : ℝ) / 100000 + 1 / 200000 := by
      have : ((9 * hi8 : ℕ) : ℝ) ≤ ((pr5 * 10000 + 5000 : ℕ) : ℝ) := by exact_mod_cast hpr.2
      push_cast at this; linarith
    linarith

/-- Certified bounds (`10⁻⁸` resolution and exact 5-decimal Table 1 agreement) for all 9
`PD(0.1, 0.9)` entries (`ArXiv.tex` L464–474). -/
theorem table1_power_one_tenth :
    (131816673 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (6 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (6 / 10) ≤ 131816790 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (6 / 10) - 13182 / 100000| ≤ 1 / 200000 ∧
    (77218812 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (6 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (6 / 10) ≤ 77218866 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (6 / 10) - 7722 / 100000| ≤ 1 / 200000 ∧
    (25219431 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (6 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (6 / 10) ≤ 25219476 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (6 / 10) - 2522 / 100000| ≤ 1 / 200000 ∧
    (158392008 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (7 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (7 / 10) ≤ 158392143 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (7 / 10) - 15839 / 100000| ≤ 1 / 200000 ∧
    (103472001 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (7 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (7 / 10) ≤ 103472073 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (7 / 10) - 10347 / 100000| ≤ 1 / 200000 ∧
    (50782842 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (7 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (7 / 10) ≤ 50782896 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (7 / 10) - 5078 / 100000| ≤ 1 / 200000 ∧
    (211450095 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (9 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (9 / 10) ≤ 211450158 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (1 / 10) (9 / 10) - 21145 / 100000| ≤ 1 / 200000 ∧
    (156290328 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (9 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (9 / 10) ≤ 156290364 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (3 / 10) (9 / 10) - 15629 / 100000| ≤ 1 / 200000 ∧
    (102576492 : ℝ) / 1000000000 ≤
        crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (9 / 10) ∧
      crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (9 / 10) ≤ 102576528 / 1000000000 ∧
      |crie (powerMeasure (1 / 10) (9 / 10)) (5 / 10) (9 / 10) - 10258 / 100000| ≤ 1 / 200000 := by
  have c16 := pd01_cell (p1 := 1) (p2 := 6) (l1 := 80274156) (u1 := 80274157)
    (l2 := 96026450) (u2 := 96026451) (lo8 := 14646297) (hi8 := 14646310) (pr5 := 13182)
    (by decide) ⟨by decide, by decide⟩
  have c36 := pd01_cell (p1 := 3) (p2 := 6) (l1 := 89595845) (u1 := 89595846)
    (l2 := 96026450) (u2 := 96026451) (lo8 := 8579868) (hi8 := 8579874) (pr5 := 7722)
    (by decide) ⟨by decide, by decide⟩
  have c56 := pd01_cell (p1 := 5) (p2 := 6) (l1 := 94291544) (u1 := 94291545)
    (l2 := 96026450) (u2 := 96026451) (lo8 := 2802159) (hi8 := 2802164) (pr5 := 2522)
    (by decide) ⟨by decide, by decide⟩
  have c17 := pd01_cell (p1 := 1) (p2 := 7) (l1 := 80274156) (u1 := 80274157)
    (l2 := 97518172) (u2 := 97518173) (lo8 := 17599112) (hi8 := 17599127) (pr5 := 15839)
    (by decide) ⟨by decide, by decide⟩
  have c37 := pd01_cell (p1 := 3) (p2 := 7) (l1 := 89595845) (u1 := 89595846)
    (l2 := 97518172) (u2 := 97518173) (lo8 := 11496889) (hi8 := 11496897) (pr5 := 10347)
    (by decide) ⟨by decide, by decide⟩
  have c57 := pd01_cell (p1 := 5) (p2 := 7) (l1 := 94291544) (u1 := 94291545)
    (l2 := 97518172) (u2 := 97518173) (lo8 := 5642538) (hi8 := 5642544) (pr5 := 5078)
    (by decide) ⟨by decide, by decide⟩
  have c19 := pd01_cell (p1 := 1) (p2 := 9) (l1 := 80274156) (u1 := 80274157)
    (l2 := 100000000) (u2 := 100000000) (lo8 := 23494455) (hi8 := 23494462) (pr5 := 21145)
    (by decide) ⟨by decide, by decide⟩
  have c39 := pd01_cell (p1 := 3) (p2 := 9) (l1 := 89595845) (u1 := 89595846)
    (l2 := 100000000) (u2 := 100000000) (lo8 := 17365592) (hi8 := 17365596) (pr5 := 15629)
    (by decide) ⟨by decide, by decide⟩
  have c59 := pd01_cell (p1 := 5) (p2 := 9) (l1 := 94291544) (u1 := 94291545)
    (l2 := 100000000) (u2 := 100000000) (lo8 := 11397388) (hi8 := 11397392) (pr5 := 10258)
    (by decide) ⟨by decide, by decide⟩
  norm_num at c16 c36 c56 c17 c37 c57 c19 c39 c59 ⊢
  exact ⟨c16.1, c16.2.1, c16.2.2, c36.1, c36.2.1, c36.2.2, c56.1, c56.2.1, c56.2.2,
    c17.1, c17.2.1, c17.2.2, c37.1, c37.2.1, c37.2.2, c57.1, c57.2.1, c57.2.2,
    c19.1, c19.2.1, c19.2.2, c39.1, c39.2.1, c39.2.2, c59.1, c59.2.1, c59.2.2⟩

/-- Row/column Table 1 monotonicity (`ArXiv.tex` L457–458) on `PD(0.1, 0.9)`, `Beta(0.2, 1)`, and
`Beta(0.5, 1)`: decreasing in `τ₁ ∈ {0.1, 0.3, 0.5}` and increasing in `τ₂ ∈ {0.6, 0.7, 0.9}`. -/
theorem table1_closedForm_grid_monotonicity :
    ∀ μ ∈ ({powerMeasure (1 / 10) (9 / 10), betaMeasure (1 / 5) 1,
        betaMeasure (1 / 2) 1} : Set (Measure ℝ)),
      (crie μ (5 / 10) (6 / 10) < crie μ (3 / 10) (6 / 10) ∧
        crie μ (3 / 10) (6 / 10) < crie μ (1 / 10) (6 / 10) ∧
        crie μ (5 / 10) (7 / 10) < crie μ (3 / 10) (7 / 10) ∧
        crie μ (3 / 10) (7 / 10) < crie μ (1 / 10) (7 / 10) ∧
        crie μ (5 / 10) (9 / 10) < crie μ (3 / 10) (9 / 10) ∧
        crie μ (3 / 10) (9 / 10) < crie μ (1 / 10) (9 / 10)) ∧
      (crie μ (1 / 10) (6 / 10) < crie μ (1 / 10) (7 / 10) ∧
        crie μ (1 / 10) (7 / 10) < crie μ (1 / 10) (9 / 10) ∧
        crie μ (3 / 10) (6 / 10) < crie μ (3 / 10) (7 / 10) ∧
        crie μ (3 / 10) (7 / 10) < crie μ (3 / 10) (9 / 10) ∧
        crie μ (5 / 10) (6 / 10) < crie μ (5 / 10) (7 / 10) ∧
        crie μ (5 / 10) (7 / 10) < crie μ (5 / 10) (9 / 10)) := by
  intro μ hμ
  rcases hμ with rfl | rfl | rfl
  · obtain ⟨h16l, h16u, _, h36l, h36u, _, h56l, h56u, _, h17l, h17u, _, h37l, h37u, _,
      h57l, h57u, _, h19l, h19u, _, h39l, h39u, _, h59l, h59u, _⟩ := table1_power_one_tenth
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith
  · obtain ⟨h16l, h16u, _, h36l, h36u, _, h56l, h56u, _, h17l, h17u, _, h37l, h37u, _,
      h57l, h57u, _, h19l, h19u, _, h39l, h39u, _, h59l, h59u, _⟩ := table1_beta_one_fifth
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith
  · obtain ⟨h16l, h16u, _, h36l, h36u, _, h56l, h56u, _, h17l, h17u, _, h37l, h37u, _,
      h57l, h57u, _, h19eq, _, h39l, h39u, _, h59l, h59u, _⟩ := table1_beta_half
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith

end Table1ClosedFormResults

end Papers.arxiv_2603_16037
