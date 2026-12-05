module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21719.Basic
public import Papers.arxiv_2602_21719.BalanceIntegral
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Squared-Amplitude Budget and Balance Regimes

This module formalizes the asymptotic analysis of the squared-amplitude budget
`B_P(x) = ∑_{p ≤ P} p ^ (-2x)` (`sqAmplitudeBudget`) and its comparison with the continuous
prime-density integral model `sqAmplitudeIntegral` (`Papers.arxiv_2602_21719.BalanceIntegral`)
from Jouni J. Takalo, *Prime-Weighted Interference Patterns Inspired by the Euler Product*
(`arXiv:2602.21719`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.isEquivalent_sqAmplitudeBudget_sqAmplitudeIntegral`: rigorous
  asymptotic equivalence `B_P(x) ~ ∫_2^P u ^ (-2x) / log u du` as `P → ∞` for `x ≤ 1 / 2`.
* High-energy regime (`x < 1 / 2`):
  - `Papers.arxiv_2602_21719.tendsto_sqAmplitudeBudget_div_rpow_div_log`
  - `Papers.arxiv_2602_21719.isEquivalent_sqAmplitudeBudget_high_energy`
  - `Papers.arxiv_2602_21719.eventually_rpow_le_sqAmplitudeBudget`
  - `Papers.arxiv_2602_21719.isBigO_sqAmplitudeBudget_rpow`
  - `Papers.arxiv_2602_21719.tendsto_sqAmplitudeBudget_atTop_of_le_half`
* Balance regime (`x = 1 / 2`):
  - `Papers.arxiv_2602_21719.sqAmplitudeBudget_half_eq_mertensSecondSum`
  - `Papers.arxiv_2602_21719.abs_sqAmplitudeBudget_half_sub_log_log_le`
  - `Papers.arxiv_2602_21719.tendsto_sqAmplitudeBudget_half_div_log_log`
  - `Papers.arxiv_2602_21719.isEquivalent_sqAmplitudeBudget_half_log_log`
* Over-damped regime (`x > 1 / 2`) and sharp threshold:
  - `Papers.arxiv_2602_21719.sqAmplitudeBudget_le_primeZeta`
  - `Papers.arxiv_2602_21719.bddAbove_range_sqAmplitudeBudget`
  - `Papers.arxiv_2602_21719.tendsto_sqAmplitudeBudget_primeZeta`
  - `Papers.arxiv_2602_21719.bddAbove_range_sqAmplitudeBudget_iff`

## Source correspondence

* Squared-amplitude integral heuristic (`isEquivalent_sqAmplitudeBudget_sqAmplitudeIntegral`):
  `Manuscript_1.tex`, Section 4.
* Proposition 2, three amplitude regimes and distinguished balance
  exponent `x = 1 / 2`: `Manuscript_1.tex`, Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace Papers.arxiv_2602_21719

section BalanceRegime

/-- At the balance exponent `x = 1 / 2`, `sqAmplitudeBudget P (1 / 2)` coincides with the
Meissel–Mertens prime reciprocal sum `EulerProduct.mertensSecondSum P`. -/
theorem sqAmplitudeBudget_half_eq_mertensSecondSum (P : ℝ) :
    sqAmplitudeBudget P (1 / 2) = EulerProduct.mertensSecondSum P := by
  rw [sqAmplitudeBudget_def, EulerProduct.mertensSecondSum_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one, one_div]

/-- Quantitative Meissel–Mertens bound at `x = 1 / 2`: for every `P ≥ 2`,
`|sqAmplitudeBudget P (1 / 2) - log (log P) - B| ≤ 15 / log P`. -/
theorem abs_sqAmplitudeBudget_half_sub_log_log_le {P : ℝ} (hP : 2 ≤ P) :
    |sqAmplitudeBudget P (1 / 2) - Real.log (Real.log P) -
        EulerProduct.meisselMertensConstant| ≤
      15 / Real.log P := by
  rw [sqAmplitudeBudget_half_eq_mertensSecondSum]
  exact EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hP

/-- In the balance regime `x = 1 / 2`, the ratio `sqAmplitudeBudget P (1 / 2) / log (log P)`
converges to `1` as `P → ∞`. -/
theorem tendsto_sqAmplitudeBudget_half_div_log_log :
    Tendsto (fun P : ℝ ↦ sqAmplitudeBudget P (1 / 2) / Real.log (Real.log P)) atTop (𝓝 1) := by
  have hloglog : Tendsto (fun P : ℝ ↦ Real.log (Real.log P)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdiff :
      Tendsto (fun P : ℝ ↦ sqAmplitudeBudget P (1 / 2) - Real.log (Real.log P))
        atTop (𝓝 EulerProduct.meisselMertensConstant) := by
    simpa only [sqAmplitudeBudget_half_eq_mertensSecondSum] using
      EulerProduct.tendsto_mertensSecondSum_sub_log_log
  have hzero :
      Tendsto
        (fun P : ℝ ↦
          (sqAmplitudeBudget P (1 / 2) - Real.log (Real.log P)) / Real.log (Real.log P))
        atTop (𝓝 0) :=
    hdiff.div_atTop hloglog
  have hadd :
      Tendsto
        (fun P : ℝ ↦
          (sqAmplitudeBudget P (1 / 2) - Real.log (Real.log P)) / Real.log (Real.log P) + 1)
        atTop (𝓝 1) := by
    simpa only [zero_add] using hzero.add tendsto_const_nhds
  refine hadd.congr' ?_
  filter_upwards [hloglog.eventually_gt_atTop 0] with P hP
  field_simp [hP.ne']
  ring

/-- In the balance regime `x = 1 / 2`, `sqAmplitudeBudget P (1 / 2) ~ log (log P)` as `P → ∞`. -/
theorem isEquivalent_sqAmplitudeBudget_half_log_log :
    (fun P : ℝ ↦ sqAmplitudeBudget P (1 / 2)) ~[atTop] (fun P : ℝ ↦ Real.log (Real.log P)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_sqAmplitudeBudget_half_div_log_log

end BalanceRegime

section HighEnergyRegime

/-- In the high-energy regime `x < 1 / 2`, the ratio
`sqAmplitudeBudget P x / (P ^ (1 - 2 * x) / ((1 - 2 * x) * log P))` converges to `1` as `P → ∞`. -/
theorem tendsto_sqAmplitudeBudget_div_rpow_div_log {x : ℝ} (hx : x < 1 / 2) :
    Tendsto
      (fun P : ℝ ↦ sqAmplitudeBudget P x / (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)))
      atTop (𝓝 1) := by
  have hsum : Tendsto
      (fun P : ℝ ↦
        (sqAmplitudeBudget P x - sqAmplitudeIntegral P x) /
            (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)) +
          sqAmplitudeIntegral P x / (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)))
      atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_budget_sub_integral_div_rpow_div_log hx).add
        (tendsto_sqAmplitudeIntegral_div_rpow_div_log hx)
  refine hsum.congr fun P ↦ ?_
  ring

/-- In the high-energy regime `x < 1 / 2`,
`sqAmplitudeBudget P x ~ P ^ (1 - 2 * x) / ((1 - 2 * x) * log P)` as `P → ∞`. -/
theorem isEquivalent_sqAmplitudeBudget_high_energy {x : ℝ} (hx : x < 1 / 2) :
    (fun P : ℝ ↦ sqAmplitudeBudget P x) ~[atTop]
      (fun P : ℝ ↦ P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_sqAmplitudeBudget_div_rpow_div_log hx)

/-- For `x ≤ 1 / 2`, the squared-amplitude budget `sqAmplitudeBudget P x` is asymptotically
equivalent as `P → ∞` to the continuous prime-density integral `sqAmplitudeIntegral P x`. -/
theorem isEquivalent_sqAmplitudeBudget_sqAmplitudeIntegral {x : ℝ} (hx : x ≤ 1 / 2) :
    (fun P : ℝ ↦ sqAmplitudeBudget P x) ~[atTop] (fun P : ℝ ↦ sqAmplitudeIntegral P x) := by
  rcases lt_or_eq_of_le hx with hx_lt | rfl
  · exact (isEquivalent_sqAmplitudeBudget_high_energy hx_lt).trans
      (isEquivalent_sqAmplitudeIntegral_high_energy hx_lt).symm
  · exact isEquivalent_sqAmplitudeBudget_half_log_log.trans
      isEquivalent_sqAmplitudeIntegral_half_log_log.symm

/-- Polynomial lower growth in the high-energy regime `x < 1 / 2`: for every `α < 1 - 2 * x`,
`P ^ α ≤ sqAmplitudeBudget P x` holds eventually as `P → ∞`. -/
theorem eventually_rpow_le_sqAmplitudeBudget {x α : ℝ} (hx : x < 1 / 2) (hα : α < 1 - 2 * x) :
    ∀ᶠ P : ℝ in atTop, P ^ α ≤ sqAmplitudeBudget P x := by
  set β : ℝ := 1 - 2 * x
  set γ : ℝ := β - α
  have hβ : 0 < β := sub_pos.mpr (by linarith)
  have hγ : 0 < γ := sub_pos.mpr hα
  have hratio : ∀ᶠ P : ℝ in atTop,
      (1 / 2 : ℝ) ≤ sqAmplitudeBudget P x / (P ^ β / (β * Real.log P)) :=
    (tendsto_sqAmplitudeBudget_div_rpow_div_log hx).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlog_pow : ∀ᶠ P : ℝ in atTop, Real.log P / P ^ γ ≤ (2 * β)⁻¹ :=
    ((isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero).eventually
      (Iic_mem_nhds (inv_pos.mpr (by positivity)))
  filter_upwards [eventually_ge_atTop (4 : ℝ), hratio, hlog_pow] with P hP hr hl
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hPγ_pos : 0 < P ^ γ := Real.rpow_pos_of_pos hP0 γ
  have hM_pos : 0 < P ^ β / (β * Real.log P) := by positivity
  have hPα_eq : P ^ α = P ^ β / P ^ γ := by
    rw [eq_div_iff hPγ_pos.ne', ← Real.rpow_add hP0]
    congr 1
    dsimp only [γ]
    ring
  have hden : 2 * β * Real.log P ≤ P ^ γ := by
    have h1 := mul_le_mul_of_nonneg_right hl hPγ_pos.le
    rw [div_mul_cancel₀ _ hPγ_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * β ≠ 0), one_mul] at h2
    linarith
  have hle_M : P ^ α ≤ (1 / 2 : ℝ) * (P ^ β / (β * Real.log P)) := by
    rw [hPα_eq]
    calc P ^ β / P ^ γ
        ≤ P ^ β / (2 * β * Real.log P) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hP0.le β) (by positivity) hden
      _ = (1 / 2 : ℝ) * (P ^ β / (β * Real.log P)) := by
          have hβne : β ≠ 0 := hβ.ne'
          have hlogne : Real.log P ≠ 0 := hlogP.ne'
          field_simp
  have hM_le : (1 / 2 : ℝ) * (P ^ β / (β * Real.log P)) ≤ sqAmplitudeBudget P x :=
    (le_div_iff₀ hM_pos).mp hr
  exact hle_M.trans hM_le

/-- Polynomial upper order in the high-energy regime `x < 1 / 2`:
`sqAmplitudeBudget P x = O(P ^ (1 - 2 * x))` as `P → ∞`. -/
theorem isBigO_sqAmplitudeBudget_rpow {x : ℝ} (hx : x < 1 / 2) :
    (fun P : ℝ ↦ sqAmplitudeBudget P x) =O[atTop] (fun P : ℝ ↦ P ^ (1 - 2 * x)) := by
  have h1 : (fun P : ℝ ↦ sqAmplitudeBudget P x) =O[atTop]
      (fun P : ℝ ↦ P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)) :=
    (isEquivalent_sqAmplitudeBudget_high_energy hx).isBigO
  have h2 : (fun P : ℝ ↦ P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)) =O[atTop]
      (fun P : ℝ ↦ P ^ (1 - 2 * x)) := by
    have hβ : 0 < 1 - 2 * x := sub_pos.mpr (by linarith)
    refine Asymptotics.isBigO_iff.mpr ⟨(1 - 2 * x)⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with P hP
    have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
    have hlog1 : 1 ≤ Real.log P := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hP
    have hden_ge : 1 - 2 * x ≤ (1 - 2 * x) * Real.log P := by nlinarith
    have hden_pos : 0 < (1 - 2 * x) * Real.log P := hβ.trans_le hden_ge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg hP0.le _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hβ hden_ge) (Real.rpow_nonneg hP0.le _)
  exact h1.trans h2

/-- For every `x ≤ 1 / 2`, `sqAmplitudeBudget P x → ∞` as `P → ∞`. -/
theorem tendsto_sqAmplitudeBudget_atTop_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) :
    Tendsto (fun P : ℝ ↦ sqAmplitudeBudget P x) atTop atTop := by
  rcases lt_or_eq_of_le hx with hx_lt | rfl
  · set α : ℝ := (1 - 2 * x) / 2
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt : α < 1 - 2 * x := by dsimp only [α]; linarith
    exact tendsto_atTop_mono' atTop (eventually_rpow_le_sqAmplitudeBudget hx_lt hα_lt)
      (tendsto_rpow_atTop hα_pos)
  · exact isEquivalent_sqAmplitudeBudget_half_log_log.symm.tendsto_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

end HighEnergyRegime

section OverDampedRegime

open PaperLib

private lemma summable_ite_prime_rpow_neg {x : ℝ} (hx : 1 / 2 < x) :
    Summable (fun n : ℕ ↦ if n.Prime then (n : ℝ) ^ (-(2 * x)) else 0) :=
  (Nat.Primes.summable_iff_summable_ite _).mp
    (Real.summable_prime_rpow_neg_iff.mpr (by linarith))

/-- In the over-damped regime `1 / 2 < x`, the real prime zeta value `Real.primeZeta (2 * x)` is
strictly positive. -/
theorem primeZeta_two_mul_pos {x : ℝ} (hx : 1 / 2 < x) : 0 < Real.primeZeta (2 * x) :=
  Real.primeZeta_pos (by linarith)

/-- In the over-damped regime `1 / 2 < x`, every finite squared-amplitude budget
`sqAmplitudeBudget P x` is bounded above by `Real.primeZeta (2 * x)`. -/
theorem sqAmplitudeBudget_le_primeZeta {x : ℝ} (hx : 1 / 2 < x) (P : ℝ) :
    sqAmplitudeBudget P x ≤ Real.primeZeta (2 * x) := by
  rw [sqAmplitudeBudget_def, Real.primeZeta_eq_tsum_ite]
  have hsum_eq :
      ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-(2 * x)) =
        ∑ p ∈ Nat.primesLE ⌊P⌋₊, if p.Prime then (p : ℝ) ^ (-(2 * x)) else 0 :=
    Finset.sum_congr rfl fun p hp ↦ (ite_eq_left (Nat.prime_of_mem_primesLE hp)).symm
  rw [hsum_eq]
  exact (summable_ite_prime_rpow_neg hx).sum_le_tsum (Nat.primesLE ⌊P⌋₊)
    fun _ _ ↦ by split_ifs <;> positivity

/-- In the over-damped regime `1 / 2 < x`, the range of `P ↦ sqAmplitudeBudget P x` is
bounded above. -/
theorem bddAbove_range_sqAmplitudeBudget {x : ℝ} (hx : 1 / 2 < x) :
    BddAbove (Set.range (fun P : ℝ ↦ sqAmplitudeBudget P x)) :=
  ⟨Real.primeZeta (2 * x), Set.forall_mem_range.mpr (sqAmplitudeBudget_le_primeZeta hx)⟩

/-- In the over-damped regime `1 / 2 < x`, `sqAmplitudeBudget P x` converges to
`Real.primeZeta (2 * x)` as `P → ∞`. -/
theorem tendsto_sqAmplitudeBudget_primeZeta {x : ℝ} (hx : 1 / 2 < x) :
    Tendsto (fun P : ℝ ↦ sqAmplitudeBudget P x) atTop (𝓝 (Real.primeZeta (2 * x))) := by
  let g : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ) ^ (-(2 * x)) else 0
  have hg_sum : Summable g := summable_ite_prime_rpow_neg hx
  have htsum : ∑' n : ℕ, g n = Real.primeZeta (2 * x) := Real.primeZeta_eq_tsum_ite.symm
  have hnat : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n) atTop (𝓝 (Real.primeZeta (2 * x))) :=
    htsum ▸ hg_sum.hasSum.tendsto_sum_nat
  have hfloor : Tendsto (fun P : ℝ ↦ ⌊P⌋₊ + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨(N : ℝ), fun P hP ↦ ?_⟩
    exact (Nat.le_floor hP).trans (Nat.le_succ _)
  refine (hnat.comp hfloor).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with P _
  have hprimes : (Finset.range (⌊P⌋₊ + 1)).filter Nat.Prime = Nat.primesLE ⌊P⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [Function.comp_apply, sqAmplitudeBudget_def, ← hprimes, Finset.sum_filter]

/-- Sharp threshold characterization: `P ↦ sqAmplitudeBudget P x` is bounded above if and only if
`1 / 2 < x`. -/
theorem bddAbove_range_sqAmplitudeBudget_iff (x : ℝ) :
    BddAbove (Set.range (fun P : ℝ ↦ sqAmplitudeBudget P x)) ↔ 1 / 2 < x := by
  refine ⟨fun hbdd ↦ ?_, fun hx ↦ bddAbove_range_sqAmplitudeBudget hx⟩
  by_contra hle
  push Not at hle
  obtain ⟨M, hM⟩ := hbdd
  have hev := (tendsto_sqAmplitudeBudget_atTop_of_le_half hle).eventually_ge_atTop (M + 1)
  obtain ⟨P, hP⟩ := hev.exists
  have hle_M : sqAmplitudeBudget P x ≤ M := hM ⟨P, rfl⟩
  linarith

end OverDampedRegime

end Papers.arxiv_2602_21719
