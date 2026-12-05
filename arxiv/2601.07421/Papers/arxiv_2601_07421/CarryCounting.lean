module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2601_07421.ValuationReduction

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Small-Prime Carry Counting and Chernoff Bounds for Erdős Problem #728

This module formalizes the setup and probabilistic counting estimates for the small-prime range
`p ≤ 2 * k` in `main.tex`, proved in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `eta`, `digitDepthWith`, `digitDepth`, `largeDigitProb`, `expectedLargeDigits`: the exponent
  slack `η = 1 / 10`, base-`p` inspection depth `L_p = ⌊(1 - η) log M / log p⌋₊`, large-digit
  probability `θ(p)` (`1 / 2` for `p = 2` and `(p - 1) / (2 * p)` otherwise), and mean
  `μ_p = L_p * θ(p)`.
* `largeDigitCountL`, `largeDigitCount`, `largeDigitCountL_le_kappa`, `largeDigitCount_le_kappa`:
  the count `X_p(m)` of low-order base-`p` digits at least `⌈p / 2⌉` and the forced-carry lower
  bound `X_p(m) ≤ κ_p(m)`.
* `spikeRadius`, `spikeSlack`, `badCarrySet`, `badSpikeSet`, `badSpikeSetStd`, `badSet`: the spike
  threshold `J_p = ⌊log_p k⌋`, slack `t(M) = ⌈10 log log M⌉`, and bad-integer sets in `[M, 2 * M]`.
* `card_Icc_mod_mem_le`, `density_Icc_mod_mem_le`: residue-class counting and uniformity bounds in
  `[M, 2 * M]` modulo `Q`.
* `prob_le_half_mean_le_exp_of_hasLaw_binomial`, `hasLaw_largeDigitCountL`,
  `card_filter_largeDigitCountL_le`: the binomial lower-tail Chernoff bound and exact binomial law
  for `largeDigitCountL` under uniform sampling modulo `p ^ L`.
* `badCarrySet_card_le`, `badSpikeSet_card_le`, `badSpikeSet_card_le_rpow`: cardinality upper
  bounds for `badCarrySet p M` and `badSpikeSet p k t M`.

## Source correspondence

* `main.tex` (, Subsection "The range
  `p ≤ 2k`" and Subsubsection ):
  * Parameters and digit counts (`η`, `L_p`, `θ(p)`, `μ_p`, `X_p(m)`, `J_p`, `t(M)`): `eta`,
    `digitDepthWith`, `digitDepth`, `largeDigitProb`, `expectedLargeDigits`, `largeDigitCountL`,
    `largeDigitCount`, `spikeRadius`, `spikeSlack`.
  *  — `largeDigitCountL_le_kappa`, `largeDigitCount_le_kappa`.
  * , , `Bad(M)` — `badCarrySet`, `badSpikeSet`,
    `badSpikeSetStd`, `badSet`.
  *  — `card_Icc_mod_mem_le`.
  *  — `density_Icc_mod_mem_le`.
  *  — `prob_le_half_mean_le_exp_of_hasLaw_binomial`,
    `hasLaw_largeDigitCountL`, `card_filter_largeDigitCountL_le`.
  *  — `badCarrySet_card_le`.
  *  — `badSpikeSet_card_le`, `badSpikeSet_card_le_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_07421

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

/-! ### Parameters, Digit Counts, and Bad-Integer Sets -/

/-- The exponent slack parameter `η = 1 / 10`. -/
def eta : ℝ := 1 / 10

/-- Definitional expansion of `eta`. -/
theorem eta_def : eta = 1 / 10 := by rfl

/-- Positivity of `eta`. -/
theorem eta_pos : (0 : ℝ) < eta := by
  rw [eta_def]
  norm_num

/-- Nonnegativity of `eta`. -/
theorem eta_nonneg : (0 : ℝ) ≤ eta := eta_pos.le

/-- Upper bound `eta ≤ 1`. -/
theorem eta_le_one : eta ≤ 1 := by
  rw [eta_def]
  norm_num

/-- Parameterized base-`p` digit depth `⌊(1 - η) * log M / log p⌋₊`. -/
def digitDepthWith (η : ℝ) (p M : ℕ) : ℕ :=
  ⌊(1 - η) * Real.log M / Real.log p⌋₊

/-- Definitional expansion of `digitDepthWith`. -/
theorem digitDepthWith_def (η : ℝ) (p M : ℕ) :
    digitDepthWith η p M = ⌊(1 - η) * Real.log M / Real.log p⌋₊ := by rfl

/-- Default base-`p` digit depth `L_p = digitDepthWith eta p M`. -/
def digitDepth (p M : ℕ) : ℕ :=
  digitDepthWith eta p M

/-- Definitional expansion of `digitDepth`. -/
theorem digitDepth_def (p M : ℕ) : digitDepth p M = digitDepthWith eta p M := by rfl

/-- Upper bound `p ^ digitDepthWith η p M ≤ M ^ (1 - η)` when `η ≤ 1`, `2 ≤ p`, and `1 ≤ M`. -/
theorem pow_digitDepthWith_le {η : ℝ} (hη1 : η ≤ 1) {p : ℕ} (hp : 2 ≤ p)
    {M : ℕ} (hM : 1 ≤ M) :
    (p : ℝ) ^ digitDepthWith η p M ≤ (M : ℝ) ^ (1 - η) := by
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := by linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have harg_nn : 0 ≤ (1 - η) * Real.log M / Real.log p := by positivity
  have hfloor : (digitDepthWith η p M : ℝ) ≤ (1 - η) * Real.log M / Real.log p := by
    rw [digitDepthWith_def]
    exact Nat.floor_le harg_nn
  have hmul : (digitDepthWith η p M : ℝ) * Real.log p ≤ (1 - η) * Real.log M :=
    (le_div_iff₀ hlogp_pos).mp hfloor
  have hexp := Real.exp_le_exp.mpr hmul
  rw [mul_comm (digitDepthWith η p M : ℝ) (Real.log p), mul_comm (1 - η) (Real.log M)] at hexp
  rwa [← Real.rpow_def_of_pos hp_pos, Real.rpow_natCast, ← Real.rpow_def_of_pos hM_pos] at hexp

/-- Default-parameter specialization `p ^ digitDepth p M ≤ M ^ (1 - eta)`. -/
theorem pow_digitDepth_le {p : ℕ} (hp : 2 ≤ p) {M : ℕ} (hM : 1 ≤ M) :
    (p : ℝ) ^ digitDepth p M ≤ (M : ℝ) ^ (1 - eta) := by
  rw [digitDepth_def]
  exact pow_digitDepthWith_le eta_le_one hp hM

/-- Probability `θ(p)` that a uniform base-`p` digit is at least `⌈p / 2⌉`. -/
def largeDigitProb (p : ℕ) : ℝ :=
  if p = 2 then 1 / 2 else ((p : ℝ) - 1) / (2 * (p : ℝ))

/-- Definitional expansion of `largeDigitProb`. -/
theorem largeDigitProb_def (p : ℕ) :
    largeDigitProb p = if p = 2 then 1 / 2 else ((p : ℝ) - 1) / (2 * (p : ℝ)) := by rfl

/-- Evaluation of `largeDigitProb` at `p = 2`. -/
@[simp]
theorem largeDigitProb_two : largeDigitProb 2 = 1 / 2 := by
  rw [largeDigitProb_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `largeDigitProb` for `p ≠ 2`. -/
theorem largeDigitProb_of_ne_two {p : ℕ} (hp : p ≠ 2) :
    largeDigitProb p = ((p : ℝ) - 1) / (2 * (p : ℝ)) := by
  rw [largeDigitProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- Lower bound `1 / 3 ≤ largeDigitProb p` for every prime `p`. -/
theorem one_third_le_largeDigitProb {p : ℕ} (hp : p.Prime) :
    (1 / 3 : ℝ) ≤ largeDigitProb p := by
  by_cases h2 : p = 2
  · subst h2
    rw [largeDigitProb_two]
    norm_num
  · rw [largeDigitProb_of_ne_two h2]
    have hp3_nat : 3 ≤ p := by have := hp.two_le; omega
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3_nat
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Upper bound `largeDigitProb p ≤ 1 / 2` for every prime `p`. -/
theorem largeDigitProb_le_half {p : ℕ} (hp : p.Prime) :
    largeDigitProb p ≤ 1 / 2 := by
  by_cases h2 : p = 2
  · subst h2
    rw [largeDigitProb_two]
  · rw [largeDigitProb_of_ne_two h2]
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- For every prime `p`, `largeDigitProb p` lies in `[0, 1]`. -/
theorem largeDigitProb_unitInterval {p : ℕ} (hp : p.Prime) :
    largeDigitProb p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_trans (by norm_num) (one_third_le_largeDigitProb hp),
    le_trans (largeDigitProb_le_half hp) (by norm_num)⟩

/-- Expected number `μ_p = L_p * θ(p)` of large base-`p` digits among the first `L_p` digits. -/
def expectedLargeDigits (p M : ℕ) : ℝ :=
  (digitDepth p M : ℝ) * largeDigitProb p

/-- Definitional expansion of `expectedLargeDigits`. -/
theorem expectedLargeDigits_def (p M : ℕ) :
    expectedLargeDigits p M = (digitDepth p M : ℝ) * largeDigitProb p := by rfl

/-- Nonnegativity of `expectedLargeDigits p M` for every prime `p`. -/
theorem expectedLargeDigits_nonneg {p : ℕ} (hp : p.Prime) (M : ℕ) :
    0 ≤ expectedLargeDigits p M := by
  rw [expectedLargeDigits_def]
  exact mul_nonneg (Nat.cast_nonneg _) (largeDigitProb_unitInterval hp).1

/-- Number of positions `j < L` whose base-`p` digit of `m` is at least `(p + 1) / 2`. -/
def largeDigitCountL (p L m : ℕ) : ℕ :=
  #{j ∈ Finset.range L | (p + 1) / 2 ≤ m / p ^ j % p}

/-- Definitional expansion of `largeDigitCountL`. -/
theorem largeDigitCountL_def (p L m : ℕ) :
    largeDigitCountL p L m = #{j ∈ Finset.range L | (p + 1) / 2 ≤ m / p ^ j % p} := by rfl

/-- At `L = 0`, `largeDigitCountL p 0 m` vanishes. -/
@[simp]
theorem largeDigitCountL_zero_middle (p m : ℕ) : largeDigitCountL p 0 m = 0 := by
  simp [largeDigitCountL_def]

/-- For `2 ≤ p`, `largeDigitCountL p L m` depends only on `m % p ^ L`. -/
theorem largeDigitCountL_mod_pow {p : ℕ} (hp : 2 ≤ p) (L m : ℕ) :
    largeDigitCountL p L (m % p ^ L) = largeDigitCountL p L m := by
  rw [largeDigitCountL_def, largeDigitCountL_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj ↦ ?_
  have hp_pos : 0 < p := by omega
  have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
  set r := L - j
  have hr : 1 ≤ r := by omega
  have hpowL : p ^ L = p ^ j * p ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hm : m = m % p ^ L + p ^ j * (p ^ r * (m / p ^ L)) := by
    calc
      m = m % p ^ L + p ^ L * (m / p ^ L) := (Nat.mod_add_div m (p ^ L)).symm
      _ = m % p ^ L + p ^ j * (p ^ r * (m / p ^ L)) := by rw [hpowL, mul_assoc]
  have hdiv : m / p ^ j = (m % p ^ L) / p ^ j + p ^ r * (m / p ^ L) := by
    conv_lhs => rw [hm]
    exact Nat.add_mul_div_left (m % p ^ L) (p ^ r * (m / p ^ L)) hpj_pos
  have hpr : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  rw [hdiv, hpr, mul_assoc, Nat.add_mul_mod_self_left]

/-- Number `X_p(m)` of the first `digitDepth p M` base-`p` digits of `m` that are at least
`(p + 1) / 2`. -/
def largeDigitCount (p M m : ℕ) : ℕ :=
  largeDigitCountL p (digitDepth p M) m

/-- Definitional expansion of `largeDigitCount`. -/
theorem largeDigitCount_def (p M m : ℕ) :
    largeDigitCount p M m = largeDigitCountL p (digitDepth p M) m := by rfl

/-- Baseline spike threshold `J_p = ⌊log_p k⌋`. -/
def spikeRadius (p k : ℕ) : ℕ :=
  Nat.log p k

/-- Definitional expansion of `spikeRadius`. -/
theorem spikeRadius_def (p k : ℕ) : spikeRadius p k = Nat.log p k := by rfl

/-- Logarithmic spike slack `t(M) = ⌈10 * log (log M)⌉₊`. -/
def spikeSlack (M : ℕ) : ℕ :=
  Nat.ceil (10 * Real.log (Real.log M))

/-- Definitional expansion of `spikeSlack`. -/
theorem spikeSlack_def (M : ℕ) : spikeSlack M = Nat.ceil (10 * Real.log (Real.log M)) := by rfl

/-- Bad-carry set `BadCarry_p(M)` of integers `m ∈ [M, 2 * M]` with
`largeDigitCount p M m < expectedLargeDigits p M / 2`. -/
def badCarrySet (p M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc M (2 * M)).filter fun m ↦
    (largeDigitCount p M m : ℝ) < expectedLargeDigits p M / 2

/-- Membership characterization for `badCarrySet`. -/
@[simp]
theorem mem_badCarrySet {p M m : ℕ} :
    m ∈ badCarrySet p M ↔
      m ∈ Finset.Icc M (2 * M) ∧ (largeDigitCount p M m : ℝ) < expectedLargeDigits p M / 2 := by
  classical
  unfold badCarrySet
  exact Finset.mem_filter

/-- `badCarrySet p M` is a subset of `Finset.Icc M (2 * M)`. -/
theorem badCarrySet_subset_Icc (p M : ℕ) : badCarrySet p M ⊆ Finset.Icc M (2 * M) := by
  intro m hm
  exact (mem_badCarrySet.mp hm).1

/-- Bad-spike set of integers `m ∈ [M, 2 * M]` with `spikeRadius p k + t ≤ maxIntervalVal p m k`.
-/
def badSpikeSet (p k t M : ℕ) : Finset ℕ :=
  (Finset.Icc M (2 * M)).filter fun m ↦ spikeRadius p k + t ≤ maxIntervalVal p m k

/-- Definitional expansion of `badSpikeSet`. -/
theorem badSpikeSet_def (p k t M : ℕ) :
    badSpikeSet p k t M =
      (Finset.Icc M (2 * M)).filter fun m ↦ spikeRadius p k + t ≤ maxIntervalVal p m k := by rfl

/-- Membership characterization for `badSpikeSet`. -/
theorem mem_badSpikeSet {p k t M m : ℕ} :
    m ∈ badSpikeSet p k t M ↔
      m ∈ Finset.Icc M (2 * M) ∧ spikeRadius p k + t ≤ maxIntervalVal p m k := by
  rw [badSpikeSet_def, Finset.mem_filter]

/-- `badSpikeSet p k t M` is a subset of `Finset.Icc M (2 * M)`. -/
theorem badSpikeSet_subset_Icc (p k t M : ℕ) : badSpikeSet p k t M ⊆ Finset.Icc M (2 * M) := by
  intro m hm
  exact (mem_badSpikeSet.mp hm).1

/-- Standard bad-spike set `BadSpike_p(M)` with `k = ⌊c * log M⌋₊` and `t = spikeSlack M`. -/
def badSpikeSetStd (c : ℝ) (p M : ℕ) : Finset ℕ :=
  badSpikeSet p ⌊c * Real.log M⌋₊ (spikeSlack M) M

/-- Definitional expansion of `badSpikeSetStd`. -/
theorem badSpikeSetStd_def (c : ℝ) (p M : ℕ) :
    badSpikeSetStd c p M = badSpikeSet p ⌊c * Real.log M⌋₊ (spikeSlack M) M := by rfl

/-- Membership characterization for `badSpikeSetStd`. -/
theorem mem_badSpikeSetStd {c : ℝ} {p M m : ℕ} :
    m ∈ badSpikeSetStd c p M ↔
      m ∈ Finset.Icc M (2 * M) ∧
        spikeRadius p ⌊c * Real.log M⌋₊ + spikeSlack M ≤
          maxIntervalVal p m ⌊c * Real.log M⌋₊ := by
  rw [badSpikeSetStd_def, mem_badSpikeSet]

/-- Union `Bad(M)` of all bad-carry and bad-spike integers across primes `p ≤ 2 * ⌊c * log M⌋₊`.
-/
def badSet (c : ℝ) (M : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * ⌊c * Real.log M⌋₊)).biUnion fun p ↦
    badCarrySet p M ∪ badSpikeSetStd c p M

/-- Definitional expansion of `badSet`. -/
theorem badSet_def (c : ℝ) (M : ℕ) :
    badSet c M =
      (Nat.primesLE (2 * ⌊c * Real.log M⌋₊)).biUnion fun p ↦
        badCarrySet p M ∪ badSpikeSetStd c p M := by rfl

/-- Membership characterization for `badSet`. -/
theorem mem_badSet {c : ℝ} {M m : ℕ} :
    m ∈ badSet c M ↔
      ∃ p ∈ Nat.primesLE (2 * ⌊c * Real.log M⌋₊),
        m ∈ badCarrySet p M ∨ m ∈ badSpikeSetStd c p M := by
  rw [badSet_def, Finset.mem_biUnion]
  simp only [Finset.mem_union]

/-- `badSet c M` is a subset of `Finset.Icc M (2 * M)`. -/
theorem badSet_subset_Icc (c : ℝ) (M : ℕ) : badSet c M ⊆ Finset.Icc M (2 * M) := by
  intro m hm
  obtain ⟨p, _, hp⟩ := mem_badSet.mp hm
  rcases hp with h | h
  · exact badCarrySet_subset_Icc p M h
  · exact badSpikeSet_subset_Icc p ⌊c * Real.log M⌋₊ (spikeSlack M) M h

/-! ### Forced Carries from Large Digits -/

/-- Forced carries from large digits: each base-`p` digit `d ≥ (p + 1) / 2` forces a carry at
that position when doubling `m`, so `largeDigitCountL p L m ≤ kappa p m`. -/
theorem largeDigitCountL_le_kappa {p : ℕ} (hp : p.Prime) (L m : ℕ) :
    largeDigitCountL p L m ≤ kappa p m := by
  rw [kappa_eq_radixCarry hp m]
  set B := max (Nat.log p (m + m)) L + 1
  have hB : Nat.log p (m + m) < B := by omega
  rw [Nat.radixCarry_eq_card_Ico hp.two_le hB, largeDigitCountL_def]
  refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h)
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
  obtain ⟨hjL, hdig⟩ := hj
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  set d := m / p ^ j % p
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hm_decomp : m = p ^ (j + 1) * (m / p ^ j / p) + (p ^ j * d + m % p ^ j) := by
    calc
      m = p ^ j * (m / p ^ j) + m % p ^ j := (Nat.div_add_mod m (p ^ j)).symm
      _ = p ^ j * (p * (m / p ^ j / p) + d) + m % p ^ j := by rw [Nat.div_add_mod (m / p ^ j) p]
      _ = p ^ (j + 1) * (m / p ^ j / p) + (p ^ j * d + m % p ^ j) := by
          rw [pow_succ]
          ring
  have hd_lt : d < p := Nat.mod_lt _ hp.pos
  have hrem_lt : p ^ j * d + m % p ^ j < p ^ (j + 1) := by
    have hm_lt : m % p ^ j < p ^ j := Nat.mod_lt m hpj_pos
    calc
      p ^ j * d + m % p ^ j < p ^ j * d + p ^ j := by omega
      _ = p ^ j * (d + 1) := by ring
      _ ≤ p ^ j * p := Nat.mul_le_mul_left (p ^ j) (by omega)
      _ = p ^ (j + 1) := (pow_succ p j).symm
  have hmod_eq : m % p ^ (j + 1) = p ^ j * d + m % p ^ j := by
    conv_lhs => rw [hm_decomp]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hp_le_2d : p ≤ 2 * d := by omega
  calc
    p ^ (j + 1) = p ^ j * p := pow_succ p j
    _ ≤ p ^ j * (2 * d) := Nat.mul_le_mul_left (p ^ j) hp_le_2d
    _ = 2 * (p ^ j * d) := by ring
    _ ≤ 2 * (m % p ^ (j + 1)) := by
      rw [hmod_eq]
      exact Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
    _ = m % p ^ (j + 1) + m % p ^ (j + 1) := by ring

/-- Specialization of `largeDigitCountL_le_kappa` to `largeDigitCount`: for every prime `p`, `M`,
and `m`, `largeDigitCount p M m ≤ kappa p m`. -/
theorem largeDigitCount_le_kappa {p : ℕ} (hp : p.Prime) (M m : ℕ) :
    largeDigitCount p M m ≤ kappa p m := by
  rw [largeDigitCount_def]
  exact largeDigitCountL_le_kappa hp (digitDepth p M) m

/-! ### Residue-Class Counting and Uniformity -/

private lemma card_Icc_mod_eq_le {Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) (r : ZMod Q) :
    #{m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) = r} ≤ M / Q + 1 := by
  have hQ_pos : 0 < Q := by omega
  let s := {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) = r}
  have hinj : Set.InjOn (fun m ↦ (m - M) / Q) (s : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm₁ hm₂
    have hdiff_lt {a b : ℕ} (haM : M ≤ a) (hab : a < b) (ha : ((a : ℕ) : ZMod Q) = r)
        (hb : ((b : ℕ) : ZMod Q) = r) (hd : (a - M) / Q = (b - M) / Q) : False := by
      have hdvd : Q ∣ b - a := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_sub hab.le, hb, ha, sub_self]
      have hQle : Q ≤ b - a := Nat.le_of_dvd (by omega) hdvd
      have hda := (Nat.div_add_mod (a - M) Q).symm
      have hdb := (Nat.div_add_mod (b - M) Q).symm
      have hma : (a - M) % Q < Q := Nat.mod_lt _ hQ_pos
      have hmb : (b - M) % Q < Q := Nat.mod_lt _ hQ_pos
      rw [hd] at hda
      omega
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact False.elim (hdiff_lt hm₁.1.1 hlt hm₁.2 hm₂.2 hdiv)
    · exact heq
    · exact False.elim (hdiff_lt hm₂.1.1 hgt hm₂.2 hm₁.2 hdiv.symm)
  have hmap : Set.MapsTo (fun m ↦ (m - M) / Q) (s : Set ℕ) (Finset.range (M / Q + 1) : Set ℕ) := by
    intro m hm
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm
    simp only [Finset.coe_range, Set.mem_Iio]
    have hle : (m - M) / Q ≤ M / Q := Nat.div_le_div_right (by omega)
    omega
  calc
    #s ≤ #(Finset.range (M / Q + 1)) := Finset.card_le_card_of_injOn _ hmap hinj
    _ = M / Q + 1 := Finset.card_range _

/-- Residue-class counting in `[M, 2 * M]`: for `1 ≤ Q` and `S : Finset (ZMod Q)`, the number of
`m ∈ [M, 2 * M]` with `(m : ZMod Q) ∈ S` is at most `|S| * ((M + 1) / Q + 2)`. -/
theorem card_Icc_mod_mem_le {Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) (S : Finset (ZMod Q)) :
    ({m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) ≤
      (S.card : ℝ) * ((M + 1 : ℝ) / Q + 2) := by
  have hsub : {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} ⊆
      S.biUnion fun r ↦ {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) = r} := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hm ⊢
    exact ⟨((m : ℕ) : ZMod Q), hm.2, hm.1, rfl⟩
  have hnat : #{m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} ≤ S.card * (M / Q + 1) := by
    calc
      #{m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}
          ≤ #(S.biUnion fun r ↦ {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) = r}) :=
            Finset.card_le_card hsub
      _ ≤ ∑ r ∈ S, #{m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) = r} := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ S, (M / Q + 1) := Finset.sum_le_sum fun r _ ↦ card_Icc_mod_eq_le hQ M r
      _ = S.card * (M / Q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hcast : (#{m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} : ℝ) ≤
      (S.card : ℝ) * ((M / Q : ℕ) + 1 : ℝ) := by
    exact_mod_cast hnat
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hdiv : ((M / Q : ℕ) : ℝ) + 1 ≤ (M + 1 : ℝ) / Q + 2 := by
    have h1 : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / Q := Nat.cast_div_le
    have h2 : (M : ℝ) / Q ≤ (M + 1 : ℝ) / Q := by
      exact div_le_div_of_nonneg_right (by linarith) hQ_pos.le
    linarith
  exact hcast.trans (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _))

/-- Uniformity consequence in `[M, 2 * M]`: when `1 ≤ Q ≤ M ^ (1 - η)`, the fraction of
`m ∈ [M, 2 * M]` with `(m : ZMod Q) ∈ S` is at most `|S| / Q + 2 / M ^ η`. -/
theorem density_Icc_mod_mem_le {Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) (η : ℝ)
    (hQM : (Q : ℝ) ≤ (M : ℝ) ^ (1 - η)) (S : Finset (ZMod Q)) :
    ({m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) / (M + 1 : ℝ) ≤
      (S.card : ℝ) / Q + 2 / (M : ℝ) ^ η := by
  rcases eq_or_ne M 0 with rfl | hM_ne
  · simp only [Nat.cast_zero, zero_add, div_one]
    by_cases hη : 1 - η = 0
    · have hQ1 : (Q : ℝ) ≤ 1 := by simpa [hη] using hQM
      have hQ_eq : Q = 1 := by
        have hQ_le : Q ≤ 1 := by exact_mod_cast hQ1
        omega
      subst hQ_eq
      simp only [Nat.cast_one, div_one]
      have hcard_le : #{m ∈ Finset.Icc 0 (2 * 0) | ((m : ℕ) : ZMod 1) ∈ S} ≤ 1 := by
        have hsub : {m ∈ Finset.Icc 0 (2 * 0) | ((m : ℕ) : ZMod 1) ∈ S} ⊆ {0} := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hcard_pos : (0 : ZMod 1) ∈ S → 1 ≤ S.card := fun h ↦ Finset.card_pos.mpr ⟨_, h⟩
      by_cases h0 : (0 : ZMod 1) ∈ S
      · have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hcard_pos h0
        have hL1 : (#{m ∈ Finset.Icc 0 (2 * 0) | ((m : ℕ) : ZMod 1) ∈ S} : ℝ) ≤ 1 := by
          exact_mod_cast hcard_le
        have hrhs : 0 ≤ 2 / (0 : ℝ) ^ η := div_nonneg (by norm_num) (Real.rpow_nonneg le_rfl η)
        linarith
      · have hempty : {m ∈ Finset.Icc 0 (2 * 0) | ((m : ℕ) : ZMod 1) ∈ S} = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m hm
          simp only [Finset.mem_Icc] at hm
          have hm0 : m = 0 := by omega
          subst hm0
          simpa using h0
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (Real.rpow_nonneg le_rfl η))
    · rw [Nat.cast_zero, Real.zero_rpow hη] at hQM
      have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      linarith
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM_ne)
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
    have : NeZero Q := ⟨by omega⟩
    have hS_le_Q : (S.card : ℝ) ≤ Q := by
      have hS_nat : S.card ≤ Q := by
        simpa [ZMod.card Q] using Finset.card_le_univ S
      exact_mod_cast hS_nat
    have hbase := card_Icc_mod_mem_le hQ M S
    have hdiv :
        ({m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) / (M + 1 : ℝ) ≤
          (S.card : ℝ) * ((M + 1 : ℝ) / Q + 2) / (M + 1 : ℝ) :=
      div_le_div_of_nonneg_right hbase hM1_pos.le
    have hsplit :
        (S.card : ℝ) * ((M + 1 : ℝ) / Q + 2) / (M + 1 : ℝ) =
          (S.card : ℝ) / Q + 2 * (S.card : ℝ) / (M + 1 : ℝ) := by
      field_simp
    have htail : 2 * (S.card : ℝ) / (M + 1 : ℝ) ≤ 2 / (M : ℝ) ^ η := by
      have h1 : 2 * (S.card : ℝ) / (M + 1 : ℝ) ≤ 2 * Q / (M + 1 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM1_pos.le
      have h2 : 2 * Q / (M + 1 : ℝ) ≤ 2 * Q / M :=
        div_le_div_of_nonneg_left (by positivity) hM_pos (by linarith)
      have h3 : 2 * Q / M ≤ 2 * (M : ℝ) ^ (1 - η) / M :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
      have h4 : 2 * (M : ℝ) ^ (1 - η) / M = 2 / (M : ℝ) ^ η := by
        rw [Real.rpow_sub hM_pos, Real.rpow_one]
        have hMr_ne : (M : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hM_pos η).ne'
        field_simp
      linarith
    linarith

/-! ### Chernoff Lower Tail and Exact Binomial Law for Large Digits -/

/-- Multiplicative Chernoff lower tail at `δ = 1 / 2`: for any binomial random variable
`X ~ Bin(L, q)`, `P.real {ω | X ω ≤ q * L / 2} ≤ exp (-q * L / 8)`. -/
theorem prob_le_half_mean_le_exp_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {L : ℕ} {q : unitInterval}
    (hX : HasLaw X (ProbabilityTheory.binomial L q) P) :
    P.real {ω | (X ω : ℝ) ≤ ((q : ℝ) * L) / 2} ≤ Real.exp (-((q : ℝ) * L) / 8) := by
  have h := ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hset : {ω | (X ω : ℝ) ≤ ((q : ℝ) * L) / 2} =
      {ω | (X ω : ℝ) ≤ (1 - 1 / 2 : ℝ) * ((q : ℝ) * L)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    ring_nf
  have hexp : -((q : ℝ) * L) * (1 / 2 : ℝ) ^ 2 / 2 = -((q : ℝ) * L) / 8 := by ring
  rw [hset, ← hexp]
  exact h

private lemma card_fin_filter_ge (p a : ℕ) :
    #{d : Fin p | a ≤ d.val} = p - a := by
  have hbij : #{d : Fin p | a ≤ d.val} = #(Finset.Ico a p) := by
    refine Finset.card_bij (fun d _ ↦ d.val) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact Finset.mem_Ico.mpr ⟨hd, d.isLt⟩
    · intro d₁ _ d₂ _ h
      exact Fin.ext h
    · intro k hk
      obtain ⟨hak, hkp⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, hkp⟩, by simp [hak], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_fin_filter_lt {p a : ℕ} (hap : a ≤ p) :
    #{d : Fin p | d.val < a} = a := by
  have hbij : #{d : Fin p | d.val < a} = #(Finset.range a) := by
    refine Finset.card_bij (fun d _ ↦ d.val) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact Finset.mem_range.mpr hd
    · intro d₁ _ d₂ _ h
      exact Fin.ext h
    · intro k hk
      have hka := Finset.mem_range.mp hk
      exact ⟨⟨k, hka.trans_le hap⟩, by simp [hka], rfl⟩
  rw [hbij, Finset.card_range]

private lemma largeDigit_count_div_eq {p : ℕ} (hp : p.Prime) :
    ((p - (p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) = largeDigitProb p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [largeDigitProb_two]
    norm_num
  · have hne2 : p ≠ 2 := by omega
    rw [largeDigitProb_of_ne_two hne2]
    have hsub : ((p - (p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
      have hp1 : (p + 1) / 2 ≤ p := by omega
      have h2m : 2 * (p - (p + 1) / 2) = p - 1 := by omega
      have h2mR : (2 : ℝ) * ((p - (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have hp_ge1 : 1 ≤ p := hp.one_le
        exact_mod_cast (by omega : 2 * (p - (p + 1) / 2) = p - 1)
      linarith
    rw [hsub]
    ring

private lemma hasLaw_largeDigitIndicator {p : ℕ} (hp : p.Prime) :
    HasLaw (fun d : Fin p ↦ if (p + 1) / 2 ≤ d.val then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, ⟨largeDigitProb p, largeDigitProb_unitInterval hp⟩)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin p))) := by
  set q : unitInterval := ⟨largeDigitProb p, largeDigitProb_unitInterval hp⟩
  set f : Fin p → ℕ := fun d ↦ if (p + 1) / 2 ≤ d.val then 1 else 0
  have hf_meas : Measurable f := Measurable.of_discrete
  refine ⟨hf_meas.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton n)]
  have hpre : f ⁻¹' {n} = (Finset.univ.filter fun d : Fin p ↦ f d = n : Set (Fin p)) := by
    ext d
    simp
  have hlhs_eq : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin p))) (f ⁻¹' {n}) =
      ((#(Finset.univ.filter fun d : Fin p ↦ f d = n) : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
    rw [hpre, ← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset,
      Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
  have hap : (p + 1) / 2 ≤ p := by have := hp.two_le; omega
  rcases eq_or_ne n 1 with rfl | hn1
  · have hfilt : Finset.univ.filter (fun d : Fin p ↦ f d = 1) =
        Finset.univ.filter (fun d : Fin p ↦ (p + 1) / 2 ≤ d.val) := by
      ext d
      simp [f]
    rw [hlhs_eq, hfilt, card_fin_filter_ge p ((p + 1) / 2),
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)]
    have hq_real : ((p - (p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) = (q : ℝ) := largeDigit_count_div_eq hp
    rw [← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hp.ne_zero))
        ENNReal.coe_ne_top,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      unitInterval.coe_toNNReal]
    exact hq_real
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hfilt : Finset.univ.filter (fun d : Fin p ↦ f d = 0) =
          Finset.univ.filter (fun d : Fin p ↦ d.val < (p + 1) / 2) := by
        ext d
        simp [f]
      rw [hlhs_eq, hfilt, card_fin_filter_lt hap, bernoulliMeasure_apply_of_notMem_of_mem q
        (measurableSet_singleton 0) (by simp) rfl]
      have hq_real : ((p - (p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) = (q : ℝ) := largeDigit_count_div_eq hp
      have hcomp_real : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) = 1 - (q : ℝ) := by
        have hp_pos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hsum : (((p + 1) / 2 : ℕ) : ℝ) + ((p - (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hap
        have : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) + ((p - (p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) = 1 := by
          rw [← add_div, hsum, div_self hp_pos]
        linarith
      rw [← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hp.ne_zero))
          ENNReal.coe_ne_top,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      exact hcomp_real
    · have hfilt : Finset.univ.filter (fun d : Fin p ↦ f d = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d _
        dsimp only [f]
        split_ifs <;> omega
      rw [hlhs_eq, hfilt, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div,
        bernoulliMeasure_apply_of_notMem_of_notMem q (measurableSet_singleton n)
          (by simpa using hn1.symm) (by simpa using hn0.symm)]

/-- Exact binomial law for `largeDigitCountL`: under uniform sampling `r : Fin (p ^ L)`,
`largeDigitCountL p L r.val` has law `Bin(L, largeDigitProb p)`. -/
theorem hasLaw_largeDigitCountL {p : ℕ} (hp : p.Prime) (L : ℕ) :
    HasLaw (fun r : Fin (p ^ L) ↦ largeDigitCountL p L r.val)
      (ProbabilityTheory.binomial L ⟨largeDigitProb p, largeDigitProb_unitInterval hp⟩)
      (ProbabilityTheory.uniformOn Set.univ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set q : unitInterval := ⟨largeDigitProb p, largeDigitProb_unitInterval hp⟩
  let e : Fin (p ^ L) ≃ (Fin L → Fin p) :=
    (finCongr (by rw [one_mul])).trans
      ((Nat.radixFieldEquiv hp.pos 1 L).trans (Equiv.piCongrRight fun _ ↦ finCongr (pow_one p)))
  have he_val : ∀ (r : Fin (p ^ L)) (j : Fin L), (e r j).val = r.val / p ^ j.val % p := by
    intro r j
    simp [e, Nat.radixField_def]
  let μ₀ : Measure (Fin p) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin p))
  let μPi : Measure (Fin L → Fin p) := Measure.pi fun _ : Fin L ↦ μ₀
  have he_map : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (p ^ L)))).map e = μPi := by
    rw [Equiv.map_uniformOn_univ e]
    have huniv : (Set.univ : Set (Fin L → Fin p)) =
        Set.univ.pi (fun _ : Fin L ↦ (Set.univ : Set (Fin p))) := by
      ext x
      simp
    rw [huniv, ProbabilityTheory.uniformOn_pi]
  have he_law : HasLaw e μPi (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (p ^ L)))) :=
    ⟨Measurable.of_discrete.aemeasurable, he_map⟩
  let ind : Fin p → ℕ := fun d ↦ if (p + 1) / 2 ≤ d.val then 1 else 0
  have hindep : iIndepFun (fun (j : Fin L) (x : Fin L → Fin p) ↦ ind (x j)) μPi :=
    iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmarg : ∀ j : Fin L,
      HasLaw (fun x : Fin L → Fin p ↦ ind (x j)) Ber((1 : ℕ), 0, q) μPi := fun j ↦
    (hasLaw_largeDigitIndicator hp).comp (measurePreserving_eval (fun _ : Fin L ↦ μ₀) j).hasLaw
  have hsum : HasLaw (fun x : Fin L → Fin p ↦ ∑ j : Fin L, ind (x j)) Bin(L, q) μPi := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hmarg
  have hcomp :
      (fun r : Fin (p ^ L) ↦ largeDigitCountL p L r.val) =
        (fun x : Fin L → Fin p ↦ ∑ j : Fin L, ind (x j)) ∘ e := by
    ext r
    simp only [Function.comp_apply, largeDigitCountL_def, Finset.card_filter]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ if (p + 1) / 2 ≤ r.val / p ^ j % p then 1 else 0) L]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev := he_val r j
    simp only [ind, hev]
  rw [hcomp]
  exact hsum.comp he_law

/-- Cardinality bound for residues `r : Fin (p ^ L)` with
`largeDigitCountL p L r.val ≤ L * θ(p) / 2`. -/
theorem card_filter_largeDigitCountL_le {p : ℕ} (hp : p.Prime) (L : ℕ)
    [DecidablePred fun r : Fin (p ^ L) ↦
      (largeDigitCountL p L r.val : ℝ) ≤ (L : ℝ) * largeDigitProb p / 2] :
    (#(Finset.univ.filter fun r : Fin (p ^ L) ↦
        (largeDigitCountL p L r.val : ℝ) ≤ (L : ℝ) * largeDigitProb p / 2) : ℝ) ≤
      (p : ℝ) ^ L * Real.exp (-((L : ℝ) * largeDigitProb p) / 8) := by
  set q : unitInterval := ⟨largeDigitProb p, largeDigitProb_unitInterval hp⟩
  have hchern := prob_le_half_mean_le_exp_of_hasLaw_binomial (hasLaw_largeDigitCountL hp L)
  let s : Finset (Fin (p ^ L)) :=
    Finset.univ.filter fun r : Fin (p ^ L) ↦
      (largeDigitCountL p L r.val : ℝ) ≤ (L : ℝ) * largeDigitProb p / 2
  have hs_set : (s : Set (Fin (p ^ L))) =
      {r : Fin (p ^ L) | (largeDigitCountL p L r.val : ℝ) ≤ ((q : ℝ) * L) / 2} := by
    ext r
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      q, mul_comm (L : ℝ) (largeDigitProb p)]
  have hprob : (s.card : ℝ) / (p : ℝ) ^ L ≤ Real.exp (-((L : ℝ) * largeDigitProb p) / 8) := by
    have hreal : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (p ^ L)))).real s =
        (s.card : ℝ) / (p : ℝ) ^ L := by
      rw [Finset.uniformOn_univ_real_finset, Fintype.card_fin]
      simp
    rw [← hreal, hs_set]
    simpa only [q, mul_comm (L : ℝ) (largeDigitProb p)] using hchern
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr hp.pos) L
  rw [div_le_iff₀ hp_pos, mul_comm] at hprob
  exact hprob

/-! ### Bad-Carry and Bad-Spike Cardinality Bounds -/

/-- Bad-carry count bound: for every prime `p` and `M : ℕ`,
`#(badCarrySet p M) ≤ (M + 1) * exp (-expectedLargeDigits p M / 8) + 2 * p ^ (digitDepth p M)`. -/
theorem badCarrySet_card_le {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ((badCarrySet p M).card : ℝ) ≤
      (M + 1 : ℝ) * Real.exp (-expectedLargeDigits p M / 8) + 2 * (p : ℝ) ^ digitDepth p M := by
  classical
  set L := digitDepth p M
  set Q := p ^ L
  have hQ_pos : 0 < Q := pow_pos hp.pos L
  have hQ : 1 ≤ Q := hQ_pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  set S : Finset (ZMod Q) :=
    Finset.univ.filter fun r ↦ (largeDigitCountL p L r.val : ℝ) < expectedLargeDigits p M / 2
  have hsub : badCarrySet p M ⊆ {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} := by
    intro m hm
    obtain ⟨hmIcc, hlt⟩ := mem_badCarrySet.mp hm
    refine Finset.mem_filter.mpr ⟨hmIcc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [ZMod.val_natCast, largeDigitCountL_mod_pow hp.two_le L m]
    simpa [largeDigitCount_def, L] using hlt
  have hS_inj : S.card ≤
      #(Finset.univ.filter fun r : Fin (p ^ L) ↦
        (largeDigitCountL p L r.val : ℝ) ≤ (L : ℝ) * largeDigitProb p / 2) := by
    refine Finset.card_le_card_of_injOn (fun r : ZMod Q ↦ (⟨r.val, ZMod.val_lt r⟩ : Fin Q)) ?_ ?_
    · intro r hr
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rw [expectedLargeDigits_def] at hr
      exact hr.le
    · intro r₁ _ r₂ _ h
      exact ZMod.val_injective Q (congrArg Fin.val h)
  have hS_bound : (S.card : ℝ) ≤ (p : ℝ) ^ L * Real.exp (-expectedLargeDigits p M / 8) := by
    have h1 : (S.card : ℝ) ≤
        (#(Finset.univ.filter fun r : Fin (p ^ L) ↦
          (largeDigitCountL p L r.val : ℝ) ≤ (L : ℝ) * largeDigitProb p / 2) : ℝ) := by
      exact_mod_cast hS_inj
    have h2 := card_filter_largeDigitCountL_le hp L
    rw [expectedLargeDigits_def]
    exact h1.trans h2
  have hmod := card_Icc_mod_mem_le hQ M S
  have hcard_le : ((badCarrySet p M).card : ℝ) ≤
      ({m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfac_nn : 0 ≤ (M + 1 : ℝ) / Q + 2 := by positivity
  have hexp_le : Real.exp (-expectedLargeDigits p M / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hmu := expectedLargeDigits_nonneg hp M
    linarith
  have hQ_cast : (Q : ℝ) = (p : ℝ) ^ L := by
    simp only [Q, Nat.cast_pow]
  have hpL_pos : (0 : ℝ) < (p : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr hp.pos) L
  calc
    ((badCarrySet p M).card : ℝ)
        ≤ (S.card : ℝ) * ((M + 1 : ℝ) / Q + 2) := hcard_le.trans hmod
    _ ≤ ((p : ℝ) ^ L * Real.exp (-expectedLargeDigits p M / 8)) *
          ((M + 1 : ℝ) / (p : ℝ) ^ L + 2) := by
        rw [hQ_cast]
        exact mul_le_mul_of_nonneg_right hS_bound (by simpa [hQ_cast] using hfac_nn)
    _ = (M + 1 : ℝ) * Real.exp (-expectedLargeDigits p M / 8) +
          2 * (p : ℝ) ^ L * Real.exp (-expectedLargeDigits p M / 8) := by
        field_simp
    _ ≤ (M + 1 : ℝ) * Real.exp (-expectedLargeDigits p M / 8) + 2 * (p : ℝ) ^ L := by
        have htail :
            2 * (p : ℝ) ^ L * Real.exp (-expectedLargeDigits p M / 8) ≤ 2 * (p : ℝ) ^ L := by
          nlinarith
        linarith

/-- Bad-spike count bound: for every prime `p`, `1 ≤ k`, `t : ℕ`, and `M : ℕ`,
`#(badSpikeSet p k t M) ≤ k * ((M + 1) / p ^ (spikeRadius p k + t) + 2)`. -/
theorem badSpikeSet_card_le {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (t M : ℕ) :
    ((badSpikeSet p k t M).card : ℝ) ≤
      (k : ℝ) * ((M + 1 : ℝ) / (p : ℝ) ^ (spikeRadius p k + t) + 2) := by
  set r := spikeRadius p k + t
  set Q := p ^ r
  have hQ : 1 ≤ Q := Nat.one_le_pow r p hp.pos
  set S : Finset (ZMod Q) := (Finset.Icc 1 k).image fun i ↦ -((i : ℕ) : ZMod Q)
  have hsub : badSpikeSet p k t M ⊆ {m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S} := by
    intro m hm
    obtain ⟨hmIcc, hmax⟩ := mem_badSpikeSet.mp hm
    refine Finset.mem_filter.mpr ⟨hmIcc, ?_⟩
    have hex : ∃ i ∈ Finset.Icc 1 k, Q ∣ m + i := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
        simp [Q, hr0]
      · obtain ⟨i, hi1, hik, hri⟩ := (le_maxIntervalVal_iff hr_pos).mp hmax
        have hmi_ne : m + i ≠ 0 := by omega
        exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hik⟩,
          (hp.pow_dvd_iff_le_factorization hmi_ne).mpr hri⟩
    obtain ⟨i, hi, hdvd⟩ := hex
    have hcast0 : ((m + i : ℕ) : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff (m + i) Q).mpr hdvd
    have hmeq : ((m : ℕ) : ZMod Q) = -((i : ℕ) : ZMod Q) := by
      rw [Nat.cast_add] at hcast0
      exact eq_neg_of_add_eq_zero_left hcast0
    rw [hmeq]
    exact Finset.mem_image_of_mem _ hi
  have hS_le : (S.card : ℝ) ≤ k := by
    have hnat : S.card ≤ k := by
      calc
        S.card ≤ (Finset.Icc 1 k).card := Finset.card_image_le
        _ = k := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hmod := card_Icc_mod_mem_le hQ M S
  have hcard_le : ((badSpikeSet p k t M).card : ℝ) ≤
      ({m ∈ Finset.Icc M (2 * M) | ((m : ℕ) : ZMod Q) ∈ S}.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfac_nn : 0 ≤ (M + 1 : ℝ) / Q + 2 := by positivity
  have hQ_cast : (Q : ℝ) = (p : ℝ) ^ (spikeRadius p k + t) := by
    simp only [Q, r, Nat.cast_pow]
  calc
    ((badSpikeSet p k t M).card : ℝ)
        ≤ (S.card : ℝ) * ((M + 1 : ℝ) / Q + 2) := hcard_le.trans hmod
    _ ≤ (k : ℝ) * ((M + 1 : ℝ) / Q + 2) := mul_le_mul_of_nonneg_right hS_le hfac_nn
    _ = (k : ℝ) * ((M + 1 : ℝ) / (p : ℝ) ^ (spikeRadius p k + t) + 2) := by rw [hQ_cast]

/-- Power-simplified bad-spike count bound: for every prime `p`, `1 ≤ k`, `t : ℕ`, and `M : ℕ`,
`#(badSpikeSet p k t M) ≤ (M + 1) * p ^ (1 - t) + 2 * k`. -/
theorem badSpikeSet_card_le_rpow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (t M : ℕ) :
    ((badSpikeSet p k t M).card : ℝ) ≤ (M + 1 : ℝ) * (p : ℝ) ^ (1 - (t : ℝ)) + 2 * (k : ℝ) := by
  have hbase := badSpikeSet_card_le hp hk t M
  have hk_lt : k < p ^ (spikeRadius p k + 1) := by
    rw [spikeRadius_def]
    exact Nat.lt_pow_succ_log_self hp.one_lt k
  have hk_le : (k : ℝ) ≤ (p : ℝ) ^ (spikeRadius p k + 1) := by
    exact_mod_cast hk_lt.le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (spikeRadius p k + t) := pow_pos hp_pos _
  have hratio : (k : ℝ) / (p : ℝ) ^ (spikeRadius p k + t) ≤ (p : ℝ) ^ (1 - (t : ℝ)) := by
    calc
      (k : ℝ) / (p : ℝ) ^ (spikeRadius p k + t)
          ≤ (p : ℝ) ^ (spikeRadius p k + 1) / (p : ℝ) ^ (spikeRadius p k + t) :=
            div_le_div_of_nonneg_right hk_le hpow_pos.le
      _ = (p : ℝ) / (p : ℝ) ^ t := by
            rw [pow_add, pow_add, pow_one]
            have hJp_ne : (p : ℝ) ^ spikeRadius p k ≠ 0 := (pow_pos hp_pos _).ne'
            field_simp
      _ = (p : ℝ) ^ (1 - (t : ℝ)) := by
            rw [Real.rpow_sub hp_pos, Real.rpow_one, Real.rpow_natCast]
  have hM1_nn : (0 : ℝ) ≤ M + 1 := by positivity
  calc
    ((badSpikeSet p k t M).card : ℝ)
        ≤ (k : ℝ) * ((M + 1 : ℝ) / (p : ℝ) ^ (spikeRadius p k + t) + 2) := hbase
    _ = (M + 1 : ℝ) * ((k : ℝ) / (p : ℝ) ^ (spikeRadius p k + t)) + 2 * (k : ℝ) := by ring
    _ ≤ (M + 1 : ℝ) * (p : ℝ) ^ (1 - (t : ℝ)) + 2 * (k : ℝ) := by
        gcongr

end Papers.arxiv_2601_07421
