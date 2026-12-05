module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Interval-Mass Lower Bounds and Finite-Chain Transfer

This module formalizes the discrete interval-mass functional and its quantitative lower bound in
terms of the `ℓ¹` and `ℓ^q` sequence norms for `q > 1`, together with the transfer to arbitrary
finite chains under a total order relation on a `Finset` (both in `ℝ` and in `ℝ≥0∞`) and concrete
benchmark evaluations establishing non-vacuity and scaling-exponent sharpness.

## Main declarations

* `Papers.arxiv_2609_17246.intervalMass`: discrete interval mass `∑ m ∈ Finset.Icc r s, a m` of
  `a : Fin N → ℝ`.
* `Papers.arxiv_2609_17246.seqL1Norm`, `Papers.arxiv_2609_17246.seqLqNorm`: discrete `ℓ¹` and
  `ℓ^q` quantities on `Fin N → ℝ`, with
  `Papers.arxiv_2609_17246.seqLqNorm_rpow_two_mul_conjExponent_eq` bridging `q.conjExponent` and
  `q / (q - 1)`.
* `Papers.arxiv_2609_17246.exists_large_intervalMass_of_sum_eq_one`: existence of a core
  subinterval `[r_*, s_*]` carrying at least half the unit mass while both `[0, r_*]` and
  `[s_*, N - 1]` carry at least one quarter of the mass.
* `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge`,
  `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge_div`,
  `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge_Icc`: quantitative lower bound on
  `∑_{r ≤ s} (∑_{m ∈ [r, s]} a_m)^q` on `Fin N` and on `Finset.Icc 1 N`.
* `Papers.arxiv_2609_17246.sum_chain_intervalMass_rpow_le`,
  `Papers.arxiv_2609_17246.sum_linearOrder_intervalMass_rpow_le`,
  `Papers.arxiv_2609_17246.ennreal_sum_chain_intervalMass_rpow_le`: transfer of the interval-mass
  lower bound to finite chains `(S, le)` in `ℝ` and `ℝ≥0∞`, valid unconditionally for nonnegative
  weights (including the identically zero case via `0 / 0 = 0`).
* `Papers.arxiv_2609_17246.sum_intervalMass_singleton_one_two`,
  `Papers.arxiv_2609_17246.uniform_seq_norm_ratio_eq`,
  `Papers.arxiv_2609_17246.sum_intervalMass_const_one_bounds`: benchmark evaluations at
  `N = 1, q = 2` and two-sided `N ^ (q + 2)` asymptotics for constant sequences on `Fin N`.

## Source correspondence

* `\label{lem:interval_mass}` (`arXiv:2609.17246v1`, Section 2):
  `Papers.arxiv_2609_17246.intervalMass`, `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge`,
  `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge_div`,
  `Papers.arxiv_2609_17246.sum_intervalMass_rpow_ge_Icc`.
* `\label{magic_lemma:large_mass}` (`arXiv:2609.17246v1`, Section 2):
  `Papers.arxiv_2609_17246.exists_large_intervalMass_of_sum_eq_one`.
* `\label{weak:dyadic:2dim}` (`arXiv:2609.17246v1`, Section 2, finite-chain step on `[P, Q]`):
  `Papers.arxiv_2609_17246.sum_chain_intervalMass_rpow_le`,
  `Papers.arxiv_2609_17246.ennreal_sum_chain_intervalMass_rpow_le`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2609_17246

/-! ### Interval mass and discrete sequence norms -/

section Defs

/-- The mass of a finite sequence `a : Fin N → ℝ` over the discrete index interval `[r, s]`,
defined as `∑ m ∈ Finset.Icc r s, a m`. -/
def intervalMass {N : ℕ} (a : Fin N → ℝ) (r s : Fin N) : ℝ :=
  ∑ m ∈ Finset.Icc r s, a m

theorem intervalMass_def {N : ℕ} (a : Fin N → ℝ) (r s : Fin N) :
    intervalMass a r s = ∑ m ∈ Finset.Icc r s, a m := by
  rfl

@[simp, grind =]
theorem intervalMass_self {N : ℕ} (a : Fin N → ℝ) (r : Fin N) :
    intervalMass a r r = a r := by
  simp [intervalMass]

@[simp, grind =]
theorem intervalMass_of_lt {N : ℕ} (a : Fin N → ℝ) {r s : Fin N} (h : s < r) :
    intervalMass a r s = 0 := by
  rw [intervalMass, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty]

@[simp, grind =]
theorem intervalMass_zero {N : ℕ} (r s : Fin N) :
    intervalMass (0 : Fin N → ℝ) r s = 0 := by
  simp [intervalMass]

/-- Scaling a sequence by a scalar multiplies every interval mass by the same scalar. -/
theorem intervalMass_const_mul {N : ℕ} (c : ℝ) (a : Fin N → ℝ) (r s : Fin N) :
    intervalMass (fun m ↦ c * a m) r s = c * intervalMass a r s := by
  rw [intervalMass, intervalMass, Finset.mul_sum]

/-- Dividing a sequence by a scalar divides every interval mass by the same scalar. -/
theorem intervalMass_div_const {N : ℕ} (a : Fin N → ℝ) (c : ℝ) (r s : Fin N) :
    intervalMass (fun m ↦ a m / c) r s = intervalMass a r s / c := by
  rw [intervalMass, intervalMass, Finset.sum_div]

/-- For a nonnegative sequence, the mass over any discrete interval is nonnegative. -/
theorem intervalMass_nonneg {N : ℕ} {a : Fin N → ℝ} (ha : ∀ m, 0 ≤ a m) (r s : Fin N) :
    0 ≤ intervalMass a r s :=
  Finset.sum_nonneg fun m _ ↦ ha m

/-- For a nonnegative sequence, enlarging the discrete interval `[r', s'] ⊆ [r, s]` increases the
interval mass. -/
theorem intervalMass_mono {N : ℕ} {a : Fin N → ℝ} (ha : ∀ m, 0 ≤ a m)
    {r r' s' s : Fin N} (hr : r ≤ r') (hs : s' ≤ s) :
    intervalMass a r' s' ≤ intervalMass a r s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hr hs) fun m _ _ ↦ ha m

/-- The discrete `ℓ¹` norm `∑ m : Fin N, |a m|` of a finite real sequence `a : Fin N → ℝ`. -/
def seqL1Norm {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  ∑ m : Fin N, |a m|

theorem seqL1Norm_def {N : ℕ} (a : Fin N → ℝ) :
    seqL1Norm a = ∑ m : Fin N, |a m| := by
  rfl

@[simp, grind =]
theorem seqL1Norm_zero {N : ℕ} : seqL1Norm (0 : Fin N → ℝ) = 0 := by
  simp [seqL1Norm]

/-- The discrete `ℓ¹` norm of any finite sequence is nonnegative. -/
theorem seqL1Norm_nonneg {N : ℕ} (a : Fin N → ℝ) : 0 ≤ seqL1Norm a :=
  Finset.sum_nonneg fun m _ ↦ abs_nonneg (a m)

/-- For a nonnegative sequence, `seqL1Norm a` coincides with the plain sum `∑ m, a m`. -/
theorem seqL1Norm_eq_sum_of_nonneg {N : ℕ} {a : Fin N → ℝ} (ha : ∀ m, 0 ≤ a m) :
    seqL1Norm a = ∑ m : Fin N, a m :=
  Finset.sum_congr rfl fun m _ ↦ abs_of_nonneg (ha m)

/-- If `a` has at least one nonzero entry, then `0 < seqL1Norm a`. -/
theorem seqL1Norm_pos_of_ne_zero {N : ℕ} {a : Fin N → ℝ} (ha_ne : ∃ m, a m ≠ 0) :
    0 < seqL1Norm a := by
  rcases ha_ne with ⟨m₀, hm₀⟩
  exact Finset.sum_pos' (fun m _ ↦ abs_nonneg (a m)) ⟨m₀, Finset.mem_univ m₀, abs_pos.mpr hm₀⟩

/-- Homogeneous scaling of `seqL1Norm` under scalar multiplication. -/
theorem seqL1Norm_const_mul {N : ℕ} (c : ℝ) (a : Fin N → ℝ) :
    seqL1Norm (fun m ↦ c * a m) = |c| * seqL1Norm a := by
  simp_rw [seqL1Norm, abs_mul, ← Finset.mul_sum]

/-- Homogeneous scaling of `seqL1Norm` under division by a nonnegative scalar. -/
theorem seqL1Norm_div_const_of_nonneg {N : ℕ} (a : Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    seqL1Norm (fun m ↦ a m / c) = seqL1Norm a / c := by
  simp_rw [seqL1Norm, abs_div, abs_of_nonneg hc, ← Finset.sum_div]

/-- The discrete `ℓ^q` quantity `(∑ m : Fin N, |a m| ^ q) ^ (1 / q)` of a finite real sequence
`a : Fin N → ℝ`, forming the `ℓ^q` norm when `1 ≤ q`. -/
noncomputable def seqLqNorm {N : ℕ} (q : ℝ) (a : Fin N → ℝ) : ℝ :=
  (∑ m : Fin N, |a m| ^ q) ^ (1 / q)

theorem seqLqNorm_def {N : ℕ} (q : ℝ) (a : Fin N → ℝ) :
    seqLqNorm q a = (∑ m : Fin N, |a m| ^ q) ^ (1 / q) := by
  rfl

/-- The discrete `ℓ^q` quantity of any finite sequence is nonnegative. -/
theorem seqLqNorm_nonneg {N : ℕ} (q : ℝ) (a : Fin N → ℝ) : 0 ≤ seqLqNorm q a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (abs_nonneg (a m)) q) (1 / q)

/-- For a nonnegative sequence, `seqLqNorm q a` drops the absolute values inside the sum. -/
theorem seqLqNorm_eq_of_nonneg {N : ℕ} (q : ℝ) {a : Fin N → ℝ} (ha : ∀ m, 0 ≤ a m) :
    seqLqNorm q a = (∑ m : Fin N, a m ^ q) ^ (1 / q) := by
  unfold seqLqNorm
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [abs_of_nonneg (ha m)]

/-- Raising `seqLqNorm q a` to the power `q > 0` recovers `∑ m, a m ^ q` for nonnegative `a`. -/
theorem seqLqNorm_rpow_eq_sum_of_nonneg {N : ℕ} {q : ℝ} (hq : 0 < q) {a : Fin N → ℝ}
    (ha : ∀ m, 0 ≤ a m) :
    seqLqNorm q a ^ q = ∑ m : Fin N, a m ^ q := by
  rw [seqLqNorm_eq_of_nonneg q ha,
    ← Real.rpow_mul (Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (ha m) q),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- For any exponent `q : ℝ`, if `a` has a nonzero entry, then `0 < seqLqNorm q a`. -/
theorem seqLqNorm_pos_of_ne_zero {N : ℕ} (q : ℝ) {a : Fin N → ℝ}
    (ha_ne : ∃ m, a m ≠ 0) :
    0 < seqLqNorm q a := by
  rcases ha_ne with ⟨m₀, hm₀⟩
  apply Real.rpow_pos_of_pos
  exact Finset.sum_pos' (fun m _ ↦ Real.rpow_nonneg (abs_nonneg (a m)) q)
    ⟨m₀, Finset.mem_univ m₀, Real.rpow_pos_of_pos (abs_pos.mpr hm₀) q⟩

/-- Homogeneous scaling of `seqLqNorm` under division by a positive scalar when `0 < q`. -/
theorem seqLqNorm_div_const_of_pos {N : ℕ} {q : ℝ} (hq : 0 < q) (a : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c) :
    seqLqNorm q (fun m ↦ a m / c) = seqLqNorm q a / c := by
  have hsum_nonneg : 0 ≤ ∑ m : Fin N, |a m| ^ q :=
    Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (abs_nonneg (a m)) q
  calc
    seqLqNorm q (fun m ↦ a m / c)
        = (∑ m : Fin N, (|a m| / c) ^ q) ^ (1 / q) := by
          unfold seqLqNorm
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_div, abs_of_pos hc]
    _ = ((∑ m : Fin N, |a m| ^ q) / c ^ q) ^ (1 / q) := by
          congr 1
          simp_rw [Real.div_rpow (abs_nonneg _) hc.le, ← Finset.sum_div]
    _ = (∑ m : Fin N, |a m| ^ q) ^ (1 / q) / (c ^ q) ^ (1 / q) :=
          Real.div_rpow hsum_nonneg (Real.rpow_nonneg hc.le q) (1 / q)
    _ = seqLqNorm q a / c := by
          rw [seqLqNorm, ← Real.rpow_mul hc.le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Bridge identity expressing `seqLqNorm q a ^ (2 * q.conjExponent)` both as a fractional power of
`∑ m, a m ^ q` with exponent `2 * q.conjExponent / q` and in explicit `q / (q - 1)` form
`2 / (q - 1)` when `1 < q`. -/
theorem seqLqNorm_rpow_two_mul_conjExponent_eq {N : ℕ} {q : ℝ} (hq : 1 < q) {a : Fin N → ℝ}
    (ha : ∀ m, 0 ≤ a m) :
    seqLqNorm q a ^ (2 * q.conjExponent) =
        (∑ m : Fin N, a m ^ q) ^ (2 * q.conjExponent / q) ∧
      (∑ m : Fin N, a m ^ q) ^ (2 * q.conjExponent / q) =
        (∑ m : Fin N, a m ^ q) ^ (2 / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsum : 0 ≤ ∑ m : Fin N, a m ^ q :=
    Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (ha m) q
  have hexp1 : 1 / q * (2 * q.conjExponent) = 2 * q.conjExponent / q := by ring
  have hexp2 : 2 * q.conjExponent / q = 2 / (q - 1) := by
    rw [Real.conjExponent]
    have hq_ne : q ≠ 0 := hq0.ne'
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    field_simp
  refine ⟨?_, by rw [hexp2]⟩
  rw [seqLqNorm_eq_of_nonneg q ha, ← Real.rpow_mul hsum, hexp1]

end Defs

/-! ### Quantitative interval-mass lower bound -/

section IntervalMassBound

/-- Discrete Hölder lower bound on the cardinality of any index subset carrying mass at least
`1 / 4`. -/
private lemma card_ge_of_sum_ge_quarter {N : ℕ} {a : Fin N → ℝ}
    (ha_ne : ∃ m, a m ≠ 0) {q : ℝ} (hq : 1 < q) {S : Finset (Fin N)}
    (hS : (1 / 4 : ℝ) ≤ ∑ m ∈ S, a m) :
    1 / (4 * seqLqNorm q a) ^ q.conjExponent ≤ (S.card : ℝ) := by
  have hq_conj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq
  have hq_pos : 0 < q := hq_conj.pos
  have hq'_pos : 0 < q.conjExponent := hq_conj.symm.pos
  have hLq_pos : 0 < seqLqNorm q a := seqLqNorm_pos_of_ne_zero q ha_ne
  have hholder := Real.inner_le_Lp_mul_Lq S a (fun _ ↦ (1 : ℝ)) hq_conj
  have hsub : (∑ m ∈ S, |a m| ^ q) ^ (1 / q) ≤ seqLqNorm q a := by
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    · exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ Real.rpow_nonneg (abs_nonneg (a m)) q
    · positivity
  have hones : (∑ _m ∈ S, |(1 : ℝ)| ^ q.conjExponent) ^ (1 / q.conjExponent) =
      (S.card : ℝ) ^ (1 / q.conjExponent) := by
    simp
  have hquarter : (1 / 4 : ℝ) ≤ seqLqNorm q a * (S.card : ℝ) ^ (1 / q.conjExponent) := by
    calc
      (1 / 4 : ℝ) ≤ ∑ m ∈ S, a m := hS
      _ = ∑ m ∈ S, a m * 1 := by simp
      _ ≤ (∑ m ∈ S, |a m| ^ q) ^ (1 / q) *
            (∑ _m ∈ S, |(1 : ℝ)| ^ q.conjExponent) ^ (1 / q.conjExponent) := hholder
      _ = (∑ m ∈ S, |a m| ^ q) ^ (1 / q) * (S.card : ℝ) ^ (1 / q.conjExponent) := by rw [hones]
      _ ≤ seqLqNorm q a * (S.card : ℝ) ^ (1 / q.conjExponent) := by gcongr
  have hbase : 1 / (4 * seqLqNorm q a) ≤ (S.card : ℝ) ^ (1 / q.conjExponent) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrpow : (1 / (4 * seqLqNorm q a)) ^ q.conjExponent ≤
      ((S.card : ℝ) ^ (1 / q.conjExponent)) ^ q.conjExponent :=
    Real.rpow_le_rpow (by positivity) hbase hq'_pos.le
  rwa [Real.div_rpow zero_le_one (by positivity) q.conjExponent, Real.one_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg S.card), one_div_mul_cancel hq'_pos.ne',
    Real.rpow_one] at hrpow

/-- Any nonnegative sequence `a : Fin N → ℝ` with total sum `1` admits endpoints `r_* ≤ s_*` in
`Fin N` such that the prefix `[0, r_*]` and suffix `[s_*, N - 1]` each have mass at least `1 / 4`,
while the core interval `[r_*, s_*]` has mass at least `1 / 2`. -/
theorem exists_large_intervalMass_of_sum_eq_one {N : ℕ} {a : Fin N → ℝ}
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha_sum : ∑ m : Fin N, a m = 1) :
    ∃ rStar sStar : Fin N,
      rStar ≤ sStar ∧
      (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Iic rStar, a m ∧
      (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Ici sStar, a m ∧
      (1 / 2 : ℝ) ≤ intervalMass a rStar sStar := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    simp at ha_sum
  let prefSet : Finset (Fin N) :=
    Finset.univ.filter fun r ↦ (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Iic r, a m
  have hpref_ne : prefSet.Nonempty := by
    let topIdx : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hIic_top : Finset.Iic topIdx = Finset.univ := by
      ext m
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, topIdx]
      omega
    refine ⟨topIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ topIdx, ?_⟩⟩
    rw [hIic_top, ha_sum]
    norm_num
  let rStar : Fin N := prefSet.min' hpref_ne
  have hr_ge : (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Iic rStar, a m :=
    (Finset.mem_filter.mp (Finset.min'_mem prefSet hpref_ne)).2
  have hr_lt : ∑ m ∈ Finset.Iio rStar, a m < 1 / 4 := by
    by_cases hr0 : rStar.val = 0
    · have hIio : Finset.Iio rStar = ∅ := by
        ext m
        simp [Fin.lt_def, hr0]
      rw [hIio, Finset.sum_empty]
      norm_num
    · let rPrev : Fin N := ⟨rStar.val - 1, by omega⟩
      have hlt : rPrev < rStar := by
        simp only [Fin.lt_def, rPrev]
        omega
      have hnot_mem : rPrev ∉ prefSet := fun hmem ↦ hlt.not_ge (Finset.min'_le prefSet rPrev hmem)
      have hsum_prev : ∑ m ∈ Finset.Iic rPrev, a m < 1 / 4 := by
        simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_mem
        exact hnot_mem
      have hIio : Finset.Iio rStar = Finset.Iic rPrev := by
        ext m
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_iff_val_le_val, rPrev]
        omega
      rwa [hIio]
  let suffSet : Finset (Fin N) :=
    Finset.univ.filter fun s ↦ (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Ici s, a m
  have hsuff_ne : suffSet.Nonempty := by
    let botIdx : Fin N := ⟨0, hN⟩
    have hIci_bot : Finset.Ici botIdx = Finset.univ := by
      ext m
      simp [botIdx, Fin.le_iff_val_le_val]
    refine ⟨botIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ botIdx, ?_⟩⟩
    rw [hIci_bot, ha_sum]
    norm_num
  let sStar : Fin N := suffSet.max' hsuff_ne
  have hs_ge : (1 / 4 : ℝ) ≤ ∑ m ∈ Finset.Ici sStar, a m :=
    (Finset.mem_filter.mp (Finset.max'_mem suffSet hsuff_ne)).2
  have hs_lt : ∑ m ∈ Finset.Ioi sStar, a m < 1 / 4 := by
    by_cases hsN : sStar.val + 1 = N
    · have hIoi : Finset.Ioi sStar = ∅ := by
        ext m
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def]
        omega
      rw [hIoi, Finset.sum_empty]
      norm_num
    · have hs_lt_N : sStar.val + 1 < N := by omega
      let sNext : Fin N := ⟨sStar.val + 1, hs_lt_N⟩
      have hlt : sStar < sNext := by simp [Fin.lt_def, sNext]
      have hnot_mem : sNext ∉ suffSet := fun hmem ↦ hlt.not_ge (Finset.le_max' suffSet sNext hmem)
      have hsum_next : ∑ m ∈ Finset.Ici sNext, a m < 1 / 4 := by
        simp only [suffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_mem
        exact hnot_mem
      have hIoi : Finset.Ioi sStar = Finset.Ici sNext := by
        ext m
        simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_iff_val_le_val, sNext]
        omega
      rwa [hIoi]
  have hpart_s : ∑ m ∈ Finset.Iic sStar, a m + ∑ m ∈ Finset.Ioi sStar, a m = 1 := by
    have hdisj : Disjoint (Finset.Iic sStar) (Finset.Ioi sStar) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Iic, Finset.mem_Ioi] at hm1 hm2
      exact not_lt_of_ge hm1 hm2
    have hunion : Finset.Iic sStar ∪ Finset.Ioi sStar = Finset.univ := by
      ext m
      simp [le_or_gt]
    rw [← Finset.sum_union hdisj, hunion, ha_sum]
  have hs_in_pref : sStar ∈ prefSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ sStar, ?_⟩
    linarith
  have hrs : rStar ≤ sStar := Finset.min'_le prefSet sStar hs_in_pref
  have hpart_r :
      ∑ m ∈ Finset.Iio rStar, a m + intervalMass a rStar sStar =
        ∑ m ∈ Finset.Iic sStar, a m := by
    rw [intervalMass]
    have hdisj : Disjoint (Finset.Iio rStar) (Finset.Icc rStar sStar) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Iio, Finset.mem_Icc] at hm1 hm2
      exact not_le_of_gt hm1 hm2.1
    have hunion : Finset.Iio rStar ∪ Finset.Icc rStar sStar = Finset.Iic sStar := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc, Finset.mem_Iic,
        Fin.lt_def, Fin.le_iff_val_le_val]
      have hrs_val : rStar.val ≤ sStar.val := Fin.le_iff_val_le_val.mp hrs
      omega
    rw [← Finset.sum_union hdisj, hunion]
  refine ⟨rStar, sStar, hrs, hr_ge, hs_ge, ?_⟩
  linarith

/-- Normalized quantitative interval-mass lower bound for nonnegative sequences of unit `ℓ¹` sum. -/
theorem sum_intervalMass_rpow_ge_of_sum_eq_one {N : ℕ} {a : Fin N → ℝ}
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha_sum : ∑ m : Fin N, a m = 1) {q : ℝ} (hq : 1 < q) :
    1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        (1 / seqLqNorm q a ^ (2 * q.conjExponent)) ≤
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := by
  obtain ⟨rStar, sStar, hrs, hr_ge, hs_ge, hmass⟩ :=
    exists_large_intervalMass_of_sum_eq_one ha_nonneg ha_sum
  have ha_ne : ∃ m, a m ≠ 0 := by
    have hsum_ne : ∑ m : Fin N, a m ≠ 0 := by rw [ha_sum]; exact one_ne_zero
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨m, hm⟩
  have hq_conj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq
  have hq_pos : 0 < q := hq_conj.pos
  have hq'_pos : 0 < q.conjExponent := hq_conj.symm.pos
  have hL_pos : 0 < seqLqNorm q a := seqLqNorm_pos_of_ne_zero q ha_ne
  have hcard_r := card_ge_of_sum_ge_quarter ha_ne hq hr_ge
  have hcard_s := card_ge_of_sum_ge_quarter ha_ne hq hs_ge
  have hsum_lower :
      ((Finset.Iic rStar).card : ℝ) * ((Finset.Ici sStar).card : ℝ) * (1 / 2 : ℝ) ^ q ≤
        ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := by
    calc
      ((Finset.Iic rStar).card : ℝ) * ((Finset.Ici sStar).card : ℝ) * (1 / 2 : ℝ) ^ q
          = ∑ _r ∈ Finset.Iic rStar, ∑ _s ∈ Finset.Ici sStar, (1 / 2 : ℝ) ^ q := by
            simp [mul_assoc]
      _ ≤ ∑ r ∈ Finset.Iic rStar, ∑ s ∈ Finset.Ici sStar, intervalMass a r s ^ q := by
            refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦ ?_
            simp only [Finset.mem_Iic, Finset.mem_Ici] at hr hs
            exact Real.rpow_le_rpow (by positivity)
              (hmass.trans (intervalMass_mono ha_nonneg hr hs)) hq_pos.le
      _ ≤ ∑ r ∈ Finset.Iic rStar, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := by
            refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun s _ _ ↦ Real.rpow_nonneg (intervalMass_nonneg ha_nonneg r s) q
            intro s hs
            simp only [Finset.mem_Iic, Finset.mem_Ici] at hr hs ⊢
            exact hr.trans (hrs.trans hs)
      _ ≤ ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q :=
            Finset.sum_le_univ_sum_of_nonneg fun r ↦
              Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (intervalMass_nonneg ha_nonneg r s) q
  have hprod :
      1 / (4 * seqLqNorm q a) ^ q.conjExponent *
          (1 / (4 * seqLqNorm q a) ^ q.conjExponent) * (1 / 2 : ℝ) ^ q ≤
        ((Finset.Iic rStar).card : ℝ) * ((Finset.Ici sStar).card : ℝ) * (1 / 2 : ℝ) ^ q := by
    gcongr
  have halg :
      1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) * (1 / seqLqNorm q a ^ (2 * q.conjExponent)) =
        1 / (4 * seqLqNorm q a) ^ q.conjExponent *
          (1 / (4 * seqLqNorm q a) ^ q.conjExponent) * (1 / 2 : ℝ) ^ q := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h4L : (4 * seqLqNorm q a) ^ q.conjExponent =
        (2 : ℝ) ^ (2 * q.conjExponent) * seqLqNorm q a ^ q.conjExponent := by
      rw [Real.mul_rpow (by positivity) hL_pos.le, h4, ← Real.rpow_mul zero_le_two]
    have h2_add : (2 : ℝ) ^ (q + 4 * q.conjExponent) =
        (2 : ℝ) ^ q * ((2 : ℝ) ^ (2 * q.conjExponent) * (2 : ℝ) ^ (2 * q.conjExponent)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      ring
    have hL_add : seqLqNorm q a ^ (2 * q.conjExponent) =
        seqLqNorm q a ^ q.conjExponent * seqLqNorm q a ^ q.conjExponent := by
      rw [← Real.rpow_add hL_pos]
      congr 1
      ring
    rw [h4L, Real.div_rpow zero_le_one zero_le_two q, Real.one_rpow, h2_add, hL_add]
    ring
  exact (halg ▸ hprod).trans hsum_lower

/-- Quantitative interval-mass lower bound: for any nonnegative sequence `a : Fin N → ℝ` that is
not identically zero and any exponent `1 < q`, the sum of `q`-th powers of interval masses over all
subintervals `[r, s]` of `Fin N` is bounded below by
`2 ^ (-(q + 4 * q')) * ‖a‖_{ℓ¹} ^ (q + 2 * q') / ‖a‖_{ℓ^q} ^ (2 * q')`, where
`q' = q.conjExponent`. -/
theorem sum_intervalMass_rpow_ge {N : ℕ} {a : Fin N → ℝ}
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha_ne : ∃ m, a m ≠ 0) {q : ℝ} (hq : 1 < q) :
    1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        (seqL1Norm a ^ (q + 2 * q.conjExponent) / seqLqNorm q a ^ (2 * q.conjExponent)) ≤
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hL1_pos : 0 < seqL1Norm a := seqL1Norm_pos_of_ne_zero ha_ne
  have hLq_pos : 0 < seqLqNorm q a := seqLqNorm_pos_of_ne_zero q ha_ne
  let b : Fin N → ℝ := fun m ↦ a m / seqL1Norm a
  have hb_nonneg : ∀ m, 0 ≤ b m := fun m ↦ div_nonneg (ha_nonneg m) hL1_pos.le
  have hb_sum : ∑ m : Fin N, b m = 1 := by
    simp only [b, ← Finset.sum_div, ← seqL1Norm_eq_sum_of_nonneg ha_nonneg]
    exact div_self hL1_pos.ne'
  have hnorm := sum_intervalMass_rpow_ge_of_sum_eq_one hb_nonneg hb_sum hq
  have hb_Lq : seqLqNorm q b = seqLqNorm q a / seqL1Norm a :=
    seqLqNorm_div_const_of_pos hq_pos a hL1_pos
  have hb_Lq_rpow :
      1 / seqLqNorm q b ^ (2 * q.conjExponent) =
        seqL1Norm a ^ (2 * q.conjExponent) / seqLqNorm q a ^ (2 * q.conjExponent) := by
    rw [hb_Lq, Real.div_rpow hLq_pos.le hL1_pos.le, one_div_div]
  have hb_mass :
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass b r s ^ q =
        (∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q) / seqL1Norm a ^ q := by
    calc
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass b r s ^ q
          = ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q / seqL1Norm a ^ q := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [intervalMass_div_const,
              Real.div_rpow (intervalMass_nonneg ha_nonneg r s) hL1_pos.le]
      _ = ∑ r : Fin N, (∑ s ∈ Finset.Ici r, intervalMass a r s ^ q) / seqL1Norm a ^ q := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_div]
      _ = (∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q) / seqL1Norm a ^ q := by
            rw [Finset.sum_div]
  rw [hb_Lq_rpow, hb_mass, le_div_iff₀ (Real.rpow_pos_of_pos hL1_pos q)] at hnorm
  calc
    1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
          (seqL1Norm a ^ (q + 2 * q.conjExponent) / seqLqNorm q a ^ (2 * q.conjExponent))
        = 1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
            (seqL1Norm a ^ (2 * q.conjExponent) / seqLqNorm q a ^ (2 * q.conjExponent)) *
            seqL1Norm a ^ q := by
          rw [Real.rpow_add hL1_pos q (2 * q.conjExponent)]
          ring
    _ ≤ ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := hnorm

/-- Explicit `q / (q - 1)` formulation of `MeasureTheory.sum_intervalMass_rpow_ge`, spelling out
the conjugate exponent `q.conjExponent = q / (q - 1)` directly. -/
theorem sum_intervalMass_rpow_ge_div {N : ℕ} {a : Fin N → ℝ}
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha_ne : ∃ m, a m ≠ 0) {q : ℝ} (hq : 1 < q) :
    1 / (2 : ℝ) ^ (q + 4 * (q / (q - 1))) *
        (seqL1Norm a ^ (q + 2 * (q / (q - 1))) / seqLqNorm q a ^ (2 * (q / (q - 1)))) ≤
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass a r s ^ q := by
  simpa only [Real.conjExponent] using sum_intervalMass_rpow_ge ha_nonneg ha_ne hq

/-- One-indexed `{1, ..., N}` (`Finset.Icc 1 N`) formulation of the quantitative interval-mass
lower bound for `a : ℕ → ℝ` nonnegative and not identically zero on `Finset.Icc 1 N`. -/
theorem sum_intervalMass_rpow_ge_Icc {N : ℕ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ m ∈ Finset.Icc 1 N, 0 ≤ a m)
    (ha_ne : ∃ m ∈ Finset.Icc 1 N, a m ≠ 0) {q : ℝ} (hq : 1 < q) :
    1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        ((∑ m ∈ Finset.Icc 1 N, a m) ^ (q + 2 * q.conjExponent) /
          ((∑ m ∈ Finset.Icc 1 N, a m ^ q) ^ (1 / q)) ^ (2 * q.conjExponent)) ≤
      ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc r N, (∑ m ∈ Finset.Icc r s, a m) ^ q := by
  let b : Fin N → ℝ := fun i ↦ a (i.val + 1)
  have hb_mem : ∀ i : Fin N, i.val + 1 ∈ Finset.Icc 1 N := fun i ↦ by
    simp only [Finset.mem_Icc]
    omega
  have hb_nonneg : ∀ i : Fin N, 0 ≤ b i := fun i ↦ ha_nonneg (i.val + 1) (hb_mem i)
  have hb_ne : ∃ i : Fin N, b i ≠ 0 := by
    rcases ha_ne with ⟨m, hmIcc, hm0⟩
    simp only [Finset.mem_Icc] at hmIcc
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    dsimp [b]
    have hm_eq : m - 1 + 1 = m := by omega
    rwa [hm_eq]
  have hmain := sum_intervalMass_rpow_ge hb_nonneg hb_ne hq
  have hL1 : seqL1Norm b = ∑ m ∈ Finset.Icc 1 N, a m := by
    rw [seqL1Norm_eq_sum_of_nonneg hb_nonneg]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      exact hb_mem i
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by omega)
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      rfl
  have hLq : seqLqNorm q b = (∑ m ∈ Finset.Icc 1 N, a m ^ q) ^ (1 / q) := by
    rw [seqLqNorm_eq_of_nonneg q hb_nonneg]
    congr 1
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      exact hb_mem i
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by omega)
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      rfl
  have hmass_ij : ∀ r s : Fin N,
      intervalMass b r s = ∑ m ∈ Finset.Icc (r.val + 1) (s.val + 1), a m := by
    intro r s
    rw [intervalMass]
    refine Finset.sum_bij (fun (k : Fin N) _ ↦ k.val + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      exact Fin.ext (by omega)
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]
      omega
    · intro k _
      rfl
  have hrhs :
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass b r s ^ q =
        ∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc r N, (∑ m ∈ Finset.Icc r s, a m) ^ q := by
    refine Finset.sum_bij (fun (r : Fin N) _ ↦ r.val + 1) ?_ ?_ ?_ ?_
    · intro r _
      exact hb_mem r
    · intro r₁ _ r₂ _ h
      exact Fin.ext (by omega)
    · intro r' hr'
      simp only [Finset.mem_Icc] at hr'
      exact ⟨⟨r' - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro r _
      refine Finset.sum_bij (fun (s : Fin N) _ ↦ s.val + 1) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_Ici, Fin.le_iff_val_le_val] at hs
        simp only [Finset.mem_Icc]
        omega
      · intro s₁ _ s₂ _ h
        exact Fin.ext (by omega)
      · intro s' hs'
        simp only [Finset.mem_Icc] at hs'
        refine ⟨⟨s' - 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_Ici, Fin.le_iff_val_le_val]
        omega
      · intro s _
        rw [hmass_ij r s]
  rwa [hL1, hLq, hrhs] at hmain

end IntervalMassBound

/-! ### Finite-chain order-interval transfer -/

section ChainTransfer

/-- Sorting a finite set `S : Finset α` equipped with a reflexive, antisymmetric, transitive, and
total relation `le` on `S` yields an order-preserving equivalence `Fin S.card ≃ S`. -/
private lemma exists_orderEquiv_fin_of_chain {α : Type*} (S : Finset α) (le : α → α → Prop)
    (hrefl : ∀ x ∈ S, le x x)
    (hanti : ∀ x ∈ S, ∀ y ∈ S, le x y → le y x → x = y)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, le x y → le y z → le x z)
    (htotal : ∀ x ∈ S, ∀ y ∈ S, le x y ∨ le y x) :
    ∃ e : Fin S.card ≃ S, ∀ i j : Fin S.card, i ≤ j ↔ le (e i).1 (e j).1 := by
  classical
  let r : S → S → Prop := fun x y ↦ le x.1 y.1
  let _ : DecidableRel r := fun x y ↦ inferInstanceAs (Decidable (le x.1 y.1))
  have hr_trans : IsTrans S r := ⟨fun x y z hxy hyz ↦ htrans x.1 x.2 y.1 y.2 z.1 z.2 hxy hyz⟩
  have hr_anti : Std.Antisymm r := ⟨fun x y hxy hyx ↦ Subtype.ext (hanti x.1 x.2 y.1 y.2 hxy hyx)⟩
  have hr_total : Std.Total r := ⟨fun x y ↦ htotal x.1 x.2 y.1 y.2⟩
  let L : List S := (Finset.univ : Finset S).sort r
  have hlen : L.length = S.card := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_coe]
  have hnodup : L.Nodup := Finset.sort_nodup _ r
  have hpair : List.Pairwise r L := Finset.pairwise_sort _ r
  let f : Fin S.card → S := fun i ↦ L[i.val]'(by rw [hlen]; exact i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hidx : i.val = j.val :=
      (hnodup.getElem_inj_iff (hi := by rw [hlen]; exact i.isLt)
        (hj := by rw [hlen]; exact j.isLt)).mp hij
    exact Fin.ext hidx
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  let e : Fin S.card ≃ S := Equiv.ofBijective f hf_bij
  have he_mono : ∀ {i j : Fin S.card}, i ≤ j → le (e i).1 (e j).1 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hrefl (e i).1 (e i).2
    · exact List.pairwise_iff_getElem.mp hpair i.val j.val
        (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hlt
  refine ⟨e, fun i j ↦ ⟨he_mono, fun hle ↦ ?_⟩⟩
  by_contra! hji
  have hge : le (e j).1 (e i).1 := he_mono hji.le
  have heq : e i = e j := Subtype.ext (hanti (e i).1 (e i).2 (e j).1 (e j).2 hle hge)
  exact hji.ne' (e.injective heq)

/-- Finite-chain order-interval bound: for any finite set `S : Finset α`, any relation
`le : α → α → Prop` that is reflexive, antisymmetric, transitive, and total on `S`, any nonnegative
weight `c : α → ℝ` on `S`, and any `1 < q`,
`(∑ x ∈ S, c x) ^ (q + 2 * q') / (∑ x ∈ S, c x ^ q) ^ (2 * q' / q)` is bounded above by
`2 ^ (q + 4 * q')` times the sum over ordered pairs `(P, Q)` in `S` with `le P Q` of the `q`-th
powers of the order-interval sums `∑_{P ≤ K ≤ Q} c_K` (holding unconditionally when `c` vanishes on
`S` under `0 / 0 = 0`). -/
theorem sum_chain_intervalMass_rpow_le {α : Type*} {S : Finset α}
    {le : α → α → Prop} [DecidableRel le]
    (hrefl : ∀ x ∈ S, le x x)
    (hanti : ∀ x ∈ S, ∀ y ∈ S, le x y → le y x → x = y)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, le x y → le y z → le x z)
    (htotal : ∀ x ∈ S, ∀ y ∈ S, le x y ∨ le y x)
    {c : α → ℝ} (hc : ∀ x ∈ S, 0 ≤ c x) {q : ℝ} (hq : 1 < q) :
    (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
        (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) ≤
      (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
          (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), c k) ^ q := by
  have hq_conj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq
  have hq_pos : 0 < q := hq_conj.pos
  have hq'_pos : 0 < q.conjExponent := hq_conj.symm.pos
  by_cases hc_zero : ∀ x ∈ S, c x = 0
  · have hsum0 : ∑ x ∈ S, c x = 0 := Finset.sum_eq_zero hc_zero
    have hexp_pos : 0 < q + 2 * q.conjExponent := by positivity
    rw [hsum0, Real.zero_rpow hexp_pos.ne', zero_div]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
    exact Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦ hc k (Finset.mem_filter.mp hk).1) q
  · push Not at hc_zero
    obtain ⟨e, he_le⟩ := exists_orderEquiv_fin_of_chain S le hrefl hanti htrans htotal
    let a : Fin S.card → ℝ := fun i ↦ c (e i).1
    have ha_nonneg : ∀ i : Fin S.card, 0 ≤ a i := fun i ↦ hc (e i).1 (e i).2
    have ha_ne : ∃ i : Fin S.card, a i ≠ 0 := by
      rcases hc_zero with ⟨x₀, hx₀S, hx₀⟩
      refine ⟨e.symm ⟨x₀, hx₀S⟩, ?_⟩
      simpa [a] using hx₀
    have hL1 : seqL1Norm a = ∑ x ∈ S, c x := by
      rw [seqL1Norm_eq_sum_of_nonneg ha_nonneg, ← Finset.sum_coe_sort S c]
      exact Equiv.sum_comp e fun z : S ↦ c z.1
    have hLq_rpow :
        seqLqNorm q a ^ (2 * q.conjExponent) =
          (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) := by
      rw [(seqLqNorm_rpow_two_mul_conjExponent_eq hq ha_nonneg).1]
      congr 1
      rw [← Finset.sum_coe_sort S (fun x ↦ c x ^ q)]
      exact Equiv.sum_comp e fun z : S ↦ c z.1 ^ q
    have hinter : ∀ i j : Fin S.card,
        intervalMass a i j =
          ∑ k ∈ S.filter (fun k ↦ le (e i).1 k ∧ le k (e j).1), c k := by
      intro i j
      rw [intervalMass]
      refine Finset.sum_bij (fun (m : Fin S.card) _ ↦ (e m).1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact Finset.mem_filter.mpr ⟨(e m).2, (he_le i m).mp hm.1, (he_le m j).mp hm.2⟩
      · intro m₁ _ m₂ _ h
        exact e.injective (Subtype.ext h)
      · intro k hk
        obtain ⟨hkS, hik, hkj⟩ := Finset.mem_filter.mp hk
        let m : Fin S.card := e.symm ⟨k, hkS⟩
        have hm_eq : (e m).1 = k := by simp [m]
        refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hm_eq⟩
        · exact (he_le i m).mpr (hm_eq.symm ▸ hik)
        · exact (he_le m j).mpr (hm_eq.symm ▸ hkj)
      · intro m _
        rfl
    have hdouble :
        ∑ i : Fin S.card, ∑ j ∈ Finset.Ici i, intervalMass a i j ^ q =
          ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
            (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), c k) ^ q := by
      have hprod_fin :
          ∑ i : Fin S.card, ∑ j ∈ Finset.Ici i, intervalMass a i j ^ q =
            ∑ p ∈ ((Finset.univ : Finset (Fin S.card)) ×ˢ Finset.univ).filter
                (fun p ↦ p.1 ≤ p.2),
              intervalMass a p.1 p.2 ^ q := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [hprod_fin]
      refine Finset.sum_bij (fun p _ ↦ ((e p.1).1, (e p.2).1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(e p.1).2, (e p.2).2⟩, (he_le p.1 p.2).mp hp⟩
      · intro p₁ _ p₂ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (e.injective (Subtype.ext h1)) (e.injective (Subtype.ext h2))
      · intro xy hxy
        obtain ⟨hxyS, hle_xy⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hxS, hyS⟩ := Finset.mem_product.mp hxyS
        let i : Fin S.card := e.symm ⟨xy.1, hxS⟩
        let j : Fin S.card := e.symm ⟨xy.2, hyS⟩
        have hi_eq : (e i).1 = xy.1 := by simp [i]
        have hj_eq : (e j).1 = xy.2 := by simp [j]
        refine ⟨(i, j), ?_, Prod.ext hi_eq hj_eq⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact (he_le i j).mpr (by rwa [hi_eq, hj_eq])
      · intro p _
        dsimp only
        rw [hinter p.1 p.2]
    have hbound := sum_intervalMass_rpow_ge ha_nonneg ha_ne hq
    rw [hL1, hLq_rpow, hdouble] at hbound
    have h2_pos : 0 < (2 : ℝ) ^ (q + 4 * q.conjExponent) := by positivity
    calc
      (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
            (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q)
          = (2 : ℝ) ^ (q + 4 * q.conjExponent) *
              (1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) *
                ((∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
                  (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q))) := by
            field_simp [h2_pos.ne']
      _ ≤ (2 : ℝ) ^ (q + 4 * q.conjExponent) *
            ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
              (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), c k) ^ q := by
            gcongr

/-- Specialization of `MeasureTheory.sum_chain_intervalMass_rpow_le` to any `Finset` in a
`LinearOrder`. -/
theorem sum_linearOrder_intervalMass_rpow_le {α : Type*} [LinearOrder α] {S : Finset α}
    {c : α → ℝ} (hc : ∀ x ∈ S, 0 ≤ c x) {q : ℝ} (hq : 1 < q) :
    (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
        (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) ≤
      (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 ≤ p.2),
          (∑ k ∈ S.filter (fun k ↦ p.1 ≤ k ∧ k ≤ p.2), c k) ^ q :=
  sum_chain_intervalMass_rpow_le
    (fun x _ ↦ le_refl x)
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (fun _ _ _ _ _ _ h1 h2 ↦ le_trans h1 h2)
    (fun x _ y _ ↦ le_total x y)
    hc hq

/-- Extended nonnegative real (`ℝ≥0∞`) counterpart of
`MeasureTheory.sum_chain_intervalMass_rpow_le` for finite weights `c : α → ℝ≥0∞` on `S`. -/
theorem ennreal_sum_chain_intervalMass_rpow_le {α : Type*} {S : Finset α}
    {le : α → α → Prop} [DecidableRel le]
    (hrefl : ∀ x ∈ S, le x x)
    (hanti : ∀ x ∈ S, ∀ y ∈ S, le x y → le y x → x = y)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, le x y → le y z → le x z)
    (htotal : ∀ x ∈ S, ∀ y ∈ S, le x y ∨ le y x)
    {c : α → ℝ≥0∞} (hc : ∀ x ∈ S, c x ≠ ⊤) {q : ℝ} (hq : 1 < q) :
    (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
        (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) ≤
      (2 : ℝ≥0∞) ^ (q + 4 * q.conjExponent) *
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
          (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), c k) ^ q := by
  have hq_conj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq
  have hq_pos : 0 < q := hq_conj.pos
  have hq'_pos : 0 < q.conjExponent := hq_conj.symm.pos
  by_cases hc_zero : ∀ x ∈ S, c x = 0
  · have hsum0 : ∑ x ∈ S, c x = 0 := Finset.sum_eq_zero hc_zero
    have hexp_pos : 0 < q + 2 * q.conjExponent := by positivity
    rw [hsum0, ENNReal.zero_rpow_of_pos hexp_pos, ENNReal.zero_div]
    exact zero_le
  · push Not at hc_zero
    let cr : α → ℝ := fun x ↦ (c x).toReal
    have hcr_nonneg : ∀ x ∈ S, 0 ≤ cr x := fun x _ ↦ ENNReal.toReal_nonneg
    have hofReal_c : ∀ x ∈ S, ENNReal.ofReal (cr x) = c x := fun x hx ↦
      ENNReal.ofReal_toReal (hc x hx)
    have hreal := sum_chain_intervalMass_rpow_le hrefl hanti htrans htotal hcr_nonneg hq
    have hden_pos : 0 < (∑ x ∈ S, cr x ^ q) ^ (2 * q.conjExponent / q) := by
      rcases hc_zero with ⟨x₀, hx₀S, hx₀⟩
      have hx₀_pos : 0 < cr x₀ := ENNReal.toReal_pos hx₀ (hc x₀ hx₀S)
      apply Real.rpow_pos_of_pos
      exact Finset.sum_pos' (fun x _ ↦ Real.rpow_nonneg (ENNReal.toReal_nonneg) q)
        ⟨x₀, hx₀S, Real.rpow_pos_of_pos hx₀_pos q⟩
    have hofReal_le := ENNReal.ofReal_le_ofReal hreal
    have hnum_eq :
        ENNReal.ofReal ((∑ x ∈ S, cr x) ^ (q + 2 * q.conjExponent)) =
          (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x hx ↦ hcr_nonneg x hx)
        (by positivity), ENNReal.ofReal_sum_of_nonneg fun x hx ↦ hcr_nonneg x hx]
      congr 1
      exact Finset.sum_congr rfl hofReal_c
    have hden_eq :
        ENNReal.ofReal ((∑ x ∈ S, cr x ^ q) ^ (2 * q.conjExponent / q)) =
          (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (hcr_nonneg x hx) q) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun x hx ↦ Real.rpow_nonneg (hcr_nonneg x hx) q]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (hcr_nonneg x hx) hq_pos.le, hofReal_c x hx]
    have hlhs_eq :
        ENNReal.ofReal
            ((∑ x ∈ S, cr x) ^ (q + 2 * q.conjExponent) /
              (∑ x ∈ S, cr x ^ q) ^ (2 * q.conjExponent / q)) =
          (∑ x ∈ S, c x) ^ (q + 2 * q.conjExponent) /
            (∑ x ∈ S, c x ^ q) ^ (2 * q.conjExponent / q) := by
      rw [ENNReal.ofReal_div_of_pos hden_pos, hnum_eq, hden_eq]
    have hrhs_eq :
        ENNReal.ofReal
            ((2 : ℝ) ^ (q + 4 * q.conjExponent) *
              ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
                (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), cr k) ^ q) =
          (2 : ℝ≥0∞) ^ (q + 4 * q.conjExponent) *
            ∑ p ∈ (S ×ˢ S).filter (fun p ↦ le p.1 p.2),
              (∑ k ∈ S.filter (fun k ↦ le p.1 k ∧ le k p.2), c k) ^ q := by
      rw [ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg fun p _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦
            hcr_nonneg k (Finset.mem_filter.mp hk).1) q]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun k hk ↦ hcr_nonneg k (Finset.mem_filter.mp hk).1) hq_pos.le,
        ENNReal.ofReal_sum_of_nonneg fun k hk ↦ hcr_nonneg k (Finset.mem_filter.mp hk).1]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ hofReal_c k (Finset.mem_filter.mp hk).1
    rwa [hlhs_eq, hrhs_eq] at hofReal_le

end ChainTransfer

/-! ### Non-vacuity and scaling-sharpness benchmarks -/

section Benchmarks

/-- Concrete benchmark evaluation at `N = 1`, `a = ![1]`, and `q = 2`, verifying exact norm values
and non-vacuity of `MeasureTheory.sum_intervalMass_rpow_ge`. -/
theorem sum_intervalMass_singleton_one_two :
    seqL1Norm (![1] : Fin 1 → ℝ) = 1 ∧
      seqLqNorm 2 (![1] : Fin 1 → ℝ) = 1 ∧
      (∑ r : Fin 1, ∑ s ∈ Finset.Ici r, intervalMass (![1] : Fin 1 → ℝ) r s ^ (2 : ℝ)) = 1 ∧
      (1 : ℝ) / 1024 ≤
        ∑ r : Fin 1, ∑ s ∈ Finset.Ici r, intervalMass (![1] : Fin 1 → ℝ) r s ^ (2 : ℝ) := by
  have h1 : seqL1Norm (![1] : Fin 1 → ℝ) = 1 := by
    simp [seqL1Norm]
  have h2 : seqLqNorm 2 (![1] : Fin 1 → ℝ) = 1 := by
    simp [seqLqNorm]
  have h3 :
      (∑ r : Fin 1, ∑ s ∈ Finset.Ici r, intervalMass (![1] : Fin 1 → ℝ) r s ^ (2 : ℝ)) = 1 := by
    have hIci : Finset.Ici (0 : Fin 1) = {0} := by
      ext x
      rw [Subsingleton.elim x 0]
      simp
    simp [hIci]
  have hbound := sum_intervalMass_rpow_ge (N := 1) (a := (![1] : Fin 1 → ℝ))
    (fun m ↦ by rw [Subsingleton.elim m 0]; norm_num) ⟨0, by norm_num⟩ (q := 2) (by norm_num)
  have hconj2 : (2 : ℝ).conjExponent = 2 := by
    rw [Real.conjExponent]
    norm_num
  rw [h1, h2, hconj2] at hbound
  refine ⟨h1, h2, h3, ?_⟩
  calc
    (1 : ℝ) / 1024 =
        1 / (2 : ℝ) ^ ((2 : ℝ) + 4 * 2) *
          ((1 : ℝ) ^ ((2 : ℝ) + 2 * 2) / (1 : ℝ) ^ (2 * (2 : ℝ))) := by
      norm_num
    _ ≤ ∑ r : Fin 1, ∑ s ∈ Finset.Ici r, intervalMass (![1] : Fin 1 → ℝ) r s ^ (2 : ℝ) := hbound

/-- The discrete `ℓ¹` norm of the constant sequence `1` on `Fin N` equals `N`. -/
@[simp]
theorem seqL1Norm_const_one (N : ℕ) :
    seqL1Norm (fun _ : Fin N ↦ (1 : ℝ)) = N := by
  simp [seqL1Norm]

/-- For any exponent `q : ℝ`, the discrete `ℓ^q` quantity of the constant sequence `1` on `Fin N`
equals `N ^ (1 / q)`. -/
theorem seqLqNorm_const_one (N : ℕ) {q : ℝ} :
    seqLqNorm q (fun _ : Fin N ↦ (1 : ℝ)) = (N : ℝ) ^ (1 / q) := by
  simp [seqLqNorm]

/-- Endpoint scaling identity: for the constant sequence `1` on `Fin N` (`1 ≤ N`, `1 < q`), the
norm ratio `‖1‖_{ℓ¹} ^ (q + 2 * q') / ‖1‖_{ℓ^q} ^ (2 * q')` simplifies to `N ^ (q + 2)`. -/
theorem uniform_seq_norm_ratio_eq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 1 < q) :
    seqL1Norm (fun _ : Fin N ↦ (1 : ℝ)) ^ (q + 2 * q.conjExponent) /
        seqLqNorm q (fun _ : Fin N ↦ (1 : ℝ)) ^ (2 * q.conjExponent) =
      (N : ℝ) ^ (q + 2) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [seqL1Norm_const_one, seqLqNorm_const_one, ← Real.rpow_mul hN_pos.le,
    ← Real.rpow_sub hN_pos]
  congr 1
  rw [Real.conjExponent]
  have hq_ne : q ≠ 0 := hq0.ne'
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  field_simp
  ring

/-- Two-sided `N ^ (q + 2)` bounds for the constant sequence `1` on `Fin N` (`1 ≤ N`, `1 < q`),
confirming that the growth exponent `q + 2` (and hence the exponent `q + 2 * q'` on `‖a‖_{ℓ¹}` at
the `ℓ^q` endpoint) is sharp independently of `N`. -/
theorem sum_intervalMass_const_one_bounds {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 1 < q) :
    1 / (2 : ℝ) ^ (q + 4 * q.conjExponent) * (N : ℝ) ^ (q + 2) ≤
        ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s ^ q ∧
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s ^ q ≤
        (N : ℝ) ^ (q + 2) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq_pos : 0 < q := zero_lt_one.trans hq
  refine ⟨?_, ?_⟩
  · have hlow := sum_intervalMass_rpow_ge (N := N) (a := fun _ : Fin N ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) ⟨⟨0, hN⟩, one_ne_zero⟩ hq
    rwa [uniform_seq_norm_ratio_eq hN hq] at hlow
  · have hmass_le : ∀ r s : Fin N, intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s ≤ N := by
      intro r s
      calc
        intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s
            = ((Finset.Icc r s).card : ℝ) := by simp [intervalMass]
        _ ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
              exact_mod_cast Finset.card_le_univ (Finset.Icc r s)
        _ = N := by simp
    calc
      ∑ r : Fin N, ∑ s ∈ Finset.Ici r, intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s ^ q
          ≤ ∑ _r : Fin N, ∑ _s : Fin N, (N : ℝ) ^ q := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            calc
              ∑ s ∈ Finset.Ici r, intervalMass (fun _ : Fin N ↦ (1 : ℝ)) r s ^ q
                  ≤ ∑ s ∈ Finset.Ici r, (N : ℝ) ^ q := by
                    refine Finset.sum_le_sum fun s _ ↦ ?_
                    exact Real.rpow_le_rpow
                      (intervalMass_nonneg (fun _ ↦ zero_le_one) r s) (hmass_le r s) hq_pos.le
              _ ≤ ∑ _s : Fin N, (N : ℝ) ^ q :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ q) := by simp
      _ = (N : ℝ) ^ (q + 2) := by
            have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
            nth_rw 1 [h1]
            nth_rw 2 [h1]
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1
            ring

end Benchmarks

end Papers.arxiv_2609_17246
