module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Two-Sided Discrete Random Walk, Parity-Corrected Lifetime, and Signed Transient Matrix

This module formalizes the stochastic-process model, parity-corrected lifetime reduction, and
signed transient matrix representation of the biased nearest-neighbor random walk on `ℤ`
(`TauCeti.Probability.integerWalk p` with path law
`markovChainLaw (Measure.dirac s) (integerWalk p)` on `ℕ → ℤ`), corresponding to Sections 2.1
and 3.2 of `arxiv.tex`.

## Main declarations

* **Two-sided barrier, raw exit time, parity-corrected lifetime, and survival functions**:
  - `twoSidedBarrier`, `rawExitTime`, `parityCorrectedTime`, `rawExitSurv`, `paritySurv`.
  - `ae_unit_steps_integerWalk`, `ae_unit_steps_and_parity_zero`, `ae_rawExitTime_ne_top`,
    `ae_rawExitTime_parity`.
  - `ae_one_le_parityCorrectedTime`, `paritySurv_zero`, `ae_rawExitTime_eq_map_parityCorrectedTime`,
    `ae_rawExitTime_one_eq_one`, `ae_parityCorrectedTime_one_eq_one`, `paritySurv_one`.
  - `rawExitSurv_eq_paritySurv_of_even`, `rawExitSurv_eq_paritySurv_of_odd`,
    `lintegral_rawExitTime_of_even`, `lintegral_rawExitTime_of_odd`,
    `tsum_rawExitSurv_of_even`, `tsum_rawExitSurv_of_odd`.
* **Signed transient matrix `P_sgn` and exact RUL matrix formulas**:
  - `SignedState`, `instFintypeSignedState`, `card_signedState`, `signedTransientMatrix`.
  - `rowSum_signedTransientMatrix`, `isRowSubstochastic_signedTransientMatrix`.
  - `pow_signedTransientMatrix_apply`, `rawExitSurv_eq_sum_pow`, `rawExitSurv_eq_pow_mulVec_one`.
  - `perronRoot_signedTransientMatrix_lt_one`, `isUnit_one_sub_signedTransientMatrix`,
    `hasSum_rawExitSurv`, `tsum_rawExitSurv_eq_inv_mulVec_one`,
    `toReal_lintegral_rawExitTime_eq_inv_mulVec_one`.
* **General second-moment Neumann formula and discrete second-moment tail identity**:
  - `hasSum_nat_smul_pow_of_perronRoot_lt_one`, `hasSum_two_mul_add_one_mul_vecMul_pow`,
    `lintegral_toENNReal_sq_eq_tsum_measure_gt`, `hasSum_two_mul_add_one_mul_rawExitSurv`,
    `toReal_lintegral_rawExitTime_sq`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 2.1 (lines 293–334, eq. `\label{eq:Tk}`): `twoSidedBarrier`, `rawExitTime`,
  `parityCorrectedTime`, `rawExitSurv`, `paritySurv`, `ae_unit_steps_and_parity_zero`,
  `ae_rawExitTime_ne_top`, `ae_rawExitTime_parity`, `ae_one_le_parityCorrectedTime`,
  `paritySurv_zero`, `ae_rawExitTime_eq_map_parityCorrectedTime`, `ae_rawExitTime_one_eq_one`,
  `ae_parityCorrectedTime_one_eq_one`, `paritySurv_one`, `rawExitSurv_eq_paritySurv_of_even`,
  `rawExitSurv_eq_paritySurv_of_odd`, `lintegral_rawExitTime_of_even`,
  `lintegral_rawExitTime_of_odd`, `tsum_rawExitSurv_of_even`, `tsum_rawExitSurv_of_odd`.
* Section 3.2 (lines 558–631, eq. `\label{eq:RUL}`): `SignedState`, `instFintypeSignedState`,
  `card_signedState`, `signedTransientMatrix`, `rowSum_signedTransientMatrix`,
  `isRowSubstochastic_signedTransientMatrix`, `pow_signedTransientMatrix_apply`,
  `rawExitSurv_eq_sum_pow`, `rawExitSurv_eq_pow_mulVec_one`,
  `perronRoot_signedTransientMatrix_lt_one`, `isUnit_one_sub_signedTransientMatrix`,
  `hasSum_rawExitSurv`, `tsum_rawExitSurv_eq_inv_mulVec_one`,
  `toReal_lintegral_rawExitTime_eq_inv_mulVec_one`,
  `hasSum_nat_smul_pow_of_perronRoot_lt_one`, `hasSum_two_mul_add_one_mul_vecMul_pow`,
  `lintegral_toENNReal_sq_eq_tsum_measure_gt`, `hasSum_two_mul_add_one_mul_rawExitSurv`,
  `toReal_lintegral_rawExitTime_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Two-sided barrier, raw exit time, and parity-corrected lifetime -/

section BarrierAndLifetimes

/-- The symmetric two-sided absorbing barrier `{z : ℤ | k ≤ z.natAbs}` at threshold `k : ℕ`. -/
def twoSidedBarrier (k : ℕ) : Set ℤ := {z : ℤ | k ≤ z.natAbs}

theorem twoSidedBarrier_def (k : ℕ) : twoSidedBarrier k = {z : ℤ | k ≤ z.natAbs} := rfl

@[simp, grind =]
theorem mem_twoSidedBarrier_iff (k : ℕ) (z : ℤ) :
    z ∈ twoSidedBarrier k ↔ k ≤ z.natAbs := Iff.rfl

/-- The two-sided barrier at any threshold `k : ℕ` is measurable in `ℤ`. -/
theorem measurableSet_twoSidedBarrier (k : ℕ) : MeasurableSet (twoSidedBarrier k) :=
  MeasurableSet.of_discrete

/-- For `k ≥ 1`, the origin lies strictly inside the two-sided barrier. -/
theorem zero_notMem_twoSidedBarrier {k : ℕ} (hk : 1 ≤ k) : (0 : ℤ) ∉ twoSidedBarrier k := by
  simp [twoSidedBarrier_def]; omega

/-- The two-sided barrier at `k = 0` is the entire integer lattice. -/
@[simp]
theorem twoSidedBarrier_zero : twoSidedBarrier 0 = Set.univ := by ext z; simp

/-- The endpoint pair `{-k, k}` is contained in `twoSidedBarrier k`. -/
theorem pair_subset_twoSidedBarrier (k : ℕ) :
    ({-(k : ℤ), (k : ℤ)} : Set ℤ) ⊆ twoSidedBarrier k := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> simp

/-- Raw first-passage time `N_k` to `twoSidedBarrier k` from time `0` on `ℕ → ℤ`. -/
noncomputable def rawExitTime (k : ℕ) (ω : ℕ → ℤ) : WithTop ℕ :=
  hittingAfter (fun n w ↦ w n) (twoSidedBarrier k) 0 ω

theorem rawExitTime_def (k : ℕ) (ω : ℕ → ℤ) :
    rawExitTime k ω = hittingAfter (fun n w ↦ w n) (twoSidedBarrier k) 0 ω := rfl

/-- The raw exit time `rawExitTime k` is measurable on `ℕ → ℤ`. -/
@[fun_prop]
theorem measurable_rawExitTime (k : ℕ) : Measurable (rawExitTime k) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (n := 0) (measurableSet_twoSidedBarrier k)).measurable'

/-- `rawExitTime k ω ≤ n` iff some coordinate at time `j ≤ n` meets or exceeds `k` in magnitude. -/
theorem rawExitTime_le_iff {k : ℕ} {ω : ℕ → ℤ} {n : ℕ} :
    rawExitTime k ω ≤ (n : WithTop ℕ) ↔ ∃ j ≤ n, k ≤ (ω j).natAbs := by
  rw [rawExitTime_def, Nat.cast_withTop, hittingAfter_le_iff]
  simp only [Set.mem_Icc, zero_le, true_and, mem_twoSidedBarrier_iff]

/-- `(n : WithTop ℕ) < rawExitTime k ω` iff the path stays strictly inside `(-k, k)` through time
`n`. -/
theorem lt_rawExitTime_iff {k : ℕ} {ω : ℕ → ℤ} {n : ℕ} :
    (n : WithTop ℕ) < rawExitTime k ω ↔ ∀ j ≤ n, (ω j).natAbs < k := by
  rw [← not_le, rawExitTime_le_iff]
  push Not
  rfl

/-- `rawExitTime k ω = ⊤` iff the path remains strictly inside `(-k, k)` at all times. -/
theorem rawExitTime_eq_top_iff {k : ℕ} {ω : ℕ → ℤ} :
    rawExitTime k ω = ⊤ ↔ ∀ j : ℕ, (ω j).natAbs < k := by
  rw [rawExitTime_def, hittingAfter_eq_top_iff]
  simp only [zero_le, true_imp_iff, mem_twoSidedBarrier_iff, not_le]

/-- Starting on or beyond the barrier gives `rawExitTime k ω = 0`. -/
theorem rawExitTime_eq_zero_of_le {k : ℕ} {ω : ℕ → ℤ} (h0 : k ≤ (ω 0).natAbs) :
    rawExitTime k ω = 0 :=
  le_bot_iff.mp (hittingAfter_le_of_mem le_rfl h0)

/-- Starting strictly inside `(-k, k)` gives `0 < rawExitTime k ω`. -/
theorem pos_rawExitTime_of_lt {k : ℕ} {ω : ℕ → ℤ} (h0 : (ω 0).natAbs < k) :
    (0 : WithTop ℕ) < rawExitTime k ω :=
  lt_rawExitTime_iff.mpr fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact h0

/-- At a finite exit time `n`, the walk lies in `twoSidedBarrier k`. -/
theorem natAbs_at_rawExitTime_ge {k n : ℕ} {ω : ℕ → ℤ}
    (h : rawExitTime k ω = (n : WithTop ℕ)) : k ≤ (ω n).natAbs := by
  have hmem := hittingAfter_mem_set_of_ne_top (u := fun j (w : ℕ → ℤ) ↦ w j)
    (s := twoSidedBarrier k) (n := 0) (ω := ω) (by simp [← rawExitTime_def, h])
  rw [← rawExitTime_def, h] at hmem
  exact hmem

/-- Survival beyond time `n` implies `(ω n).natAbs < k`. -/
theorem lt_of_lt_rawExitTime {k n : ℕ} {ω : ℕ → ℤ}
    (h : (n : WithTop ℕ) < rawExitTime k ω) : (ω n).natAbs < k :=
  lt_rawExitTime_iff.mp h n le_rfl

/-- One-step characterization of survival past `n + 1`. -/
theorem lt_rawExitTime_succ_iff {k n : ℕ} {ω : ℕ → ℤ} :
    ((n + 1 : ℕ) : WithTop ℕ) < rawExitTime k ω ↔
      (n : WithTop ℕ) < rawExitTime k ω ∧ (ω (n + 1)).natAbs < k := by
  simp only [lt_rawExitTime_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (hj.trans (Nat.le_succ n)), h (n + 1) le_rfl⟩,
    fun ⟨hn, hsucc⟩ j hj ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · exact hn j (Nat.lt_succ_iff.mp hlt)
  · exact hsucc

/-- The survival event `{(n : WithTop ℕ) < rawExitTime k ω}` is measurable in
`Filtration.piLE n`. -/
theorem measurableSet_piLE_lt_rawExitTime (k n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n]
      {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω} := by
  have hstop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (rawExitTime k) :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (measurableSet_twoSidedBarrier k)
  have hcompl : {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω} =
      {ω : ℕ → ℤ | rawExitTime k ω ≤ (n : WithTop ℕ)}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl]
  exact (hstop n).compl

/-- Parity-corrected lifetime `T_k`: `N_k / 2` for even `k`, and `(N_k + 1) / 2` for odd `k`. -/
noncomputable def parityCorrectedTime (k : ℕ) (ω : ℕ → ℤ) : WithTop ℕ :=
  (rawExitTime k ω).map fun n ↦ if Even k then n / 2 else (n + 1) / 2

theorem parityCorrectedTime_def (k : ℕ) (ω : ℕ → ℤ) :
    parityCorrectedTime k ω =
      (rawExitTime k ω).map fun n ↦ if Even k then n / 2 else (n + 1) / 2 := rfl

/-- The parity-corrected lifetime `parityCorrectedTime k` is measurable on `ℕ → ℤ`. -/
@[fun_prop]
theorem measurable_parityCorrectedTime (k : ℕ) : Measurable (parityCorrectedTime k) :=
  (measurable_of_countable _).comp (measurable_rawExitTime k)

private lemma withTop_map_natCast (f : ℕ → ℕ) (n : ℕ) :
    WithTop.map f (n : WithTop ℕ) = (f n : WithTop ℕ) := by
  rw [Nat.cast_withTop, WithTop.map_coe, ← Nat.cast_withTop]

@[simp, grind =]
theorem parityCorrectedTime_eq_top_iff {k : ℕ} {ω : ℕ → ℤ} :
    parityCorrectedTime k ω = ⊤ ↔ rawExitTime k ω = ⊤ := by
  rw [parityCorrectedTime_def]
  induction rawExitTime k ω using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [ENat.some_eq_natCast, withTop_map_natCast]
    split_ifs <;> exact iff_of_false (WithTop.natCast_ne_top _) (WithTop.natCast_ne_top _)

/-- Value of `parityCorrectedTime k ω` when `rawExitTime k ω = (n : WithTop ℕ)`. -/
theorem parityCorrectedTime_of_rawExitTime_eq {k n : ℕ} {ω : ℕ → ℤ}
    (h : rawExitTime k ω = (n : WithTop ℕ)) :
    parityCorrectedTime k ω = ((if Even k then n / 2 else (n + 1) / 2 : ℕ) : WithTop ℕ) := by
  rw [parityCorrectedTime_def, h, withTop_map_natCast]

/-- Real survival probability `ℙ_s(N_k > n)` of the raw exit time `rawExitTime k` under
`markovChainLaw (Measure.dirac s) (integerWalk p)`. -/
noncomputable def rawExitSurv (p : unitInterval) (k : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac s) (integerWalk p)).real
    {ω | (n : WithTop ℕ) < rawExitTime k ω}

theorem rawExitSurv_def (p : unitInterval) (k : ℕ) (s : ℤ) (n : ℕ) :
    rawExitSurv p k s n =
      (markovChainLaw (Measure.dirac s) (integerWalk p)).real
        {ω | (n : WithTop ℕ) < rawExitTime k ω} := rfl

theorem rawExitSurv_nonneg (p : unitInterval) (k : ℕ) (s : ℤ) (n : ℕ) :
    0 ≤ rawExitSurv p k s n :=
  measureReal_nonneg

theorem rawExitSurv_le_one (p : unitInterval) (k : ℕ) (s : ℤ) (n : ℕ) :
    rawExitSurv p k s n ≤ 1 :=
  measureReal_le_one

theorem rawExitSurv_antitone (p : unitInterval) (k : ℕ) (s : ℤ) :
    Antitone (rawExitSurv p k s) := fun _ _ hmn ↦
  measureReal_mono fun _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmn) hω

/-- Real survival probability `ℙ₀(T_k > n)` of the parity-corrected lifetime
`parityCorrectedTime k` started from `0`. -/
noncomputable def paritySurv (p : unitInterval) (k : ℕ) (n : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
    {ω | (n : WithTop ℕ) < parityCorrectedTime k ω}

theorem paritySurv_def (p : unitInterval) (k : ℕ) (n : ℕ) :
    paritySurv p k n =
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
        {ω | (n : WithTop ℕ) < parityCorrectedTime k ω} := rfl

theorem paritySurv_nonneg (p : unitInterval) (k : ℕ) (n : ℕ) :
    0 ≤ paritySurv p k n :=
  measureReal_nonneg

theorem paritySurv_le_one (p : unitInterval) (k : ℕ) (n : ℕ) :
    paritySurv p k n ≤ 1 :=
  measureReal_le_one

theorem paritySurv_antitone (p : unitInterval) (k : ℕ) :
    Antitone (paritySurv p k) := fun _ _ hmn ↦
  measureReal_mono fun _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmn) hω

private lemma toENNReal_natCast (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

private theorem ofReal_rawExitSurv_eq (p : unitInterval) (k : ℕ) (s : ℤ) (n : ℕ) :
    ENNReal.ofReal (rawExitSurv p k s n) =
      markovChainLaw (Measure.dirac s) (integerWalk p)
        {ω | (n : WithTop ℕ) < rawExitTime k ω} := by
  rw [rawExitSurv_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma ae_pair_mem_integerWalk (p : unitInterval) (s : ℤ) (stepSet : Set (ℤ × ℤ))
    (hzero : ∀ z : ℤ, (integerWalk p) z (Prod.mk z ⁻¹' stepSet)ᶜ = 0) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p),
      ω 0 = s ∧ ∀ n : ℕ, (ω n, ω (n + 1)) ∈ stepSet := by
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (integerWalk p) s) ?_
  rw [ae_all_iff]
  intro n
  have hstep : MeasurableSet stepSet := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p), (ω n, ω (n + 1)) ∈ stepSet
  rw [ae_iff]
  change markovChainLaw (Measure.dirac s) (integerWalk p)
    ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' stepSetᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hstep.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hstep.compl]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

/-- **Almost-sure unit steps of `integerWalk p` started at `s`.** Under
`markovChainLaw (Measure.dirac s) (integerWalk p)`, almost every trajectory starts at `s` and moves
by `±1` at every step. -/
theorem ae_unit_steps_integerWalk (p : unitInterval) (s : ℤ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p),
      ω 0 = s ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 :=
  ae_pair_mem_integerWalk p s {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1} fun z ↦ by
    rw [integerWalk_apply]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
      (by simp) (by simp)

/-- **Almost-sure unit steps and parity invariant from the origin.** Under
`markovChainLaw (Measure.dirac 0) (integerWalk p)`, almost every path has `ω 0 = 0`, `±1` steps, and
`(ω n).natAbs % 2 = n % 2` for every `n : ℕ`. -/
theorem ae_unit_steps_and_parity_zero (p : unitInterval) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      ω 0 = 0 ∧ (∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) ∧
        ∀ n : ℕ, (ω n).natAbs % 2 = n % 2 := by
  filter_upwards [ae_unit_steps_integerWalk p 0] with ω ⟨h0, hstep⟩
  refine ⟨h0, hstep, fun n ↦ ?_⟩
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rcases hstep n with h1 | h2
    · rw [h1]; omega
    · rw [h2]; omega

private lemma ae_rawExitTime_le_of_zero {p : unitInterval} (hp : (p : ℝ) = 0) {k : ℕ}
    {s : ℤ} (hs : s.natAbs < k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p),
      rawExitTime k ω ≤ (((s + k).toNat : ℕ) : WithTop ℕ) := by
  have hleft := ae_pair_mem_integerWalk p s {q | q.2 = q.1 - 1} fun z ↦ by
    have hpre : (Prod.mk z ⁻¹' {q : ℤ × ℤ | q.2 = q.1 - 1})ᶜ = ({z - 1} : Set ℤ)ᶜ := by
      ext y; simp
    rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton _), integerWalk_apply_sub_one, hp]
    simp
  filter_upwards [hleft] with ω ⟨h0, hstep⟩
  have hval : ∀ n : ℕ, ω n = s - (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [hstep n, ih]; push_cast; ring
  have hsk : (0 : ℤ) ≤ s + k := by omega
  have hhit : ω (s + k).toNat = -(k : ℤ) := by
    rw [hval, Int.toNat_of_nonneg hsk]
    ring
  refine hittingAfter_le_of_mem (i := (s + k).toNat) (Nat.zero_le _) ?_
  rw [mem_twoSidedBarrier_iff, hhit]
  simp

/-- **Almost-sure finite exit for all `p : unitInterval`.** Whenever `k ≥ 1` and `s.natAbs < k`,
`rawExitTime k ω ≠ ⊤` almost surely under `markovChainLaw (Measure.dirac s) (integerWalk p)`. -/
theorem ae_rawExitTime_ne_top (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s : ℤ}
    (hs : s.natAbs < k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p), rawExitTime k ω ≠ ⊤ := by
  by_cases hp : 0 < (p : ℝ)
  · have hpair := integerWalk_hittingAfter_pair_ne_top hp (a := -(k : ℤ)) (b := (k : ℤ))
      (x := s) (by omega) (by omega) (by omega)
    have hmeas : MeasurableSet
        {ω : ℕ → ℤ | hittingAfter (fun j w ↦ w j) ({-(k : ℤ), (k : ℤ)} : Set ℤ) 0 ω ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p),
        hittingAfter (fun j w ↦ w j) ({-(k : ℤ), (k : ℤ)} : Set ℤ) 0 ω ≠ ⊤ := by
      rw [ae_iff, show {a : ℕ → ℤ |
          ¬ hittingAfter (fun j w ↦ w j) ({-(k : ℤ), (k : ℤ)} : Set ℤ) 0 a ≠ ⊤} =
          {ω : ℕ → ℤ | hittingAfter (fun j w ↦ w j)
            ({-(k : ℤ), (k : ℤ)} : Set ℤ) 0 ω ≠ ⊤}ᶜ from by ext; simp,
        prob_compl_eq_zero_iff hmeas]
      exact hpair
    filter_upwards [hae] with ω hω
    exact ne_top_of_le_ne_top hω
      (hittingAfter_apply_anti _ 0 ω (pair_subset_twoSidedBarrier k))
  · have hp0 : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp) p.2.1
    filter_upwards [ae_rawExitTime_le_of_zero hp0 hs] with ω hω
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hω

/-- Measure-one form of `ae_rawExitTime_ne_top`. -/
theorem markovChainLaw_rawExitTime_ne_top_eq_one (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    {s : ℤ} (hs : s.natAbs < k) :
    markovChainLaw (Measure.dirac s) (integerWalk p) {ω | rawExitTime k ω ≠ ⊤} = 1 := by
  have hmeas : MeasurableSet {ω : ℕ → ℤ | rawExitTime k ω ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top (measurableSet_twoSidedBarrier k) 0
  rw [← prob_compl_eq_zero_iff hmeas]
  convert ae_iff.mp (ae_rawExitTime_ne_top p hk hs)

/-- **Parity of `rawExitTime k`.** For `k ≥ 1`, almost every path from `0` exits at a finite time
`n ≥ k` satisfying `(ω n).natAbs = k` and `n % 2 = k % 2`. -/
theorem ae_rawExitTime_parity (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      ∃ n : ℕ, rawExitTime k ω = (n : WithTop ℕ) ∧ k ≤ n ∧ (ω n).natAbs = k ∧ n % 2 = k % 2 := by
  filter_upwards [ae_unit_steps_and_parity_zero p,
    ae_rawExitTime_ne_top p hk (by simp; omega)] with ω ⟨h0, hstep, hpar⟩ hne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  have hn' : rawExitTime k ω = (n : WithTop ℕ) := hn.symm
  have hge : k ≤ (ω n).natAbs := natAbs_at_rawExitTime_ge hn'
  have hbound : ∀ j : ℕ, (ω j).natAbs ≤ j := fun j ↦ by
    induction j with
    | zero => simp [h0]
    | succ j ih => rcases hstep j with h1 | h2 <;> omega
  have hnatAbs_eq : (ω n).natAbs = k := by
    cases n with
    | zero => simp [h0] at hge; omega
    | succ m =>
      have hm_lt : (ω m).natAbs < k := lt_of_lt_rawExitTime
        (hn' ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))
      rcases hstep m with h1 | h2 <;> omega
  exact ⟨n, hn', hnatAbs_eq ▸ hbound n, hnatAbs_eq, by rw [← hpar n, hnatAbs_eq]⟩

/-- For `k ≥ 1`, `parityCorrectedTime k ω ≥ 1` almost surely from `0`. -/
theorem ae_one_le_parityCorrectedTime (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      (1 : WithTop ℕ) ≤ parityCorrectedTime k ω := by
  filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, hkn, _, hpar⟩
  rw [parityCorrectedTime_of_rawExitTime_eq hn, show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ)
    from Nat.cast_one.symm]
  refine Nat.cast_le.mpr ?_
  by_cases he : Even k
  · rw [ite_eq_left he]
    obtain ⟨m, rfl⟩ := he
    have hm : 1 ≤ m := by omega
    have hmod : (m + m) % 2 = 0 := by omega
    have hn2 : 2 ≤ n := by omega
    omega
  · rw [ite_eq_right he]
    have hn1 : 1 ≤ n := by omega
    omega

/-- At horizon `0`, `paritySurv p k 0 = 1` for every `k ≥ 1`. -/
@[simp]
theorem paritySurv_zero (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    paritySurv p k 0 = 1 := by
  rw [paritySurv_def]
  have hset : {ω : ℕ → ℤ | ((0 : ℕ) : WithTop ℕ) < parityCorrectedTime k ω} =
      {ω : ℕ → ℤ | (1 : WithTop ℕ) ≤ parityCorrectedTime k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    induction parityCorrectedTime k ω using WithTop.recTopCoe with
    | top => simp
    | coe t => simp; omega
  have hmeas : MeasurableSet {ω : ℕ → ℤ | (1 : WithTop ℕ) ≤ parityCorrectedTime k ω} :=
    (measurableSet_Ici : MeasurableSet (Set.Ici (1 : WithTop ℕ))).preimage
      (measurable_parityCorrectedTime k)
  rw [hset, measureReal_def, (prob_compl_eq_zero_iff hmeas).mp (by
    convert ae_iff.mp (ae_one_le_parityCorrectedTime p hk))]
  simp

/-- Pathwise recovery of `rawExitTime k ω` from `parityCorrectedTime k ω` for `k ≥ 1`. -/
theorem ae_rawExitTime_eq_map_parityCorrectedTime (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      rawExitTime k ω =
        (parityCorrectedTime k ω).map (fun t ↦ if Even k then 2 * t else 2 * t - 1) := by
  filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, hkn, _, hpar⟩
  rw [hn, parityCorrectedTime_of_rawExitTime_eq hn, withTop_map_natCast]
  congr 1
  by_cases he : Even k
  · obtain ⟨m, rfl⟩ := he
    rw [ite_eq_left ⟨m, rfl⟩, ite_eq_left ⟨m, rfl⟩]
    omega
  · have hodd : k % 2 = 1 :=
      Nat.not_even_iff_odd.mp he |> fun ho ↦ by obtain ⟨m, rfl⟩ := ho; omega
    rw [ite_eq_right he, ite_eq_right he]
    omega

/-- In the degenerate case `k = 1`, `rawExitTime 1 ω = 1` almost surely from `0`. -/
theorem ae_rawExitTime_one_eq_one (p : unitInterval) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p), rawExitTime 1 ω = 1 := by
  filter_upwards [ae_unit_steps_integerWalk p 0] with ω ⟨h0, hstep⟩
  refine le_antisymm ?_ ?_
  · refine hittingAfter_le_of_mem (Nat.zero_le 1) ?_
    have hstep0 := hstep 0
    simp only [Nat.zero_add, h0] at hstep0
    rcases hstep0 with h1 | h1 <;> simp [h1]
  · change ((1 : ℕ) : WithTop ℕ) ≤ rawExitTime 1 ω
    by_contra hlt
    push Not at hlt
    have hlt' : rawExitTime 1 ω ≤ ((0 : ℕ) : WithTop ℕ) := by
      induction h : rawExitTime 1 ω using WithTop.recTopCoe with
      | top => simp [h] at hlt
      | coe m =>
        rw [h] at hlt
        exact WithTop.coe_le_coe.mpr (Nat.lt_one_iff.mp (WithTop.coe_lt_coe.mp hlt)).le
    obtain ⟨j, hj0, hj1⟩ := rawExitTime_le_iff.mp hlt'
    rw [Nat.le_zero.mp hj0, h0] at hj1
    omega

/-- In the degenerate case `k = 1`, `parityCorrectedTime 1 ω = 1` almost surely from `0`. -/
theorem ae_parityCorrectedTime_one_eq_one (p : unitInterval) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p), parityCorrectedTime 1 ω = 1 := by
  filter_upwards [ae_rawExitTime_one_eq_one p] with ω h1
  rw [parityCorrectedTime_of_rawExitTime_eq (k := 1) (n := 1) h1]
  simp

/-- In the degenerate case `k = 1`, `paritySurv p 1 n = if n = 0 then 1 else 0`. -/
theorem paritySurv_one (p : unitInterval) (n : ℕ) :
    paritySurv p 1 n = if n = 0 then 1 else 0 := by
  rw [paritySurv_def, measureReal_def]
  by_cases hn : n = 0
  · subst hn
    have heq : (markovChainLaw (Measure.dirac 0) (integerWalk p))
        {ω | ((0 : ℕ) : WithTop ℕ) < parityCorrectedTime 1 ω} =
        (markovChainLaw (Measure.dirac 0) (integerWalk p)) Set.univ := by
      refine measure_congr ?_
      filter_upwards [ae_parityCorrectedTime_one_eq_one p] with ω h1
      simp [h1]
    rw [heq, measure_univ, ite_eq_left rfl]
    simp
  · have heq : (markovChainLaw (Measure.dirac 0) (integerWalk p))
        {ω | (n : WithTop ℕ) < parityCorrectedTime 1 ω} = 0 := by
      rw [← measure_empty (μ := markovChainLaw (Measure.dirac 0) (integerWalk p))]
      refine measure_congr ?_
      have hle : (1 : WithTop ℕ) ≤ (n : WithTop ℕ) := by
        rw [← Nat.cast_one]
        exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hn)
      filter_upwards [ae_parityCorrectedTime_one_eq_one p] with ω h1
      simp only [Set.mem_empty_iff_false, h1]
      exact ⟨not_lt_of_ge hle, False.elim⟩
    rw [heq, ite_eq_right hn]
    simp

/-- Exact survival conversion for even `k ≥ 1`: `ℙ₀(N_k > H) = ℙ₀(T_k > H / 2)` for all `H : ℕ`. -/
theorem rawExitSurv_eq_paritySurv_of_even (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even k) (H : ℕ) :
    rawExitSurv p k 0 H = paritySurv p k (H / 2) := by
  rw [rawExitSurv_def, paritySurv_def, measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, _, _, hpar⟩
  rw [hn, parityCorrectedTime_of_rawExitTime_eq hn, ite_eq_left heven]
  simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
  obtain ⟨m, rfl⟩ := heven
  have hq : n = 2 * (n / 2) := by omega
  have hH : H = 2 * (H / 2) + H % 2 := (Nat.div_add_mod H 2).symm
  have hHmod : H % 2 < 2 := Nat.mod_lt H Nat.two_pos
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Exact survival conversion for odd `k ≥ 1`: `ℙ₀(N_k > H) = ℙ₀(T_k > (H + 1) / 2)` for all
`H : ℕ`. -/
theorem rawExitSurv_eq_paritySurv_of_odd (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (hodd : ¬ Even k) (H : ℕ) :
    rawExitSurv p k 0 H = paritySurv p k ((H + 1) / 2) := by
  rw [rawExitSurv_def, paritySurv_def, measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, hkn, _, hpar⟩
  rw [hn, parityCorrectedTime_of_rawExitTime_eq hn, ite_eq_right hodd]
  simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
  have hodd_k : k % 2 = 1 :=
    Nat.not_even_iff_odd.mp hodd |> fun ho ↦ by obtain ⟨m, rfl⟩ := ho; omega
  have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
  have hH : H + 1 = 2 * ((H + 1) / 2) + (H + 1) % 2 := (Nat.div_add_mod (H + 1) 2).symm
  have hHmod : (H + 1) % 2 < 2 := Nat.mod_lt (H + 1) Nat.two_pos
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Finiteness of the extended expected raw exit time `𝔼_s[N_k]` for all `p : unitInterval`,
`k ≥ 1`, and `s.natAbs < k`. -/
theorem lintegral_rawExitTime_lt_top (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s : ℤ}
    (hs : s.natAbs < k) :
    ∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
        ∂markovChainLaw (Measure.dirac s) (integerWalk p) < ⊤ := by
  by_cases hp : 0 < (p : ℝ)
  · have hle : ∀ ω : ℕ → ℤ,
        ENat.toENNReal (rawExitTime k ω) ≤
          ENat.toENNReal
            (hittingAfter (fun j w ↦ w j) ({-(k : ℤ), (k : ℤ)} : Set ℤ) 0 ω) := fun ω ↦
      ENat.toENNReal_mono (hittingAfter_apply_anti _ 0 ω (pair_subset_twoSidedBarrier k))
    have hmean := (integerWalk_meanSetHittingTime_pair_ne_top hp (a := -(k : ℤ))
      (b := (k : ℤ)) (x := s) (by omega) (by omega) (by omega)).lt_top
    rw [Kernel.meanSetHittingTime_def] at hmean
    exact (lintegral_mono hle).trans_lt hmean
  · have hp0 : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp) p.2.1
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) (integerWalk p),
        ENat.toENNReal (rawExitTime k ω) ≤ (((s + k).toNat : ℕ) : ℝ≥0∞) := by
      filter_upwards [ae_rawExitTime_le_of_zero hp0 hs] with ω hω
      exact (ENat.toENNReal_mono hω).trans_eq (toENNReal_natCast _)
    calc ∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
            ∂markovChainLaw (Measure.dirac s) (integerWalk p)
        ≤ ∫⁻ _, (((s + k).toNat : ℕ) : ℝ≥0∞)
            ∂markovChainLaw (Measure.dirac s) (integerWalk p) := lintegral_mono_ae hae
      _ = (((s + k).toNat : ℕ) : ℝ≥0∞) := by simp
      _ < ⊤ := ENNReal.natCast_lt_top _

private lemma summable_and_tsum_eq_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P < ⊤) :
    Summable (fun n : ℕ ↦ P.real {ω | (n : WithTop ℕ) < τ ω}) ∧
      ∑' n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω} =
        (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hlt_tsum : ∑' n : ℕ, P {ω | (n : WithTop ℕ) < τ ω} < ⊤ := by
    rwa [← lintegral_toENNReal_eq_tsum_measure_gt P hτ]
  let g : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (P.real {ω | (n : WithTop ℕ) < τ ω})
  have hg_coe : ∀ n : ℕ, (g n : ℝ≥0∞) = P {ω | (n : WithTop ℕ) < τ ω} := fun n ↦ by
    change ENNReal.ofReal (P.real {ω | (n : WithTop ℕ) < τ ω}) = _
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hg_sum : Summable g := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simp_rw [hg_coe]
    exact hlt_tsum.ne
  have hsumm : Summable (fun n : ℕ ↦ P.real {ω | (n : WithTop ℕ) < τ ω}) :=
    (NNReal.summable_coe.mpr hg_sum).congr fun n ↦ Real.coe_toNNReal _ measureReal_nonneg
  have hofReal : ENNReal.ofReal (∑' n : ℕ, P.real {ω | (n : WithTop ℕ) < τ ω}) =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm,
      lintegral_toENNReal_eq_tsum_measure_gt P hτ]
    refine tsum_congr fun n ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨hsumm, ?_⟩
  rw [← hofReal, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]

/-- Summability of the raw survival probabilities `n ↦ rawExitSurv p k s n`. -/
theorem summable_rawExitSurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s : ℤ}
    (hs : s.natAbs < k) :
    Summable (fun n : ℕ ↦ rawExitSurv p k s n) :=
  (summable_and_tsum_eq_of_lintegral_lt_top (markovChainLaw (Measure.dirac s) (integerWalk p))
    (measurable_rawExitTime k) (lintegral_rawExitTime_lt_top p hk hs)).1

/-- The series of raw survival probabilities equals the real expected exit time
`(∫⁻ ω, ENat.toENNReal (rawExitTime k ω) ∂ℙ_s).toReal`. -/
theorem tsum_rawExitSurv_eq_toReal_lintegral (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) {s : ℤ}
    (hs : s.natAbs < k) :
    ∑' n : ℕ, rawExitSurv p k s n =
      (∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
        ∂markovChainLaw (Measure.dirac s) (integerWalk p)).toReal :=
  (summable_and_tsum_eq_of_lintegral_lt_top (markovChainLaw (Measure.dirac s) (integerWalk p))
    (measurable_rawExitTime k) (lintegral_rawExitTime_lt_top p hk hs)).2

/-- Exact `lintegral` conversion for even `k ≥ 1`: `𝔼₀[N_k] = 2 * 𝔼₀[T_k]`. -/
theorem lintegral_rawExitTime_of_even (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    ∫⁻ ω, ENat.toENNReal (rawExitTime k ω) ∂markovChainLaw (Measure.dirac 0) (integerWalk p) =
      2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      ENat.toENNReal (rawExitTime k ω) =
        2 * ENat.toENNReal (parityCorrectedTime k ω) := by
    filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, _, _, hpar⟩
    rw [hn, parityCorrectedTime_of_rawExitTime_eq hn, ite_eq_left heven,
      toENNReal_natCast, toENNReal_natCast, ← Nat.cast_two, ← Nat.cast_mul]
    obtain ⟨m, rfl⟩ := heven
    exact congrArg Nat.cast (by omega)
  have hmeas : Measurable fun ω : ℕ → ℤ ↦ ENat.toENNReal (parityCorrectedTime k ω) :=
    (measurable_of_countable _).comp (measurable_parityCorrectedTime k)
  rw [lintegral_congr_ae hae, lintegral_const_mul (2 : ℝ≥0∞) hmeas]

/-- Exact `lintegral` conversion for odd `k ≥ 1`: `𝔼₀[N_k] + 1 = 2 * 𝔼₀[T_k]`. -/
theorem lintegral_rawExitTime_add_one_of_odd (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (hodd : ¬ Even k) :
    ∫⁻ ω, ENat.toENNReal (rawExitTime k ω) ∂markovChainLaw (Measure.dirac 0) (integerWalk p) + 1 =
      2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      ENat.toENNReal (rawExitTime k ω) + 1 =
        2 * ENat.toENNReal (parityCorrectedTime k ω) := by
    filter_upwards [ae_rawExitTime_parity p hk] with ω ⟨n, hn, _, _, hpar⟩
    rw [hn, parityCorrectedTime_of_rawExitTime_eq hn, ite_eq_right hodd,
      toENNReal_natCast, toENNReal_natCast, ← Nat.cast_one, ← Nat.cast_add,
      ← Nat.cast_two, ← Nat.cast_mul]
    have hodd_k : k % 2 = 1 :=
      Nat.not_even_iff_odd.mp hodd |> fun ho ↦ by obtain ⟨m, rfl⟩ := ho; omega
    exact congrArg Nat.cast (by omega)
  have hmeas : Measurable fun ω : ℕ → ℤ ↦ ENat.toENNReal (parityCorrectedTime k ω) :=
    (measurable_of_countable _).comp (measurable_parityCorrectedTime k)
  calc ∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p) + 1
      = ∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p) +
          ∫⁻ _, (1 : ℝ≥0∞) ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := by simp
    _ = ∫⁻ ω, (ENat.toENNReal (rawExitTime k ω) + 1)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p) :=
        (lintegral_add_right _ measurable_const).symm
    _ = ∫⁻ ω, 2 * ENat.toENNReal (parityCorrectedTime k ω)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := lintegral_congr_ae hae
    _ = 2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
          ∂markovChainLaw (Measure.dirac 0) (integerWalk p) :=
        lintegral_const_mul (2 : ℝ≥0∞) hmeas

/-- Exact `lintegral` conversion for odd `k ≥ 1`: `𝔼₀[N_k] = 2 * 𝔼₀[T_k] - 1`. -/
theorem lintegral_rawExitTime_of_odd (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (hodd : ¬ Even k) :
    ∫⁻ ω, ENat.toENNReal (rawExitTime k ω) ∂markovChainLaw (Measure.dirac 0) (integerWalk p) =
      2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p) - 1 := by
  rw [← lintegral_rawExitTime_add_one_of_odd p hk hodd,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-- Finiteness of the extended expected parity-corrected lifetime `𝔼₀[T_k]` for `k ≥ 1`. -/
theorem lintegral_parityCorrectedTime_lt_top (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p) < ⊤ := by
  have hle : ∀ ω : ℕ → ℤ,
      ENat.toENNReal (parityCorrectedTime k ω) ≤
        ENat.toENNReal (rawExitTime k ω) + 1 := fun ω ↦ by
    rw [parityCorrectedTime_def]
    induction rawExitTime k ω using WithTop.recTopCoe with
    | top => simp
    | coe n =>
      rw [ENat.some_eq_natCast, withTop_map_natCast, toENNReal_natCast, toENNReal_natCast,
        show (n : ℝ≥0∞) + 1 = ((n + 1 : ℕ) : ℝ≥0∞) from by push_cast; rfl]
      refine Nat.cast_le.mpr ?_
      split_ifs <;> omega
  have hraw := lintegral_rawExitTime_lt_top p hk (s := 0) (by simp; omega)
  have hadd : ∫⁻ ω, (ENat.toENNReal (rawExitTime k ω) + 1)
      ∂markovChainLaw (Measure.dirac 0) (integerWalk p) < ⊤ := by
    rw [lintegral_add_right _ measurable_const]
    simpa using ENNReal.add_lt_top.mpr ⟨hraw, ENNReal.one_lt_top⟩
  exact (lintegral_mono hle).trans_lt hadd

/-- Summability of the parity-corrected survival probabilities `n ↦ paritySurv p k n`. -/
theorem summable_paritySurv (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ paritySurv p k n) :=
  (summable_and_tsum_eq_of_lintegral_lt_top (markovChainLaw (Measure.dirac 0) (integerWalk p))
    (measurable_parityCorrectedTime k) (lintegral_parityCorrectedTime_lt_top p hk)).1

/-- The series of parity-corrected survival probabilities equals
`(∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω) ∂ℙ₀).toReal`. -/
theorem tsum_paritySurv_eq_toReal_lintegral (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, paritySurv p k n =
      (∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk p)).toReal :=
  (summable_and_tsum_eq_of_lintegral_lt_top (markovChainLaw (Measure.dirac 0) (integerWalk p))
    (measurable_parityCorrectedTime k) (lintegral_parityCorrectedTime_lt_top p hk)).2

/-- Exact expectation conversion for even `k ≥ 1`:
`∑' n, rawExitSurv p k 0 n = 2 * ∑' n, paritySurv p k n`. -/
theorem tsum_rawExitSurv_of_even (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    ∑' n : ℕ, rawExitSurv p k 0 n = 2 * ∑' n : ℕ, paritySurv p k n := by
  rw [tsum_rawExitSurv_eq_toReal_lintegral p hk (by simp; omega),
    tsum_paritySurv_eq_toReal_lintegral p hk,
    lintegral_rawExitTime_of_even p hk heven, ENNReal.toReal_mul]
  norm_num

/-- Exact expectation conversion for odd `k ≥ 1`:
`∑' n, rawExitSurv p k 0 n = 2 * ∑' n, paritySurv p k n - 1`. -/
theorem tsum_rawExitSurv_of_odd (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (hodd : ¬ Even k) :
    ∑' n : ℕ, rawExitSurv p k 0 n = 2 * ∑' n : ℕ, paritySurv p k n - 1 := by
  have hlt : 2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
      ∂markovChainLaw (Measure.dirac 0) (integerWalk p) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (lintegral_parityCorrectedTime_lt_top p hk).ne
  have h1_le : (1 : ℝ≥0∞) ≤ 2 * ∫⁻ ω, ENat.toENNReal (parityCorrectedTime k ω)
      ∂markovChainLaw (Measure.dirac 0) (integerWalk p) := by
    rw [← lintegral_rawExitTime_add_one_of_odd p hk hodd]
    exact le_add_self
  rw [tsum_rawExitSurv_eq_toReal_lintegral p hk (by simp; omega),
    tsum_paritySurv_eq_toReal_lintegral p hk,
    lintegral_rawExitTime_of_odd p hk hodd, ENNReal.toReal_sub_of_le h1_le hlt,
    ENNReal.toReal_mul]
  norm_num

end BarrierAndLifetimes

/-! ### 2. Signed transient matrix `P_sgn`, exact RUL formulas, and second moments -/

section SignedTransientMatrix

/-- Transient signed state space `{-k + 1, …, k - 1}` for the two-sided barrier at `±k`. -/
abbrev SignedState (k : ℕ) : Type := {s : ℤ // s.natAbs < k}

/-- Explicit `Fintype` instance on `SignedState k` via `Finset.Ioo (-(k : ℤ)) (k : ℤ)`. -/
scoped instance instFintypeSignedState (k : ℕ) : Fintype (SignedState k) :=
  Fintype.ofFinset (p := {s : ℤ | s.natAbs < k}) (Finset.Ioo (-(k : ℤ)) (k : ℤ)) fun s ↦ by
    simp only [Finset.mem_Ioo, Set.mem_ofPred_eq]
    omega

/-- Cardinality of `SignedState k` for `k ≥ 1`: `|{-k + 1, …, k - 1}| = 2 * k - 1`. -/
theorem card_signedState {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (SignedState k) = 2 * k - 1 := by
  have hcard : Fintype.card (SignedState k) = (Finset.Ioo (-(k : ℤ)) (k : ℤ)).card :=
    Fintype.card_ofFinset (p := {s : ℤ | s.natAbs < k}) _ _
  rw [hcard, Int.card_Ioo]
  omega

/-- `SignedState 0` is empty. -/
theorem isEmpty_signedState_zero : IsEmpty (SignedState 0) :=
  ⟨fun s ↦ by have h := s.2; omega⟩

/-- The signed transient transition matrix `P_sgn` on `SignedState k`, with entries
`P_sgn i j = p` if `j = i + 1`, `1 - p` if `j = i - 1`, and `0` otherwise. -/
def signedTransientMatrix (p : unitInterval) (k : ℕ) :
    Matrix (SignedState k) (SignedState k) ℝ :=
  fun i j ↦ if j.1 = i.1 + 1 then (p : ℝ) else if j.1 = i.1 - 1 then 1 - (p : ℝ) else 0

theorem signedTransientMatrix_def (p : unitInterval) (k : ℕ) :
    signedTransientMatrix p k =
      fun i j ↦ if j.1 = i.1 + 1 then (p : ℝ) else if j.1 = i.1 - 1 then 1 - (p : ℝ) else 0 := rfl

@[simp, grind =]
theorem signedTransientMatrix_apply (p : unitInterval) (k : ℕ) (i j : SignedState k) :
    signedTransientMatrix p k i j =
      if j.1 = i.1 + 1 then (p : ℝ) else if j.1 = i.1 - 1 then 1 - (p : ℝ) else 0 := rfl

/-- Every entry of `signedTransientMatrix p k` is nonnegative. -/
theorem signedTransientMatrix_nonneg (p : unitInterval) (k : ℕ) (i j : SignedState k) :
    0 ≤ signedTransientMatrix p k i j := by
  rw [signedTransientMatrix_apply]
  split_ifs
  · exact p.2.1
  · exact sub_nonneg.mpr p.2.2
  · exact le_rfl

/-- Exact row-sum formula for `signedTransientMatrix p k`:
`∑ j, (P_sgn) i j = 1 - (p * 1_{i = k - 1} + (1 - p) * 1_{i = -(k - 1)})`. -/
theorem rowSum_signedTransientMatrix (p : unitInterval) (k : ℕ) (i : SignedState k) :
    ∑ j : SignedState k, signedTransientMatrix p k i j =
      1 - ((if i.1 = (k : ℤ) - 1 then (p : ℝ) else 0) +
        (if i.1 = -((k : ℤ) - 1) then 1 - (p : ℝ) else 0)) := by
  have hi : i.1.natAbs < k := i.2
  have hr_sum : (∑ j : SignedState k, if j.1 = i.1 + 1 then (p : ℝ) else 0) =
      if i.1 = (k : ℤ) - 1 then 0 else (p : ℝ) := by
    by_cases htop : i.1 = (k : ℤ) - 1
    · rw [ite_eq_left htop]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have hj := j.2; omega)
    · rw [ite_eq_right htop]
      let j₀ : SignedState k := ⟨i.1 + 1, by omega⟩
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ ite_eq_right fun hval ↦ hj (Subtype.ext hval))
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), ite_eq_left rfl]
  have hl_sum : (∑ j : SignedState k, if j.1 = i.1 - 1 then 1 - (p : ℝ) else 0) =
      if i.1 = -((k : ℤ) - 1) then 0 else 1 - (p : ℝ) := by
    by_cases hbot : i.1 = -((k : ℤ) - 1)
    · rw [ite_eq_left hbot]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have hj := j.2; omega)
    · rw [ite_eq_right hbot]
      let j₀ : SignedState k := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ ite_eq_right fun hval ↦ hj (Subtype.ext hval))
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem), ite_eq_left rfl]
  have hsplit : ∀ j : SignedState k, signedTransientMatrix p k i j =
      (if j.1 = i.1 + 1 then (p : ℝ) else 0) +
        (if j.1 = i.1 - 1 then 1 - (p : ℝ) else 0) := fun j ↦ by
    rw [signedTransientMatrix_apply]
    by_cases h1 : j.1 = i.1 + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, hr_sum, hl_sum]
  split_ifs <;> ring

/-- `signedTransientMatrix p k` is row-substochastic for every `p : unitInterval` and `k : ℕ`. -/
theorem isRowSubstochastic_signedTransientMatrix (p : unitInterval) (k : ℕ) :
    (signedTransientMatrix p k).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨signedTransientMatrix_nonneg p k, fun i ↦ ?_⟩
  rw [rowSum_signedTransientMatrix]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  split_ifs <;> linarith

private lemma integerWalk_apply_singleton_toReal (p : unitInterval) (k : ℕ)
    (u t : SignedState k) :
    ((integerWalk p) u.1 {t.1}).toReal = signedTransientMatrix p k u t := by
  rw [signedTransientMatrix_apply]
  by_cases h1 : t.1 = u.1 + 1
  · rw [ite_eq_left h1, h1, integerWalk_apply_add_one, ENNReal.toReal_ofReal p.2.1]
  · rw [ite_eq_right h1]
    by_cases h2 : t.1 = u.1 - 1
    · rw [ite_eq_left h2, h2, integerWalk_apply_sub_one,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
    · rw [ite_eq_right h2, integerWalk_apply, bernoulliMeasure_apply_of_notMem_of_notMem p
        (measurableSet_singleton _) (by simp; omega) (by simp; omega)]
      simp

/-- **Exact matrix-power entry formula.** For every `n : ℕ` and `s, t : SignedState k`,
`((signedTransientMatrix p k) ^ n) s t` equals the probability under `ℙ_{s}` of surviving past
time `n` (`N_k > n`) and occupying state `t` at time `n`. -/
theorem pow_signedTransientMatrix_apply (p : unitInterval) (k : ℕ) (s t : SignedState k)
    (n : ℕ) :
    ((signedTransientMatrix p k) ^ n) s t =
      (markovChainLaw (Measure.dirac s.1) (integerWalk p)).real
        {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = t.1} := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero]
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s.1) (integerWalk p),
        ((0 : WithTop ℕ) < rawExitTime k ω ∧ ω 0 = t.1) ↔ s = t := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (integerWalk p) s.1] with ω h0
      have hpos : (0 : WithTop ℕ) < rawExitTime k ω := pos_rawExitTime_of_lt (h0 ▸ s.2)
      simp only [hpos, true_and, h0, Subtype.ext_iff]
    by_cases hst : s = t
    · subst hst
      rw [Matrix.one_apply_eq, measureReal_def]
      have heq : markovChainLaw (Measure.dirac s.1) (integerWalk p)
          {ω | ((0 : ℕ) : WithTop ℕ) < rawExitTime k ω ∧ ω 0 = s.1} =
          markovChainLaw (Measure.dirac s.1) (integerWalk p) Set.univ := by
        refine measure_congr ?_
        filter_upwards [hae] with ω hω
        simp [hω]
      rw [heq, measure_univ, ENNReal.toReal_one]
    · rw [Matrix.one_apply_ne hst, measureReal_def]
      have heq : markovChainLaw (Measure.dirac s.1) (integerWalk p)
          {ω | ((0 : ℕ) : WithTop ℕ) < rawExitTime k ω ∧ ω 0 = t.1} = 0 := by
        rw [← measure_empty (μ := markovChainLaw (Measure.dirac s.1) (integerWalk p))]
        refine measure_congr ?_
        filter_upwards [hae] with ω hω
        simp [hω, hst]
      rw [heq, ENNReal.toReal_zero]
  | succ n ih =>
    let P := markovChainLaw (Measure.dirac s.1) (integerWalk p)
    let B : SignedState k → Set (ℕ → ℤ) := fun u ↦
      {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = u.1}
    have hB_meas : ∀ u : SignedState k,
        MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℤ) n] (B u) := fun u ↦
      (measurableSet_piLE_lt_rawExitTime k n).inter
        (Filtration.adapted_piLE n (measurableSet_singleton u.1))
    have hE_eq : {ω : ℕ → ℤ | ((n + 1 : ℕ) : WithTop ℕ) < rawExitTime k ω ∧ ω (n + 1) = t.1} =
        ⋃ u : SignedState k, B u ∩ (fun ω : ℕ → ℤ ↦ ω (n + 1)) ⁻¹' {t.1} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hsucc, hnt⟩
        have hn : (n : WithTop ℕ) < rawExitTime k ω := (lt_rawExitTime_succ_iff.mp hsucc).1
        exact ⟨⟨ω n, lt_of_lt_rawExitTime hn⟩, ⟨hn, rfl⟩, hnt⟩
      · rintro ⟨u, ⟨hn, -⟩, hnt⟩
        exact ⟨lt_rawExitTime_succ_iff.mpr ⟨hn, hnt ▸ t.2⟩, hnt⟩
    have hdisj : Pairwise (Function.onFun Disjoint
        fun u : SignedState k ↦ B u ∩ (fun ω : ℕ → ℤ ↦ ω (n + 1)) ⁻¹' {t.1}) := by
      intro u v huv
      rw [Function.onFun, Set.disjoint_left]
      intro ω hu hv
      exact huv (Subtype.ext (hu.1.2.symm.trans hv.1.2))
    have hmeas_int : ∀ u : SignedState k,
        MeasurableSet (B u ∩ (fun ω : ℕ → ℤ ↦ ω (n + 1)) ⁻¹' {t.1}) := fun u ↦
      (Filtration.le _ n _ (hB_meas u)).inter
        ((measurable_pi_apply (n + 1)) (measurableSet_singleton t.1))
    have hstep_meas : ∀ u : SignedState k,
        P (B u ∩ (fun ω : ℕ → ℤ ↦ ω (n + 1)) ⁻¹' {t.1}) =
          P (B u) * (integerWalk p) u.1 {t.1} := fun u ↦ by
      rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s.1) (integerWalk p)
        n (hB_meas u) (measurableSet_singleton t.1)]
      have hcongr : Set.EqOn (fun ω : ℕ → ℤ ↦ (integerWalk p) (ω n) {t.1})
          (fun _ ↦ (integerWalk p) u.1 {t.1}) (B u) := fun ω hω ↦ by
        dsimp only; rw [hω.2]
      rw [setLIntegral_congr_fun (Filtration.le _ n _ (hB_meas u)) hcongr,
        setLIntegral_const (B u), mul_comm]
    rw [pow_succ, Matrix.mul_apply, measureReal_def, hE_eq,
      measure_iUnion (fun u v huv ↦ hdisj huv) hmeas_int, tsum_fintype,
      ENNReal.toReal_sum (fun u _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hstep_meas u, ENNReal.toReal_mul, integerWalk_apply_singleton_toReal p k u t, ih u]
    rfl

/-- **Row-sum form of eq. `eq:RUL` (left)**: `rawExitSurv p k s.1 n` equals the `s`-row sum of
`(signedTransientMatrix p k) ^ n`. -/
theorem rawExitSurv_eq_sum_pow (p : unitInterval) (k : ℕ) (s : SignedState k) (n : ℕ) :
    rawExitSurv p k s.1 n = ∑ t : SignedState k, ((signedTransientMatrix p k) ^ n) s t := by
  have hE : {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω} =
      ⋃ t : SignedState k, {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = t.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hn ↦ ⟨⟨ω n, lt_of_lt_rawExitTime hn⟩, hn, rfl⟩, fun ⟨_, hn, _⟩ ↦ hn⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun t : SignedState k ↦
      {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = t.1}) := by
    intro u v huv
    rw [Function.onFun, Set.disjoint_left]
    intro ω hu hv
    exact huv (Subtype.ext (hu.2.symm.trans hv.2))
  have hmeas : ∀ t : SignedState k,
      MeasurableSet {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = t.1} := fun t ↦
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (n : WithTop ℕ))).preimage
      (measurable_rawExitTime k)).inter
      ((measurable_pi_apply n) (measurableSet_singleton t.1))
  rw [rawExitSurv_def, measureReal_def, hE, measure_iUnion (fun u v huv ↦ hdisj huv) hmeas,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun t _ ↦ (pow_signedTransientMatrix_apply p k s t n).symm

/-- **Matrix-vector form of eq. `eq:RUL` (left)**:
`rawExitSurv p k s.1 n = ((signedTransientMatrix p k) ^ n *ᵥ (fun _ ↦ 1)) s`. -/
theorem rawExitSurv_eq_pow_mulVec_one (p : unitInterval) (k : ℕ) (s : SignedState k) (n : ℕ) :
    rawExitSurv p k s.1 n = ((signedTransientMatrix p k) ^ n *ᵥ (fun _ ↦ 1)) s := by
  rw [rawExitSurv_eq_sum_pow]
  simp [Matrix.mulVec, dotProduct]

private lemma pow_signedTransientMatrix_pos_right {p : unitInterval} (hp : 0 < (p : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ (d : ℕ) (i : SignedState k), i.1 + (d : ℤ) = (k : ℤ) - 1 →
      0 < ((signedTransientMatrix p k) ^ d) i ⟨(k : ℤ) - 1, by omega⟩
  | 0, i, hi => by
    have hij : i = ⟨(k : ℤ) - 1, by omega⟩ := Subtype.ext (by dsimp only; omega)
    rw [hij, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | d + 1, i, hi => by
    let i' : SignedState k := ⟨i.1 + 1, by have h := i.2; omega⟩
    have hi' : i'.1 + (d : ℤ) = (k : ℤ) - 1 := by simp [i']; omega
    have hih := pow_signedTransientMatrix_pos_right hp hk d i' hi'
    have hstep : signedTransientMatrix p k i i' = (p : ℝ) := by
      rw [signedTransientMatrix_apply, ite_eq_left rfl]
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (signedTransientMatrix_nonneg p k i m)
      ((isRowSubstochastic_signedTransientMatrix p k).pow d |>.nonneg m _))
      ⟨i', Finset.mem_univ i', mul_pos (hstep ▸ hp) hih⟩

private lemma pow_signedTransientMatrix_pos_left {p : unitInterval} (hq : 0 < 1 - (p : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ (d : ℕ) (i : SignedState k), i.1 - (d : ℤ) = -((k : ℤ) - 1) →
      0 < ((signedTransientMatrix p k) ^ d) i ⟨-((k : ℤ) - 1), by omega⟩
  | 0, i, hi => by
    have hij : i = ⟨-((k : ℤ) - 1), by omega⟩ := Subtype.ext (by dsimp only; omega)
    rw [hij, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | d + 1, i, hi => by
    let i' : SignedState k := ⟨i.1 - 1, by have h := i.2; omega⟩
    have hi' : i'.1 - (d : ℤ) = -((k : ℤ) - 1) := by simp [i']; omega
    have hih := pow_signedTransientMatrix_pos_left hq hk d i' hi'
    have hstep : signedTransientMatrix p k i i' = 1 - (p : ℝ) := by
      rw [signedTransientMatrix_apply, ite_eq_right (by simp [i']; omega), ite_eq_left rfl]
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (signedTransientMatrix_nonneg p k i m)
      ((isRowSubstochastic_signedTransientMatrix p k).pow d |>.nonneg m _))
      ⟨i', Finset.mem_univ i', mul_pos (hstep ▸ hq) hih⟩

private lemma rowSum_pow_succ_lt_one_of_pow_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsRowSubstochastic) {d : ℕ} {i j : ι}
    (hij : 0 < (Q ^ d) i j) (hj : ∑ t : ι, Q j t < 1) :
    ∑ t : ι, (Q ^ (d + 1)) i t < 1 := by
  have hQpow : (Q ^ d).IsRowSubstochastic := hQ.pow d
  have hcalc : ∑ t : ι, (Q ^ (d + 1)) i t = ∑ u : ι, (Q ^ d) i u * ∑ t : ι, Q u t := by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hlt : ∑ u : ι, (Q ^ d) i u * ∑ t : ι, Q u t < ∑ u : ι, (Q ^ d) i u * 1 :=
    Finset.sum_lt_sum
      (fun u _ ↦ mul_le_mul_of_nonneg_left (hQ.rowSum_le_one u) (hQpow.nonneg i u))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj hij⟩
  have hle : ∑ u : ι, (Q ^ d) i u * 1 ≤ 1 := by
    simpa only [mul_one] using hQpow.rowSum_le_one i
  rw [hcalc]
  exact hlt.trans_le hle

/-- **Subcriticality of `signedTransientMatrix p k`**:
`Matrix.perronRoot (signedTransientMatrix p k) < 1` for every `p : unitInterval` and `k : ℕ`. -/
theorem perronRoot_signedTransientMatrix_lt_one (p : unitInterval) (k : ℕ) :
    Matrix.perronRoot (signedTransientMatrix p k) < 1 := by
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    (isRowSubstochastic_signedTransientMatrix p k) fun i ↦ ?_
  have hk : 1 ≤ k := by have h := i.2; omega
  by_cases hp : 0 < (p : ℝ)
  · let j : SignedState k := ⟨(k : ℤ) - 1, by omega⟩
    let d : ℕ := ((k : ℤ) - 1 - i.1).toNat
    have hd : i.1 + (d : ℤ) = (k : ℤ) - 1 := by
      dsimp only [d]; have h := i.2; omega
    have hj : ∑ t : SignedState k, signedTransientMatrix p k j t < 1 := by
      rw [rowSum_signedTransientMatrix]
      have hq : 0 ≤ (if j.1 = -((k : ℤ) - 1) then 1 - (p : ℝ) else 0) := by
        split_ifs
        · exact sub_nonneg.mpr p.2.2
        · exact le_rfl
      rw [ite_eq_left rfl]
      linarith
    exact ⟨d + 1, Nat.succ_pos d, rowSum_pow_succ_lt_one_of_pow_pos
      (isRowSubstochastic_signedTransientMatrix p k)
      (pow_signedTransientMatrix_pos_right hp hk d i hd) hj⟩
  · have hp0 : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp) p.2.1
    have hq : 0 < 1 - (p : ℝ) := by linarith
    let j : SignedState k := ⟨-((k : ℤ) - 1), by omega⟩
    let d : ℕ := (i.1 + ((k : ℤ) - 1)).toNat
    have hd : i.1 - (d : ℤ) = -((k : ℤ) - 1) := by
      dsimp only [d]; have h := i.2; omega
    have hj : ∑ t : SignedState k, signedTransientMatrix p k j t < 1 := by
      rw [rowSum_signedTransientMatrix, hp0, ite_eq_left rfl]
      split_ifs <;> linarith
    exact ⟨d + 1, Nat.succ_pos d, rowSum_pow_succ_lt_one_of_pow_pos
      (isRowSubstochastic_signedTransientMatrix p k)
      (pow_signedTransientMatrix_pos_left hq hk d i hd) hj⟩

/-- `1 - signedTransientMatrix p k` is invertible for every `p : unitInterval` and `k : ℕ`. -/
theorem isUnit_one_sub_signedTransientMatrix (p : unitInterval) (k : ℕ) :
    IsUnit ((1 : Matrix (SignedState k) (SignedState k) ℝ) - signedTransientMatrix p k) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_signedTransientMatrix_lt_one p k)

/-- **Resolvent `HasSum` form of eq. `eq:RUL` (right)**:
`HasSum (fun n ↦ rawExitSurv p k s.1 n) (((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s)`. -/
theorem hasSum_rawExitSurv (p : unitInterval) (k : ℕ) (s : SignedState k) :
    HasSum (fun n : ℕ ↦ rawExitSurv p k s.1 n)
      (((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s) := by
  have hmat := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_signedTransientMatrix_lt_one p k)
  have hentry : ∀ t : SignedState k,
      HasSum (fun n : ℕ ↦ ((signedTransientMatrix p k) ^ n) s t)
        ((1 - signedTransientMatrix p k)⁻¹ s t) := fun t ↦
    Pi.hasSum.mp (Pi.hasSum.mp hmat s) t
  have hsum := hasSum_sum fun t (_ : t ∈ Finset.univ) ↦ hentry t
  simpa only [← rawExitSurv_eq_sum_pow p k s, Matrix.mulVec, dotProduct, mul_one] using hsum

/-- **Exact mean RUL formula (eq. `eq:RUL` right)**:
`∑' n, rawExitSurv p k s.1 n = ((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s`. -/
theorem tsum_rawExitSurv_eq_inv_mulVec_one (p : unitInterval) (k : ℕ) (s : SignedState k) :
    ∑' n : ℕ, rawExitSurv p k s.1 n =
      ((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s :=
  (hasSum_rawExitSurv p k s).tsum_eq

/-- Expected raw exit time `𝔼_s[N_k]` in `toReal` form equals
`((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s`. -/
theorem toReal_lintegral_rawExitTime_eq_inv_mulVec_one (p : unitInterval) (k : ℕ)
    (s : SignedState k) :
    (∫⁻ ω, ENat.toENNReal (rawExitTime k ω)
        ∂markovChainLaw (Measure.dirac s.1) (integerWalk p)).toReal =
      ((1 - signedTransientMatrix p k)⁻¹ *ᵥ (fun _ ↦ 1)) s := by
  have hk : 1 ≤ k := by have h := s.2; omega
  rw [← tsum_rawExitSurv_eq_toReal_lintegral p hk s.2,
    tsum_rawExitSurv_eq_inv_mulVec_one p k s]

end SignedTransientMatrix

/-! ### 3. General second-moment Neumann formula and discrete second-moment tail identity -/

section SecondMoment

private lemma one_sub_mul_sum_nat_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (N : ℕ) :
    ((1 : Matrix ι ι ℝ) - Q) * ∑ k ∈ Finset.range N, (k : ℝ) • Q ^ k =
      (∑ k ∈ Finset.range N, Q ^ (k + 1)) - (N : ℝ) • Q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, sub_mul, Matrix.one_mul,
      Matrix.mul_smul, ← pow_succ', Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul]
    abel

/-- **General matrix second-moment Neumann series**: for any finite nonnegative square matrix `Q`
with `Matrix.perronRoot Q < 1`, `∑' n, n • Q ^ n = Q * ((1 - Q)⁻¹ ^ 2)`. -/
theorem hasSum_nat_smul_pow_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ_nn : ∀ i j, 0 ≤ Q i j) (hρ : Matrix.perronRoot Q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) • Q ^ n) (Q * ((1 - Q)⁻¹ ^ 2)) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hQpow_nn : ∀ k i j, 0 ≤ (Q ^ k) i j := fun k ↦ Matrix.pow_apply_nonneg hQ_nn k
  have hsumm_geom : Summable (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hρ0.le])
  have hnorm_bound : ∀ (n : ℕ) (i j : ι),
      ‖((n : ℝ) • Q ^ n) i j‖ ≤ C * ((n : ℝ) * ρ ^ n) := by
    intro n i j
    have hnn : 0 ≤ ((n : ℝ) • Q ^ n) i j :=
      mul_nonneg (Nat.cast_nonneg n) (hQpow_nn n i j)
    rw [Real.norm_of_nonneg hnn, Matrix.smul_apply, smul_eq_mul]
    calc (n : ℝ) * (Q ^ n) i j ≤ (n : ℝ) * |(Q ^ n) i j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (C * ρ ^ n) := mul_le_mul_of_nonneg_left (hbound n i j) (Nat.cast_nonneg n)
      _ = C * ((n : ℝ) * ρ ^ n) := by ring
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) • Q ^ n) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hQpow_nn n i j))
        (fun n ↦ by simpa [Real.norm_eq_abs] using (le_abs_self _).trans (hnorm_bound n i j))
        (hsumm_geom.mul_left C)
  have hterm_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) • Q ^ N) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ squeeze_zero_norm
      (fun N ↦ hnorm_bound N i j)
      (by simpa [mul_zero] using hsumm_geom.tendsto_atTop_zero.const_mul C)
  set S : Matrix ι ι ℝ := ∑' n : ℕ, (n : ℝ) • Q ^ n
  have hl : Tendsto (fun N : ℕ ↦ (1 - Q) * ∑ k ∈ Finset.range N, (k : ℝ) • Q ^ k)
      atTop (𝓝 ((1 - Q) * S)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto S).comp hsumm.hasSum.tendsto_sum_nat
  have hQpow : HasSum (fun k : ℕ ↦ Q ^ (k + 1)) (Q * (1 - Q)⁻¹) := by
    have hpow := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
    refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
    have hrow := hasSum_sum fun l (_ : l ∈ Finset.univ) ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hpow l) j).mul_left (Q i l)
    simpa only [pow_succ', Matrix.mul_apply] using hrow
  have hr : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Q ^ (k + 1)) - (N : ℝ) • Q ^ N)
      atTop (𝓝 (Q * (1 - Q)⁻¹)) := by
    simpa [sub_zero] using hQpow.tendsto_sum_nat.sub hterm_tend
  have heq : (1 - Q) * S = Q * (1 - Q)⁻¹ :=
    tendsto_nhds_unique hl (by simpa only [one_sub_mul_sum_nat_smul_pow Q _] using hr)
  have hdet : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
  have hcomm : (1 - Q)⁻¹ * Q = Q * (1 - Q)⁻¹ := by
    calc (1 - Q)⁻¹ * Q
        = (1 - Q)⁻¹ * (Q * ((1 - Q) * (1 - Q)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (1 - Q)⁻¹ * (((1 - Q) * Q) * (1 - Q)⁻¹) := by
          have hq : Q * (1 - Q) = (1 - Q) * Q := by simp [mul_sub, sub_mul]
          rw [← Matrix.mul_assoc Q, hq]
      _ = ((1 - Q)⁻¹ * (1 - Q)) * (Q * (1 - Q)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q * (1 - Q)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hS : S = Q * ((1 - Q)⁻¹ ^ 2) := by
    calc S = ((1 - Q)⁻¹ * (1 - Q)) * S := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 - Q)⁻¹ * ((1 - Q) * S) := Matrix.mul_assoc _ _ _
      _ = (1 - Q)⁻¹ * (Q * (1 - Q)⁻¹) := by rw [heq]
      _ = ((1 - Q)⁻¹ * Q) * (1 - Q)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (Q * (1 - Q)⁻¹) * (1 - Q)⁻¹ := by rw [hcomm]
      _ = Q * ((1 - Q)⁻¹ ^ 2) := by rw [sq, Matrix.mul_assoc]
  exact hS ▸ hsumm.hasSum

/-- **Weighted second-moment matrix-vector series**: for any finite nonnegative square matrix `Q`
with `Matrix.perronRoot Q < 1` and row vector `α : ι → ℝ`,
`∑' n, (2 * n + 1) * ((α ᵥ* Q ^ n) ⬝ᵥ 1) = (α ᵥ* (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹)) ⬝ᵥ 1`. -/
theorem hasSum_two_mul_add_one_mul_vecMul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ_nn : ∀ i j, 0 ≤ Q i j) (hρ : Matrix.perronRoot Q < 1)
    (α : ι → ℝ) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * ((α ᵥ* Q ^ n) ⬝ᵥ 1))
      ((α ᵥ* (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹)) ⬝ᵥ 1) := by
  have h1 := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  have h2 := (hasSum_nat_smul_pow_of_perronRoot_lt_one hQ_nn hρ).const_smul (2 : ℝ)
  have hmat : HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) • Q ^ n)
      (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹) := by
    have hadd := h2.add h1
    have hfun : (fun n : ℕ ↦ (2 : ℝ) • ((n : ℝ) • Q ^ n) + Q ^ n) =
        fun n : ℕ ↦ (2 * (n : ℝ) + 1) • Q ^ n := by
      funext n; rw [smul_smul, add_smul, one_smul]
    have hrhs : (2 : ℝ) • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹ =
        2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹ := by
      rw [two_smul, two_smul]
    rwa [hfun, hrhs] at hadd
  have hentry : ∀ i j : ι,
      HasSum (fun n : ℕ ↦ α i * ((2 * (n : ℝ) + 1) • Q ^ n) i j)
        (α i * (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹) i j) := fun i j ↦
    (Pi.hasSum.mp (Pi.hasSum.mp hmat i) j).mul_left (α i)
  have hsum := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hentry i j
  have hcongr : (fun n : ℕ ↦ ∑ j : ι, ∑ i : ι, α i * ((2 * (n : ℝ) + 1) • Q ^ n) i j) =
      fun n : ℕ ↦ (2 * (n : ℝ) + 1) * ((α ᵥ* Q ^ n) ⬝ᵥ 1) := by
    funext n
    simp only [Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.vecMul, Pi.one_apply, mul_one,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : (∑ j : ι, ∑ i : ι, α i * (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹) i j) =
      (α ᵥ* (2 • (Q * ((1 - Q)⁻¹ ^ 2)) + (1 - Q)⁻¹)) ⬝ᵥ 1 := by
    simp [dotProduct, Matrix.vecMul]
  rwa [hcongr, hrhs] at hsum

private lemma sum_range_two_mul_add_one (m : ℕ) :
    ∑ n ∈ Finset.range m, (2 * n + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Discrete second-moment tail-sum identity**: for any measurable `WithTop ℕ`-valued lifetime
`τ` with `τ ω ≠ ⊤` a.e. under `P`,
`∑' n, ((2 * n + 1 : ℕ) : ℝ≥0∞) * P {ω | (n : WithTop ℕ) < τ ω} =`
`∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂P`. -/
theorem lintegral_toENNReal_sq_eq_tsum_measure_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞) * P {ω | (n : WithTop ℕ) < τ ω} =
      ∫⁻ ω, (ENat.toENNReal (τ ω)) ^ 2 ∂P := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    {ω' : Ω | (n : WithTop ℕ) < τ ω'}.indicator (fun _ ↦ ((2 * n + 1 : ℕ) : ℝ≥0∞)) ω
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    measurable_const.indicator
      ((measurableSet_Ioi : MeasurableSet (Set.Ioi (n : WithTop ℕ))).preimage hτ)
  have hpoint : ∀ᵐ ω ∂P, (ENat.toENNReal (τ ω)) ^ 2 = ∑' n : ℕ, f n ω := by
    filter_upwards [hfin] with ω hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have h : τ ω = WithTop.some m := hm.symm
    have htsum : ∑' n : ℕ, f n ω = ∑ n ∈ Finset.range m, f n ω := by
      refine tsum_eq_sum fun n hn ↦ ?_
      dsimp only [f]
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      rw [Set.mem_ofPred_eq, h, Nat.cast_withTop, WithTop.coe_lt_coe] at hmem
      exact Finset.mem_range.not.mp hn hmem
    have hsum : ∑ n ∈ Finset.range m, f n ω = ((m ^ 2 : ℕ) : ℝ≥0∞) := by
      calc ∑ n ∈ Finset.range m, f n ω
          = ∑ n ∈ Finset.range m, ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            dsimp only [f]
            refine Set.indicator_of_mem ?_ _
            rw [Set.mem_ofPred_eq, h, Nat.cast_withTop, WithTop.coe_lt_coe]
            exact Finset.mem_range.mp hn
        _ = ((m ^ 2 : ℕ) : ℝ≥0∞) := by rw [← Nat.cast_sum, sum_range_two_mul_add_one]
    rw [h, htsum, hsum, ENat.some_eq_natCast, toENNReal_natCast, Nat.cast_pow]
  have hint : ∀ n : ℕ,
      ∫⁻ ω, f n ω ∂P = ((2 * n + 1 : ℕ) : ℝ≥0∞) * P {ω | (n : WithTop ℕ) < τ ω} := fun n ↦
    lintegral_indicator_const
      ((measurableSet_Ioi : MeasurableSet (Set.Ioi (n : WithTop ℕ))).preimage hτ)
      ((2 * n + 1 : ℕ) : ℝ≥0∞)
  rw [lintegral_congr_ae hpoint, lintegral_tsum fun n ↦ (hf_meas n).aemeasurable]
  exact tsum_congr fun n ↦ (hint n).symm

/-- **Weighted second-moment series for `rawExitSurv p k s.1`**:
`HasSum (fun n ↦ (2 * n + 1) * rawExitSurv p k s.1 n)` to the matrix resolvent formula. -/
theorem hasSum_two_mul_add_one_mul_rawExitSurv (p : unitInterval) (k : ℕ) (s : SignedState k) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * rawExitSurv p k s.1 n)
      (((2 • (signedTransientMatrix p k * ((1 - signedTransientMatrix p k)⁻¹ ^ 2)) +
        (1 - signedTransientMatrix p k)⁻¹) *ᵥ (fun _ ↦ 1)) s) := by
  classical
  have h := hasSum_two_mul_add_one_mul_vecMul_pow
    (signedTransientMatrix_nonneg p k) (perronRoot_signedTransientMatrix_lt_one p k)
    (Pi.single s (1 : ℝ))
  have hvec : ∀ (M : Matrix (SignedState k) (SignedState k) ℝ),
      (Pi.single s (1 : ℝ) ᵥ* M) ⬝ᵥ 1 = (M *ᵥ (fun _ ↦ 1)) s := fun M ↦ by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hvec, ← rawExitSurv_eq_pow_mulVec_one p k s] at h
  exact h

/-- **Exact second moment of `rawExitTime k`** started at `s : SignedState k` via the signed
transient matrix resolvent. -/
theorem toReal_lintegral_rawExitTime_sq (p : unitInterval) (k : ℕ) (s : SignedState k) :
    (∫⁻ ω, (ENat.toENNReal (rawExitTime k ω)) ^ 2
        ∂markovChainLaw (Measure.dirac s.1) (integerWalk p)).toReal =
      (((2 • (signedTransientMatrix p k * ((1 - signedTransientMatrix p k)⁻¹ ^ 2)) +
        (1 - signedTransientMatrix p k)⁻¹) *ᵥ (fun _ ↦ 1)) s) := by
  have hk : 1 ≤ k := by have h := s.2; omega
  have hhas := hasSum_two_mul_add_one_mul_rawExitSurv p k s
  have hnonneg : ∀ n : ℕ, 0 ≤ (2 * (n : ℝ) + 1) * rawExitSurv p k s.1 n := fun n ↦
    mul_nonneg (by positivity) (rawExitSurv_nonneg p k s.1 n)
  have hofReal : ENNReal.ofReal (∑' n : ℕ, (2 * (n : ℝ) + 1) * rawExitSurv p k s.1 n) =
      ∫⁻ ω, (ENat.toENNReal (rawExitTime k ω)) ^ 2
        ∂markovChainLaw (Measure.dirac s.1) (integerWalk p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable,
      ← lintegral_toENNReal_sq_eq_tsum_measure_gt _ (measurable_rawExitTime k)
        (ae_rawExitTime_ne_top p hk s.2)]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_rawExitSurv_eq, ← ENNReal.ofReal_natCast (2 * n + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [← hofReal, ENNReal.toReal_ofReal (tsum_nonneg hnonneg), hhas.tsum_eq]

end SecondMoment

end Papers.arxiv_2609_13000
