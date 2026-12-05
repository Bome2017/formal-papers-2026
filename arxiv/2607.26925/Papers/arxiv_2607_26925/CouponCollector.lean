module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eros De Simone, Giuseppe Bifulco, Lorenza
   Di Mauro, Antonio Policicchio, Raoul Heese, "Sparse Quantum Voxel Encoding for
   Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices", arXiv:2607.26925,
   https://arxiv.org/abs/2607.26925. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_26925.Quantum

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupon Collector Readout Bounds, Stopping-Time Moments, and Reconstruction Recall

Formalization of the probabilistic decoding analysis from *Sparse Quantum Voxel Encoding for
Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices* (`arXiv:2607.26925`),
Section 3.2, Section 4.3,
and Appendix C.

## Main definitions

* `observedAtoms`, `IsCompleteReconstruction`, `reconstructionRecall`: finite-horizon `s`-shot
  atom recovery set `\mathcal{A}_{\mathrm{found}}`, complete reconstruction event, and recall
  `R = |\mathcal{A}_{\mathrm{found}}| / A` (`main.tex`, Eq. (13)
  `\label{eq:reconstruction_recall}`).
* `usefulMass`, `wastedProb`, `etaEstimator`: useful measurement probability `η = ∑_i p_i`,
  wasted-shot probability `1 - η`, and erasure-noise estimator `\hat{η}` (Appendix C.2 & C.4).
* `couponMeasure`, `collectTime`, `couponStoppingTime`: canonical infinite i.i.d. uniform product
  measure on `ℕ → Fin A` (`MeasureTheory.Measure.infinitePi`) and coupon-collector stopping time
  `S` (`main.tex`, Section 3.2 & Appendix C.1).

## Main results

* `single_atom_miss_prob`: exact probability `(1 - p_i)^s` of missing atom `i` after `s` shots.
* `noisy_incomplete_prob_le_sum_pow`, `noisy_incomplete_prob_le_sum_exp`,
  `noisy_incomplete_prob_le_card_mul_exp_min`: Appendix C.2 union and exponential tail bounds.
* `noisy_confidence_bound`, `erasure_confidence_bound`: sufficient shot bounds
  `S ≥ (ln A + ln(1/ε)) / p_min` and `S ≥ (A / η) (ln A + ln(1/ε))` for confidence `1 - ε`.
* `ideal_voxel_incomplete_prob_le_pow`, `ideal_voxel_incomplete_prob_le_exp`,
  `ideal_voxel_confidence_bound`: end-to-end ideal readout guarantees directly on
  `decodedVoxelMeasurementPMF` of `voxelQuantumState G M` (`main.tex`, Eq. (12)
  `\label{eq:shots_confidence}`).
* `expected_recall_eq`, `expected_recall_erasure`, `etaEstimator_expected_recall`:
  exact expected recall `𝔼[R_S] = 1 - (1 - η / A)^S`
  and its inversion for `η`.
* `couponStoppingTime_tail_eq_iid`, `couponStoppingTime_expectation`,
  `couponStoppingTime_variance`: exact stopping-time expectation `𝔼[S] = A H_A`
  (`main.tex`, Eq. (11) `\label{eq:coupon_expected}`) and variance
  `Var[S] = A² ∑_{i=1}^A 1/i² - A H_A` (Appendix C.1).
* `couponStoppingTime_expectation_eulerMascheroni`, `couponStoppingTime_expectation_isBigO`,
  `couponStoppingTime_variance_tendsto`: `O(A log A)` scaling, Euler–Mascheroni asymptotic
  `A(ln A + γ)`, and variance asymptotic `(π² / 6) A²`.
-/

public section

namespace Papers.arxiv_2607_26925

open Cslib.Probability.PMF MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped ENNReal Topology

/-! ### Finite-Horizon `s`-Shot Recovery and Reconstruction Recall -/

/-- Set `\mathcal{A}_{\mathrm{found}} ⊆ Fin A` of atoms observed at least once across `s`
measurement shots (`main.tex`, Section 4.3 `\label{eq:reconstruction_recall}`). -/
def observedAtoms {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) : Finset (Fin A) :=
  Finset.univ.filter fun i ↦ ∃ t : Fin s, shots t = embed i

/-- Membership characterization for `observedAtoms`. -/
theorem mem_observedAtoms_iff {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) (i : Fin A) :
    i ∈ observedAtoms embed shots ↔ ∃ t : Fin s, shots t = embed i := by
  simp [observedAtoms]

/-- Complete reconstruction event: all `A` atoms are observed at least once across `s` shots. -/
def IsCompleteReconstruction {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) : Prop :=
  observedAtoms embed shots = Finset.univ

/-- Characterization of `IsCompleteReconstruction`: every atom appears in at least one shot. -/
theorem isCompleteReconstruction_iff {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) :
    IsCompleteReconstruction embed shots ↔ ∀ i : Fin A, ∃ t : Fin s, shots t = embed i := by
  simp [IsCompleteReconstruction, Finset.ext_iff, mem_observedAtoms_iff]

/-- Reconstruction recall `R = |\mathcal{A}_{\mathrm{found}}| / A`
(`main.tex`, Section 4.3, Eq. (13) `\label{eq:reconstruction_recall}`). -/
noncomputable def reconstructionRecall {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) : ℝ :=
  ((observedAtoms embed shots).card : ℝ) / (A : ℝ)

/-- Reconstruction recall lies in `[0, 1]`. -/
theorem reconstructionRecall_mem_Icc {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) :
    0 ≤ reconstructionRecall embed shots ∧ reconstructionRecall embed shots ≤ 1 := by
  unfold reconstructionRecall
  constructor
  · positivity
  · by_cases hA : A = 0
    · subst hA; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))]
      exact_mod_cast (Finset.card_le_univ (observedAtoms embed shots)).trans_eq (Fintype.card_fin A)

/-- For a nonempty molecule (`0 < A`), recall equals `1` if and only if reconstruction is
complete (`main.tex`, Section 4.3). -/
theorem reconstructionRecall_eq_one_iff {Ω : Type*} [DecidableEq Ω] {A s : ℕ} (hA : 0 < A)
    (embed : Fin A ↪ Ω) (shots : Fin s → Ω) :
    reconstructionRecall embed shots = 1 ↔ IsCompleteReconstruction embed shots := by
  unfold reconstructionRecall IsCompleteReconstruction
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  rw [div_eq_one_iff_eq hA']
  constructor
  · intro hcard
    have hnat : (observedAtoms embed shots).card = A := by exact_mod_cast hcard
    exact Finset.eq_univ_of_card _ (by simpa using hnat)
  · intro huniv
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Total probability mass of useful (correct-atom) measurement outcomes: `η = ∑_{i=1}^A p_i`
(`main.tex`, Appendix C.2). -/
noncomputable def usefulMass {Ω : Type*} {A : ℕ} (embed : Fin A ↪ Ω) (μ : PMF Ω) : ℝ :=
  ∑ i : Fin A, (μ (embed i)).toReal

/-- Wasted-shot probability mass `1 - η` (`main.tex`, Appendix C.2). -/
noncomputable def wastedProb {Ω : Type*} {A : ℕ} (embed : Fin A ↪ Ω) (μ : PMF Ω) : ℝ :=
  1 - usefulMass embed μ

/-- Useful probability mass lies in `[0, 1]`. -/
theorem usefulMass_mem_Icc {Ω : Type*} {A : ℕ} (embed : Fin A ↪ Ω) (μ : PMF Ω) :
    0 ≤ usefulMass embed μ ∧ usefulMass embed μ ≤ 1 := by
  classical
  unfold usefulMass
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · have hsum_le : ∑ i : Fin A, μ (embed i) ≤ 1 := by
      have hsub : ∑ i : Fin A, μ (embed i) =
          ∑ x ∈ Finset.univ.image embed, μ x := by
        rw [Finset.sum_image (fun a _ b _ h ↦ embed.injective h)]
      rw [hsub, ← μ.tsum_coe]
      exact sum_le_tsum _
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin A)), μ (embed i) ≠ ⊤ :=
      fun i _ ↦ μ.apply_ne_top (embed i)
    rw [← ENNReal.toReal_sum hne]
    exact (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr hne) ENNReal.one_ne_top).mpr hsum_le

/-- Probability of drawing a wasted outcome equals `1 - η` (`main.tex`, Appendix C.2). -/
theorem toOuterMeasure_wasted_eq {Ω : Type*} {A : ℕ} (embed : Fin A ↪ Ω) (μ : PMF Ω) :
    (μ.toOuterMeasure {x : Ω | ∀ i : Fin A, x ≠ embed i}).toReal = wastedProb embed μ := by
  classical
  have hcompl : ({x : Ω | ∀ i : Fin A, x ≠ embed i} : Set Ω)ᶜ =
      ↑(Finset.univ.image embed : Finset Ω) := by
    ext x
    simp [Set.mem_compl_iff, eq_comm]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {x : Ω | ∀ i : Fin A, x ≠ embed i}
  rw [hcompl] at hadd
  have him : μ.toOuterMeasure (↑(Finset.univ.image embed : Finset Ω)) =
      ∑ i : Fin A, μ (embed i) := by
    rw [PMF.toOuterMeasure_apply_finset, Finset.sum_image (fun a _ b _ h ↦ embed.injective h)]
  rw [him, ENNReal.toReal_sum (fun i _ ↦ μ.apply_ne_top _)] at hadd
  unfold wastedProb usefulMass
  linarith

/-! ### Exact Single-Atom Miss Probability and Noisy Coupon Collector Bounds -/

/-- Exact probability that a fixed target outcome `c : Ω` never occurs in `s` i.i.d. draws from
`μ`: `Pr[∀ t < s, ω_t ≠ c] = (1 - μ c)^s` (in `ℝ≥0∞`). -/
theorem iid_miss_single_ennreal {Ω : Type*} (μ : PMF Ω) (c : Ω) :
    ∀ s : ℕ, (iid μ s).toOuterMeasure {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ c} =
      (1 - μ c) ^ s := by
  classical
  intro s
  induction s with
  | zero =>
    have huniv : ({shots : Fin 0 → Ω | ∀ t : Fin 0, shots t ≠ c} : Set (Fin 0 → Ω)) = Set.univ := by
      ext shots
      simp
    rw [huniv, pow_zero, PMF.toOuterMeasure_apply]
    simp
  | succ k ih =>
    have hiid : iid μ (k + 1) =
        μ.bind fun first ↦ (iid μ k).map (Fin.cons first) := rfl
    rw [hiid, PMF.toOuterMeasure_bind_apply]
    have hstep : ∀ first : Ω,
        ((iid μ k).map (Fin.cons first)).toOuterMeasure
          {shots : Fin (k + 1) → Ω | ∀ t : Fin (k + 1), shots t ≠ c} =
          if first = c then 0 else (1 - μ c) ^ k := by
      intro first
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hf : first = c
      · have hemp : Fin.cons first ⁻¹'
            {shots : Fin (k + 1) → Ω | ∀ t : Fin (k + 1), shots t ≠ c} = ∅ := by
          ext tail
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_not]
          exact ⟨0, by simp [hf]⟩
        rw [hemp]
        simp [hf]
      · have hpre : Fin.cons first ⁻¹'
            {shots : Fin (k + 1) → Ω | ∀ t : Fin (k + 1), shots t ≠ c} =
            {tail : Fin k → Ω | ∀ t : Fin k, tail t ≠ c} := by
          ext tail
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          constructor
          · intro h t
            exact h t.succ
          · intro h t
            refine Fin.cases ?_ ?_ t
            · simpa using hf
            · intro i; exact h i
        rw [hpre, ih]
        simp [hf]
    simp_rw [hstep]
    have hfactor : (∑' first : Ω, μ first * if first = c then 0 else (1 - μ c) ^ k) =
        (∑' first : Ω, if first = c then 0 else μ first) * (1 - μ c) ^ k := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun first ↦ ?_
      split_ifs <;> simp
    rw [hfactor]
    have hcompl : (∑' first : Ω, if first = c then 0 else μ first) = 1 - μ c := by
      have h1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ ({c} : Set Ω)
      have hsing : μ.toOuterMeasure {c} = μ c := PMF.toOuterMeasure_apply_singleton μ c
      have hc : μ.toOuterMeasure ({c} : Set Ω)ᶜ =
          ∑' first : Ω, if first = c then 0 else μ first := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun first ↦ ?_
        by_cases h : first = c <;> simp [h]
      rw [hsing, hc, add_comm] at h1
      exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top h1
    rw [hcompl, pow_succ']

/-- Exact real probability that atom `i` is never observed across `s` i.i.d. draws from `μ`:
`Pr[atom i missed in s shots] = (1 - p_i)^s` (`main.tex`, Appendix C.1 & C.2). -/
theorem single_atom_miss_prob {Ω : Type*} {A : ℕ} (embed : Fin A ↪ Ω) (μ : PMF Ω)
    (s : ℕ) (i : Fin A) :
    ((iid μ s).toOuterMeasure {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i}).toReal =
      (1 - (μ (embed i)).toReal) ^ s := by
  rw [iid_miss_single_ennreal, ENNReal.toReal_pow]
  have hle : μ (embed i) ≤ 1 := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    exact Cslib.Probability.PMF.toOuterMeasure_le_one μ {embed i}
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Noisy coupon-collector union bound (`main.tex`, Appendix C.2, Eq. at line 470):
`Pr[incomplete after s shots] ≤ ∑_{i=1}^A (1 - p_i)^s`. -/
theorem noisy_incomplete_prob_le_sum_pow {Ω : Type*} [DecidableEq Ω] {A : ℕ}
    (embed : Fin A ↪ Ω) (μ : PMF Ω) (s : ℕ) :
    ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤
      ∑ i : Fin A, (1 - (μ (embed i)).toReal) ^ s := by
  have hunion : {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots} =
      ⋃ i : Fin A, {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i} := by
    ext shots
    simp [isCompleteReconstruction_iff]
  rw [hunion]
  have hle_enn : (iid μ s).toOuterMeasure
        (⋃ i : Fin A, {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i}) ≤
      ∑ i : Fin A, (iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i} := by
    have hbi : (⋃ i : Fin A, {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i}) =
        ⋃ i ∈ (Finset.univ : Finset (Fin A)),
          {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i} := by simp
    rw [hbi]
    exact MeasureTheory.measure_biUnion_finset_le _ _
  have hne_top : ∀ i ∈ (Finset.univ : Finset (Fin A)),
      (iid μ s).toOuterMeasure {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i} ≠ ⊤ :=
    fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hle_real :=
    (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (ENNReal.sum_ne_top.mpr hne_top)).mpr hle_enn
  rw [ENNReal.toReal_sum hne_top] at hle_real
  simpa only [single_atom_miss_prob] using hle_real

/-- Noisy coupon-collector exponential bound (`main.tex`, Appendix C.2, Eq. at line 470):
`Pr[incomplete after s shots] ≤ ∑_{i=1}^A exp(-s p_i)`. -/
theorem noisy_incomplete_prob_le_sum_exp {Ω : Type*} [DecidableEq Ω] {A : ℕ}
    (embed : Fin A ↪ Ω) (μ : PMF Ω) (s : ℕ) :
    ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤
      ∑ i : Fin A, Real.exp (-(s : ℝ) * (μ (embed i)).toReal) := by
  refine (noisy_incomplete_prob_le_sum_pow embed μ s).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpi_le : (μ (embed i)).toReal ≤ 1 := by
    have h1 : μ (embed i) ≤ 1 := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact Cslib.Probability.PMF.toOuterMeasure_le_one μ {embed i}
    exact (ENNReal.toReal_le_toReal (μ.apply_ne_top _) ENNReal.one_ne_top).mpr h1
  have h0 : 0 ≤ 1 - (μ (embed i)).toReal := by linarith
  have hexp : 1 - (μ (embed i)).toReal ≤ Real.exp (-(μ (embed i)).toReal) := by
    have h := Real.add_one_le_exp (-(μ (embed i)).toReal)
    linarith
  calc
    (1 - (μ (embed i)).toReal) ^ s
      ≤ (Real.exp (-(μ (embed i)).toReal)) ^ s := pow_le_pow_left₀ h0 hexp s
    _ = Real.exp ((s : ℝ) * -(μ (embed i)).toReal) := (Real.exp_nat_mul _ s).symm
    _ = Real.exp (-(s : ℝ) * (μ (embed i)).toReal) := by ring_nf

/-- Minimum-probability exponential tail bound (`main.tex`, Appendix C.2, Eq. at line 470):
if `p_min ≤ p_i` for every atom `i`, then `Pr[incomplete after s shots] ≤ A exp(-s p_min)`. -/
theorem noisy_incomplete_prob_le_card_mul_exp_min {Ω : Type*} [DecidableEq Ω] {A : ℕ}
    (embed : Fin A ↪ Ω) (μ : PMF Ω) (s : ℕ) {pMin : ℝ}
    (hpMin : ∀ i : Fin A, pMin ≤ (μ (embed i)).toReal) :
    ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤
      (A : ℝ) * Real.exp (-(s : ℝ) * pMin) := by
  refine (noisy_incomplete_prob_le_sum_exp embed μ s).trans ?_
  calc
    ∑ i : Fin A, Real.exp (-(s : ℝ) * (μ (embed i)).toReal)
      ≤ ∑ _i : Fin A, Real.exp (-(s : ℝ) * pMin) := by
        refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
        have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith [hpMin i]
    _ = (A : ℝ) * Real.exp (-(s : ℝ) * pMin) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- General noisy coupon-collector sufficient shot bound (`main.tex`, Appendix C.2, Eq. at
line 479): assuming `0 < p_min ≤ p_i` for all `i`, choosing
`s ≥ (ln A + ln(1 / ε)) / p_min` guarantees failure probability at most `ε` and complete
reconstruction with confidence at least `1 - ε`. -/
theorem noisy_confidence_bound {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (hA : 0 < A) (embed : Fin A ↪ Ω) (μ : PMF Ω) {pMin ε : ℝ}
    (hpMin : ∀ i : Fin A, pMin ≤ (μ (embed i)).toReal) (hpPos : 0 < pMin) (hε : 0 < ε)
    (hs : (Real.log A + Real.log (1 / ε)) / pMin ≤ (s : ℝ)) :
    ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤ ε ∧
    1 - ε ≤ ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | IsCompleteReconstruction embed shots}).toReal := by
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hmul : Real.log A + Real.log (1 / ε) ≤ (s : ℝ) * pMin := by
    have h := (div_le_iff₀ hpPos).mp hs
    linarith
  have hexp_bound : (A : ℝ) * Real.exp (-(s : ℝ) * pMin) ≤ ε := by
    have h1 : -(s : ℝ) * pMin ≤ -(Real.log A + Real.log (1 / ε)) := by linarith
    have h2 : Real.exp (-(s : ℝ) * pMin) ≤ Real.exp (-(Real.log A + Real.log (1 / ε))) :=
      Real.exp_le_exp.mpr h1
    have h3 : Real.exp (-(Real.log A + Real.log (1 / ε))) = (A : ℝ)⁻¹ * ε := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hApos,
        Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
    calc
      (A : ℝ) * Real.exp (-(s : ℝ) * pMin)
        ≤ (A : ℝ) * ((A : ℝ)⁻¹ * ε) := by
          rw [← h3]
          exact mul_le_mul_of_nonneg_left h2 hApos.le
      _ = ε := by rw [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul]
  have hfail : ((iid μ s).toOuterMeasure
      {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤ ε :=
    (noisy_incomplete_prob_le_card_mul_exp_min embed μ s hpMin).trans hexp_bound
  have hcomp : 1 - ε ≤ ((iid μ s).toOuterMeasure
      {shots : Fin s → Ω | IsCompleteReconstruction embed shots}).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (iid μ s)
      {shots : Fin s → Ω | IsCompleteReconstruction embed shots}
    have hceq : ({shots : Fin s → Ω | IsCompleteReconstruction embed shots} : Set _)ᶜ =
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots} := rfl
    rw [hceq] at hadd
    linarith
  exact ⟨hfail, hcomp⟩

/-- Erasure-noise specialization (`main.tex`, Appendix C.2, Eq. at line 486): when useful draws
are uniformly distributed with total useful mass `η > 0` (`p_i = η / A`), choosing
`s ≥ (A / η) (ln A + ln(1 / ε))` guarantees complete reconstruction with confidence `≥ 1 - ε`. -/
theorem erasure_confidence_bound {Ω : Type*} [DecidableEq Ω] {A s : ℕ}
    (hA : 0 < A) (embed : Fin A ↪ Ω) (μ : PMF Ω) {η ε : ℝ}
    (hη : 0 < η) (hunif : ∀ i : Fin A, (μ (embed i)).toReal = η / (A : ℝ)) (hε : 0 < ε)
    (hs : ((A : ℝ) / η) * (Real.log A + Real.log (1 / ε)) ≤ (s : ℝ)) :
    ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | ¬ IsCompleteReconstruction embed shots}).toReal ≤ ε ∧
    1 - ε ≤ ((iid μ s).toOuterMeasure
        {shots : Fin s → Ω | IsCompleteReconstruction embed shots}).toReal := by
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hpPos : 0 < η / (A : ℝ) := div_pos hη hApos
  have hs' : (Real.log A + Real.log (1 / ε)) / (η / (A : ℝ)) ≤ (s : ℝ) := by
    have heq : (Real.log A + Real.log (1 / ε)) / (η / (A : ℝ)) =
        ((A : ℝ) / η) * (Real.log A + Real.log (1 / ε)) := by
      field_simp
    rwa [heq]
  exact noisy_confidence_bound hA embed μ (fun i ↦ (hunif i).ge) hpPos hε hs'

/-! ### End-to-End Quantum Voxelization Ideal Confidence Bounds -/

/-- Canonical embedding of the `A` atoms of a collision-free molecule `M` into computational
basis indices `Fin (2 ^ qubitCount G.res T)`. -/
noncomputable def VoxelGrid.atomBasisEmbedding (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hcf : G.CollisionFree M) : Fin A ↪ Fin (2 ^ qubitCount G.res T) :=
  ⟨fun a ↦ configToBasisIndex G.res T (G.atomIndex (M a)),
    (configToBasisIndex_injective G.res T).comp (G.atomIndex_injective_of_collisionFree hcf)⟩

/-- Evaluation of `VoxelGrid.atomBasisEmbedding` at atom `a`. -/
@[simp]
theorem VoxelGrid.atomBasisEmbedding_apply (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hcf : G.CollisionFree M) (a : Fin A) :
    G.atomBasisEmbedding M hcf a = configToBasisIndex G.res T (G.atomIndex (M a)) := by
  rfl

/-- End-to-end ideal quantum voxelization tail bound (`main.tex`, Appendix C.1, Eq. at line 454):
measuring `|ψ_{M^*}⟩` repeatedly `s` times in the computational basis leaves at least one atom
unobserved with probability at most `A (1 - 1 / A)^s`. -/
theorem ideal_voxel_incomplete_prob_le_pow (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) (s : ℕ) :
    ((iid (decodedVoxelMeasurementPMF G M hA hcf) s).toOuterMeasure
        {shots | ¬ IsCompleteReconstruction (G.atomBasisEmbedding M hcf) shots}).toReal ≤
      (A : ℝ) * (1 - 1 / (A : ℝ)) ^ s := by
  have h := noisy_incomplete_prob_le_sum_pow (G.atomBasisEmbedding M hcf)
    (decodedVoxelMeasurementPMF G M hA hcf) s
  have hterm : ∀ i : Fin A,
      (1 - (decodedVoxelMeasurementPMF G M hA hcf (G.atomBasisEmbedding M hcf i)).toReal) ^ s =
        (1 - 1 / (A : ℝ)) ^ s := by
    intro i
    change (1 - (decodedVoxelMeasurementPMF G M hA hcf
        (configToBasisIndex G.res T (G.atomIndex (M i)))).toReal) ^ s = _
    rw [decodedVoxelMeasurementPMF_apply_atom G M hA hcf i, one_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- End-to-end ideal quantum voxelization exponential tail bound (`main.tex`, Appendix C.1,
Eq. at line 458): `Pr[incomplete after s shots] ≤ A exp(-s / A)`. -/
theorem ideal_voxel_incomplete_prob_le_exp (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) (s : ℕ) :
    ((iid (decodedVoxelMeasurementPMF G M hA hcf) s).toOuterMeasure
        {shots | ¬ IsCompleteReconstruction (G.atomBasisEmbedding M hcf) shots}).toReal ≤
      (A : ℝ) * Real.exp (-(s : ℝ) / (A : ℝ)) := by
  have h := noisy_incomplete_prob_le_card_mul_exp_min (G.atomBasisEmbedding M hcf)
    (decodedVoxelMeasurementPMF G M hA hcf) s (pMin := (A : ℝ)⁻¹) (fun i ↦ by
      change (A : ℝ)⁻¹ ≤ (decodedVoxelMeasurementPMF G M hA hcf
        (configToBasisIndex G.res T (G.atomIndex (M i)))).toReal
      rw [decodedVoxelMeasurementPMF_apply_atom G M hA hcf i])
  have hexp : -(s : ℝ) * (A : ℝ)⁻¹ = -(s : ℝ) / (A : ℝ) := by ring
  rwa [hexp] at h

/-- End-to-end ideal quantum voxelization confidence theorem (`main.tex`, Section 1 & Section 3.2,
Eq. (12) `\label{eq:shots_confidence}`): for any collision-free `A`-atom molecule `M` encoded as
`|ψ_{M^*}⟩`, taking `s ≥ A (ln A + ln(1 / ε))` computational-basis measurement shots achieves
complete molecular reconstruction with probability at least `1 - ε`. -/
theorem ideal_voxel_confidence_bound (G : VoxelGrid) {A T s : ℕ} (M : Molecule A T)
    (hA : 0 < A) (hcf : G.CollisionFree M) {ε : ℝ} (hε : 0 < ε)
    (hs : (A : ℝ) * (Real.log A + Real.log (1 / ε)) ≤ (s : ℝ)) :
    ((iid (decodedVoxelMeasurementPMF G M hA hcf) s).toOuterMeasure
        {shots | ¬ IsCompleteReconstruction (G.atomBasisEmbedding M hcf) shots}).toReal ≤ ε ∧
    1 - ε ≤ ((iid (decodedVoxelMeasurementPMF G M hA hcf) s).toOuterMeasure
        {shots | IsCompleteReconstruction (G.atomBasisEmbedding M hcf) shots}).toReal := by
  have hunif : ∀ i : Fin A,
      (decodedVoxelMeasurementPMF G M hA hcf (G.atomBasisEmbedding M hcf i)).toReal =
        1 / (A : ℝ) := by
    intro i
    change (decodedVoxelMeasurementPMF G M hA hcf
      (configToBasisIndex G.res T (G.atomIndex (M i)))).toReal = 1 / (A : ℝ)
    rw [decodedVoxelMeasurementPMF_apply_atom G M hA hcf i, one_div]
  have hs' : ((A : ℝ) / 1) * (Real.log A + Real.log (1 / ε)) ≤ (s : ℝ) := by
    simpa using hs
  exact erasure_confidence_bound hA (G.atomBasisEmbedding M hcf)
    (decodedVoxelMeasurementPMF G M hA hcf) one_pos hunif hε hs'

/-! ### Expected Reconstruction Recall and Erasure-Noise Estimator -/

/-- Exact expected reconstruction recall after `s` noisy i.i.d. shots:
`𝔼[R_s] = (1 / A) ∑_{i=1}^A (1 - (1 - p_i)^s)` (`main.tex`, Appendix C.4). -/
theorem expected_recall_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A s : ℕ}
    (embed : Fin A ↪ Ω) (μ : PMF Ω) :
    ∑ shots : Fin s → Ω,
        ((iid μ s) shots).toReal * reconstructionRecall embed shots =
      (A : ℝ)⁻¹ * ∑ i : Fin A, (1 - (1 - (μ (embed i)).toReal) ^ s) := by
  have hrec : ∀ shots : Fin s → Ω,
      reconstructionRecall embed shots =
        (A : ℝ)⁻¹ * ∑ i : Fin A, if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0 := by
    intro shots
    unfold reconstructionRecall observedAtoms
    rw [div_eq_inv_mul, Finset.sum_boole]
  simp_rw [hrec]
  have hswap : (∑ shots : Fin s → Ω, ((iid μ s) shots).toReal *
        ((A : ℝ)⁻¹ * ∑ i : Fin A, if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0)) =
      (A : ℝ)⁻¹ * ∑ i : Fin A, ∑ shots : Fin s → Ω,
        ((iid μ s) shots).toReal * (if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0) := by
    calc
      (∑ shots : Fin s → Ω, ((iid μ s) shots).toReal *
          ((A : ℝ)⁻¹ * ∑ i : Fin A, if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0))
        = (A : ℝ)⁻¹ * ∑ shots : Fin s → Ω, ∑ i : Fin A,
            ((iid μ s) shots).toReal * (if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun shots _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (A : ℝ)⁻¹ * ∑ i : Fin A, ∑ shots : Fin s → Ω,
            ((iid μ s) shots).toReal * (if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (∑ shots : Fin s → Ω,
        ((iid μ s) shots).toReal * (if ∃ t : Fin s, shots t = embed i then (1 : ℝ) else 0)) =
      ((iid μ s).toOuterMeasure {shots : Fin s → Ω | ∃ t : Fin s, shots t = embed i}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  rw [hev]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (iid μ s)
    {shots : Fin s → Ω | ∃ t : Fin s, shots t = embed i}
  have hcompl : ({shots : Fin s → Ω | ∃ t : Fin s, shots t = embed i} : Set _)ᶜ =
      {shots : Fin s → Ω | ∀ t : Fin s, shots t ≠ embed i} := by
    ext shots
    simp
  rw [hcompl, single_atom_miss_prob] at hadd
  linarith

/-- Expected reconstruction recall under uniform erasure noise (`p_i = η / A`)
(`main.tex`, Appendix C.4, Eq. (24) `\label{eq:reconstruction_recall_expected}`):
`𝔼[R_s] = 1 - (1 - η / A)^s`. -/
theorem expected_recall_erasure {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {A s : ℕ}
    (hA : 0 < A) (embed : Fin A ↪ Ω) (μ : PMF Ω) {η : ℝ}
    (hunif : ∀ i : Fin A, (μ (embed i)).toReal = η / (A : ℝ)) :
    ∑ shots : Fin s → Ω,
        ((iid μ s) shots).toReal * reconstructionRecall embed shots =
      1 - (1 - η / (A : ℝ)) ^ s := by
  rw [expected_recall_eq]
  simp_rw [hunif]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.ne'), one_mul]

/-- Erasure-noise useful-mass estimator from observed mean recall `\bar{R}` after `s` shots
(`main.tex`, Appendix C.4, Eq. at line 539): `\hat{η} = A (1 - (1 - \bar{R})^{1/s})`. -/
noncomputable def etaEstimator (A s : ℕ) (rBar : ℝ) : ℝ :=
  (A : ℝ) * (1 - (1 - rBar) ^ ((s : ℝ)⁻¹))

/-- Exact algebraic inversion of the erasure recall formula (`main.tex`, Appendix C.4, Eq. at
line 535): `η = A [1 - (1 - 𝔼[R_s])^{1/s}]` for `0 < A`, `0 < s`, and `0 ≤ η ≤ A`. -/
theorem etaEstimator_expected_recall {A s : ℕ} (hA : 0 < A) (hs : 0 < s) {η : ℝ}
    (hη_le : η ≤ (A : ℝ)) :
    etaEstimator A s (1 - (1 - η / (A : ℝ)) ^ s) = η := by
  unfold etaEstimator
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hbase : 0 ≤ 1 - η / (A : ℝ) := by
    have hdiv : η / (A : ℝ) ≤ 1 := (div_le_one hApos).mpr hη_le
    linarith
  have hsub : 1 - (1 - (1 - η / (A : ℝ)) ^ s) = (1 - η / (A : ℝ)) ^ s := by ring
  rw [hsub, ← Real.rpow_natCast, ← Real.rpow_mul hbase, mul_inv_cancel₀ hspos.ne',
    Real.rpow_one]
  field_simp
  ring

/-! ### Infinite-Horizon Coupon Collector Stopping Time: Exact Expectation and Variance -/

/-- Canonical uniform probability measure on `Fin A` (`0 < A`). -/
noncomputable def uniformFinMeasure (A : ℕ) [NeZero A] : Measure (Fin A) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin A)).toMeasure

/-- `uniformFinMeasure A` is a probability measure. -/
instance instIsProbabilityMeasureUniformFinMeasure (A : ℕ) [NeZero A] :
    IsProbabilityMeasure (uniformFinMeasure A) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Infinite i.i.d. uniform product probability measure on `ℕ → Fin A`
(`MeasureTheory.Measure.infinitePi`). -/
noncomputable def couponMeasure (A : ℕ) [NeZero A] : Measure (ℕ → Fin A) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure A

/-- `couponMeasure A` is a probability measure. -/
instance instIsProbabilityMeasureCouponMeasure (A : ℕ) [NeZero A] :
    IsProbabilityMeasure (couponMeasure A) := by
  unfold couponMeasure
  infer_instance

/-- Event that every coupon in `K ⊆ Fin A` has appeared among the first `s` draws
`ω 0, ..., ω (s - 1)`. -/
def AllCouponsSeen {A : ℕ} (K : Finset (Fin A)) (s : ℕ) : Set (ℕ → Fin A) :=
  {ω | ∀ c ∈ K, ∃ t < s, ω t = c}

/-- Number of draws needed to observe every coupon in `K ⊆ Fin A` at least once (`0` on the
measure-zero set where some coupon never appears). -/
noncomputable def collectTime {A : ℕ} (K : Finset (Fin A)) (ω : ℕ → Fin A) : ℕ :=
  sInf {s : ℕ | ω ∈ AllCouponsSeen K s}

/-- Full coupon-collector stopping time `S` for observing all `A` atoms at least once
(`main.tex`, Section 3.2 & Appendix C.1). -/
noncomputable def couponStoppingTime (A : ℕ) (ω : ℕ → Fin A) : ℕ :=
  collectTime Finset.univ ω

/-- `AllCouponsSeen K s` is a measurable cylinder set. -/
private theorem measurableSet_allCouponsSeen {A : ℕ} (K : Finset (Fin A)) (s : ℕ) :
    MeasurableSet (AllCouponsSeen K s) := by
  have heq : AllCouponsSeen K s =
      ⋂ c ∈ K, ⋃ t ∈ Finset.range s, {ω : ℕ → Fin A | ω t = c} := by
    ext ω
    simp [AllCouponsSeen]
  rw [heq]
  refine Finset.measurableSet_biInter K fun c _ ↦ Finset.measurableSet_biUnion (Finset.range s)
    fun t _ ↦ ?_
  exact measurableSet_eq_fun (measurable_pi_apply t) measurable_const

/-- `AllCouponsSeen K` is monotone in the number of draws `s`. -/
private theorem allCouponsSeen_mono {A : ℕ} (K : Finset (Fin A)) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    AllCouponsSeen K s₁ ⊆ AllCouponsSeen K s₂ := by
  intro ω hω c hc
  rcases hω c hc with ⟨t, ht, hwt⟩
  exact ⟨t, lt_of_lt_of_le ht h, hwt⟩

/-- Event that all coupons in `K` are eventually observed. -/
private def EventuallyAllSeen {A : ℕ} (K : Finset (Fin A)) : Set (ℕ → Fin A) :=
  ⋃ s : ℕ, AllCouponsSeen K s

private theorem measurableSet_eventuallyAllSeen {A : ℕ} (K : Finset (Fin A)) :
    MeasurableSet (EventuallyAllSeen K) :=
  MeasurableSet.iUnion fun s ↦ measurableSet_allCouponsSeen K s

/-- Single-coupon miss probability under `couponMeasure A` equals `(1 - 1 / A)^s`. -/
private theorem couponMeasure_miss_single (A : ℕ) [NeZero A] (c : Fin A) (s : ℕ) :
    couponMeasure A {ω : ℕ → Fin A | ∀ t < s, ω t ≠ c} =
      (1 - (A : ℝ≥0∞)⁻¹) ^ s := by
  have hpi : {ω : ℕ → Fin A | ∀ t < s, ω t ≠ c} =
      Set.pi (Finset.range s : Set ℕ) fun _ ↦ ({c} : Set (Fin A))ᶜ := by
    ext ω
    simp [Set.mem_pi]
  rw [hpi, couponMeasure,
    Measure.infinitePi_pi (fun _ ↦ uniformFinMeasure A)
      (fun _ _ ↦ (measurableSet_singleton c).compl)]
  have hone : uniformFinMeasure A ({c} : Set (Fin A))ᶜ = 1 - (A : ℝ≥0∞)⁻¹ := by
    unfold uniformFinMeasure
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_singleton c).compl]
    have hadd := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (Cslib.Probability.PMF.uniformOfFintype (Fin A)) {c}
    rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, add_comm] at hadd
    exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top hadd
  simp [hone]

/-- Tail bound for `AllCouponsSeen K s` under `couponMeasure A`. -/
private theorem couponMeasure_not_allCouponsSeen_le (A : ℕ) [NeZero A]
    (K : Finset (Fin A)) (s : ℕ) :
    couponMeasure A (AllCouponsSeen K s)ᶜ ≤ (K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ s := by
  have hcompl : (AllCouponsSeen K s)ᶜ =
      ⋃ c ∈ K, {ω : ℕ → Fin A | ∀ t < s, ω t ≠ c} := by
    ext ω
    simp [AllCouponsSeen]
  rw [hcompl]
  calc
    couponMeasure A (⋃ c ∈ K, {ω : ℕ → Fin A | ∀ t < s, ω t ≠ c})
      ≤ ∑ c ∈ K, couponMeasure A {ω : ℕ → Fin A | ∀ t < s, ω t ≠ c} :=
        measure_biUnion_finset_le _ _
    _ = ∑ _c ∈ K, (1 - (A : ℝ≥0∞)⁻¹) ^ s := by
        refine Finset.sum_congr rfl fun c _ ↦ couponMeasure_miss_single A c s
    _ = (K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Every target set `K` is almost surely eventually collected under `couponMeasure A`. -/
private theorem couponMeasure_eventuallyAllSeen_compl (A : ℕ) [NeZero A] (K : Finset (Fin A)) :
    couponMeasure A (EventuallyAllSeen K)ᶜ = 0 := by
  have hle : ∀ s : ℕ, couponMeasure A (EventuallyAllSeen K)ᶜ ≤
      (K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ s := by
    intro s
    have hsub : (EventuallyAllSeen K)ᶜ ⊆ (AllCouponsSeen K s)ᶜ :=
      Set.compl_subset_compl.mpr (Set.subset_iUnion _ s)
    exact (measure_mono hsub).trans (couponMeasure_not_allCouponsSeen_le A K s)
  have hlt1 : 1 - (A : ℝ≥0∞)⁻¹ < 1 := by
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top A)
  have htend : Tendsto (fun s : ℕ ↦ (K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ s) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
      (Or.inr (ENNReal.natCast_ne_top K.card)))
  exact le_antisymm (ge_of_tendsto' htend hle) (zero_le)

/-- On `EventuallyAllSeen K`, `collectTime K ω ≤ s ↔ ω ∈ AllCouponsSeen K s`. -/
private theorem collectTime_le_iff_of_mem {A : ℕ} {K : Finset (Fin A)} {ω : ℕ → Fin A}
    (hω : ω ∈ EventuallyAllSeen K) (s : ℕ) :
    collectTime K ω ≤ s ↔ ω ∈ AllCouponsSeen K s := by
  rcases Set.mem_iUnion.mp hω with ⟨s₀, hs₀⟩
  have hne : {m : ℕ | ω ∈ AllCouponsSeen K m}.Nonempty := ⟨s₀, hs₀⟩
  constructor
  · intro hle
    exact allCouponsSeen_mono K hle (Nat.sInf_mem hne)
  · intro hs
    exact Nat.sInf_le hs

/-- Tail probability identity linking the infinite-horizon stopping time `couponStoppingTime`
(`Measure.infinitePi`) directly to the finite-horizon `s`-shot `PMF.iid` model. -/
theorem couponStoppingTime_tail_eq_iid (A : ℕ) [NeZero A] (s : ℕ) :
    ((couponMeasure A) {ω : ℕ → Fin A | s < couponStoppingTime A ω}).toReal =
      ((iid (Cslib.Probability.PMF.uniformOfFintype (Fin A)) s).toOuterMeasure
        {v : Fin s → Fin A | ¬ IsCompleteReconstruction (Function.Embedding.refl _) v}).toReal := by
  have hae : {ω : ℕ → Fin A | s < couponStoppingTime A ω} =ᵐ[couponMeasure A]
      (AllCouponsSeen (Finset.univ : Finset (Fin A)) s)ᶜ := by
    have hzero : couponMeasure A (EventuallyAllSeen (Finset.univ : Finset (Fin A)))ᶜ = 0 :=
      couponMeasure_eventuallyAllSeen_compl A Finset.univ
    filter_upwards [mem_ae_iff.mpr hzero] with ω hω
    simp only [Set.mem_compl_iff]
    rw [couponStoppingTime, ← not_le, collectTime_le_iff_of_mem hω s]
  rw [measure_congr hae]
  -- Project onto the first `s` coordinates via `Finset.range s`
  let restr : (ℕ → Fin A) → (Fin s → Fin A) := fun ω t ↦ ω t.val
  have hmp : MeasurePreserving restr (couponMeasure A)
      (iid (Cslib.Probability.PMF.uniformOfFintype (Fin A)) s).toMeasure := by
    rw [Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.toMeasure_pi]
    have h1 : MeasurePreserving (Finset.range s).restrict (couponMeasure A)
        (Measure.pi fun _ : Finset.range s ↦ uniformFinMeasure A) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1,
        Measure.infinitePi_map_restrict (fun _ ↦ uniformFinMeasure A)⟩
    let eIdx : Fin s ≃ Finset.range s :=
      { toFun := fun t ↦ ⟨t.val, Finset.mem_range.mpr t.isLt⟩
        invFun := fun t ↦ ⟨t.1, Finset.mem_range.mp t.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Fin A) eIdx.symm)
        (Measure.pi fun _ : Finset.range s ↦ uniformFinMeasure A)
        (Measure.pi fun _ : Fin s ↦ uniformFinMeasure A) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ uniformFinMeasure A) eIdx.symm
    exact h2.comp h1
  have hpre : (AllCouponsSeen (Finset.univ : Finset (Fin A)) s)ᶜ =
      restr ⁻¹' {v : Fin s → Fin A | ¬ IsCompleteReconstruction (Function.Embedding.refl _) v} := by
    ext ω
    simp only [Set.mem_compl_iff, AllCouponsSeen, Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff,
      Set.mem_preimage, isCompleteReconstruction_iff, Function.Embedding.refl_apply, restr]
    constructor <;> intro h h' <;> apply h
    · intro c
      rcases h' c with ⟨t, ht⟩
      exact ⟨t.val, t.isLt, ht⟩
    · intro c
      rcases h' c with ⟨t, hts, ht⟩
      exact ⟨⟨t, hts⟩, ht⟩
  rw [hpre, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]

/-- `collectTime K` is measurable. -/
private theorem measurable_collectTime {A : ℕ} (K : Finset (Fin A)) :
    Measurable (collectTime K) := by
  have hsing : ∀ n : ℕ, MeasurableSet (collectTime K ⁻¹' {n}) := by
    intro n
    cases n with
    | zero =>
      have hset : collectTime K ⁻¹' {0} =
          AllCouponsSeen K 0 ∪ (EventuallyAllSeen K)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff]
        by_cases hω : ω ∈ EventuallyAllSeen K
        · simp only [hω, not_true_eq_false, or_false]
          rw [← Nat.le_zero, collectTime_le_iff_of_mem hω 0]
        · simp only [hω, not_false_eq_true, or_true, iff_true]
          have hemp : {s : ℕ | ω ∈ AllCouponsSeen K s} = ∅ := by
            ext s
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hs
            exact hω (Set.mem_iUnion.mpr ⟨s, hs⟩)
          simp [collectTime, hemp]
      rw [hset]
      exact (measurableSet_allCouponsSeen K 0).union (measurableSet_eventuallyAllSeen K).compl
    | succ m =>
      have hset : collectTime K ⁻¹' {m + 1} =
          EventuallyAllSeen K ∩ (AllCouponsSeen K (m + 1) \ AllCouponsSeen K m) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_sdiff]
        by_cases hω : ω ∈ EventuallyAllSeen K
        · simp only [hω, true_and]
          rw [← collectTime_le_iff_of_mem hω (m + 1), ← collectTime_le_iff_of_mem hω m]
          omega
        · simp only [hω, false_and, iff_false]
          have hemp : {s : ℕ | ω ∈ AllCouponsSeen K s} = ∅ := by
            ext s
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hs
            exact hω (Set.mem_iUnion.mpr ⟨s, hs⟩)
          simp [collectTime, hemp]
      rw [hset]
      exact (measurableSet_eventuallyAllSeen K).inter
        ((measurableSet_allCouponsSeen K (m + 1)).diff (measurableSet_allCouponsSeen K m))
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hsing n

/-- `collectTime K` is square-integrable (`MemLp 2`) under `couponMeasure A`, ensuring finite
first and second moments. -/
private theorem memLp_two_collectTime (A : ℕ) [NeZero A] (K : Finset (Fin A)) :
    MemLp (fun ω ↦ (collectTime K ω : ℝ)) 2 (couponMeasure A) := by
  have hmeas : Measurable (fun ω ↦ (collectTime K ω : ℝ)) :=
    measurable_from_top.comp (measurable_collectTime K)
  rw [memLp_iff]
  have hpow : eLpNorm (fun ω ↦ (collectTime K ω : ℝ)) 2 (couponMeasure A) ^ (2 : ℝ) =
      ∫⁻ ω, ‖(collectTime K ω : ℝ)‖ₑ ^ (2 : ℝ) ∂couponMeasure A := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hmeas.aestronglyMeasurable
  suffices hlt : ∫⁻ ω, ‖(collectTime K ω : ℝ)‖ₑ ^ 2 ∂couponMeasure A < ∞ by
    by_contra htop
    have heq : eLpNorm (fun ω ↦ (collectTime K ω : ℝ)) 2 (couponMeasure A) = ∞ :=
      top_le_iff.mp (not_lt.mp htop)
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
    simp only [ENNReal.rpow_two] at hpow
    exact hlt.ne hpow.symm
  have hdecomp : ∫⁻ ω, ‖(collectTime K ω : ℝ)‖ₑ ^ 2 ∂couponMeasure A =
      ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * couponMeasure A (collectTime K ⁻¹' {n}) := by
    have hpart : ∀ ω, ‖(collectTime K ω : ℝ)‖ₑ ^ 2 =
        ∑' n : ℕ, (collectTime K ⁻¹' {n}).indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) ω := by
      intro ω
      rw [tsum_eq_single (collectTime K ω)]
      · simp
      · intro n hn
        simp [Set.indicator_of_notMem, hn.symm]
    simp_rw [hpart]
    rw [lintegral_tsum fun n ↦ (measurable_const.indicator
      (measurable_collectTime K (measurableSet_singleton n))).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_indicator (measurable_collectTime K (measurableSet_singleton n)),
      setLIntegral_const]
  rw [hdecomp]
  have hbound : ∀ n : ℕ,
      (n : ℝ≥0∞) ^ 2 * couponMeasure A (collectTime K ⁻¹' {n}) ≤
        ENNReal.ofReal ((n : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ (n - 1))) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      have hsub : collectTime K ⁻¹' {m + 1} ⊆ (AllCouponsSeen K m)ᶜ := by
        intro ω hω
        have hEq : collectTime K ω = m + 1 := hω
        by_contra hseen
        have hle : collectTime K ω ≤ m := Nat.sInf_le (not_not.mp hseen)
        omega
      have hmeas_le : couponMeasure A (collectTime K ⁻¹' {m + 1}) ≤
          (K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ m :=
        (measure_mono hsub).trans (couponMeasure_not_allCouponsSeen_le A K m)
      have hsub_real : (1 - (A : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (A : ℝ)⁻¹) := by
        have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A)
        have hinv_le : (A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1
        rw [ENNReal.ofReal_sub _ (inv_nonneg.mpr (Nat.cast_nonneg A)), ENNReal.ofReal_one,
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne A))),
          ENNReal.ofReal_natCast]
      have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 * ((K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ m) =
          ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ m)) := by
        have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A)
        have hnn : 0 ≤ 1 - (A : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ hA1]
        rw [hsub_real, ← ENNReal.ofReal_pow hnn, ← ENNReal.ofReal_natCast K.card,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg K.card), ← ENNReal.ofReal_natCast (m + 1),
          ← ENNReal.ofReal_pow (Nat.cast_nonneg (m + 1)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
      calc
        ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 * couponMeasure A (collectTime K ⁻¹' {m + 1})
          ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 * ((K.card : ℝ≥0∞) * (1 - (A : ℝ≥0∞)⁻¹) ^ m) := by
            gcongr
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ m)) :=
            hcast
  refine lt_of_le_of_lt (tsum_le_tsum hbound) ?_
  have hr_lt : ‖(1 : ℝ) - (A : ℝ)⁻¹‖ < 1 := by
    have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne A))
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [inv_le_one_of_one_le₀ hA1])]
    have hinv_pos : (0 : ℝ) < (A : ℝ)⁻¹ := inv_pos.mpr hApos
    linarith
  have hsum0 : Summable (fun m : ℕ ↦ (1 - (A : ℝ)⁻¹) ^ m) :=
    summable_geometric_of_norm_lt_one hr_lt
  have hsum1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * (1 - (A : ℝ)⁻¹) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr_lt
  have hsum2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * (1 - (A : ℝ)⁻¹) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_lt
  have hshift : Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ m)) := by
    have heq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ m)) =
        fun m : ℕ ↦ (K.card : ℝ) *
          ((m : ℝ) ^ 2 * (1 - (A : ℝ)⁻¹) ^ m +
            2 * ((m : ℝ) ^ 1 * (1 - (A : ℝ)⁻¹) ^ m) +
            (1 - (A : ℝ)⁻¹) ^ m) := by
      funext m; push_cast; ring
    rw [heq]
    exact ((hsum2.add (hsum1.mul_left 2)).add hsum0).mul_left _
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ (n - 1))) :=
    (summable_nat_add_iff 1).mp (by simpa using hshift)
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ 2 * ((K.card : ℝ) * (1 - (A : ℝ)⁻¹) ^ (n - 1)) := by
    intro n
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A)
    have h1 : 0 ≤ 1 - (A : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ hA1]
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
  exact ENNReal.ofReal_lt_top

/-- Measurable equivalence splitting an infinite sequence `ℕ → Fin A` into head and shifted
tail: `ω ↦ (ω 0, fun n ↦ ω (n + 1))`. -/
private def headTailEquiv (A : ℕ) : (ℕ → Fin A) ≃ᵐ Fin A × (ℕ → Fin A) where
  toFun ω := (ω 0, fun n ↦ ω (n + 1))
  invFun p n := Nat.casesOn n p.1 p.2
  left_inv ω := by funext n; cases n <;> rfl
  right_inv p := by rcases p with ⟨c, τ⟩; rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-- One-step shift invariance: `headTailEquiv A` preserves `couponMeasure A` into
`(uniformFinMeasure A).prod (couponMeasure A)`. -/
private theorem measurePreserving_headTail (A : ℕ) [NeZero A] :
    MeasurePreserving (headTailEquiv A) (couponMeasure A)
      ((uniformFinMeasure A).prod (couponMeasure A)) := by
  have hsymm : Measure.map (headTailEquiv A).symm ((uniformFinMeasure A).prod (couponMeasure A)) =
      couponMeasure A := by
    unfold couponMeasure
    refine Measure.eq_infinitePi (fun _ ↦ uniformFinMeasure A) fun s t ht ↦ ?_
    rw [Measure.map_apply (headTailEquiv A).symm.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let sTail : Finset ℕ := (s.filter (· ≠ 0)).image (· - 1)
    have hpre : (headTailEquiv A).symm ⁻¹' (Set.pi (s : Set ℕ) t) =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ
          Set.pi (sTail : Set ℕ) (fun n ↦ t (n + 1)) := by
      ext ⟨c, τ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, sTail,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        constructor
        · split_ifs with h0
          · exact h 0 h0
          · trivial
        · rintro n ⟨k, ⟨hk, hk0⟩, rfl⟩
          have hkt := h k hk
          cases k with
          | zero => contradiction
          | succ m => simpa [headTailEquiv] using hkt
      · rintro ⟨hc, hτ⟩ k hk
        cases k with
        | zero =>
          simpa [headTailEquiv, hk] using hc
        | succ m =>
          have hm : ∃ k', (k' ∈ s ∧ k' ≠ 0) ∧ k' - 1 = m :=
            ⟨m + 1, ⟨hk, Nat.succ_ne_zero m⟩, rfl⟩
          simpa [headTailEquiv] using hτ m hm
    rw [hpre, Measure.prod_prod,
      Measure.infinitePi_pi (fun _ ↦ uniformFinMeasure A) (fun n _ ↦ ht (n + 1))]
    have htail_prod : (∏ n ∈ sTail, uniformFinMeasure A (t (n + 1))) =
        ∏ k ∈ s.filter (· ≠ 0), uniformFinMeasure A (t k) := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
    rw [htail_prod]
    by_cases h0 : 0 ∈ s
    · simp only [h0, ↓reduceIte]
      have herase : s.filter (· ≠ 0) = s.erase 0 := by
        ext k; simp [and_comm]
      rw [herase, Finset.mul_prod_erase s (fun k ↦ uniformFinMeasure A (t k)) h0]
    · simp only [h0, ↓reduceIte, measure_univ, one_mul]
      have hfilt : s.filter (· ≠ 0) = s := by
        ext k
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hk hk0
        exact h0 (hk0 ▸ hk)
      rw [hfilt]
  refine ⟨(headTailEquiv A).measurable, ?_⟩
  conv_lhs => rw [← hsymm]
  rw [Measure.map_map (headTailEquiv A).measurable (headTailEquiv A).symm.measurable]
  simp

/-- Pointwise one-step recurrence for `collectTime` on any nonempty `K` and terminating
trajectory `ω`: `collectTime K ω = 1 + collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1))`. -/
private theorem collectTime_step {A : ℕ} {K : Finset (Fin A)} (hK : K.Nonempty)
    {ω : ℕ → Fin A} (hω : ω ∈ EventuallyAllSeen K) :
    collectTime K ω = 1 + collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) := by
  let τ : ℕ → Fin A := fun n ↦ ω (n + 1)
  have hiff : ∀ m : ℕ, ω ∈ AllCouponsSeen K (m + 1) ↔ τ ∈ AllCouponsSeen (K.erase (ω 0)) m := by
    intro m
    simp only [AllCouponsSeen, Set.mem_ofPred_eq, Finset.mem_erase, τ]
    constructor
    · intro h c ⟨hcne, hcK⟩
      rcases h c hcK with ⟨t, ht, hwt⟩
      cases t with
      | zero => exact (hcne hwt.symm).elim
      | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ ht, hwt⟩
    · intro h c hcK
      by_cases hc0 : c = ω 0
      · exact ⟨0, Nat.succ_pos m, hc0.symm⟩
      · rcases h c ⟨hc0, hcK⟩ with ⟨j, hj, hwj⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, hwj⟩
  have hτ : τ ∈ EventuallyAllSeen (K.erase (ω 0)) := by
    rcases Set.mem_iUnion.mp hω with ⟨s, hs⟩
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    exact (hiff s).mp (allCouponsSeen_mono K (Nat.le_succ s) hs)
  have hpos : 0 < collectTime K ω := by
    by_contra h0
    have hle0 : collectTime K ω ≤ 0 := Nat.le_of_not_lt h0
    have hseen0 := (collectTime_le_iff_of_mem hω 0).mp hle0
    rcases hK with ⟨c, hc⟩
    rcases hseen0 c hc with ⟨t, ht, _⟩
    exact Nat.not_lt_zero t ht
  apply le_antisymm
  · have hstep1 : ω ∈ AllCouponsSeen K (collectTime (K.erase (ω 0)) τ + 1) :=
      (hiff _).mpr ((collectTime_le_iff_of_mem hτ _).mp le_rfl)
    have hle := (collectTime_le_iff_of_mem hω _).mpr hstep1
    change collectTime K ω ≤ 1 + collectTime (K.erase (ω 0)) τ
    omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hseen := (collectTime_le_iff_of_mem hω (m + 1)).mp hm.le
    have hleτ : collectTime (K.erase (ω 0)) τ ≤ m :=
      (collectTime_le_iff_of_mem hτ m).mpr ((hiff m).mp hseen)
    change 1 + collectTime (K.erase (ω 0)) τ ≤ collectTime K ω
    omega

/-- Helper: joint measurability on a product `α × β` with countable discrete first factor. -/
private theorem measurable_prod_of_countable_left {α β γ : Type*} [Countable α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun p : α × β ↦ f p.1 p.2) := by
  intro s hs
  have heq : (fun p : α × β ↦ f p.1 p.2) ⁻¹' s =
      ⋃ a : α, ({a} : Set α) ×ˢ (f a ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hf a hs)

/-- Helper: integrating `f : Fin A → ℝ` against `uniformFinMeasure A` equals the uniform
average `(A : ℝ)⁻¹ * ∑ c : Fin A, f c`. -/
private theorem integral_uniformFinMeasure (A : ℕ) [NeZero A] (f : Fin A → ℝ) :
    ∫ c, f c ∂uniformFinMeasure A = (A : ℝ)⁻¹ * ∑ c : Fin A, f c := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hterm : ∀ c : Fin A, (uniformFinMeasure A).real {c} • f c = (A : ℝ)⁻¹ * f c := by
    intro c
    unfold uniformFinMeasure
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Closed-form first and second moments of `collectTime K` by induction on `k = K.card`:
`𝔼[T_K] = A H_k` and `𝔼[T_K²] - 𝔼[T_K]² = A² ∑_{i=1}^k 1/i² - A H_k`. -/
private theorem collectTime_moments (A : ℕ) [NeZero A] :
    ∀ k : ℕ, ∀ K : Finset (Fin A), K.card = k →
      (∫ ω, (collectTime K ω : ℝ) ∂couponMeasure A = (A : ℝ) * (harmonic k : ℝ)) ∧
      (∫ ω, (collectTime K ω : ℝ) ^ 2 ∂couponMeasure A -
          (∫ ω, (collectTime K ω : ℝ) ∂couponMeasure A) ^ 2 =
        (A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 k, ((i : ℝ) ^ 2)⁻¹) - (A : ℝ) * (harmonic k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro K hK
    have hK0 : K = ∅ := Finset.card_eq_zero.mp hK
    subst hK0
    have hzero : ∀ ω : ℕ → Fin A, collectTime (∅ : Finset (Fin A)) ω = 0 := by
      intro ω
      have h0 : ω ∈ AllCouponsSeen (∅ : Finset (Fin A)) 0 := by simp [AllCouponsSeen]
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
    simp [hzero]
  | succ m ih =>
    intro K hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    let μ := couponMeasure A
    let E : Finset (Fin A) → ℝ := fun S ↦ ∫ ω, (collectTime S ω : ℝ) ∂μ
    let M₂ : Finset (Fin A) → ℝ := fun S ↦ ∫ ω, (collectTime S ω : ℝ) ^ 2 ∂μ
    have hInt1 : ∀ S : Finset (Fin A), Integrable (fun ω ↦ (collectTime S ω : ℝ)) μ :=
      fun S ↦ (memLp_two_collectTime A S).integrable one_le_two
    have hInt2 : ∀ S : Finset (Fin A), Integrable (fun ω ↦ (collectTime S ω : ℝ) ^ 2) μ :=
      fun S ↦ (memLp_two_collectTime A S).integrable_sq
    -- Step 1: One-step Fubini recurrence for E(K)
    have hrecE : E K = 1 + (A : ℝ)⁻¹ * ∑ c : Fin A, E (K.erase c) := by
      have hae : (fun ω ↦ (collectTime K ω : ℝ)) =ᵐ[μ]
          (fun ω ↦ 1 + (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ)) := by
        filter_upwards [mem_ae_iff.mpr (couponMeasure_eventuallyAllSeen_compl A K)] with ω hω
        rw [collectTime_step hKne hω]
        push_cast
        rfl
      have hprod_int : Integrable (fun p : Fin A × (ℕ → Fin A) ↦
            1 + (collectTime (K.erase p.1) p.2 : ℝ))
          ((uniformFinMeasure A).prod μ) := by
        have h1 : Integrable (fun _ : Fin A × (ℕ → Fin A) ↦ (1 : ℝ))
            ((uniformFinMeasure A).prod μ) := integrable_const 1
        have h2 : Integrable (fun p : Fin A × (ℕ → Fin A) ↦
            (collectTime (K.erase p.1) p.2 : ℝ)) ((uniformFinMeasure A).prod μ) := by
          have hmeas : Measurable (fun p : Fin A × (ℕ → Fin A) ↦
              (collectTime (K.erase p.1) p.2 : ℝ)) :=
            measurable_prod_of_countable_left fun c ↦
              measurable_from_top.comp (measurable_collectTime (K.erase c))
          refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
          · exact Filter.Eventually.of_forall fun c ↦ hInt1 (K.erase c)
          · exact Integrable.of_finite
        exact h1.add h2
      have hcompE : ∫ ω, (1 + (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ)) ∂μ =
          ∫ p : Fin A × (ℕ → Fin A), (1 + (collectTime (K.erase p.1) p.2 : ℝ))
            ∂((uniformFinMeasure A).prod μ) :=
        (measurePreserving_headTail A).integral_comp (headTailEquiv A).measurableEmbedding
          (fun p : Fin A × (ℕ → Fin A) ↦ 1 + (collectTime (K.erase p.1) p.2 : ℝ))
      calc
        E K = ∫ ω, (1 + (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ)) ∂μ :=
            integral_congr_ae hae
        _ = ∫ p : Fin A × (ℕ → Fin A), (1 + (collectTime (K.erase p.1) p.2 : ℝ))
              ∂((uniformFinMeasure A).prod μ) := hcompE
        _ = ∫ c : Fin A, (∫ τ : ℕ → Fin A, (1 + (collectTime (K.erase c) τ : ℝ)) ∂μ)
              ∂uniformFinMeasure A :=
            integral_prod _ hprod_int
        _ = (A : ℝ)⁻¹ * ∑ c : Fin A, (1 + E (K.erase c)) := by
            rw [integral_uniformFinMeasure]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [integral_add (integrable_const 1) (hInt1 (K.erase c)), integral_const,
              probReal_univ, one_smul]
        _ = 1 + (A : ℝ)⁻¹ * ∑ c : Fin A, E (K.erase c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne A))]
    -- Split ∑_{c : Fin A} E(K.erase c) into c ∈ K (size m) and c ∉ K (unchanged K)
    have hsplitE : ∑ c : Fin A, E (K.erase c) =
        ((m + 1 : ℕ) : ℝ) * ((A : ℝ) * (harmonic m : ℝ)) +
        ((A - (m + 1) : ℕ) : ℝ) * E K := by
      rw [← Finset.sum_add_sum_compl K (fun c ↦ E (K.erase c))]
      have h1 : ∑ c ∈ K, E (K.erase c) = ((m + 1 : ℕ) : ℝ) * ((A : ℝ) * (harmonic m : ℝ)) := by
        have hterm : ∀ c ∈ K, E (K.erase c) = (A : ℝ) * (harmonic m : ℝ) := by
          intro c hc
          have hcard : (K.erase c).card = m := by
            rw [Finset.card_erase_of_mem hc, hK]
            omega
          exact (ih (K.erase c) hcard).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hK, nsmul_eq_mul]
      have h2 : ∑ c ∈ Kᶜ, E (K.erase c) = ((A - (m + 1) : ℕ) : ℝ) * E K := by
        have hterm : ∀ c ∈ Kᶜ, E (K.erase c) = E K := by
          intro c hc
          rw [Finset.erase_eq_of_notMem (Finset.mem_compl.mp hc)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hK,
          nsmul_eq_mul]
      rw [h1, h2]
    have hm1_le_A : m + 1 ≤ A := by
      rw [← hK]
      exact (Finset.card_le_univ K).trans_eq (Fintype.card_fin A)
    have hcast_sub : ((A - (m + 1) : ℕ) : ℝ) = (A : ℝ) - ((m + 1 : ℕ) : ℝ) :=
      Nat.cast_sub hm1_le_A
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hE_eq : E K = (A : ℝ) * (harmonic (m + 1) : ℝ) := by
      rw [hsplitE, hcast_sub] at hrecE
      have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harmonic_succ]
        push_cast
        rfl
      rw [hharm]
      have hlin : ((m + 1 : ℕ) : ℝ) / (A : ℝ) * E K =
          1 + ((m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by
        field_simp at hrecE ⊢
        linarith
      field_simp at hlin ⊢
      linarith
    -- Step 2: One-step Fubini recurrence for M₂(K)
    have hrecM2 : M₂ K =
        1 + 2 * ((A : ℝ)⁻¹ * ∑ c : Fin A, E (K.erase c)) +
        (A : ℝ)⁻¹ * ∑ c : Fin A, M₂ (K.erase c) := by
      have hae : (fun ω ↦ (collectTime K ω : ℝ) ^ 2) =ᵐ[μ]
          (fun ω ↦ 1 + 2 * (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) +
            (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) ^ 2) := by
        filter_upwards [mem_ae_iff.mpr (couponMeasure_eventuallyAllSeen_compl A K)] with ω hω
        rw [collectTime_step hKne hω]
        push_cast
        ring
      have hprod_int : Integrable (fun p : Fin A × (ℕ → Fin A) ↦
            1 + 2 * (collectTime (K.erase p.1) p.2 : ℝ) +
              (collectTime (K.erase p.1) p.2 : ℝ) ^ 2)
          ((uniformFinMeasure A).prod μ) := by
        have h1 : Integrable (fun _ : Fin A × (ℕ → Fin A) ↦ (1 : ℝ))
            ((uniformFinMeasure A).prod μ) := integrable_const 1
        have h2 : Integrable (fun p : Fin A × (ℕ → Fin A) ↦
            2 * (collectTime (K.erase p.1) p.2 : ℝ)) ((uniformFinMeasure A).prod μ) := by
          have hmeas : Measurable (fun p : Fin A × (ℕ → Fin A) ↦
              2 * (collectTime (K.erase p.1) p.2 : ℝ)) :=
            measurable_prod_of_countable_left fun c ↦
              measurable_const.mul (measurable_from_top.comp (measurable_collectTime (K.erase c)))
          refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, Integrable.of_finite⟩
          exact Filter.Eventually.of_forall fun c ↦ (hInt1 (K.erase c)).const_mul 2
        have h3 : Integrable (fun p : Fin A × (ℕ → Fin A) ↦
            (collectTime (K.erase p.1) p.2 : ℝ) ^ 2) ((uniformFinMeasure A).prod μ) := by
          have hmeas : Measurable (fun p : Fin A × (ℕ → Fin A) ↦
              (collectTime (K.erase p.1) p.2 : ℝ) ^ 2) :=
            measurable_prod_of_countable_left fun c ↦
              (measurable_from_top.comp (measurable_collectTime (K.erase c))).pow_const 2
          refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, Integrable.of_finite⟩
          exact Filter.Eventually.of_forall fun c ↦ hInt2 (K.erase c)
        exact (h1.add h2).add h3
      have hcompM2 : ∫ ω, (1 + 2 * (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) +
            (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) ^ 2) ∂μ =
          ∫ p : Fin A × (ℕ → Fin A),
            (1 + 2 * (collectTime (K.erase p.1) p.2 : ℝ) +
              (collectTime (K.erase p.1) p.2 : ℝ) ^ 2)
            ∂((uniformFinMeasure A).prod μ) :=
        (measurePreserving_headTail A).integral_comp (headTailEquiv A).measurableEmbedding
          (fun p : Fin A × (ℕ → Fin A) ↦
            1 + 2 * (collectTime (K.erase p.1) p.2 : ℝ) +
              (collectTime (K.erase p.1) p.2 : ℝ) ^ 2)
      calc
        M₂ K = ∫ ω, (1 + 2 * (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) +
              (collectTime (K.erase (ω 0)) (fun n ↦ ω (n + 1)) : ℝ) ^ 2) ∂μ :=
            integral_congr_ae hae
        _ = ∫ p : Fin A × (ℕ → Fin A),
              (1 + 2 * (collectTime (K.erase p.1) p.2 : ℝ) +
                (collectTime (K.erase p.1) p.2 : ℝ) ^ 2)
              ∂((uniformFinMeasure A).prod μ) := hcompM2
        _ = ∫ c : Fin A,
              (∫ τ : ℕ → Fin A,
                (1 + 2 * (collectTime (K.erase c) τ : ℝ) +
                  (collectTime (K.erase c) τ : ℝ) ^ 2) ∂μ)
              ∂uniformFinMeasure A :=
            integral_prod _ hprod_int
        _ = (A : ℝ)⁻¹ * ∑ c : Fin A, (1 + 2 * E (K.erase c) + M₂ (K.erase c)) := by
            rw [integral_uniformFinMeasure]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have h12 : Integrable (fun τ ↦ 1 + 2 * (collectTime (K.erase c) τ : ℝ)) μ :=
              (integrable_const 1).add ((hInt1 (K.erase c)).const_mul 2)
            rw [integral_add h12 (hInt2 (K.erase c)),
              integral_add (integrable_const 1) ((hInt1 (K.erase c)).const_mul 2),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ = 1 + 2 * ((A : ℝ)⁻¹ * ∑ c : Fin A, E (K.erase c)) +
              (A : ℝ)⁻¹ * ∑ c : Fin A, M₂ (K.erase c) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            field_simp
    -- Define the m-coupon second moment constant from IH
    let Em : ℝ := (A : ℝ) * (harmonic m : ℝ)
    let Vm : ℝ := (A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 m, ((i : ℝ) ^ 2)⁻¹) - Em
    let M2m : ℝ := Vm + Em ^ 2
    have hsplitM2 : ∑ c : Fin A, M₂ (K.erase c) =
        ((m + 1 : ℕ) : ℝ) * M2m + ((A - (m + 1) : ℕ) : ℝ) * M₂ K := by
      rw [← Finset.sum_add_sum_compl K (fun c ↦ M₂ (K.erase c))]
      have h1 : ∑ c ∈ K, M₂ (K.erase c) = ((m + 1 : ℕ) : ℝ) * M2m := by
        have hterm : ∀ c ∈ K, M₂ (K.erase c) = M2m := by
          intro c hc
          have hcard : (K.erase c).card = m := by
            rw [Finset.card_erase_of_mem hc, hK]
            omega
          have hih := ih (K.erase c) hcard
          have hE_c : E (K.erase c) = Em := hih.1
          have hV_c : M₂ (K.erase c) - (E (K.erase c)) ^ 2 = Vm := hih.2
          rw [hE_c] at hV_c
          dsimp only [M2m]
          linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hK, nsmul_eq_mul]
      have h2 : ∑ c ∈ Kᶜ, M₂ (K.erase c) = ((A - (m + 1) : ℕ) : ℝ) * M₂ K := by
        have hterm : ∀ c ∈ Kᶜ, M₂ (K.erase c) = M₂ K := by
          intro c hc
          rw [Finset.erase_eq_of_notMem (Finset.mem_compl.mp hc)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hK,
          nsmul_eq_mul]
      rw [h1, h2]
    have hV_eq : M₂ K - (E K) ^ 2 =
        (A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 (m + 1), ((i : ℝ) ^ 2)⁻¹) -
        (A : ℝ) * (harmonic (m + 1) : ℝ) := by
      have havgE : (A : ℝ)⁻¹ * ∑ c : Fin A, E (K.erase c) = E K - 1 := by linarith
      rw [havgE, hsplitM2, hcast_sub] at hrecM2
      set d : ℝ := (A : ℝ) / ((m + 1 : ℕ) : ℝ)
      have hM2_step : M₂ K = M2m + d * (2 * E K - 1) := by
        have hsub : M₂ K - M2m = d * (2 * E K - 1) := by
          dsimp only [d]
          field_simp at hrecM2 ⊢
          linarith
        linarith
      have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harmonic_succ]
        push_cast
        rfl
      have hE_step : E K = Em + d := by
        rw [hE_eq, hharm]
        dsimp only [Em, d]
        field_simp
      have hIcc : ∑ i ∈ Finset.Icc 1 (m + 1), ((i : ℝ) ^ 2)⁻¹ =
          (∑ i ∈ Finset.Icc 1 m, ((i : ℝ) ^ 2)⁻¹) + (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
        have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert hmem, add_comm]
      calc
        M₂ K - (E K) ^ 2
          = M2m + d * (2 * (Em + d) - 1) - (Em + d) ^ 2 := by rw [hM2_step, hE_step]
        _ = Vm + d ^ 2 - d := by dsimp only [M2m]; ring
        _ = (A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 (m + 1), ((i : ℝ) ^ 2)⁻¹) -
              (A : ℝ) * (harmonic (m + 1) : ℝ) := by
            rw [hIcc, hharm]
            dsimp only [Vm, Em, d]
            field_simp
            ring
    exact ⟨hE_eq, hV_eq⟩

/-- Exact expectation of the coupon-collector stopping time (`main.tex`, Section 3.2, Eq. (11)
`\label{eq:coupon_expected}`): `𝔼[S] = A H_A = A ∑_{i=1}^A 1 / i`. -/
theorem couponStoppingTime_expectation (A : ℕ) [NeZero A] :
    ∫ ω, (couponStoppingTime A ω : ℝ) ∂couponMeasure A = (A : ℝ) * (harmonic A : ℝ) := by
  unfold couponStoppingTime
  exact (collectTime_moments A A Finset.univ (by simp)).1

/-- Exact variance of the coupon-collector stopping time (`main.tex`, Appendix C.1, Eq. at
line 448): `Var[S] = A² ∑_{i=1}^A 1 / i² - A H_A`. -/
theorem couponStoppingTime_variance (A : ℕ) [NeZero A] :
    ProbabilityTheory.variance (fun ω ↦ (couponStoppingTime A ω : ℝ)) (couponMeasure A) =
      (A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 A, ((i : ℝ) ^ 2)⁻¹) - (A : ℝ) * (harmonic A : ℝ) := by
  have hmem : MemLp (fun ω ↦ (couponStoppingTime A ω : ℝ)) 2 (couponMeasure A) :=
    memLp_two_collectTime A Finset.univ
  rw [ProbabilityTheory.variance_eq_sub hmem]
  exact (collectTime_moments A A Finset.univ (by simp)).2

/-! ### Asymptotics of Coupon-Collector Expectation and Variance -/

/-- Explicit logarithmic sandwich bounds for `𝔼[S] = A H_A` (`main.tex`, Section 3.2):
`A ln(A + 1) ≤ A H_A ≤ A (1 + ln A)`. -/
theorem couponStoppingTime_expectation_bounds (A : ℕ) :
    (A : ℝ) * Real.log (A + 1) ≤ (A : ℝ) * (harmonic A : ℝ) ∧
    (A : ℝ) * (harmonic A : ℝ) ≤ (A : ℝ) * (1 + Real.log A) := by
  have hnn : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  constructor
  · have h := log_add_one_le_harmonic A
    exact mul_le_mul_of_nonneg_left (by simpa using h) hnn
  · exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log A) hnn

/-- Euler–Mascheroni asymptotic (`main.tex`, Eq. (11)):
`𝔼[S_A] / A - ln A → γ` as `A → ∞`, i.e., `𝔼[S_A] ≈ A (ln A + γ)`. -/
theorem couponStoppingTime_expectation_eulerMascheroni :
    Tendsto (fun A : ℕ ↦ ((A : ℝ) * (harmonic A : ℝ)) / (A : ℝ) - Real.log A)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_left₀ _ hA']

/-- `O(A log A)` asymptotic scaling of the expected shot count (`main.tex`, Section 1 & 3.2). -/
theorem couponStoppingTime_expectation_isBigO :
    (fun A : ℕ ↦ (A : ℝ) * (harmonic A : ℝ)) =O[atTop] (fun A : ℕ ↦ (A : ℝ) * Real.log A) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with A hA
  have hA3 : (3 : ℝ) ≤ A := by exact_mod_cast hA
  have hlog1 : 1 ≤ Real.log A := by
    have hlt : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ A := by linarith
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  have hlog_nn : 0 ≤ Real.log A := by linarith
  have hharm_nn : 0 ≤ (harmonic A : ℝ) := by
    have hle := log_add_one_le_harmonic A
    have : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith [show Real.log (A + 1 : ℕ) = Real.log ((A : ℝ) + 1) by push_cast; rfl]
  have hupper := harmonic_le_one_add_log A
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hharm_nn),
    Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_nn)]
  nlinarith

/-- Quadratic variance asymptotic (`main.tex`, Appendix C.1, Eq. at line 448):
`Var[S_A] / A² → π² / 6` as `A → ∞`. -/
theorem couponStoppingTime_variance_tendsto :
    Tendsto (fun A : ℕ ↦
        ((A : ℝ) ^ 2 * (∑ i ∈ Finset.Icc 1 A, ((i : ℝ) ^ 2)⁻¹) - (A : ℝ) * (harmonic A : ℝ)) /
          (A : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hzeta : Tendsto (fun A : ℕ ↦ ∑ i ∈ Finset.Icc 1 A, ((i : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
      simpa only [one_div] using hasSum_zeta_two
    have htend := hsum.tendsto_sum_nat
    have hshift : Tendsto (fun A : ℕ ↦ ∑ i ∈ Finset.range (A + 1), ((i : ℝ) ^ 2)⁻¹)
        atTop (𝓝 (Real.pi ^ 2 / 6)) :=
      htend.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun A ↦ ?_
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos A)]
    have hIco : Finset.Ico 1 (A + 1) = Finset.Icc 1 A := rfl
    simp [hIco]
  have hrem : Tendsto (fun A : ℕ ↦ (harmonic A : ℝ) / (A : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun A : ℕ ↦ Real.log A / (A : ℝ)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun A : ℕ ↦ (1 : ℝ) / (A : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ (by simpa using hinv.add hlog)
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hharm_nn : 0 ≤ (harmonic A : ℝ) := by
        have h := log_add_one_le_harmonic A
        have : Real.log (A + 1 : ℕ) = Real.log ((A : ℝ) + 1) := by push_cast; rfl
        linarith
      exact div_nonneg hharm_nn hApos.le
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
      have hle := harmonic_le_one_add_log A
      rw [← one_div, ← add_div]
      exact div_le_div_of_nonneg_right hle hApos.le
  have hsub : Tendsto (fun A : ℕ ↦
      (∑ i ∈ Finset.Icc 1 A, ((i : ℝ) ^ 2)⁻¹) - (harmonic A : ℝ) / (A : ℝ))
      atTop (𝓝 (Real.pi ^ 2 / 6 - 0)) := hzeta.sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

end Papers.arxiv_2607_26925

end
