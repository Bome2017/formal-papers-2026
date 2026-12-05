module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justice Owusu Agyemang, Jerry John Kponyo,
   Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum,
   James Dzisi Gadze, "Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in
   LLM Pipelines", arXiv:2606.03739 (v1), https://arxiv.org/abs/2606.03739v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.List.Count
public import Papers.arxiv_2606_03739.Energy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Energy-Squared Amplification, Quenching Dynamics, and Fidelity Lower Bounds

Formalization of energy-squared variance amplification, inverse-linear entropy quenching schedules,
deterministic top-`k` and independent Boltzmann survival modes, energy-weighted token similarity,
fidelity lower bounds, and bounded/unbounded quenching termination guarantees from Agyemang, Kponyo,
Obour Agyekum, Acheampong, Agyekum, and Gadze, *Entropy Gate: Entropy Quenching for Near-Lossless
Token Compression in LLM Pipelines* (`arXiv:2606.03739v1`).

## Main declarations

* **Energy-squared amplification**: `meanEnergy`, `meanEnergy_def`, `energyVariance`,
  `energyVariance_def`, `energy_second_moment_eq_mean_sq_add_var`,
  `energy_squaring_amplification_factor`, `energy_squaring_cross_diff_eq`,
  `energy_squaring_preserved_ratio_le`, `energy_squaring_preserved_ratio_lt`,
  `energy_squaring_preserved_ratio_eq_of_const`,
  `energy_squaring_preserved_ratio_eq_of_discard_zero`.
* **Quenching schedule and survival modes**: `quenchingTemp`, `quenchingTemp_def`,
  `quenchingTemp_zero`, `quenchingTemp_pos`, `quenchingTemp_strictAnti`,
  `tendsto_quenchingTemp_zero`, `detSurvivalCount`, `detSurvivalCount_def`,
  `detSurvivalCount_self_temp`, `detSurvivalSet`, `detSurvivalSet_def`,
  `detSurvivalSet_self_temp`, `detSurvivalSet_zero_step`, `boltzmannSurvivalProb`,
  `boltzmannSurvivalProb_def`, `boltzmannExpectedCount`, `boltzmannExpectedCount_def`,
  `boltzmannSurvivalPMF`, `boltzmannSurvivalPMF_def`, `boltzmannSurvivalPMF_apply`,
  `boltzmannExpectedCount_eq_expectation`, `detSurvivalSet_antitone`,
  `boltzmannExpectedCount_strictAnti`.
* **Energy-weighted similarity and fidelity guarantees**: `energySimilarity`,
  `energySimilarity_def`, `subsetEnergySimilarity`, `subsetEnergySimilarity_def`,
  `subsetEnergySimilarity_empty`, `subsetEnergySimilarity_univ`, `subsetEnergySimilarity_mono`,
  `subsetEnergySimilarity_of_const`, `energySimilarity_sublist_eq`,
  `energySimilarity_filter_finRange_eq`, `meanKeptEnergy`, `meanKeptEnergy_def`,
  `fidelity_lower_bound_ratio`, `kept_mean_ge_all_mean`, `fidelity_lower_bound_fraction`,
  `subsetEnergySimilarity_detSurvival_antitone`, `termination_guarantee_bounded`,
  `termination_guarantee_unbounded`.
* **Domain-authentic non-vacuity witnesses**: `exists_energy_squaring_strict_amplification`,
  `exists_quenching_fidelity_and_termination_witness`.

## Source correspondence

In `arXiv:2606.03739v1`:
* Energy-Squared Amplification (`\mathrm{sec:squaring}`, Energy Squaring Lemma): `meanEnergy`,
  `energyVariance`, `energy_second_moment_eq_mean_sq_add_var`,
  `energy_squaring_amplification_factor`, `energy_squaring_cross_diff_eq`,
  `energy_squaring_preserved_ratio_le`, `energy_squaring_preserved_ratio_lt`,
  `energy_squaring_preserved_ratio_eq_of_const`,
  `energy_squaring_preserved_ratio_eq_of_discard_zero`.
* Entropy Quenching Schedule (`\mathrm{sec:quenching}`, Quenching Schedule Definition, Survival
  Modes Definition, Quenching Monotonicity Theorem): `quenchingTemp`, `detSurvivalCount`,
  `detSurvivalSet`, `boltzmannSurvivalProb`, `boltzmannExpectedCount`, `boltzmannSurvivalPMF`,
  `boltzmannExpectedCount_eq_expectation`, `detSurvivalSet_antitone`,
  `boltzmannExpectedCount_strictAnti`.
* Fidelity Preservation (`\mathrm{sec:fidelity}`, Energy-Weighted Similarity Definition, Fidelity
  Lower Bound Theorem, Termination Guarantee Corollary): `energySimilarity`,
  `subsetEnergySimilarity`, `subsetEnergySimilarity_of_const`, `energySimilarity_sublist_eq`,
  `energySimilarity_filter_finRange_eq`, `meanKeptEnergy`, `fidelity_lower_bound_ratio`,
  `kept_mean_ge_all_mean`, `fidelity_lower_bound_fraction`, `termination_guarantee_bounded`,
  `termination_guarantee_unbounded`.
* Domain-Authentic Non-Vacuity Witnesses: `exists_energy_squaring_strict_amplification`,
  `exists_quenching_fidelity_and_termination_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Filter ProbabilityTheory

namespace Papers.arxiv_2606_03739

/-! ### Energy-Squared Amplification -/

/-- Arithmetic mean token energy $\mu = \frac{1}{n} \sum_{i=1}^n E_i$. -/
noncomputable def meanEnergy {n : ℕ} (E : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, E i) / (n : ℝ)

/-- Definitional unfolding of `meanEnergy`. -/
theorem meanEnergy_def {n : ℕ} (E : Fin n → ℝ) :
    meanEnergy E = (∑ i : Fin n, E i) / (n : ℝ) :=
  rfl

/-- Population variance of token energies $\sigma^2 = \frac{1}{n} \sum_{i=1}^n (E_i - \mu)^2$. -/
noncomputable def energyVariance {n : ℕ} (E : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (E i - meanEnergy E) ^ 2) / (n : ℝ)

/-- Definitional unfolding of `energyVariance`. -/
theorem energyVariance_def {n : ℕ} (E : Fin n → ℝ) :
    energyVariance E = (∑ i : Fin n, (E i - meanEnergy E) ^ 2) / (n : ℝ) :=
  rfl

/-- Population energy variance is always nonnegative. -/
theorem energyVariance_nonneg {n : ℕ} (E : Fin n → ℝ) : 0 ≤ energyVariance E := by
  rw [energyVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Second-moment identity: for a nonempty prompt (`0 < n`), the mean squared energy decomposes as
`meanEnergy E ^ 2 + energyVariance E`. -/
theorem energy_second_moment_eq_mean_sq_add_var {n : ℕ} (E : Fin n → ℝ) (hn : 0 < n) :
    (∑ i : Fin n, E i ^ 2) / (n : ℝ) = meanEnergy E ^ 2 + energyVariance E := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_eq : ∑ i : Fin n, E i = (n : ℝ) * meanEnergy E := by
    rw [meanEnergy_def, mul_div_cancel₀ _ hn_ne]
  set μ := meanEnergy E
  have hvar_num : ∑ i : Fin n, (E i - μ) ^ 2 = (∑ i : Fin n, E i ^ 2) - (n : ℝ) * μ ^ 2 := by
    have hexpand : ∑ i : Fin n, (E i - μ) ^ 2 =
        (∑ i : Fin n, E i ^ 2) - 2 * (∑ i : Fin n, E i) * μ + ∑ _i : Fin n, μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
    rw [hexpand, hsum_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [energyVariance_def, hvar_num]
  field_simp
  ring

/-- **Energy-Squaring Second-Moment Amplification Factor**: for `0 < n` and `meanEnergy E ≠ 0`,
squaring energies scales the second moment relative to `meanEnergy E ^ 2` by factor
`1 + energyVariance E / meanEnergy E ^ 2`. -/
theorem energy_squaring_amplification_factor {n : ℕ} (E : Fin n → ℝ) (hn : 0 < n)
    (hμ : meanEnergy E ≠ 0) :
    ((∑ i : Fin n, E i ^ 2) / (n : ℝ)) / (meanEnergy E ^ 2) =
      1 + energyVariance E / (meanEnergy E ^ 2) := by
  have hμ_sq : meanEnergy E ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  rw [energy_second_moment_eq_mean_sq_add_var E hn, add_div, div_self hμ_sq]

/-- Exact cross-difference identity comparing preserved-to-total energy ratios before and after
squaring: `(∑ i ∈ S, E i ^ 2) * (∑ j, E j) - (∑ i ∈ S, E i) * (∑ j, E j ^ 2)` equals the double
sum over `i ∈ S` and `j ∉ S` of `E i * E j * (E i - E j)`. -/
theorem energy_squaring_cross_diff_eq {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, E i ^ 2) * (∑ j : Fin n, E j) - (∑ i ∈ S, E i) * (∑ j : Fin n, E j ^ 2) =
      ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, E i * E j * (E i - E j) := by
  have hsplit₁ : ∑ j : Fin n, E j = (∑ j ∈ S, E j) + ∑ j ∈ Finset.univ \ S, E j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hsplit₂ : ∑ j : Fin n, E j ^ 2 = (∑ j ∈ S, E j ^ 2) + ∑ j ∈ Finset.univ \ S, E j ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  rw [hsplit₁, hsplit₂]
  have hcancel : (∑ i ∈ S, E i ^ 2) * ((∑ j ∈ S, E j) + ∑ j ∈ Finset.univ \ S, E j) -
      (∑ i ∈ S, E i) * ((∑ j ∈ S, E j ^ 2) + ∑ j ∈ Finset.univ \ S, E j ^ 2) =
      (∑ i ∈ S, E i ^ 2) * (∑ j ∈ Finset.univ \ S, E j) -
        (∑ i ∈ S, E i) * (∑ j ∈ Finset.univ \ S, E j ^ 2) := by
    ring
  rw [hcancel]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_pos_of_nonneg_of_sum_sq_pos {n : ℕ} {E : Fin n → ℝ} (hE : ∀ i, 0 ≤ E i)
    (hsq : 0 < ∑ j : Fin n, E j ^ 2) : 0 < ∑ j : Fin n, E j := by
  by_contra hle
  push Not at hle
  have hzero : ∑ j : Fin n, E j = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hE j)
  have hpt : ∀ j ∈ (Finset.univ : Finset (Fin n)), E j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hE j).mp hzero
  have hsq_zero : ∑ j : Fin n, E j ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hpt j hj]
  linarith

/-- **Energy-Squaring Preserved Ratio Dominance**: for nonnegative energies `E` and any upper cut
`S` (meaning `E j ≤ E i` whenever `i ∈ S` and `j ∉ S`), squaring energies never decreases the
preserved-to-total energy ratio. -/
theorem energy_squaring_preserved_ratio_le {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n))
    (hE : ∀ i, 0 ≤ E i) (hS : ∀ i ∈ S, ∀ j ∉ S, E j ≤ E i)
    (hsq : 0 < ∑ j : Fin n, E j ^ 2) :
    (∑ i ∈ S, E i) / (∑ j : Fin n, E j) ≤ (∑ i ∈ S, E i ^ 2) / (∑ j : Fin n, E j ^ 2) := by
  have hsum_pos : 0 < ∑ j : Fin n, E j := sum_pos_of_nonneg_of_sum_sq_pos hE hsq
  rw [div_le_div_iff₀ hsum_pos hsq, ← sub_nonneg, energy_squaring_cross_diff_eq]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
  have hle : E j ≤ E i := hS i hi j hj_not
  exact mul_nonneg (mul_nonneg (hE i) (hE j)) (sub_nonneg.mpr hle)

/-- **Strict Energy-Squaring Amplification**: when some kept token `i ∈ S` strictly dominates
some discarded token `j ∉ S` with `0 < E j`, squaring strictly increases the preserved-to-total
energy ratio. -/
theorem energy_squaring_preserved_ratio_lt {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n))
    (hE : ∀ i, 0 ≤ E i) (hS : ∀ i ∈ S, ∀ j ∉ S, E j ≤ E i)
    (hex : ∃ i ∈ S, ∃ j ∉ S, 0 < E j ∧ E j < E i) :
    (∑ i ∈ S, E i) / (∑ j : Fin n, E j) < (∑ i ∈ S, E i ^ 2) / (∑ j : Fin n, E j ^ 2) := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hj₀_pos, hj₀_lt⟩ := hex
  have hsq_pos : 0 < ∑ j : Fin n, E j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hj₀_pos)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (E j)) (Finset.mem_univ j₀))
  have hsum_pos : 0 < ∑ j : Fin n, E j := sum_pos_of_nonneg_of_sum_sq_pos hE hsq_pos
  rw [div_lt_div_iff₀ hsum_pos hsq_pos, ← sub_pos, energy_squaring_cross_diff_eq]
  have hterm_nonneg : ∀ i ∈ S, ∀ j ∈ Finset.univ \ S, 0 ≤ E i * E j * (E i - E j) := by
    intro i hi j hj
    exact mul_nonneg (mul_nonneg (hE i) (hE j))
      (sub_nonneg.mpr (hS i hi j (Finset.mem_sdiff.mp hj).2))
  have hj₀_sdiff : j₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  have hterm_pos : 0 < E i₀ * E j₀ * (E i₀ - E j₀) :=
    mul_pos (mul_pos (hj₀_pos.trans hj₀_lt) hj₀_pos) (sub_pos.mpr hj₀_lt)
  have hinner_pos : 0 < ∑ j ∈ Finset.univ \ S, E i₀ * E j * (E i₀ - E j) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (hterm_nonneg i₀ hi₀) hj₀_sdiff)
  exact lt_of_lt_of_le hinner_pos
    (Finset.single_le_sum (fun i hi ↦ Finset.sum_nonneg (hterm_nonneg i hi)) hi₀)

/-- Sharpness of energy squaring under uniform token energies: when all tokens have equal energy,
the preserved-to-total energy ratio is unchanged by squaring. -/
theorem energy_squaring_preserved_ratio_eq_of_const {n : ℕ} (E : Fin n → ℝ)
    (S : Finset (Fin n)) (hconst : ∀ i j, E i = E j) :
    (∑ i ∈ S, E i) / (∑ j : Fin n, E j) = (∑ i ∈ S, E i ^ 2) / (∑ j : Fin n, E j ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i
    simp [hS]
  · set c := E ⟨0, hn⟩
    have hc_eq : ∀ i : Fin n, E i = c := fun i ↦ hconst i ⟨0, hn⟩
    simp_rw [hc_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rcases eq_or_ne c 0 with hc0 | hc
    · simp [hc0]
    · field_simp [hc]

/-- Sharpness of energy squaring when all discarded tokens have zero energy: for nonnegative `E`,
if `E j = 0` for every `j ∉ S`, then squaring leaves the preserved-to-total energy ratio
unchanged. -/
theorem energy_squaring_preserved_ratio_eq_of_discard_zero {n : ℕ} (E : Fin n → ℝ)
    (S : Finset (Fin n)) (hE : ∀ i, 0 ≤ E i) (hzero : ∀ j ∉ S, E j = 0) :
    (∑ i ∈ S, E i) / (∑ j : Fin n, E j) = (∑ i ∈ S, E i ^ 2) / (∑ j : Fin n, E j ^ 2) := by
  have hsum1 : ∑ j : Fin n, E j = ∑ i ∈ S, E i :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hzero j hj).symm
  have hsum2 : ∑ j : Fin n, E j ^ 2 = ∑ i ∈ S, E i ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hzero j hj]).symm
  rw [hsum1, hsum2]
  rcases eq_or_ne (∑ i ∈ S, E i) 0 with h0 | hne
  · have hpt : ∀ i ∈ S, E i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hE i).mp h0
    have hsq0 : ∑ i ∈ S, E i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hpt i hi]
    rw [h0, hsq0]
  · have hsq_pos : 0 < ∑ i ∈ S, E i ^ 2 := by
      by_contra hle
      push Not at hle
      have hsq0 : ∑ i ∈ S, E i ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg (E i))
      have hpt2 : ∀ i ∈ S, E i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (E i)).mp hsq0
      have h0 : ∑ i ∈ S, E i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ sq_eq_zero_iff.mp (hpt2 i hi)
      exact hne h0
    rw [div_self hne, div_self hsq_pos.ne']

/-! ### Quenching Schedule and Survival Modes -/

/-- Inverse-linear quenching schedule `T(τ) = T₀ / (1 + α * τ)` at quenching step `τ : ℕ`. -/
noncomputable def quenchingTemp (T₀ α : ℝ) (τ : ℕ) : ℝ :=
  T₀ / (1 + α * (τ : ℝ))

/-- Definitional unfolding of `quenchingTemp`. -/
theorem quenchingTemp_def (T₀ α : ℝ) (τ : ℕ) :
    quenchingTemp T₀ α τ = T₀ / (1 + α * (τ : ℝ)) :=
  rfl

/-- At quenching step `τ = 0`, temperature equals the initial temperature `T₀`. -/
@[simp, grind =]
theorem quenchingTemp_zero (T₀ α : ℝ) : quenchingTemp T₀ α 0 = T₀ := by
  simp [quenchingTemp_def]

/-- For `0 < T₀` and `0 ≤ α`, the quenching temperature is strictly positive at every step `τ`. -/
theorem quenchingTemp_pos {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 ≤ α) (τ : ℕ) :
    0 < quenchingTemp T₀ α τ := by
  rw [quenchingTemp_def]
  positivity

/-- For `0 ≤ T₀` and `0 ≤ α`, the quenching temperature never exceeds `T₀`. -/
theorem quenchingTemp_le_init {T₀ α : ℝ} (hT₀ : 0 ≤ T₀) (hα : 0 ≤ α) (τ : ℕ) :
    quenchingTemp T₀ α τ ≤ T₀ := by
  rw [quenchingTemp_def]
  exact div_le_self hT₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) τ])

/-- For `0 < T₀` and `0 < α`, `quenchingTemp T₀ α` is strictly decreasing in `τ`. -/
theorem quenchingTemp_strictAnti {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 < α) :
    StrictAnti (quenchingTemp T₀ α) := by
  intro τ₁ τ₂ hτ
  rw [quenchingTemp_def, quenchingTemp_def]
  exact div_lt_div_of_pos_left hT₀ (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hτ) hα) 1)

/-- For `0 < α`, the quenching temperature converges to `0` as `τ → ∞`. -/
theorem tendsto_quenchingTemp_zero (T₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (quenchingTemp T₀ α) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun τ : ℕ ↦ α * (τ : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun τ : ℕ ↦ 1 + α * (τ : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop hmul
  have hinv : Filter.Tendsto (fun τ : ℕ ↦ (1 + α * (τ : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hfn : quenchingTemp T₀ α = fun τ : ℕ ↦ T₀ * (1 + α * (τ : ℝ))⁻¹ := by
    ext τ
    rw [quenchingTemp_def, div_eq_mul_inv]
  rw [hfn]
  simpa using (tendsto_const_nhds (x := T₀)).mul hinv

/-- Deterministic survival token count `⌈n * (T / T₀)⌉` at temperature `T` and initial temperature
`T₀`. -/
noncomputable def detSurvivalCount (n : ℕ) (T₀ T : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) * (T / T₀))

/-- Definitional unfolding of `detSurvivalCount`. -/
theorem detSurvivalCount_def (n : ℕ) (T₀ T : ℝ) :
    detSurvivalCount n T₀ T = Nat.ceil ((n : ℝ) * (T / T₀)) :=
  rfl

/-- At `T = T₀` with `T₀ ≠ 0`, the deterministic survival count equals `n`. -/
@[simp, grind =]
theorem detSurvivalCount_self_temp (n : ℕ) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) :
    detSurvivalCount n T₀ T₀ = n := by
  rw [detSurvivalCount_def, div_self hT₀, mul_one, Nat.ceil_natCast]

/-- Deterministic survival count is monotone in temperature `T` when `0 < T₀`. -/
theorem detSurvivalCount_mono_temp (n : ℕ) {T₀ T₁ T₂ : ℝ} (hT₀ : 0 < T₀) (hT : T₁ ≤ T₂) :
    detSurvivalCount n T₀ T₁ ≤ detSurvivalCount n T₀ T₂ := by
  rw [detSurvivalCount_def, detSurvivalCount_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT hT₀.le)
    (Nat.cast_nonneg n))

/-- When `0 < T₀` and `T ≤ T₀`, the deterministic survival count never exceeds `n`. -/
theorem detSurvivalCount_le (n : ℕ) {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : T ≤ T₀) :
    detSurvivalCount n T₀ T ≤ n := by
  simpa [detSurvivalCount_self_temp n hT₀.ne'] using detSurvivalCount_mono_temp n hT₀ hT

/-- For a nonempty prompt (`0 < n`) and positive temperatures `0 < T₀`, `0 < T`, at least one token
survives deterministic selection. -/
theorem detSurvivalCount_pos {n : ℕ} (hn : 0 < n) {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    0 < detSurvivalCount n T₀ T := by
  rw [detSurvivalCount_def, Nat.ceil_pos]
  positivity

/-- Deterministic surviving token index set selecting the top `detSurvivalCount n T₀ T` tokens by
descending energy. -/
noncomputable def detSurvivalSet {n : ℕ} (E : Fin n → ℝ) (T₀ T : ℝ) : Finset (Fin n) :=
  topKIndices E (detSurvivalCount n T₀ T)

/-- Definitional unfolding of `detSurvivalSet`. -/
theorem detSurvivalSet_def {n : ℕ} (E : Fin n → ℝ) (T₀ T : ℝ) :
    detSurvivalSet E T₀ T = topKIndices E (detSurvivalCount n T₀ T) :=
  rfl

/-- At `T = T₀` with `T₀ ≠ 0`, all `n` tokens survive deterministic selection. -/
@[simp, grind =]
theorem detSurvivalSet_self_temp {n : ℕ} (E : Fin n → ℝ) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) :
    detSurvivalSet E T₀ T₀ = Finset.univ := by
  rw [detSurvivalSet_def, detSurvivalCount_self_temp n hT₀]
  exact topKIndices_univ_of_le E le_rfl

/-- At quenching step `τ = 0` with `T₀ ≠ 0`, all `n` tokens survive deterministic selection. -/
theorem detSurvivalSet_zero_step {n : ℕ} (E : Fin n → ℝ) {T₀ : ℝ} (α : ℝ) (hT₀ : T₀ ≠ 0) :
    detSurvivalSet E T₀ (quenchingTemp T₀ α 0) = Finset.univ := by
  simp [hT₀]

/-- Boltzmann survival probability `exp(-E / (kB * T))` for a token of energy `E` at temperature
`T` and Boltzmann constant `kB`. -/
noncomputable def boltzmannSurvivalProb (kB T E : ℝ) : ℝ :=
  Real.exp (-E / (kB * T))

/-- Definitional unfolding of `boltzmannSurvivalProb`. -/
theorem boltzmannSurvivalProb_def (kB T E : ℝ) :
    boltzmannSurvivalProb kB T E = Real.exp (-E / (kB * T)) :=
  rfl

/-- Boltzmann survival probability is strictly positive. -/
theorem boltzmannSurvivalProb_pos (kB T E : ℝ) : 0 < boltzmannSurvivalProb kB T E :=
  Real.exp_pos _

/-- Boltzmann survival probability is nonnegative. -/
theorem boltzmannSurvivalProb_nonneg (kB T E : ℝ) : 0 ≤ boltzmannSurvivalProb kB T E :=
  (boltzmannSurvivalProb_pos kB T E).le

/-- For nonnegative energy `E ≥ 0`, Boltzmann constant `kB ≥ 0`, and temperature `T ≥ 0`,
Boltzmann survival probability is at most `1`. -/
theorem boltzmannSurvivalProb_le_one {kB T E : ℝ} (hE : 0 ≤ E) (hkB : 0 ≤ kB) (hT : 0 ≤ T) :
    boltzmannSurvivalProb kB T E ≤ 1 := by
  rw [boltzmannSurvivalProb_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) (mul_nonneg hkB hT)

/-- For `0 ≤ E`, `0 < kB`, and `0 < T₁ ≤ T₂`, Boltzmann survival probability is monotone in `T`. -/
theorem boltzmannSurvivalProb_mono_temp {kB E : ℝ} (hE : 0 ≤ E) (hkB : 0 < kB)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    boltzmannSurvivalProb kB T₁ E ≤ boltzmannSurvivalProb kB T₂ E := by
  rw [boltzmannSurvivalProb_def, boltzmannSurvivalProb_def, Real.exp_le_exp, neg_div, neg_div]
  exact neg_le_neg
    (div_le_div_of_nonneg_left hE (mul_pos hkB hT₁) (mul_le_mul_of_nonneg_left hT hkB.le))

/-- For `0 < E`, `0 < kB`, and `0 < T₁ < T₂`, Boltzmann survival probability is strictly increasing
in `T`. -/
theorem boltzmannSurvivalProb_strictMono_temp {kB E : ℝ} (hE : 0 < E) (hkB : 0 < kB)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    boltzmannSurvivalProb kB T₁ E < boltzmannSurvivalProb kB T₂ E := by
  rw [boltzmannSurvivalProb_def, boltzmannSurvivalProb_def, Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg
    (div_lt_div_of_pos_left hE (mul_pos hkB hT₁) (mul_lt_mul_of_pos_left hT hkB))

/-- Expected number of surviving tokens `∑ i, exp(-E i / (kB * T))` under independent Boltzmann
sampling. -/
noncomputable def boltzmannExpectedCount {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ) : ℝ :=
  ∑ i : Fin n, boltzmannSurvivalProb kB T (E i)

/-- Definitional unfolding of `boltzmannExpectedCount`. -/
theorem boltzmannExpectedCount_def {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ) :
    boltzmannExpectedCount E kB T = ∑ i : Fin n, boltzmannSurvivalProb kB T (E i) :=
  rfl

/-- Independent product Bernoulli probability mass function on survival masks `Fin n → Bool` with
marginal survival probabilities `boltzmannSurvivalProb kB T (E i)`. -/
noncomputable def boltzmannSurvivalPMF {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ)
    (hE : ∀ i, 0 ≤ E i) (hkB : 0 < kB) (hT : 0 < T) : PMF (Fin n → Bool) :=
  ProbabilityTheory.prodPMF fun i : Fin n ↦
    PMF.ofFintype
      (fun b : Bool ↦
        ENNReal.ofReal (if b then boltzmannSurvivalProb kB T (E i) else
          1 - boltzmannSurvivalProb kB T (E i)))
      (by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (boltzmannSurvivalProb_nonneg kB T (E i))
          (sub_nonneg.mpr (boltzmannSurvivalProb_le_one (hE i) hkB.le hT.le)),
          add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `boltzmannSurvivalPMF`. -/
theorem boltzmannSurvivalPMF_def {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ)
    (hE : ∀ i, 0 ≤ E i) (hkB : 0 < kB) (hT : 0 < T) :
    boltzmannSurvivalPMF E kB T hE hkB hT =
      ProbabilityTheory.prodPMF fun i : Fin n ↦
        PMF.ofFintype
          (fun b : Bool ↦
            ENNReal.ofReal (if b then boltzmannSurvivalProb kB T (E i) else
              1 - boltzmannSurvivalProb kB T (E i)))
          (by
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
            rw [← ENNReal.ofReal_add (boltzmannSurvivalProb_nonneg kB T (E i))
              (sub_nonneg.mpr (boltzmannSurvivalProb_le_one (hE i) hkB.le hT.le)),
              add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `boltzmannSurvivalPMF` on a survival mask `s : Fin n → Bool`. -/
@[simp, grind =]
theorem boltzmannSurvivalPMF_apply {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ)
    (hE : ∀ i, 0 ≤ E i) (hkB : 0 < kB) (hT : 0 < T) (s : Fin n → Bool) :
    boltzmannSurvivalPMF E kB T hE hkB hT s =
      ∏ i : Fin n, ENNReal.ofReal
        (if s i then boltzmannSurvivalProb kB T (E i) else
          1 - boltzmannSurvivalProb kB T (E i)) := by
  rw [boltzmannSurvivalPMF_def, ProbabilityTheory.prodPMF_apply]
  rfl

/-- `boltzmannExpectedCount` equals the exact expectation of the surviving token count under the
product Bernoulli distribution `boltzmannSurvivalPMF`. -/
theorem boltzmannExpectedCount_eq_expectation {n : ℕ} (E : Fin n → ℝ) (kB T : ℝ)
    (hE : ∀ i, 0 ≤ E i) (hkB : 0 < kB) (hT : 0 < T) :
    boltzmannExpectedCount E kB T =
      ∑ s : Fin n → Bool, (boltzmannSurvivalPMF E kB T hE hkB hT s).toReal *
        ((Finset.univ.filter fun i ↦ s i).card : ℝ) := by
  let P : Fin n → PMF Bool := fun i ↦
    PMF.ofFintype
      (fun b : Bool ↦
        ENNReal.ofReal (if b then boltzmannSurvivalProb kB T (E i) else
          1 - boltzmannSurvivalProb kB T (E i)))
      (by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (boltzmannSurvivalProb_nonneg kB T (E i))
          (sub_nonneg.mpr (boltzmannSurvivalProb_le_one (hE i) hkB.le hT.le)),
          add_sub_cancel, ENNReal.ofReal_one])
  have hcoord : ∀ i : Fin n, boltzmannSurvivalProb kB T (E i) =
      ∑ s : Fin n → Bool, (ProbabilityTheory.prodPMF P s).toReal *
        (if s i then (1 : ℝ) else 0) := by
    intro i
    have hm : (ProbabilityTheory.prodPMF P).map (fun s : Fin n → Bool ↦ s i) = P i :=
      ProbabilityTheory.map_eval_prodPMF P i
    have hpi : (P i true).toReal = boltzmannSurvivalProb kB T (E i) := by
      simp [P, boltzmannSurvivalProb_nonneg]
    rw [← hpi, ← hm, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ ↦ by
        split_ifs
        · exact (ProbabilityTheory.prodPMF P).apply_ne_top s
        · simp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases s i <;> simp
  rw [boltzmannExpectedCount_def]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum]
  change (ProbabilityTheory.prodPMF P s).toReal * (∑ i : Fin n, if s i then (1 : ℝ) else 0) =
    (ProbabilityTheory.prodPMF P s).toReal * ((Finset.univ.filter fun i ↦ s i).card : ℝ)
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

/-- **Quenching Monotonicity (Deterministic Mode)**: for `0 < T₀` and `0 < α`, the deterministic
surviving token set `detSurvivalSet E T₀ (quenchingTemp T₀ α τ)` is antitone in `τ`. -/
theorem detSurvivalSet_antitone {n : ℕ} (E : Fin n → ℝ) {T₀ α : ℝ}
    (hT₀ : 0 < T₀) (hα : 0 < α) :
    Antitone (fun τ ↦ detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) := by
  intro τ₁ τ₂ hτ
  exact topKIndices_mono E
    (detSurvivalCount_mono_temp n hT₀ ((quenchingTemp_strictAnti hT₀ hα).antitone hτ))

/-- **Quenching Monotonicity (Boltzmann Mode)**: for `0 < T₀`, `0 < α`, `0 < kB`, nonnegative
energies `E`, and at least one strictly positive token energy `0 < E i`, the expected Boltzmann
survival count is strictly decreasing in `τ`. -/
theorem boltzmannExpectedCount_strictAnti {n : ℕ} (E : Fin n → ℝ) {T₀ α kB : ℝ}
    (hT₀ : 0 < T₀) (hα : 0 < α) (hkB : 0 < kB)
    (hE : ∀ i, 0 ≤ E i) (hE_pos : ∃ i, 0 < E i) :
    StrictAnti (fun τ ↦ boltzmannExpectedCount E kB (quenchingTemp T₀ α τ)) := by
  intro τ₁ τ₂ hτ
  dsimp only
  rw [boltzmannExpectedCount_def, boltzmannExpectedCount_def]
  have hT₂ : 0 < quenchingTemp T₀ α τ₂ := quenchingTemp_pos hT₀ hα.le τ₂
  have hT_lt : quenchingTemp T₀ α τ₂ < quenchingTemp T₀ α τ₁ :=
    quenchingTemp_strictAnti hT₀ hα hτ
  obtain ⟨i₀, hi₀⟩ := hE_pos
  exact Finset.sum_lt_sum
    (fun i _ ↦ boltzmannSurvivalProb_mono_temp (hE i) hkB hT₂ hT_lt.le)
    ⟨i₀, Finset.mem_univ i₀, boltzmannSurvivalProb_strictMono_temp hi₀ hkB hT₂ hT_lt⟩

/-! ### Energy-Weighted Similarity, Fidelity Lower Bound, and Termination -/

/-- Energy-weighted token similarity `S_E(P, Ptilde)` defined via multiset token count overlap
over vocabulary `vocab`. -/
noncomputable def energySimilarity {V : Type*} [DecidableEq V] (vocab : Finset V)
    (E_tok : V → ℝ) (P Ptilde : List V) : ℝ :=
  (∑ t ∈ vocab, ((min (P.count t) (Ptilde.count t) : ℕ) : ℝ) * E_tok t) /
    (∑ t ∈ vocab, ((P.count t : ℕ) : ℝ) * E_tok t)

/-- Definitional unfolding of `energySimilarity`. -/
theorem energySimilarity_def {V : Type*} [DecidableEq V] (vocab : Finset V)
    (E_tok : V → ℝ) (P Ptilde : List V) :
    energySimilarity vocab E_tok P Ptilde =
      (∑ t ∈ vocab, ((min (P.count t) (Ptilde.count t) : ℕ) : ℝ) * E_tok t) /
        (∑ t ∈ vocab, ((P.count t : ℕ) : ℝ) * E_tok t) :=
  rfl

/-- Subset energy similarity `(∑ i ∈ S, E i) / (∑ i : Fin n, E i)` measuring the fraction of
total prompt energy retained by index subset `S`. -/
noncomputable def subsetEnergySimilarity {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, E i) / (∑ i : Fin n, E i)

/-- Definitional unfolding of `subsetEnergySimilarity`. -/
theorem subsetEnergySimilarity_def {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) :
    subsetEnergySimilarity E S = (∑ i ∈ S, E i) / (∑ i : Fin n, E i) :=
  rfl

/-- Retaining no tokens yields zero subset energy similarity. -/
@[simp, grind =]
theorem subsetEnergySimilarity_empty {n : ℕ} (E : Fin n → ℝ) :
    subsetEnergySimilarity E ∅ = 0 := by
  simp [subsetEnergySimilarity_def]

/-- Retaining all tokens yields unit subset energy similarity whenever total energy is nonzero. -/
@[simp, grind =]
theorem subsetEnergySimilarity_univ {n : ℕ} (E : Fin n → ℝ) (hE : ∑ i : Fin n, E i ≠ 0) :
    subsetEnergySimilarity E Finset.univ = 1 := by
  rw [subsetEnergySimilarity_def, div_self hE]

/-- For nonnegative energies, `subsetEnergySimilarity E` is monotone under subset inclusion. -/
theorem subsetEnergySimilarity_mono {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) :
    subsetEnergySimilarity E S₁ ≤ subsetEnergySimilarity E S₂ := by
  rw [subsetEnergySimilarity_def, subsetEnergySimilarity_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ hE i)
    (Finset.sum_nonneg fun i _ ↦ hE i)

/-- For nonnegative energies, `subsetEnergySimilarity` is nonnegative. -/
theorem subsetEnergySimilarity_nonneg {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    (S : Finset (Fin n)) : 0 ≤ subsetEnergySimilarity E S := by
  rw [subsetEnergySimilarity_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hE i) (Finset.sum_nonneg fun i _ ↦ hE i)

/-- For nonnegative energies, `subsetEnergySimilarity` never exceeds `1`. -/
theorem subsetEnergySimilarity_le_one {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    (S : Finset (Fin n)) : subsetEnergySimilarity E S ≤ 1 := by
  rcases eq_or_ne (∑ i : Fin n, E i) 0 with h0 | hne
  · rw [subsetEnergySimilarity_def, h0, div_zero]
    exact zero_le_one
  · calc
      subsetEnergySimilarity E S ≤ subsetEnergySimilarity E Finset.univ :=
        subsetEnergySimilarity_mono E hE (Finset.subset_univ S)
      _ = 1 := subsetEnergySimilarity_univ E hne

/-- Under uniform nonzero token energies, `subsetEnergySimilarity E S` equals the kept token
fraction `S.card / n`. -/
theorem subsetEnergySimilarity_of_const {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (S : Finset (Fin n)) :
    subsetEnergySimilarity (fun _ : Fin n ↦ c) S = (S.card : ℝ) / (n : ℝ) := by
  rw [subsetEnergySimilarity_def, Finset.sum_const, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hc]

private lemma sum_count_mul_eq_map_sum {V : Type*} [DecidableEq V] (vocab : Finset V)
    (E_tok : V → ℝ) :
    ∀ L : List V, (∀ t ∈ L, t ∈ vocab) →
      ∑ t ∈ vocab, ((L.count t : ℕ) : ℝ) * E_tok t = (L.map E_tok).sum
  | [], _ => by simp
  | a :: L, hL => by
    have ha : a ∈ vocab := hL a (List.mem_cons_self)
    have hL' : ∀ t ∈ L, t ∈ vocab := fun t ht ↦ hL t (List.mem_cons_of_mem a ht)
    have ih := sum_count_mul_eq_map_sum vocab E_tok L hL'
    have hterm : ∀ t ∈ vocab, (((a :: L).count t : ℕ) : ℝ) * E_tok t =
        ((L.count t : ℕ) : ℝ) * E_tok t + (if t = a then E_tok a else 0) := by
      intro t _
      rw [List.count_cons]
      by_cases hta : t = a
      · subst hta
        simp [Nat.cast_add, add_mul]
      · have hbeq : (a == t) = false := beq_false_of_ne (Ne.symm hta)
        simp [hta, hbeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq' vocab a (fun _ ↦ E_tok a), List.map_cons, List.sum_cons, add_comm]
    simp [ha]

/-- For any sublist `Ptilde` of a vocabulary-supported prompt `P`, `energySimilarity` reduces to
the ratio of mapped token energy sums `(Ptilde.map E_tok).sum / (P.map E_tok).sum`. -/
theorem energySimilarity_sublist_eq {V : Type*} [DecidableEq V] (vocab : Finset V)
    (E_tok : V → ℝ) {P Ptilde : List V} (hsub : Ptilde.Sublist P) (hP : ∀ t ∈ P, t ∈ vocab) :
    energySimilarity vocab E_tok P Ptilde = (Ptilde.map E_tok).sum / (P.map E_tok).sum := by
  have hPtilde : ∀ t ∈ Ptilde, t ∈ vocab := fun t ht ↦ hP t (hsub.mem ht)
  have hmin : ∀ t ∈ vocab, ((min (P.count t) (Ptilde.count t) : ℕ) : ℝ) * E_tok t =
      ((Ptilde.count t : ℕ) : ℝ) * E_tok t := by
    intro t _
    rw [min_eq_right (hsub.count_le t)]
  rw [energySimilarity_def, Finset.sum_congr rfl hmin,
    sum_count_mul_eq_map_sum vocab E_tok Ptilde hPtilde,
    sum_count_mul_eq_map_sum vocab E_tok P hP]

/-- Filtering prompt `(List.finRange n).map p` to positions in `S : Finset (Fin n)` yields
`energySimilarity` equal to `subsetEnergySimilarity (fun i ↦ E_tok (p i)) S`. -/
theorem energySimilarity_filter_finRange_eq {n : ℕ} {V : Type*} [DecidableEq V]
    (vocab : Finset V) (E_tok : V → ℝ) (p : Fin n → V) (hp : ∀ i, p i ∈ vocab)
    (S : Finset (Fin n)) :
    energySimilarity vocab E_tok ((List.finRange n).map p)
        (((List.finRange n).filter (· ∈ S)).map p) =
      subsetEnergySimilarity (fun i ↦ E_tok (p i)) S := by
  have hsub : (((List.finRange n).filter (· ∈ S)).map p).Sublist ((List.finRange n).map p) :=
    (List.filter_sublist).map p
  have hP : ∀ t ∈ (List.finRange n).map p, t ∈ vocab := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    exact hp i
  rw [energySimilarity_sublist_eq vocab E_tok hsub hP, List.map_map, List.map_map]
  have hden : ((List.finRange n).map (E_tok ∘ p)).sum = ∑ i : Fin n, E_tok (p i) := by
    rw [← Fin.sum_univ_def]
    rfl
  have hnodup : ((List.finRange n).filter (· ∈ S)).Nodup := (List.nodup_finRange n).filter _
  have htoFinset : ((List.finRange n).filter (· ∈ S)).toFinset = S := by
    ext i
    simp
  have hnum : (((List.finRange n).filter (· ∈ S)).map (E_tok ∘ p)).sum =
      ∑ i ∈ S, E_tok (p i) := by
    rw [← List.sum_toFinset (E_tok ∘ p) hnodup, htoFinset]
    rfl
  rw [hnum, hden, subsetEnergySimilarity_def]

/-- Mean energy `(∑ i ∈ S, E i) / (S.card : ℝ)` of the surviving token subset `S`. -/
noncomputable def meanKeptEnergy {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, E i) / (S.card : ℝ)

/-- Definitional unfolding of `meanKeptEnergy`. -/
theorem meanKeptEnergy_def {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) :
    meanKeptEnergy E S = (∑ i ∈ S, E i) / (S.card : ℝ) :=
  rfl

/-- **Fidelity Lower Bound (Ratio Form)**: at quenching step `τ`, the survival fraction
`T(τ) / T₀` times the kept-to-all mean energy ratio never exceeds `subsetEnergySimilarity`. -/
theorem fidelity_lower_bound_ratio {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 ≤ α) (τ : ℕ) :
    (quenchingTemp T₀ α τ / T₀) *
        (meanKeptEnergy E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) / meanEnergy E) ≤
      subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) := by
  set T := quenchingTemp T₀ α τ
  set S := detSurvivalSet E T₀ T
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i
    simp [S, hS, meanKeptEnergy_def, meanEnergy_def, subsetEnergySimilarity_def]
  · rcases eq_or_ne (∑ i : Fin n, E i) 0 with hsum0 | hsum_ne
    · have hpt : ∀ i ∈ (Finset.univ : Finset (Fin n)), E i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hE i).mp hsum0
      have hS0 : ∑ i ∈ S, E i = 0 := Finset.sum_eq_zero fun i _ ↦ hpt i (Finset.mem_univ i)
      simp [meanKeptEnergy_def, meanEnergy_def, subsetEnergySimilarity_def, hsum0, hS0]
    · have hT_pos : 0 < T := quenchingTemp_pos hT₀ hα τ
      have hT_le : T ≤ T₀ := quenchingTemp_le_init hT₀.le hα τ
      have hk_le : detSurvivalCount n T₀ T ≤ n := detSurvivalCount_le n hT₀ hT_le
      have hk_pos : 0 < detSurvivalCount n T₀ T := detSurvivalCount_pos hn hT₀ hT_pos
      have hcard : S.card = detSurvivalCount n T₀ T := by
        dsimp only [S]
        rw [detSurvivalSet_def, topKIndices_card, min_eq_left hk_le]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_real_pos : (0 : ℝ) < detSurvivalCount n T₀ T := Nat.cast_pos.mpr hk_pos
      have hsum_pos : 0 < ∑ i : Fin n, E i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hE i) hsum_ne.symm
      have hfrac_le : (n : ℝ) * (T / T₀) / (detSurvivalCount n T₀ T : ℝ) ≤ 1 := by
        rw [div_le_one hk_real_pos, detSurvivalCount_def]
        exact Nat.le_ceil _
      have hsim_nonneg : 0 ≤ subsetEnergySimilarity E S := subsetEnergySimilarity_nonneg E hE S
      have hid : (T / T₀) * (meanKeptEnergy E S / meanEnergy E) =
          ((n : ℝ) * (T / T₀) / (detSurvivalCount n T₀ T : ℝ)) * subsetEnergySimilarity E S := by
        rw [meanKeptEnergy_def, meanEnergy_def, subsetEnergySimilarity_def, hcard]
        field_simp
      rw [hid]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac_le hsim_nonneg

/-- The mean energy of tokens selected by deterministic quenching is at least the overall prompt
mean energy. -/
theorem kept_mean_ge_all_mean {n : ℕ} (E : Fin n → ℝ) {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 ≤ α)
    (τ : ℕ) :
    meanEnergy E ≤ meanKeptEnergy E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) := by
  set T := quenchingTemp T₀ α τ
  set k := detSurvivalCount n T₀ T
  set S := detSurvivalSet E T₀ T
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i
    simp [S, hS, meanKeptEnergy_def, meanEnergy_def]
  · have hT_pos : 0 < T := quenchingTemp_pos hT₀ hα τ
    have hk_pos : 0 < k := detSurvivalCount_pos hn hT₀ hT_pos
    have hcard_pos : 0 < S.card := by
      dsimp only [S]
      rw [detSurvivalSet_def, topKIndices_card]
      exact lt_min hk_pos hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hcard_pos
    rw [meanEnergy_def, meanKeptEnergy_def, div_le_div_iff₀ hn_pos hS_pos]
    have hdouble : (S.card : ℝ) * (∑ j ∈ Finset.univ \ S, E j) ≤
        ((Finset.univ \ S).card : ℝ) * (∑ i ∈ S, E i) := by
      have hle_sum : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, E j ≤
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, E i :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          topKIndices_ge_of_notMem E k hi (Finset.mem_sdiff.mp hj).2
      simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        mul_comm (∑ _ ∈ _, _)] using hle_sum
    have hsplit_sum : ∑ j : Fin n, E j = (∑ i ∈ S, E i) + ∑ j ∈ Finset.univ \ S, E j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hsplit_card : (n : ℝ) = (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) := by
      have hc : (Finset.univ \ S).card + S.card = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_fin]
      exact_mod_cast hc.symm.trans (add_comm _ _)
    rw [hsplit_sum, hsplit_card]
    linarith

/-- **Fidelity Lower Bound (Fraction Form)**: for nonnegative energies with positive total energy,
the energy-weighted similarity at quenching step `τ` is at least the survival fraction
`quenchingTemp T₀ α τ / T₀`. -/
theorem fidelity_lower_bound_fraction {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hsum : 0 < ∑ i : Fin n, E i) {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 ≤ α) (τ : ℕ) :
    quenchingTemp T₀ α τ / T₀ ≤
      subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) := by
  have hn : 0 < n := by
    by_contra hle
    push Not at hle
    obtain rfl : n = 0 := Nat.le_zero.mp hle
    simp at hsum
  have hmean_pos : 0 < meanEnergy E := div_pos hsum (Nat.cast_pos.mpr hn)
  have hratio_ge :
      1 ≤ meanKeptEnergy E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) / meanEnergy E :=
    (one_le_div hmean_pos).mpr (kept_mean_ge_all_mean E hT₀ hα τ)
  have hf_nonneg : 0 ≤ quenchingTemp T₀ α τ / T₀ :=
    div_nonneg (quenchingTemp_pos hT₀ hα τ).le hT₀.le
  calc
    quenchingTemp T₀ α τ / T₀
        = (quenchingTemp T₀ α τ / T₀) * 1 := (mul_one _).symm
    _ ≤ (quenchingTemp T₀ α τ / T₀) *
          (meanKeptEnergy E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) / meanEnergy E) :=
        mul_le_mul_of_nonneg_left hratio_ge hf_nonneg
    _ ≤ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) :=
        fidelity_lower_bound_ratio E hE hT₀ hα τ

/-- For nonnegative energies, `0 < T₀`, and `0 < α`, `subsetEnergySimilarity` along the
deterministic quenching schedule is antitone in `τ`. -/
theorem subsetEnergySimilarity_detSurvival_antitone {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    {T₀ α : ℝ} (hT₀ : 0 < T₀) (hα : 0 < α) :
    Antitone (fun τ ↦ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ))) :=
  fun _ _ hτ ↦ subsetEnergySimilarity_mono E hE (detSurvivalSet_antitone E hT₀ hα hτ)

/-- **Bounded Termination Guarantee**: for any step horizon `τMax : ℕ` and threshold `θ ≤ 1`,
when `E` has nonzero total energy and `T₀ ≠ 0`, there exists a largest step `τ* ≤ τMax` at which
`subsetEnergySimilarity` is at least `θ`. -/
theorem termination_guarantee_bounded {n : ℕ} (E : Fin n → ℝ) (hsum : ∑ i : Fin n, E i ≠ 0)
    {T₀ : ℝ} (α : ℝ) (hT₀ : T₀ ≠ 0) {θ : ℝ} (hθ : θ ≤ 1) (τMax : ℕ) :
    ∃ τStar : ℕ, τStar ≤ τMax ∧
      θ ≤ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τStar)) ∧
      ∀ τ : ℕ, τ ≤ τMax →
        θ ≤ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) → τ ≤ τStar := by
  classical
  let sim : ℕ → ℝ := fun τ ↦ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ))
  let valid : Finset ℕ := (Finset.range (τMax + 1)).filter fun τ ↦ θ ≤ sim τ
  have h0_mem : 0 ∈ valid := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ τMax, ?_⟩
    dsimp only [sim]
    rwa [detSurvivalSet_zero_step E α hT₀, subsetEnergySimilarity_univ E hsum]
  have hne : valid.Nonempty := ⟨0, h0_mem⟩
  refine ⟨valid.max' hne, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (valid.max'_mem hne)).1)
  · exact (Finset.mem_filter.mp (valid.max'_mem hne)).2
  · intro τ hτ_le hτ_sim
    exact Finset.le_max' valid τ
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hτ_le), hτ_sim⟩)

private lemma sum_topK_one_eq_sup' {n : ℕ} [NeZero n] (E : Fin n → ℝ) :
    ∑ i ∈ topKIndices E 1, E i = Finset.univ.sup' Finset.univ_nonempty E := by
  have hn : 1 ≤ n := NeZero.pos n
  have hcard : (topKIndices E 1).card = 1 := by
    rw [topKIndices_card, min_eq_left hn]
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  rw [hi₀, Finset.sum_singleton]
  refine le_antisymm (Finset.le_sup' E (Finset.mem_univ i₀)) ?_
  refine Finset.sup'_le Finset.univ_nonempty E fun j _ ↦ ?_
  have hmax := topKIndices_maximizes_sum E 1 {j} (by simp [min_eq_left hn])
  simpa [hi₀] using hmax

/-- **Unbounded Termination Guarantee**: when the highest single-token energy fraction strictly
exceeds `θ` and `θ ≤ 1` with `0 < α`, quenching terminates globally at a unique largest step
`τ* : ℕ` where `subsetEnergySimilarity` is at least `θ`, and drops strictly below `θ` for all
`τ > τ*`. -/
theorem termination_guarantee_unbounded {n : ℕ} [NeZero n] (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hsum : 0 < ∑ i : Fin n, E i) {T₀ α θ : ℝ} (hT₀ : 0 < T₀) (hα : 0 < α)
    (hθ_low : (Finset.univ.sup' Finset.univ_nonempty E) / (∑ i : Fin n, E i) < θ)
    (hθ_high : θ ≤ 1) :
    ∃ τStar : ℕ,
      θ ≤ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τStar)) ∧
      ∀ τ : ℕ, τStar < τ →
        subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) < θ := by
  let sim : ℕ → ℝ := fun τ ↦ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ))
  have hsim_anti : Antitone sim := subsetEnergySimilarity_detSurvival_antitone E hE hT₀ hα
  obtain ⟨τMax, hτMax⟩ : ∃ τMax : ℕ, (n : ℝ) ≤ 1 + α * (τMax : ℝ) := by
    obtain ⟨τMax, hτMax⟩ := exists_nat_gt ((n : ℝ) / α)
    refine ⟨τMax, ?_⟩
    have hmul : (n : ℝ) < α * (τMax : ℝ) := (div_lt_iff₀' hα).mp hτMax
    linarith
  have hcount_max : detSurvivalCount n T₀ (quenchingTemp T₀ α τMax) = 1 := by
    have hden_pos : 0 < 1 + α * (τMax : ℝ) := by positivity
    have hfrac_le : (n : ℝ) * (quenchingTemp T₀ α τMax / T₀) ≤ 1 := by
      rw [quenchingTemp_def, div_div_cancel_left₀ hT₀.ne', ← div_eq_mul_inv]
      exact (div_le_one hden_pos).mpr hτMax
    have hle1 : detSurvivalCount n T₀ (quenchingTemp T₀ α τMax) ≤ 1 := by
      rw [detSurvivalCount_def]
      exact Nat.ceil_le.mpr (by simpa using hfrac_le)
    have hge1 : 1 ≤ detSurvivalCount n T₀ (quenchingTemp T₀ α τMax) :=
      detSurvivalCount_pos (NeZero.pos n) hT₀ (quenchingTemp_pos hT₀ hα.le τMax)
    exact le_antisymm hle1 hge1
  have hsim_max : sim τMax < θ := by
    have hset : detSurvivalSet E T₀ (quenchingTemp T₀ α τMax) = topKIndices E 1 := by
      rw [detSurvivalSet_def, hcount_max]
    simpa [sim, hset, subsetEnergySimilarity_def, sum_topK_one_eq_sup' E] using hθ_low
  obtain ⟨τStar, hτStar_le, hτStar_ge, hτStar_max⟩ :=
    termination_guarantee_bounded E hsum.ne' α hT₀.ne' hθ_high τMax
  refine ⟨τStar, hτStar_ge, fun τ hτ_gt ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hτ_le_max : τ ≤ τMax := by
    by_contra hgt_max
    push Not at hgt_max
    have hlt := (hsim_anti hgt_max.le).trans_lt hsim_max
    exact hlt.not_ge hnot
  exact hτ_gt.not_ge (hτStar_max τ hτ_le_max hnot)

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

/-- Non-vacuity witness for strict energy-squared variance amplification and strict
preserved-to-total energy ratio increase on a four-token prompt. -/
theorem exists_energy_squaring_strict_amplification :
    ∃ (n : ℕ) (E : Fin n → ℝ) (S : Finset (Fin n)),
      0 < n ∧ (∀ i, 0 ≤ E i) ∧ meanEnergy E ≠ 0 ∧
      1 < ((∑ i : Fin n, E i ^ 2) / (n : ℝ)) / (meanEnergy E ^ 2) ∧
      (∑ i ∈ S, E i) / (∑ j : Fin n, E j) <
        (∑ i ∈ S, E i ^ 2) / (∑ j : Fin n, E j ^ 2) := by
  let E : Fin 4 → ℝ := ![0.8, 0.6, 0.2, 0.1]
  let S : Finset (Fin 4) := {0, 1}
  have hE : ∀ i, 0 ≤ E i := by
    intro i
    fin_cases i <;> norm_num [E]
  have hmean : meanEnergy E = 1.7 / 4 := by
    rw [meanEnergy_def, Fin.sum_univ_four]
    norm_num [E]
  have hmean_ne : meanEnergy E ≠ 0 := by rw [hmean]; norm_num
  have hvar_pos : 0 < energyVariance E := by
    rw [energyVariance_def, Fin.sum_univ_four, hmean]
    norm_num [E]
  have hamp : 1 < ((∑ i : Fin 4, E i ^ 2) / ((4 : ℕ) : ℝ)) / (meanEnergy E ^ 2) := by
    rw [energy_squaring_amplification_factor E (by decide) hmean_ne]
    linarith [div_pos hvar_pos (sq_pos_of_ne_zero hmean_ne)]
  have hcut : ∀ i ∈ S, ∀ j ∉ S, E j ≤ E i := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [S] at hi hj <;> norm_num [E]
  have hstrict : (∑ i ∈ S, E i) / (∑ j : Fin 4, E j) <
      (∑ i ∈ S, E i ^ 2) / (∑ j : Fin 4, E j ^ 2) :=
    energy_squaring_preserved_ratio_lt E S hE hcut
      ⟨1, by simp [S], 2, by simp [S], by norm_num [E], by norm_num [E]⟩
  exact ⟨4, E, S, by decide, hE, hmean_ne, hamp, hstrict⟩

/-- Non-vacuity witness for deterministic and Boltzmann quenching monotonicity, fidelity lower
bound, and global termination on a four-token prompt. -/
theorem exists_quenching_fidelity_and_termination_witness :
    ∃ (n : ℕ) (E : Fin n → ℝ) (T₀ α kB θ : ℝ) (τStar : ℕ),
      0 < n ∧ (∀ i, 0 ≤ E i) ∧ 0 < T₀ ∧ 0 < α ∧ 0 < kB ∧ 0 < θ ∧ θ ≤ 1 ∧
      detSurvivalSet E T₀ (quenchingTemp T₀ α 1) ⊂
        detSurvivalSet E T₀ (quenchingTemp T₀ α 0) ∧
      boltzmannExpectedCount E kB (quenchingTemp T₀ α 1) <
        boltzmannExpectedCount E kB (quenchingTemp T₀ α 0) ∧
      quenchingTemp T₀ α τStar / T₀ ≤
        subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τStar)) ∧
      θ ≤ subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τStar)) ∧
      ∀ τ : ℕ, τStar < τ →
        subsetEnergySimilarity E (detSurvivalSet E T₀ (quenchingTemp T₀ α τ)) < θ := by
  let E : Fin 4 → ℝ := ![0.9, 0.6, 0.2, 0.1]
  have hE : ∀ i, 0 ≤ E i := fun i ↦ by fin_cases i <;> norm_num [E]
  have hsum_eq : ∑ i : Fin 4, E i = 1.8 := by rw [Fin.sum_univ_four]; norm_num [E]
  have hsum : 0 < ∑ i : Fin 4, E i := by linarith
  have hsup : Finset.univ.sup' Finset.univ_nonempty E ≤ 0.9 :=
    Finset.sup'_le Finset.univ_nonempty E fun i _ ↦ by fin_cases i <;> norm_num [E]
  have hθ_low : (Finset.univ.sup' Finset.univ_nonempty E) / (∑ i : Fin 4, E i) < 0.8 := by
    rw [hsum_eq, div_lt_iff₀ (by norm_num)]; linarith
  obtain ⟨τStar, hτStar_ge, hτStar_gt⟩ :=
    termination_guarantee_unbounded E hE hsum (T₀ := 1) (α := 1) (θ := 0.8)
      zero_lt_one zero_lt_one hθ_low (by norm_num)
  have hS0 : detSurvivalSet E 1 (quenchingTemp 1 1 0) = Finset.univ :=
    detSurvivalSet_zero_step E 1 one_ne_zero
  have hS1_card : (detSurvivalSet E 1 (quenchingTemp 1 1 1)).card = 2 := by
    have hc : detSurvivalCount 4 1 (quenchingTemp 1 1 1) = 2 := by
      rw [detSurvivalCount_def, quenchingTemp_def]; norm_num
    rw [detSurvivalSet_def, topKIndices_card, hc]; norm_num
  have hsub_ssub : detSurvivalSet E 1 (quenchingTemp 1 1 1) ⊂
      detSurvivalSet E 1 (quenchingTemp 1 1 0) := by
    rw [Finset.ssubset_iff_of_subset
      (detSurvivalSet_antitone E zero_lt_one zero_lt_one zero_le_one)]
    by_contra hnot; push Not at hnot
    have hge4 : 4 ≤ (detSurvivalSet E 1 (quenchingTemp 1 1 1)).card := by
      simpa using Finset.card_le_card fun x hx ↦ hnot x (hS0 ▸ hx)
    omega
  have hboltz : boltzmannExpectedCount E 1 (quenchingTemp 1 1 1) <
      boltzmannExpectedCount E 1 (quenchingTemp 1 1 0) :=
    boltzmannExpectedCount_strictAnti E zero_lt_one zero_lt_one zero_lt_one hE
      ⟨0, by norm_num [E]⟩ zero_lt_one
  have hfid : quenchingTemp 1 1 τStar / 1 ≤
      subsetEnergySimilarity E (detSurvivalSet E 1 (quenchingTemp 1 1 τStar)) :=
    fidelity_lower_bound_fraction E hE hsum zero_lt_one zero_le_one τStar
  exact ⟨4, E, 1, 1, 1, 0.8, τStar, by decide, hE, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, hsub_ssub, hboltz, hfid, hτStar_ge, hτStar_gt⟩

end Papers.arxiv_2606_03739
