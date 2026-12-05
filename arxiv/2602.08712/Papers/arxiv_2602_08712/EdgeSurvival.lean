module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08712.MeanSemigroup
public import Papers.arxiv_2602_08712.SupercriticalSurvival

/-!
# Critical Box Radius and Edge-Effect Survival Dichotomy

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
probabilistic critical birth rate `λ_c(N)`, the global subcritical (`λ ≤ 1 / 2`) and supercritical
(`λ > √2 / 2`) regimes, and **Theorem 1** of Rinaldo B. Schinazi (`arXiv:2602.08712`): for every
`1 / 2 < λ ≤ √2 / 2`, there exists a critical half-width `N_c ≥ 2` such that the branching random
walk restricted to `I_N = {-N, ..., N}` dies out with probability `1` for all `N < N_c` and survives
forever with strictly positive probability for all `N ≥ N_c`.

## Main declarations

* `Papers.«arxiv-2602.08712».criticalRate`, `Papers.«arxiv-2602.08712».boxCriticalRate`:
  probabilistic critical birth rates on `S ⊆ ℤ` and on `I_N` via `boxPopCount`.
* `Papers.«arxiv-2602.08712».criticalRate_univ_eq_half`,
  `Papers.«arxiv-2602.08712».boxCriticalRate_eq_liggettCriticalRateAlg`,
  `Papers.«arxiv-2602.08712».diesOut_boxSet_at_boxCriticalRate`: identification of the
  probabilistic critical rate on `ℤ` as `1 / 2` and on `I_N` as
  `λ_c(N) = (2 cos(π / (2(N + 1))))⁻¹`, including critical extinction at `λ = λ_c(N)`.
* `Papers.«arxiv-2602.08712».diesOut_boxSet_of_le_half`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_of_sqrt_two_div_two_lt`: the Section 2 global
  extinction regime `λ ≤ 1 / 2` (for all `N`) and global survival regime `λ > √2 / 2` (for all
  `N ≥ 1`).
* `Papers.«arxiv-2602.08712».criticalBoxRadiusAlg`, `Papers.«arxiv-2602.08712».criticalBoxRadius`,
  `Papers.«arxiv-2602.08712».two_le_criticalBoxRadiusAlg`: critical box half-width `N_c ≥ 2`.
* `Papers.«arxiv-2602.08712».theorem_1_single_origin`,
  `Papers.«arxiv-2602.08712».theorem_1_of_ne_zero`: **Theorem 1** of `arXiv:2602.08712` for a
  single ancestor at the origin and for arbitrary nonzero finite initial configurations `η₀ ≠ 0`.
* `Papers.«arxiv-2602.08712».not_tendsto_sq_mul_two_boxCriticalRate_sub_one_pi_sq_div_two`:
  counterexample showing that `N² (2 λ_c(N) - 1) → π² / 8 ≠ π² / 2` at `d = 1`.

## Source correspondence

* Section 2 (`main_15.tex`, lines 67–81): global regimes `λ > √2 / 2` and `λ ≤ 1 / 2`, and
  **Theorem 1** for `1 / 2 < λ ≤ √2 / 2`.
* Section 4.3 (`main_15.tex`, lines 105–151): critical rate definition
  `λ_c(N) = inf {λ > 0 : P_λ(A_t(N) ≥ 1 for all t) > 0}`, monotonicity and convergence
  `λ_c(N) → 1 / 2`, critical extinction at `λ = λ_c(N)`, and construction of
  `N_c = min {N ∈ ℕ : λ > λ_c(N)} ≥ 2`.

## Formalization notes

* Line 142 of `main_15.tex` (`arXiv:2602.08712v1`) quotes Liggett's asymptotic formula
  `lim_{N → ∞} N² (2 √d λ_c(N) - 1) = π² / 2` and applies it at `d = 1` in line 143 only to deduce
  `λ_c(N) → 1 / 2`. At `d = 1` on `I_N = {-N, ..., N}`, `boxCriticalRate` satisfies
  `lim_{N → ∞} N² (2 λ_c(N) - 1) = π² / 8`
  (`tendsto_sq_mul_two_boxCriticalRate_sub_one_of_ne_zero`) and hence does not converge to `π² / 2`
  (`not_tendsto_sq_mul_two_boxCriticalRate_sub_one_pi_sq_div_two`), while `λ_c(N) > 1 / 2` and
  `λ_c(N) → 1 / 2` hold unconditionally.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_08712

/-! ### 1. Probabilistic Critical Birth Rate `λ_c(N)` -/

/-- Probabilistic critical birth rate for survival on `S ⊆ ℤ` starting from `η₀`. -/
def criticalRate (η₀ : ℤ →₀ ℕ) (S : Set ℤ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ 0 < brwMeasure (survivesOn η₀ S lam)}

/-- Defining unfolding of `criticalRate`. -/
theorem criticalRate_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) :
    criticalRate η₀ S = sInf {lam : ℝ | 0 < lam ∧ 0 < brwMeasure (survivesOn η₀ S lam)} := rfl

/-- Probabilistic critical birth rate `λ_c(N)` on `I_N = {-N, ..., N}` defined via the total
alive population `A_t(N) = boxPopCount η₀ N lam t`. -/
def boxCriticalRate (η₀ : ℤ →₀ ℕ) (N : ℕ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧
    0 < brwMeasure {ω : BrwSample | ∀ t : ℝ, 0 ≤ t → 1 ≤ boxPopCount η₀ N lam t ω}}

/-- Defining unfolding of `boxCriticalRate`. -/
theorem boxCriticalRate_def (η₀ : ℤ →₀ ℕ) (N : ℕ) :
    boxCriticalRate η₀ N =
      sInf {lam : ℝ | 0 < lam ∧
        0 < brwMeasure {ω : BrwSample | ∀ t : ℝ, 0 ≤ t → 1 ≤ boxPopCount η₀ N lam t ω}} := rfl

/-- `boxCriticalRate η₀ N` coincides with `criticalRate η₀ (boxSet N)` because
`{∀ t ≥ 0, 1 ≤ boxPopCount η₀ N lam t}` and `survivesOn η₀ (boxSet N) lam` agree almost surely. -/
theorem boxCriticalRate_eq_criticalRate_boxSet (η₀ : ℤ →₀ ℕ) (N : ℕ) :
    boxCriticalRate η₀ N = criticalRate η₀ (boxSet N) := by
  rw [boxCriticalRate_def, criticalRate_def]
  congr 1
  ext lam
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [measure_congr (survivesOn_boxSet_ae_eq_forall_one_le_boxPopCount η₀ N lam)]

/-- On the whole line `ℤ`, the probabilistic critical rate equals `1 / 2` for every `η₀ ≠ 0`. -/
theorem criticalRate_univ_eq_half {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) :
    criticalRate η₀ Set.univ = 1 / 2 := by
  have hset : {lam : ℝ | 0 < lam ∧ 0 < brwMeasure (survivesOn η₀ Set.univ lam)} =
      Set.Ioi (1 / 2 : ℝ) := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, survives_univ_pos_iff hη₀]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
  rw [criticalRate_def, hset, csInf_Ioi]

/-- For every `N ≥ 1` and every initial configuration `η₀` with at least one individual in `I_N`,
the probabilistic critical rate `boxCriticalRate η₀ N` equals the spectral value
`liggettCriticalRateAlg N = (2 cos(π / (2(N + 1))))⁻¹`. -/
theorem boxCriticalRate_eq_liggettCriticalRateAlg {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) :
    boxCriticalRate η₀ N = liggettCriticalRateAlg N := by
  have hset : {lam : ℝ | 0 < lam ∧ 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)} =
      Set.Ioi (liggettCriticalRateAlg N) := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, survives_boxSet_pos_iff_criticalRateAlg_lt hN hη₀]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(liggettCriticalRateAlg_pos hN).trans h, h⟩⟩
  rw [boxCriticalRate_eq_criticalRate_boxSet, criticalRate_def, hset, csInf_Ioi]

/-- Exact critical rate on `I_1 = {-1, 0, 1}`: `λ_c(1) = √2 / 2`. -/
theorem boxCriticalRate_one {η₀ : ℤ →₀ ℕ} (hη₀ : ∃ x ∈ boxSet 1, 0 < η₀ x) :
    boxCriticalRate η₀ 1 = Real.sqrt 2 / 2 := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg le_rfl hη₀, liggettCriticalRateAlg_one]

/-- Exact critical rate on `I_2 = {-2, -1, 0, 1, 2}`: `λ_c(2) = √3 / 3`. -/
theorem boxCriticalRate_two {η₀ : ℤ →₀ ℕ} (hη₀ : ∃ x ∈ boxSet 2, 0 < η₀ x) :
    boxCriticalRate η₀ 2 = Real.sqrt 3 / 3 := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg (by omega) hη₀, liggettCriticalRateAlg_two]

/-- For every `N ≥ 1` and `η₀` meeting `I_N`, `λ_c(N) > 1 / 2`. -/
theorem half_lt_boxCriticalRate {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) :
    1 / 2 < boxCriticalRate η₀ N := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg hN hη₀]
  exact half_lt_liggettCriticalRateAlg hN

/-- For every `N ≥ 1` and `η₀` meeting `I_N`, `λ_c(N) ≤ √2 / 2`. -/
theorem boxCriticalRate_le_sqrt_two_div_two {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) :
    boxCriticalRate η₀ N ≤ Real.sqrt 2 / 2 := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg hN hη₀]
  exact liggettCriticalRateAlg_le_sqrt_two_div_two hN

/-- Critical extinction at `λ = λ_c(N)`: for `N ≥ 1` and `η₀` meeting `I_N`, the population on
`I_N` at the critical birth rate `λ = boxCriticalRate η₀ N` dies out with probability `1`. -/
theorem diesOut_boxSet_at_boxCriticalRate {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) :
    brwMeasure (survivesOn η₀ (boxSet N) (boxCriticalRate η₀ N)) = 0 := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg hN hη₀]
  exact diesOut_boxSet_of_le_criticalRateAlg hN η₀ le_rfl

/-- At `λ = boxCriticalRate η₀ N`, `diesOutOn η₀ (boxSet N)` has probability `1`. -/
theorem measure_diesOutOn_boxSet_at_boxCriticalRate {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) :
    brwMeasure (diesOutOn η₀ (boxSet N) (boxCriticalRate η₀ N)) = 1 := by
  rw [diesOutOn_def, measure_compl (measurableSet_survivesOn _ _ _) (measure_ne_top _ _),
    diesOut_boxSet_at_boxCriticalRate hN hη₀, measure_univ, tsub_zero]

/-- Complete survival dichotomy on `I_N` in terms of `boxCriticalRate η₀ N`: for `N ≥ 1` and `η₀`
meeting `I_N`, the process survives with positive probability iff `λ > boxCriticalRate η₀ N`. -/
theorem survives_boxSet_pos_iff_boxCriticalRate_lt {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) (lam : ℝ) :
    0 < brwMeasure (survivesOn η₀ (boxSet N) lam) ↔ boxCriticalRate η₀ N < lam := by
  rw [boxCriticalRate_eq_liggettCriticalRateAlg hN hη₀]
  exact survives_boxSet_pos_iff_criticalRateAlg_lt hN hη₀ lam

/-- For any nonzero finite initial configuration `η₀ ≠ 0`, `boxCriticalRate η₀ N` eventually
coincides with `liggettCriticalRateAlg N`. -/
theorem boxCriticalRate_eventuallyEq_liggettCriticalRateAlg {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) :
    boxCriticalRate η₀ =ᶠ[Filter.atTop] liggettCriticalRateAlg := by
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hη₀
  have hx₀_pos : 0 < η₀ x₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₀)
  filter_upwards [Filter.eventually_ge_atTop (max 1 x₀.natAbs)] with N hN
  refine boxCriticalRate_eq_liggettCriticalRateAlg ((le_max_left 1 x₀.natAbs).trans hN) ?_
  exact ⟨x₀, mem_boxSet_iff_natAbs_le.mpr ((le_max_right 1 x₀.natAbs).trans hN), hx₀_pos⟩

/-- For every `η₀ ≠ 0`, `lim_{N → ∞} boxCriticalRate η₀ N = 1 / 2`. -/
theorem tendsto_boxCriticalRate_of_ne_zero {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) :
    Filter.Tendsto (boxCriticalRate η₀) Filter.atTop (nhds (1 / 2)) :=
  tendsto_liggettCriticalRateAlg.congr'
    (boxCriticalRate_eventuallyEq_liggettCriticalRateAlg hη₀).symm

/-- Sharp `d = 1` asymptotic limit for `boxCriticalRate η₀ N`:
`lim_{N → ∞} N² (2 boxCriticalRate η₀ N - 1) = π² / 8`. -/
theorem tendsto_sq_mul_two_boxCriticalRate_sub_one_of_ne_zero {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (2 * boxCriticalRate η₀ N - 1))
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
  refine tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one.congr' ?_
  filter_upwards [boxCriticalRate_eventuallyEq_liggettCriticalRateAlg hη₀] with N hN
  rw [hN]

/-- Disproof of the unscaled `π² / 2` constant at `d = 1` (`main_15.tex`, line 142) for the
probabilistic critical rate `boxCriticalRate η₀ N`. -/
theorem not_tendsto_sq_mul_two_boxCriticalRate_sub_one_pi_sq_div_two {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) :
    ¬ Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (2 * boxCriticalRate η₀ N - 1))
        Filter.atTop (nhds (Real.pi ^ 2 / 2)) := fun hbad ↦ by
  have heq := tendsto_nhds_unique (tendsto_sq_mul_two_boxCriticalRate_sub_one_of_ne_zero hη₀) hbad
  linarith [sq_pos_of_pos Real.pi_pos]

/-! ### 2. Global Subcritical (`λ ≤ 1 / 2`) and Supercritical (`λ > √2 / 2`) Regimes -/

/-- Global subcritical/critical extinction on `I_N` (`main_15.tex`, line 69 and lines 107–109):
if `λ ≤ 1 / 2`, the population restricted to `I_N` dies out with probability `1` for every `N`,
deduced via monotone coupling from whole-line extinction on `ℤ`. -/
theorem diesOut_boxSet_of_le_half (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam : ℝ} (hlam : lam ≤ 1 / 2) :
    brwMeasure (survivesOn η₀ (boxSet N) lam) = 0 :=
  le_antisymm
    ((measure_survivesOn_boxSet_le_univ η₀ N lam).trans_eq (diesOut_univ_of_le_half η₀ hlam))
    zero_le

/-- Under `λ ≤ 1 / 2`, `diesOutOn η₀ (boxSet N) lam` has probability `1` for every `N`. -/
theorem measure_diesOutOn_boxSet_eq_one_of_le_half (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam : ℝ}
    (hlam : lam ≤ 1 / 2) :
    brwMeasure (diesOutOn η₀ (boxSet N) lam) = 1 := by
  rw [diesOutOn_def, measure_compl (measurableSet_survivesOn _ _ _) (measure_ne_top _ _),
    diesOut_boxSet_of_le_half η₀ N hlam, measure_univ, tsub_zero]

/-- Global supercritical survival on `I_N` (`main_15.tex`, line 69): if `λ > √2 / 2`, the
population restricted to `I_N` survives with strictly positive probability for every `N ≥ 1` and
every initial configuration `η₀` with at least one individual in `I_N`. -/
theorem survives_boxSet_pos_of_sqrt_two_div_two_lt {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) {lam : ℝ} (hlam : Real.sqrt 2 / 2 < lam) :
    0 < brwMeasure (survivesOn η₀ (boxSet N) lam) :=
  survives_boxSet_pos_of_criticalRateAlg_lt hN hη₀
    ((liggettCriticalRateAlg_le_sqrt_two_div_two hN).trans_lt hlam)

/-! ### 3. Critical Box Half-Width `N_c` and Main Theorem 1 -/

/-- Spectral critical box half-width `N_c = min {N ≥ 1 : λ > λ_c(N)}` (`main_15.tex`, line 147). -/
def criticalBoxRadiusAlg (lam : ℝ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ liggettCriticalRateAlg N < lam}

/-- Defining unfolding of `criticalBoxRadiusAlg`. -/
theorem criticalBoxRadiusAlg_def (lam : ℝ) :
    criticalBoxRadiusAlg lam = sInf {N : ℕ | 1 ≤ N ∧ liggettCriticalRateAlg N < lam} := rfl

/-- Probabilistic critical box half-width `N_c(η₀, λ) = min {N ∈ ℕ : P_λ(survives on I_N) > 0}`. -/
def criticalBoxRadius (η₀ : ℤ →₀ ℕ) (lam : ℝ) : ℕ :=
  sInf {N : ℕ | 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)}

/-- Defining unfolding of `criticalBoxRadius`. -/
theorem criticalBoxRadius_def (η₀ : ℤ →₀ ℕ) (lam : ℝ) :
    criticalBoxRadius η₀ lam = sInf {N : ℕ | 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)} := rfl

/-- For every `λ > 1 / 2`, `{N ≥ 1 : λ_c(N) < λ}` is nonempty (`main_15.tex`, line 148). -/
theorem exists_nat_ge_one_liggettCriticalRateAlg_lt {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ N : ℕ, 1 ≤ N ∧ liggettCriticalRateAlg N < lam := by
  have hev : ∀ᶠ N in Filter.atTop, liggettCriticalRateAlg N < lam :=
    tendsto_liggettCriticalRateAlg.eventually (Iio_mem_nhds hlam)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max M 1, le_max_right M 1, hM (max M 1) (le_max_left M 1)⟩

/-- For every `λ > 1 / 2`, `criticalBoxRadiusAlg lam` belongs to `{N ≥ 1 : λ_c(N) < λ}` and is
its least element. -/
theorem isLeast_criticalBoxRadiusAlg {lam : ℝ} (hlam : 1 / 2 < lam) :
    IsLeast {N : ℕ | 1 ≤ N ∧ liggettCriticalRateAlg N < lam} (criticalBoxRadiusAlg lam) := by
  rw [criticalBoxRadiusAlg_def]
  have hne : {N : ℕ | 1 ≤ N ∧ liggettCriticalRateAlg N < lam}.Nonempty :=
    exists_nat_ge_one_liggettCriticalRateAlg_lt hlam
  exact ⟨Nat.sInf_mem hne, fun _ hN ↦ Nat.sInf_le hN⟩

/-- Lower bound `N_c ≥ 2` for `1 / 2 < λ ≤ √2 / 2` (`main_15.tex`, line 150). -/
theorem two_le_criticalBoxRadiusAlg {lam : ℝ} (hlam_lo : 1 / 2 < lam)
    (hlam_hi : lam ≤ Real.sqrt 2 / 2) :
    2 ≤ criticalBoxRadiusAlg lam := by
  obtain ⟨hge1, hlt⟩ := (isLeast_criticalBoxRadiusAlg hlam_lo).1
  by_contra hlt2
  have h1 : criticalBoxRadiusAlg lam = 1 := by omega
  rw [h1, liggettCriticalRateAlg_one] at hlt
  linarith

/-- For any initial configuration `η₀` with at least one particle in `I_1 = {-1, 0, 1}` (in
particular, a single particle at the origin), `criticalBoxRadius η₀ lam` agrees with
`criticalBoxRadiusAlg lam`. -/
theorem criticalBoxRadius_eq_criticalBoxRadiusAlg {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet 1, 0 < η₀ x) (lam : ℝ) :
    criticalBoxRadius η₀ lam = criticalBoxRadiusAlg lam := by
  rw [criticalBoxRadius_def, criticalBoxRadiusAlg_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [diesOut_boxSet_zero]
  · obtain ⟨x, hx1, hxpos⟩ := hη₀
    have hxN : ∃ y ∈ boxSet N, 0 < η₀ y := ⟨x, boxSet_mono hN hx1, hxpos⟩
    rw [survives_boxSet_pos_iff_criticalRateAlg_lt hN hxN]
    exact ⟨fun h ↦ ⟨hN, h⟩, fun h ↦ h.2⟩

/-- **Theorem 1** of `arXiv:2602.08712` (single ancestor at the origin `η₀ = Finsupp.single 0 1`):
for every `1 / 2 < λ ≤ √2 / 2`, with `N_c = criticalBoxRadiusAlg lam ≥ 2`, the branching random
walk restricted to `I_N = {-N, ..., N}` dies out with probability `1` for every `N < N_c` and
survives forever with strictly positive probability for every `N ≥ N_c`. -/
theorem theorem_1_single_origin {lam : ℝ} (hlam_lo : 1 / 2 < lam)
    (hlam_hi : lam ≤ Real.sqrt 2 / 2) :
    let η₀ : ℤ →₀ ℕ := Finsupp.single 0 1
    let N_c : ℕ := criticalBoxRadiusAlg lam
    2 ≤ N_c ∧
      (∀ N : ℕ, N < N_c → brwMeasure (diesOutOn η₀ (boxSet N) lam) = 1) ∧
      (∀ N : ℕ, N_c ≤ N → 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)) := by
  intro η₀ N_c
  have hNc2 : 2 ≤ N_c := two_le_criticalBoxRadiusAlg hlam_lo hlam_hi
  obtain ⟨hNc1, hNc_lt⟩ := (isLeast_criticalBoxRadiusAlg hlam_lo).1
  refine ⟨hNc2, fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · rw [diesOutOn_def, measure_compl (measurableSet_survivesOn _ _ _) (measure_ne_top _ _),
      measure_univ]
    have hsurv0 : brwMeasure (survivesOn η₀ (boxSet N) lam) = 0 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN1
      · exact diesOut_boxSet_zero η₀ lam
      · refine diesOut_boxSet_of_le_criticalRateAlg hN1 η₀ ?_
        by_contra hlt
        push Not at hlt
        have hmem : N ∈ {M : ℕ | 1 ≤ M ∧ liggettCriticalRateAlg M < lam} := ⟨hN1, hlt⟩
        have hle : N_c ≤ N := Nat.sInf_le hmem
        omega
    rw [hsurv0, tsub_zero]
  · have hN1 : 1 ≤ N := hNc1.trans hN
    have hη₀N : ∃ x ∈ boxSet N, 0 < η₀ x := ⟨0, zero_mem_boxSet N, by simp [η₀]⟩
    refine survives_boxSet_pos_of_criticalRateAlg_lt hN1 hη₀N ?_
    rcases eq_or_lt_of_le hN with rfl | hlt
    · exact hNc_lt
    · exact (strictAntiOn_liggettCriticalRateAlg (Set.mem_Ici.mpr hNc1)
        (Set.mem_Ici.mpr hN1) hlt).trans hNc_lt

private lemma diesOut_boxSet_of_disjoint_support {η₀ : ℤ →₀ ℕ} {N : ℕ}
    (hdisj : ∀ x ∈ boxSet N, η₀ x = 0) (lam : ℝ) :
    brwMeasure (survivesOn η₀ (boxSet N) lam) = 0 := by
  have hemp : survivesOn η₀ (boxSet N) lam = ∅ := by
    ext ω
    simp only [mem_survivesOn_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, le_rfl, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty]
    ext ⟨p, u⟩
    simp only [mem_totalAliveParticles_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp halive
    have hstays := staysIn_of_isBornTree halive.1
    have hxN : p.1 ∈ boxSet N := by
      cases u with
      | nil => exact hstays
      | cons _ _ => exact hstays.1
    have h0 := hdisj p.1 hxN
    omega
  rw [hemp, measure_empty]

/-- General **Theorem 1** of `arXiv:2602.08712` for an arbitrary nonzero finite initial
configuration `η₀ ≠ 0`: for every `1 / 2 < λ ≤ √2 / 2`, setting `N_c = criticalBoxRadius η₀ lam`,
one has `N_c ≥ 2`, the process on `I_N` dies out with probability `1` for every `N < N_c`, and it
survives forever with strictly positive probability for every `N ≥ N_c`. -/
theorem theorem_1_of_ne_zero {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) {lam : ℝ}
    (hlam_lo : 1 / 2 < lam) (hlam_hi : lam ≤ Real.sqrt 2 / 2) :
    let N_c : ℕ := criticalBoxRadius η₀ lam
    2 ≤ N_c ∧
      (∀ N : ℕ, N < N_c → brwMeasure (diesOutOn η₀ (boxSet N) lam) = 1) ∧
      (∀ N : ℕ, N_c ≤ N → 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)) := by
  intro N_c
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hη₀
  have hx₀_pos : 0 < η₀ x₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₀)
  let N_alg : ℕ := criticalBoxRadiusAlg lam
  have hN_alg2 : 2 ≤ N_alg := two_le_criticalBoxRadiusAlg hlam_lo hlam_hi
  obtain ⟨hN_alg1, hN_alg_lt⟩ := (isLeast_criticalBoxRadiusAlg hlam_lo).1
  let M₀ : ℕ := max N_alg x₀.natAbs
  have hM₀_mem : M₀ ∈ {N : ℕ | 0 < brwMeasure (survivesOn η₀ (boxSet N) lam)} := by
    have hM₀1 : 1 ≤ M₀ := hN_alg1.trans (le_max_left N_alg x₀.natAbs)
    have hη₀M₀ : ∃ x ∈ boxSet M₀, 0 < η₀ x :=
      ⟨x₀, mem_boxSet_iff_natAbs_le.mpr (le_max_right N_alg x₀.natAbs), hx₀_pos⟩
    refine survives_boxSet_pos_of_criticalRateAlg_lt hM₀1 hη₀M₀ ?_
    rcases eq_or_lt_of_le (le_max_left N_alg x₀.natAbs : N_alg ≤ M₀) with h_eq | h_lt
    · dsimp only [M₀]
      rw [← h_eq]
      exact hN_alg_lt
    · exact (strictAntiOn_liggettCriticalRateAlg (Set.mem_Ici.mpr hN_alg1)
        (Set.mem_Ici.mpr hM₀1) h_lt).trans hN_alg_lt
  have hNc_mem : 0 < brwMeasure (survivesOn η₀ (boxSet N_c) lam) :=
    Nat.sInf_mem ⟨M₀, hM₀_mem⟩
  have hNc_ge2 : 2 ≤ N_c := by
    by_contra hlt2
    rcases Nat.eq_zero_or_pos N_c with h0 | h1
    · rw [h0, diesOut_boxSet_zero] at hNc_mem; exact lt_irrefl 0 hNc_mem
    · have hNc1 : N_c = 1 := by omega
      rw [hNc1] at hNc_mem
      by_cases hmeet : ∃ x ∈ boxSet 1, 0 < η₀ x
      · have hlt := (survives_boxSet_pos_iff_criticalRateAlg_lt le_rfl hmeet lam).mp hNc_mem
        rw [liggettCriticalRateAlg_one] at hlt; linarith
      · push Not at hmeet
        rw [diesOut_boxSet_of_disjoint_support
          (fun x hx ↦ Nat.eq_zero_of_le_zero (hmeet x hx)) lam] at hNc_mem
        exact lt_irrefl 0 hNc_mem
  refine ⟨hNc_ge2, fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · rw [diesOutOn_def, measure_compl (measurableSet_survivesOn _ _ _) (measure_ne_top _ _),
      measure_univ]
    have hsurv0 : brwMeasure (survivesOn η₀ (boxSet N) lam) = 0 := by
      by_contra hpos
      have hle : N_c ≤ N := Nat.sInf_le (pos_iff_ne_zero.mpr hpos)
      omega
    rw [hsurv0, tsub_zero]
  · exact hNc_mem.trans_le (measure_survivesOn_boxSet_mono hN lam)

/-! ### 4. Concrete Critical Radius Evaluations (`λ = 3/5`, `√2/2`, `11/20`) -/

/-- At `λ = 3 / 5 ∈ (1 / 2, √2 / 2]`, the critical box half-width is `N_c = 2`. -/
theorem criticalBoxRadiusAlg_three_fifths : criticalBoxRadiusAlg (3 / 5) = 2 := by
  have h1 : ¬ (liggettCriticalRateAlg 1 < 3 / 5) := by
    rw [liggettCriticalRateAlg_one, not_lt, div_le_div_iff₀ (by norm_num) two_pos]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2 : liggettCriticalRateAlg 2 < 3 / 5 := by
    rw [liggettCriticalRateAlg_two, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hle : criticalBoxRadiusAlg (3 / 5) ≤ 2 := Nat.sInf_le ⟨by omega, h2⟩
  have hge : 2 ≤ criticalBoxRadiusAlg (3 / 5) := by
    have hlo : (1 / 2 : ℝ) < 3 / 5 := by norm_num
    have hhi : (3 / 5 : ℝ) ≤ Real.sqrt 2 / 2 :=
      not_lt.mp (by simpa [liggettCriticalRateAlg_one] using h1)
    exact two_le_criticalBoxRadiusAlg hlo hhi
  omega

/-- At the upper threshold `λ = √2 / 2`, the critical box half-width is `N_c = 2`. -/
theorem criticalBoxRadiusAlg_sqrt_two_div_two :
    criticalBoxRadiusAlg (Real.sqrt 2 / 2) = 2 := by
  have hlo : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
    rw [div_lt_div_iff₀ two_pos two_pos]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2 : liggettCriticalRateAlg 2 < Real.sqrt 2 / 2 := by
    rw [liggettCriticalRateAlg_two, div_lt_div_iff₀ (by norm_num) two_pos]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hle : criticalBoxRadiusAlg (Real.sqrt 2 / 2) ≤ 2 := Nat.sInf_le ⟨by omega, h2⟩
  have hge : 2 ≤ criticalBoxRadiusAlg (Real.sqrt 2 / 2) := two_le_criticalBoxRadiusAlg hlo le_rfl
  omega

/-- At `λ = 11 / 20 = 0.55`, since `11 / 20 < √3 / 3 = λ_c(2)`, the critical box half-width
satisfies `N_c ≥ 3`. -/
theorem three_le_criticalBoxRadiusAlg_eleven_twentieths :
    3 ≤ criticalBoxRadiusAlg (11 / 20) := by
  have hlo : (1 / 2 : ℝ) < 11 / 20 := by norm_num
  have hhi : (11 / 20 : ℝ) ≤ Real.sqrt 2 / 2 := by
    rw [div_le_div_iff₀ (by norm_num) two_pos]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h2 : ¬ (liggettCriticalRateAlg 2 < 11 / 20) := by
    rw [liggettCriticalRateAlg_two, not_lt, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  obtain ⟨hge1, hlt⟩ := (isLeast_criticalBoxRadiusAlg hlo).1
  have hge2 : 2 ≤ criticalBoxRadiusAlg (11 / 20) := two_le_criticalBoxRadiusAlg hlo hhi
  by_contra hlt3
  have hEq2 : criticalBoxRadiusAlg (11 / 20) = 2 := by omega
  rw [hEq2] at hlt
  exact h2 hlt

end Papers.arxiv_2602_08712
