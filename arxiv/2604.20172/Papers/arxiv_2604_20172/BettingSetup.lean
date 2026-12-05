module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.CoinBetting.MixtureMartingale
public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Bounded Betting Setup, Mixture Wealth Processes, and Elementary Bounds

Core pathwise definitions and elementary bounds for the bounded-data betting game on `[0, 1]`
with reference mean `m₀ ∈ (0, 1)` from `arXiv:2604.20172v3` (Sections 1–4 and Appendices B, D).

## Main declarations

* Bet domains and asymmetry constants: `betInterval`, `betIntervalInterior`,
  `betIntervalBoundary`, `betaLow`, `betaHigh`, `alphaSide`, `betaSide`,
  `forall_mem_Icc_one_sub_mul_nonneg_iff`, `forall_mem_Icc_neg_one_sub_mul_nonneg_iff`.
* Pathwise processes and regret: `singleBetWealth`, `partialDrift`, `intrinsicVariance`,
  `optimalWealth`, `optimalBet`, `mixtureWealth`, `regret`, `villeEvent`, `limsupBoundedEvent`,
  `lilEvent`.
* Uniform and modified Robbins priors and wealth processes: `uniformPriorDensity`,
  `uniformMixtureWealth`, `lebesgueMixtureWealth`, `robbinsConstant`, `robbinsPrior`,
  `robbinsMixtureWealth`.
* Elementary log-wealth inequalities: `robbinsConstant_pos`, `log_one_sub_le`,
  `log_one_sub_ge_sub_sq`, `log_one_sub_le_sub_sq_quarter`, `log_one_add_le_rational`,
  `sqrt_le_sub_one_div_log`, `log_le_sq_div_four`, `log_one_sub_ge_linear_add_sq`.
* Per-round e-variable decomposition of a nonnegative martingale: `perRoundEVar`,
  `perRoundEVar_def`, `perRoundEVar_nonneg`, `ae_eq_zero_succ_of_isTestMartingale`,
  `ae_prod_perRoundEVar_eq_of_isTestMartingale`, `integrable_perRoundEVar_of_isTestMartingale`,
  `condExp_perRoundEVar_ae_eq_of_isTestMartingale`,
  `condExp_perRoundEVar_le_one_of_isTestMartingale`.

## Source correspondence (`arXiv:2604.20172`)

* `Bounded_CR_content_revised.tex` Section 1:
  `singleBetWealth`, `mixtureWealth`, `optimalWealth`, `regret`, `villeEvent`.
* `Bounded_CR_content_revised.tex` Section 2 (lines 71–72): `perRoundEVar`,
  `ae_eq_zero_succ_of_isTestMartingale`, `ae_prod_perRoundEVar_eq_of_isTestMartingale`,
  `condExp_perRoundEVar_ae_eq_of_isTestMartingale`,
  `condExp_perRoundEVar_le_one_of_isTestMartingale`.
* `Bounded_CR_content_revised.tex` Section 3: `uniformMixtureWealth`,
  `lebesgueMixtureWealth`, `partialDrift`, `intrinsicVariance`.
* `Bounded_CR_content_revised.tex` Section 4: `robbinsPrior`,
  `robbinsMixtureWealth`, `optimalBet`, `betaLow`, `betaHigh`, `betInterval`,
  `betIntervalInterior`, `betIntervalBoundary`.
* `Bounded_CR_Appendix.tex` Appendix B: `alphaSide`, `betaSide`.
* `Bounded_CR_Appendix.tex` Appendix D (`\label{app:bettinggame}`, Remark 5, lines 722–724):
  `forall_mem_Icc_one_sub_mul_nonneg_iff`, `forall_mem_Icc_neg_one_sub_mul_nonneg_iff`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Bet domains and asymmetry parameters -/

/-- Closed admissible bet interval `I_{m₀} = [-1 / m₀, 1 / (1 - m₀)]`. -/
@[expose]
noncomputable def betInterval (m₀ : ℝ) : Set ℝ :=
  Set.Icc (-(1 / m₀)) (1 / (1 - m₀))

/-- Definitional unfolding of `betInterval`. -/
theorem betInterval_def (m₀ : ℝ) :
    betInterval m₀ = Set.Icc (-(1 / m₀)) (1 / (1 - m₀)) := by rfl

/-- Membership characterization for `betInterval`. -/
@[grind =]
theorem mem_betInterval_iff {m₀ lam : ℝ} :
    lam ∈ betInterval m₀ ↔ -(1 / m₀) ≤ lam ∧ lam ≤ 1 / (1 - m₀) := by
  rfl

/-- Open interior `I^\circ_{m₀} = (-1 / m₀, 1 / (1 - m₀))` of admissible bets. -/
@[expose]
noncomputable def betIntervalInterior (m₀ : ℝ) : Set ℝ :=
  Set.Ioo (-(1 / m₀)) (1 / (1 - m₀))

/-- Definitional unfolding of `betIntervalInterior`. -/
theorem betIntervalInterior_def (m₀ : ℝ) :
    betIntervalInterior m₀ = Set.Ioo (-(1 / m₀)) (1 / (1 - m₀)) := by rfl

/-- Membership characterization for `betIntervalInterior`. -/
@[grind =]
theorem mem_betIntervalInterior_iff {m₀ lam : ℝ} :
    lam ∈ betIntervalInterior m₀ ↔ -(1 / m₀) < lam ∧ lam < 1 / (1 - m₀) := by
  rfl

/-- Boundary `Bd(I_{m₀}) = {-1 / m₀, 1 / (1 - m₀)}` of admissible bets. -/
@[expose]
noncomputable def betIntervalBoundary (m₀ : ℝ) : Set ℝ :=
  {-(1 / m₀), 1 / (1 - m₀)}

/-- Definitional unfolding of `betIntervalBoundary`. -/
theorem betIntervalBoundary_def (m₀ : ℝ) :
    betIntervalBoundary m₀ = {-(1 / m₀), 1 / (1 - m₀)} := by rfl

/-- Membership characterization for `betIntervalBoundary`. -/
@[grind =]
theorem mem_betIntervalBoundary_iff {m₀ lam : ℝ} :
    lam ∈ betIntervalBoundary m₀ ↔ lam = -(1 / m₀) ∨ lam = 1 / (1 - m₀) := by
  rfl

theorem betIntervalInterior_subset_betInterval (m₀ : ℝ) :
    betIntervalInterior m₀ ⊆ betInterval m₀ :=
  Ioo_subset_Icc_self

theorem betIntervalBoundary_subset_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    betIntervalBoundary m₀ ⊆ betInterval m₀ := by
  have h1 : -(1 / m₀) < 1 / (1 - m₀) := by
    have : (0 : ℝ) < 1 / m₀ := one_div_pos.mpr hm0
    have : (0 : ℝ) < 1 / (1 - m₀) := one_div_pos.mpr (sub_pos.mpr hm1)
    linarith
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨le_rfl, h1.le⟩
  · exact ⟨h1.le, le_rfl⟩

theorem mem_betInterval_iff_interior_or_boundary {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    lam ∈ betInterval m₀ ↔ lam ∈ betIntervalInterior m₀ ∨ lam ∈ betIntervalBoundary m₀ := by
  simp only [mem_betInterval_iff, mem_betIntervalInterior_iff, mem_betIntervalBoundary_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1', h2'⟩
  · rintro (⟨h1, h2⟩ | rfl | rfl)
    · exact ⟨h1.le, h2.le⟩
    · have h1 : (0 : ℝ) < 1 / m₀ := one_div_pos.mpr hm0
      have h2 : (0 : ℝ) < 1 / (1 - m₀) := one_div_pos.mpr (sub_pos.mpr hm1)
      exact ⟨le_rfl, by linarith⟩
    · have h1 : (0 : ℝ) < 1 / m₀ := one_div_pos.mpr hm0
      have h2 : (0 : ℝ) < 1 / (1 - m₀) := one_div_pos.mpr (sub_pos.mpr hm1)
      exact ⟨by linarith, le_rfl⟩

theorem isCompact_betInterval (m₀ : ℝ) : IsCompact (betInterval m₀) :=
  isCompact_Icc

theorem nonempty_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (betInterval m₀).Nonempty :=
  ⟨0, by
    rw [mem_betInterval_iff]
    exact ⟨neg_nonpos.mpr (one_div_nonneg.mpr hm0.le), one_div_nonneg.mpr (sub_pos.mpr hm1).le⟩⟩

theorem zero_mem_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (0 : ℝ) ∈ betInterval m₀ := by
  rw [mem_betInterval_iff]
  exact ⟨neg_nonpos.mpr (one_div_nonneg.mpr hm0.le), one_div_nonneg.mpr (sub_pos.mpr hm1).le⟩

theorem zero_mem_betIntervalInterior {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (0 : ℝ) ∈ betIntervalInterior m₀ := by
  rw [mem_betIntervalInterior_iff]
  exact ⟨neg_lt_zero.mpr (one_div_pos.mpr hm0), one_div_pos.mpr (sub_pos.mpr hm1)⟩

/-- Smaller distance `β_l = min m₀ (1 - m₀)` from `m₀` to the endpoints of `[0, 1]`. -/
@[expose]
noncomputable def betaLow (m₀ : ℝ) : ℝ := min m₀ (1 - m₀)

/-- Larger distance `β_u = max m₀ (1 - m₀)` from `m₀` to the endpoints of `[0, 1]`. -/
@[expose]
noncomputable def betaHigh (m₀ : ℝ) : ℝ := max m₀ (1 - m₀)

theorem betaLow_def (m₀ : ℝ) : betaLow m₀ = min m₀ (1 - m₀) := by rfl
theorem betaHigh_def (m₀ : ℝ) : betaHigh m₀ = max m₀ (1 - m₀) := by rfl

theorem betaLow_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) : 0 < betaLow m₀ :=
  lt_min hm0 (sub_pos.mpr hm1)

theorem betaLow_le_left (m₀ : ℝ) : betaLow m₀ ≤ m₀ := min_le_left _ _
theorem betaLow_le_one_sub (m₀ : ℝ) : betaLow m₀ ≤ 1 - m₀ := min_le_right _ _
theorem left_le_betaHigh (m₀ : ℝ) : m₀ ≤ betaHigh m₀ := le_max_left _ _
theorem one_sub_le_betaHigh (m₀ : ℝ) : 1 - m₀ ≤ betaHigh m₀ := le_max_right _ _
theorem betaLow_le_betaHigh (m₀ : ℝ) : betaLow m₀ ≤ betaHigh m₀ := min_le_max

theorem betaLow_le_half (m₀ : ℝ) : betaLow m₀ ≤ 1 / 2 := by
  rw [betaLow_def, min_le_iff]
  rcases le_total m₀ (1 - m₀) with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem half_le_betaHigh (m₀ : ℝ) : 1 / 2 ≤ betaHigh m₀ := by
  rw [betaHigh_def, le_max_iff]
  rcases le_total m₀ (1 - m₀) with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem betaHigh_lt_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) : betaHigh m₀ < 1 :=
  max_lt hm1 (by linarith)

theorem betaHigh_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) : 0 < betaHigh m₀ :=
  (betaLow_pos hm0 hm1).trans_le (betaLow_le_betaHigh m₀)

theorem betaLow_add_betaHigh (m₀ : ℝ) : betaLow m₀ + betaHigh m₀ = 1 := by
  rw [betaLow_def, betaHigh_def, min_add_max]; ring

theorem betaLow_mul_betaHigh (m₀ : ℝ) : betaLow m₀ * betaHigh m₀ = m₀ * (1 - m₀) := by
  rw [betaLow_def, betaHigh_def]; exact min_mul_max m₀ (1 - m₀)

/-- Side-specific endpoint distance `α_n`: `1 - m₀` when `0 ≤ lam`, and `m₀` when `lam < 0`. -/
@[expose]
noncomputable def alphaSide (m₀ lam : ℝ) : ℝ := if 0 ≤ lam then 1 - m₀ else m₀

/-- Complementary endpoint distance `β_n`: `m₀` when `0 ≤ lam`, and `1 - m₀` when `lam < 0`. -/
@[expose]
noncomputable def betaSide (m₀ lam : ℝ) : ℝ := if 0 ≤ lam then m₀ else 1 - m₀

theorem alphaSide_def (m₀ lam : ℝ) : alphaSide m₀ lam = if 0 ≤ lam then 1 - m₀ else m₀ := by rfl
theorem betaSide_def (m₀ lam : ℝ) : betaSide m₀ lam = if 0 ≤ lam then m₀ else 1 - m₀ := by rfl

@[simp]
theorem alphaSide_of_nonneg {m₀ lam : ℝ} (h : 0 ≤ lam) : alphaSide m₀ lam = 1 - m₀ :=
  ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

@[simp]
theorem alphaSide_of_neg {m₀ lam : ℝ} (h : lam < 0) : alphaSide m₀ lam = m₀ :=
  ite_eq_right_iff.mpr (fun hle ↦ absurd h (not_lt.mpr hle))

@[simp]
theorem betaSide_of_nonneg {m₀ lam : ℝ} (h : 0 ≤ lam) : betaSide m₀ lam = m₀ :=
  ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

@[simp]
theorem betaSide_of_neg {m₀ lam : ℝ} (h : lam < 0) : betaSide m₀ lam = 1 - m₀ :=
  ite_eq_right_iff.mpr (fun hle ↦ absurd h (not_lt.mpr hle))

theorem alphaSide_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (lam : ℝ) :
    0 < alphaSide m₀ lam := by
  by_cases h : 0 ≤ lam
  · rw [alphaSide_of_nonneg h]; exact sub_pos.mpr hm1
  · rw [alphaSide_of_neg (not_le.mp h)]; exact hm0

theorem betaSide_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (lam : ℝ) :
    0 < betaSide m₀ lam := by
  by_cases h : 0 ≤ lam
  · rw [betaSide_of_nonneg h]; exact hm0
  · rw [betaSide_of_neg (not_le.mp h)]; exact sub_pos.mpr hm1

theorem alphaSide_lt_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (lam : ℝ) :
    alphaSide m₀ lam < 1 := by
  by_cases h : 0 ≤ lam
  · rw [alphaSide_of_nonneg h]; linarith
  · rw [alphaSide_of_neg (not_le.mp h)]; exact hm1

theorem betaSide_lt_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (lam : ℝ) :
    betaSide m₀ lam < 1 := by
  by_cases h : 0 ≤ lam
  · rw [betaSide_of_nonneg h]; exact hm1
  · rw [betaSide_of_neg (not_le.mp h)]; linarith

theorem alphaSide_add_betaSide (m₀ lam : ℝ) :
    alphaSide m₀ lam + betaSide m₀ lam = 1 := by
  by_cases h : 0 ≤ lam
  · rw [alphaSide_of_nonneg h, betaSide_of_nonneg h]; ring
  · rw [alphaSide_of_neg (not_le.mp h), betaSide_of_neg (not_le.mp h)]; ring

theorem betaLow_le_alphaSide (m₀ lam : ℝ) : betaLow m₀ ≤ alphaSide m₀ lam := by
  by_cases h : 0 ≤ lam
  · rw [alphaSide_of_nonneg h]; exact betaLow_le_one_sub m₀
  · rw [alphaSide_of_neg (not_le.mp h)]; exact betaLow_le_left m₀

theorem betaLow_le_betaSide (m₀ lam : ℝ) : betaLow m₀ ≤ betaSide m₀ lam := by
  by_cases h : 0 ≤ lam
  · rw [betaSide_of_nonneg h]; exact betaLow_le_left m₀
  · rw [betaSide_of_neg (not_le.mp h)]; exact betaLow_le_one_sub m₀

theorem alphaSide_le_betaHigh (m₀ lam : ℝ) : alphaSide m₀ lam ≤ betaHigh m₀ := by
  by_cases h : 0 ≤ lam
  · rw [alphaSide_of_nonneg h]; exact one_sub_le_betaHigh m₀
  · rw [alphaSide_of_neg (not_le.mp h)]; exact left_le_betaHigh m₀

theorem betaSide_le_betaHigh (m₀ lam : ℝ) : betaSide m₀ lam ≤ betaHigh m₀ := by
  by_cases h : 0 ≤ lam
  · rw [betaSide_of_nonneg h]; exact left_le_betaHigh m₀
  · rw [betaSide_of_neg (not_le.mp h)]; exact one_sub_le_betaHigh m₀

theorem abs_mul_alphaSide_lt_one_of_mem_interior {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalInterior m₀) : |lam| * alphaSide m₀ lam < 1 := by
  rw [mem_betIntervalInterior_iff] at hlam
  by_cases h : 0 ≤ lam
  · rw [abs_of_nonneg h, alphaSide_of_nonneg h]
    exact (mul_lt_mul_of_pos_right hlam.2 (sub_pos.mpr hm1)).trans_eq
      (one_div_mul_cancel (sub_pos.mpr hm1).ne')
  · have hlt : lam < 0 := not_le.mp h
    rw [abs_of_neg hlt, alphaSide_of_neg hlt]
    have hpos : -lam < 1 / m₀ := by linarith [hlam.1]
    exact (mul_lt_mul_of_pos_right hpos hm0).trans_eq (one_div_mul_cancel hm0.ne')

theorem abs_mul_alphaSide_eq_one_of_mem_boundary {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalBoundary m₀) : |lam| * alphaSide m₀ lam = 1 := by
  rw [mem_betIntervalBoundary_iff] at hlam
  rcases hlam with rfl | rfl
  · have hneg : -(1 / m₀) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hm0)
    rw [abs_of_neg hneg, alphaSide_of_neg hneg, neg_neg, one_div_mul_cancel hm0.ne']
  · have hpos : 0 ≤ 1 / (1 - m₀) := one_div_nonneg.mpr (sub_pos.mpr hm1).le
    rw [abs_of_nonneg hpos, alphaSide_of_nonneg hpos, one_div_mul_cancel (sub_pos.mpr hm1).ne']

/-! ### Pathwise betting wealth, drift, variance, optimal bet, and regret -/

/-- Fixed-fraction betting wealth process `W_n(λ) = ∏_{i < n} (1 - λ (X_i - m₀))`. -/
@[expose]
noncomputable def singleBetWealth (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - lam * (X i - m₀))

theorem singleBetWealth_def (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    singleBetWealth X m₀ lam n = ∏ i ∈ Finset.range n, (1 - lam * (X i - m₀)) := by rfl

@[simp, grind =]
theorem singleBetWealth_zero (X : ℕ → ℝ) (m₀ lam : ℝ) :
    singleBetWealth X m₀ lam 0 = 1 := by
  simp [singleBetWealth]

@[simp, grind =]
theorem singleBetWealth_succ (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    singleBetWealth X m₀ lam (n + 1) =
      singleBetWealth X m₀ lam n * (1 - lam * (X n - m₀)) := by
  simp [singleBetWealth, Finset.prod_range_succ]

@[simp]
theorem singleBetWealth_zero_bet (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    singleBetWealth X m₀ 0 n = 1 := by
  simp [singleBetWealth]

theorem singleBetWealth_eq_bettingWealthProcess (X : ℕ → ℝ) (m₀ lam : ℝ) (n : ℕ) :
    singleBetWealth X m₀ lam n =
      ProbabilityTheory.bettingWealthProcess (fun i (_ : Unit) ↦ X i) (fun _ _ ↦ -lam) m₀ n () := by
  rw [ProbabilityTheory.bettingWealthProcess_eq_prod, singleBetWealth]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

theorem one_sub_mul_nonneg {m₀ lam x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betInterval m₀) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - lam * (x - m₀) := by
  rw [mem_betInterval_iff] at hlam
  by_cases h : 0 ≤ lam
  · have h1 : x - m₀ ≤ 1 - m₀ := sub_le_sub_right hx.2 m₀
    have h2 : lam * (x - m₀) ≤ (1 / (1 - m₀)) * (1 - m₀) := by
      rcases le_total 0 (x - m₀) with hxm | hxm
      · exact mul_le_mul hlam.2 h1 hxm (one_div_nonneg.mpr (sub_pos.mpr hm1).le)
      · exact (mul_nonpos_of_nonneg_of_nonpos h hxm).trans (by positivity)
    rw [one_div_mul_cancel (sub_pos.mpr hm1).ne'] at h2
    linarith
  · have hlt : lam < 0 := not_le.mp h
    have h2 : lam * (x - m₀) ≤ 1 := by
      rcases le_total (x - m₀) 0 with hxm | hxm
      · have hneg2 : 0 ≤ m₀ - x := sub_nonneg.mpr (by linarith)
        have hle1 : -lam ≤ 1 / m₀ := by linarith [hlam.1]
        have hle2 : m₀ - x ≤ m₀ := by linarith [hx.1]
        calc lam * (x - m₀) = (-lam) * (m₀ - x) := by ring
          _ ≤ (1 / m₀) * m₀ := mul_le_mul hle1 hle2 hneg2 (one_div_nonneg.mpr hm0.le)
          _ = 1 := one_div_mul_cancel hm0.ne'
      · exact (mul_nonpos_of_nonpos_of_nonneg hlt.le hxm).trans zero_le_one
    linarith

/-- Appendix B Remark (`\label{app:bettinggame}`, `Bounded_CR_Appendix.tex:722–724`): for
`m₀ ∈ (0, 1)`, the admissible bet interval `I_{m₀} = [-1 / m₀, 1 / (1 - m₀)]` consists precisely
of those `λ` for which `1 - λ (x - m₀) ≥ 0` for every outcome `x ∈ [0, 1]`. -/
theorem forall_mem_Icc_one_sub_mul_nonneg_iff {m₀ lam : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - lam * (x - m₀)) ↔ lam ∈ betInterval m₀ := by
  refine ⟨fun h ↦ ?_, fun hlam x hx ↦ one_sub_mul_nonneg hm0 hm1 hlam hx⟩
  have h0 : 0 ≤ 1 + lam * m₀ := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have h1 : 0 ≤ 1 - lam * (1 - m₀) := h 1 ⟨zero_le_one, le_rfl⟩
  rw [mem_betInterval_iff]
  refine ⟨?_, ?_⟩
  · have hdiv : -lam ≤ 1 / m₀ := (le_div_iff₀ hm0).mpr (by rw [neg_mul]; linarith)
    linarith
  · rw [le_div_iff₀ (sub_pos.mpr hm1)]
    linarith

/-- Sharp admissible bet interval on `[-a, b]` with mean `m₀ ∈ (-a, b)` (`0 < a`, `0 < b`,
`Bounded_CR_Appendix.tex:722–724`): `1 - λ (x - m₀) ≥ 0` for all `x ∈ [-a, b]` iff
`λ ∈ [-1 / (a + m₀), 1 / (b - m₀)]`. -/
theorem forall_mem_Icc_neg_one_sub_mul_nonneg_iff {a b m₀ lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm_lo : -a < m₀) (hm_hi : m₀ < b) :
    (∀ x ∈ Set.Icc (-a) b, 0 ≤ 1 - lam * (x - m₀)) ↔
      lam ∈ Set.Icc (-(1 / (a + m₀))) (1 / (b - m₀)) := by
  have ham : 0 < a + m₀ := by linarith
  have hbm : 0 < b - m₀ := by linarith
  have hab : -a ≤ b := by linarith
  refine ⟨fun h ↦ ?_, fun hlam x hx ↦ ?_⟩
  · have hlo : 0 ≤ 1 + lam * (a + m₀) := by
      have := h (-a) ⟨le_rfl, hab⟩
      linarith
    have hhi : 0 ≤ 1 - lam * (b - m₀) := h b ⟨hab, le_rfl⟩
    have hdiv : -lam ≤ 1 / (a + m₀) := (le_div_iff₀ ham).mpr (by rw [neg_mul]; linarith)
    exact ⟨by linarith, (le_div_iff₀ hbm).mpr (by linarith)⟩
  · rw [Set.mem_Icc] at hlam hx
    by_cases h : 0 ≤ lam
    · have h1 : x - m₀ ≤ b - m₀ := sub_le_sub_right hx.2 m₀
      have h2 : lam * (x - m₀) ≤ (1 / (b - m₀)) * (b - m₀) := by
        rcases le_total 0 (x - m₀) with hxm | hxm
        · exact mul_le_mul hlam.2 h1 hxm (one_div_nonneg.mpr hbm.le)
        · exact (mul_nonpos_of_nonneg_of_nonpos h hxm).trans (by positivity)
      rw [one_div_mul_cancel hbm.ne'] at h2
      linarith
    · have hlt : lam < 0 := not_le.mp h
      have h2 : lam * (x - m₀) ≤ 1 := by
        rcases le_total (x - m₀) 0 with hxm | hxm
        · have hneg2 : 0 ≤ m₀ - x := sub_nonneg.mpr (by linarith)
          have hle1 : -lam ≤ 1 / (a + m₀) := by linarith [hlam.1]
          have hle2 : m₀ - x ≤ a + m₀ := by linarith [hx.1]
          calc lam * (x - m₀) = (-lam) * (m₀ - x) := by ring
            _ ≤ (1 / (a + m₀)) * (a + m₀) :=
              mul_le_mul hle1 hle2 hneg2 (one_div_nonneg.mpr ham.le)
            _ = 1 := one_div_mul_cancel ham.ne'
        · exact (mul_nonpos_of_nonpos_of_nonneg hlt.le hxm).trans zero_le_one
      linarith

theorem one_sub_mul_pos_of_interior {m₀ lam x : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlam : lam ∈ betIntervalInterior m₀) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - lam * (x - m₀) := by
  rw [mem_betIntervalInterior_iff] at hlam
  by_cases h : 0 ≤ lam
  · rcases eq_or_lt_of_le h with rfl | hpos
    · simp
    · have h1 : x - m₀ ≤ 1 - m₀ := sub_le_sub_right hx.2 m₀
      have h2 : lam * (x - m₀) < 1 := by
        rcases le_total 0 (x - m₀) with hxm | hxm
        · calc lam * (x - m₀) ≤ lam * (1 - m₀) := mul_le_mul_of_nonneg_left h1 hpos.le
            _ < (1 / (1 - m₀)) * (1 - m₀) := mul_lt_mul_of_pos_right hlam.2 (sub_pos.mpr hm1)
            _ = 1 := one_div_mul_cancel (sub_pos.mpr hm1).ne'
        · exact (mul_nonpos_of_nonneg_of_nonpos h hxm).trans_lt zero_lt_one
      linarith
  · have hlt : lam < 0 := not_le.mp h
    have h2 : lam * (x - m₀) < 1 := by
      rcases le_total (x - m₀) 0 with hxm | hxm
      · have hle2 : m₀ - x ≤ m₀ := by linarith [hx.1]
        have hlt1 : -lam < 1 / m₀ := by linarith [hlam.1]
        calc lam * (x - m₀) = (-lam) * (m₀ - x) := by ring
          _ ≤ (-lam) * m₀ := mul_le_mul_of_nonneg_left hle2 (neg_nonneg.mpr hlt.le)
          _ < (1 / m₀) * m₀ := mul_lt_mul_of_pos_right hlt1 hm0
          _ = 1 := one_div_mul_cancel hm0.ne'
      · exact (mul_nonpos_of_nonpos_of_nonneg hlt.le hxm).trans_lt zero_lt_one
    linarith

theorem singleBetWealth_nonneg {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ betInterval m₀) : 0 ≤ singleBetWealth X m₀ lam n :=
  Finset.prod_nonneg fun i hi ↦
    one_sub_mul_nonneg hm0 hm1 hlam (hX i (Finset.mem_range.mp hi))

theorem singleBetWealth_pos_of_interior {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ betIntervalInterior m₀) : 0 < singleBetWealth X m₀ lam n :=
  Finset.prod_pos fun i hi ↦
    one_sub_mul_pos_of_interior hm0 hm1 hlam (hX i (Finset.mem_range.mp hi))

theorem continuous_singleBetWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    Continuous (fun lam ↦ singleBetWealth X m₀ lam n) := by
  induction n with
  | zero =>
    simpa [singleBetWealth] using continuous_const
  | succ k ih =>
    simp_rw [singleBetWealth_succ]
    exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))

theorem log_singleBetWealth_eq_sum {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)) :
    Real.log (singleBetWealth X m₀ lam n) =
      ∑ i ∈ Finset.range n, Real.log (1 - lam * (X i - m₀)) := by
  rw [singleBetWealth]
  exact Real.log_prod (fun i hi ↦ (hpos i (Finset.mem_range.mp hi)).ne')

/-- Cumulative centered sum `S_n = ∑_{i < n} (X_i - m₀)`. -/
@[expose]
noncomputable def partialDrift (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (X i - m₀)

theorem partialDrift_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    partialDrift X m₀ n = ∑ i ∈ Finset.range n, (X i - m₀) := by rfl

@[simp, grind =]
theorem partialDrift_zero (X : ℕ → ℝ) (m₀ : ℝ) : partialDrift X m₀ 0 = 0 := by
  simp [partialDrift]

@[simp, grind =]
theorem partialDrift_succ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    partialDrift X m₀ (n + 1) = partialDrift X m₀ n + (X n - m₀) := by
  rw [partialDrift, Finset.sum_range_succ, partialDrift]

/-- Intrinsic quadratic variation process `V_n = ∑_{i < n} (X_i - m₀)^2`. -/
@[expose]
noncomputable def intrinsicVariance (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (X i - m₀) ^ 2

theorem intrinsicVariance_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    intrinsicVariance X m₀ n = ∑ i ∈ Finset.range n, (X i - m₀) ^ 2 := by rfl

@[simp, grind =]
theorem intrinsicVariance_zero (X : ℕ → ℝ) (m₀ : ℝ) : intrinsicVariance X m₀ 0 = 0 := by
  simp [intrinsicVariance]

@[simp, grind =]
theorem intrinsicVariance_succ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    intrinsicVariance X m₀ (n + 1) = intrinsicVariance X m₀ n + (X n - m₀) ^ 2 := by
  rw [intrinsicVariance, Finset.sum_range_succ, intrinsicVariance]

theorem intrinsicVariance_nonneg (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    0 ≤ intrinsicVariance X m₀ n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem intrinsicVariance_mono (X : ℕ → ℝ) (m₀ : ℝ) :
    Monotone (intrinsicVariance X m₀) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _

theorem intrinsicVariance_le_mul {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 ≤ m₀) (hm1 : m₀ ≤ 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    intrinsicVariance X m₀ n ≤ n := by
  calc intrinsicVariance X m₀ n
      = ∑ i ∈ Finset.range n, (X i - m₀) ^ 2 := rfl
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hxi := hX i (Finset.mem_range.mp hi)
        have habs : |X i - m₀| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        rw [← sq_abs (X i - m₀)]
        nlinarith [abs_nonneg (X i - m₀)]
    _ = n := by simp

theorem sq_partialDrift_le_mul_intrinsicVariance (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    partialDrift X m₀ n ^ 2 ≤ (n : ℝ) * intrinsicVariance X m₀ n := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) (fun i ↦ X i - m₀)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  simpa [partialDrift, intrinsicVariance] using h

theorem partialDrift_eq_zero_of_intrinsicVariance_eq_zero {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV : intrinsicVariance X m₀ n = 0) : partialDrift X m₀ n = 0 := by
  have hsq : partialDrift X m₀ n ^ 2 ≤ 0 := by
    calc partialDrift X m₀ n ^ 2 ≤ (n : ℝ) * intrinsicVariance X m₀ n :=
          sq_partialDrift_le_mul_intrinsicVariance X m₀ n
      _ = 0 := by rw [hV, mul_zero]
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Maximum hindsight wealth `W^*_n = sup_{λ ∈ I_{m₀}} W_n(λ)`. -/
@[expose]
noncomputable def optimalWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun lam ↦ singleBetWealth X m₀ lam n) '' betInterval m₀)

theorem optimalWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    optimalWealth X m₀ n = sSup ((fun lam ↦ singleBetWealth X m₀ lam n) '' betInterval m₀) := by rfl

private lemma bddAbove_singleBetWealth_image (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    BddAbove ((fun lam ↦ singleBetWealth X m₀ lam n) '' betInterval m₀) :=
  (isCompact_betInterval m₀).bddAbove_image (continuous_singleBetWealth X m₀ n).continuousOn

theorem singleBetWealth_le_optimalWealth {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ}
    (hlam : lam ∈ betInterval m₀) :
    singleBetWealth X m₀ lam n ≤ optimalWealth X m₀ n := by
  rw [optimalWealth_def]
  exact le_csSup (bddAbove_singleBetWealth_image X m₀ n) ⟨lam, hlam, rfl⟩

theorem one_le_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    1 ≤ optimalWealth X m₀ n := by
  calc (1 : ℝ) = singleBetWealth X m₀ 0 n := (singleBetWealth_zero_bet X m₀ n).symm
    _ ≤ optimalWealth X m₀ n := singleBetWealth_le_optimalWealth (zero_mem_betInterval hm0 hm1)

theorem optimalWealth_pos {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    0 < optimalWealth X m₀ n :=
  zero_lt_one.trans_le (one_le_optimalWealth hm0 hm1 n)

@[simp]
theorem optimalWealth_zero (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    optimalWealth X m₀ 0 = 1 := by
  refine le_antisymm ?_ (one_le_optimalWealth hm0 hm1 0)
  rw [optimalWealth_def]
  refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
  rintro _ ⟨_, _, rfl⟩
  simp

theorem optimalWealth_le_pow {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    optimalWealth X m₀ n ≤ (1 + 1 / betaLow m₀) ^ n := by
  have hbl := betaLow_pos hm0 hm1
  rw [optimalWealth_def]
  refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  change singleBetWealth X m₀ lam n ≤ (1 + 1 / betaLow m₀) ^ n
  have hfac : ∀ i < n, 0 ≤ 1 - lam * (X i - m₀) ∧
      1 - lam * (X i - m₀) ≤ 1 + 1 / betaLow m₀ := by
    intro i hi
    have hxi := hX i hi
    have hfac_nn := one_sub_mul_nonneg hm0 hm1 hlam hxi
    have habs_lam : |lam| ≤ 1 / betaLow m₀ := by
      rw [mem_betInterval_iff] at hlam
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : -(1 / betaLow m₀) ≤ -(1 / m₀) :=
          neg_le_neg (one_div_le_one_div_of_le hbl (betaLow_le_left m₀))
        linarith
      · have : 1 / (1 - m₀) ≤ 1 / betaLow m₀ :=
          one_div_le_one_div_of_le hbl (betaLow_le_one_sub m₀)
        linarith
    have habs_x : |X i - m₀| ≤ 1 := abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hmul : -lam * (X i - m₀) ≤ 1 / betaLow m₀ := by
      calc -lam * (X i - m₀) ≤ |-lam * (X i - m₀)| := le_abs_self _
        _ = |lam| * |X i - m₀| := by rw [abs_mul, abs_neg]
        _ ≤ (1 / betaLow m₀) * 1 :=
          mul_le_mul habs_lam habs_x (abs_nonneg _) (one_div_nonneg.mpr hbl.le)
        _ = 1 / betaLow m₀ := mul_one _
    exact ⟨hfac_nn, by linarith⟩
  have haux : ∀ k ≤ n, 0 ≤ singleBetWealth X m₀ lam k ∧
      singleBetWealth X m₀ lam k ≤ (1 + 1 / betaLow m₀) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < n := hk
      obtain ⟨ih_nn, ih_le⟩ := ih hk_lt.le
      obtain ⟨hf_nn, hf_le⟩ := hfac k hk_lt
      rw [singleBetWealth_succ, pow_succ]
      exact ⟨mul_nonneg ih_nn hf_nn, mul_le_mul ih_le hf_le hf_nn (by positivity)⟩
  exact (haux n le_rfl).2

theorem exists_isMaxOn_betInterval (X : ℕ → ℝ) {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (n : ℕ) :
    ∃ lam ∈ betInterval m₀, IsMaxOn (fun y ↦ singleBetWealth X m₀ y n) (betInterval m₀) lam :=
  (isCompact_betInterval m₀).exists_isMaxOn (nonempty_betInterval hm0 hm1)
    (continuous_singleBetWealth X m₀ n).continuousOn

/-- Hindsight-optimal bet `λ^*_n ∈ argmax_{λ ∈ I_{m₀}} W_n(λ)`. -/
@[expose]
noncomputable def optimalBet (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < m₀ ∧ m₀ < 1 then Classical.choose (exists_isMaxOn_betInterval X h.1 h.2 n) else 0

theorem optimalBet_mem {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    optimalBet X m₀ n ∈ betInterval m₀ := by
  have h : 0 < m₀ ∧ m₀ < 1 := ⟨hm0, hm1⟩
  rw [optimalBet, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (exists_isMaxOn_betInterval X hm0 hm1 n)).1

theorem isMaxOn_optimalBet {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    IsMaxOn (fun y ↦ singleBetWealth X m₀ y n) (betInterval m₀) (optimalBet X m₀ n) := by
  have h : 0 < m₀ ∧ m₀ < 1 := ⟨hm0, hm1⟩
  rw [optimalBet, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (exists_isMaxOn_betInterval X hm0 hm1 n)).2

theorem singleBetWealth_optimalBet_eq {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (n : ℕ) :
    singleBetWealth X m₀ (optimalBet X m₀ n) n = optimalWealth X m₀ n := by
  refine le_antisymm (singleBetWealth_le_optimalWealth (optimalBet_mem hm0 hm1 n)) ?_
  rw [optimalWealth_def]
  refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact isMaxOn_optimalBet hm0 hm1 n hy

theorem one_sub_optimalBet_mul_pos {X : ℕ → ℝ} {m₀ : ℝ} {n i : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ j < n, X j ∈ Set.Icc (0 : ℝ) 1) (hi : i < n) :
    0 < 1 - optimalBet X m₀ n * (X i - m₀) := by
  have hmem := optimalBet_mem (X := X) hm0 hm1 n
  have hnn : 0 ≤ 1 - optimalBet X m₀ n * (X i - m₀) :=
    one_sub_mul_nonneg hm0 hm1 hmem (hX i hi)
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  have hprod0 : singleBetWealth X m₀ (optimalBet X m₀ n) n = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hi) heq.symm
  rw [singleBetWealth_optimalBet_eq hm0 hm1 n] at hprod0
  linarith [one_le_optimalWealth (X := X) hm0 hm1 n]

/-- Mixture wealth `W_n = ∫_{I_{m₀}} W_n(λ) π(λ) dλ` with respect to density `π`. -/
@[expose]
noncomputable def mixtureWealth (prior : ℝ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n * prior lam

theorem mixtureWealth_def (prior : ℝ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    mixtureWealth prior X m₀ n =
      ∫ lam in betInterval m₀, singleBetWealth X m₀ lam n * prior lam := by
  rfl

/-- Pathwise regret `R_n = ln W^*_n - ln W_n` of wealth sequence `W` against `W^*_n`. -/
@[expose]
noncomputable def regret (W : ℕ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  Real.log (optimalWealth X m₀ n) - Real.log (W n)

theorem regret_def (W : ℕ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    regret W X m₀ n = Real.log (optimalWealth X m₀ n) - Real.log (W n) := by rfl

/-- Ville event `E_α = {∀ n ≥ 1, W_n ≤ 1 / α}` of paths with uniformly bounded wealth. -/
@[expose]
def villeEvent (W : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ n ≥ 1, W n ≤ 1 / α

theorem villeEvent_def (W : ℕ → ℝ) (α : ℝ) :
    villeEvent W α = (∀ n ≥ 1, W n ≤ 1 / α) := by rfl

theorem villeEvent_iff (W : ℕ → ℝ) (α : ℝ) :
    villeEvent W α ↔ ∀ n ≥ 1, W n ≤ 1 / α := by rfl

/-- Event `E_0 = {limsup_{n → ∞} W_n < ∞}` of paths with eventually bounded wealth. -/
@[expose]
def limsupBoundedEvent (W : ℕ → ℝ) : Prop :=
  Filter.IsBoundedUnder (· ≤ ·) Filter.atTop W

theorem limsupBoundedEvent_def (W : ℕ → ℝ) :
    limsupBoundedEvent W = Filter.IsBoundedUnder (· ≤ ·) Filter.atTop W := by rfl

/-- Event `\tilde{E}_0 = {V_n ↑ ∞ ∧ limsup_{n → ∞} W_n < ∞}`. -/
@[expose]
def lilEvent (W : ℕ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) : Prop :=
  Filter.Tendsto (intrinsicVariance X m₀) Filter.atTop Filter.atTop ∧ limsupBoundedEvent W

theorem lilEvent_def (W : ℕ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) :
    lilEvent W X m₀ =
      (Filter.Tendsto (intrinsicVariance X m₀) Filter.atTop Filter.atTop ∧
        limsupBoundedEvent W) := by rfl

theorem lilEvent_iff (W : ℕ → ℝ) (X : ℕ → ℝ) (m₀ : ℝ) :
    lilEvent W X m₀ ↔
      Filter.Tendsto (intrinsicVariance X m₀) Filter.atTop Filter.atTop ∧
        limsupBoundedEvent W := by rfl

/-! ### Uniform and modified Robbins priors and wealth processes -/

/-- Uniform probability density `m₀ (1 - m₀)` on `I_{m₀} = [-1 / m₀, 1 / (1 - m₀)]`. -/
@[expose]
noncomputable def uniformPriorDensity (m₀ : ℝ) : ℝ := m₀ * (1 - m₀)

theorem uniformPriorDensity_def (m₀ : ℝ) : uniformPriorDensity m₀ = m₀ * (1 - m₀) := by rfl

/-- Unit-initialized uniform mixture wealth `W_n^{(1)}` on `I_{m₀}`. -/
@[expose]
noncomputable def uniformMixtureWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  mixtureWealth (fun _ ↦ uniformPriorDensity m₀) X m₀ n

theorem uniformMixtureWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    uniformMixtureWealth X m₀ n = mixtureWealth (fun _ ↦ uniformPriorDensity m₀) X m₀ n := by rfl

/-- Unnormalized Lebesgue mixture integral `∫_{I_{m₀}} W_n(λ) dλ`. -/
@[expose]
noncomputable def lebesgueMixtureWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  mixtureWealth (fun _ ↦ 1) X m₀ n

theorem lebesgueMixtureWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    lebesgueMixtureWealth X m₀ n = mixtureWealth (fun _ ↦ 1) X m₀ n := by rfl

theorem uniformMixtureWealth_eq_density_mul_lebesgue (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    uniformMixtureWealth X m₀ n = uniformPriorDensity m₀ * lebesgueMixtureWealth X m₀ n := by
  rw [uniformMixtureWealth_def, lebesgueMixtureWealth_def, mixtureWealth_def, mixtureWealth_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
  ring

/-- Scale constant `ln ln (6.6 e)` appearing in the modified Robbins prior. -/
@[expose]
noncomputable def robbinsConstant : ℝ :=
  Real.log (Real.log (6.6 * Real.exp 1))

theorem robbinsConstant_def :
    robbinsConstant = Real.log (Real.log (6.6 * Real.exp 1)) := by rfl

/-- Modified Robbins prior density `π(λ)` supported on `I_{m₀} = [-1 / m₀, 1 / (1 - m₀)]`
(active v3 `Bounded_CR_content_revised.tex:140–143`). -/
@[expose]
noncomputable def robbinsPrior (m₀ lam : ℝ) : ℝ :=
  if 0 < lam then
    robbinsConstant / (2 * lam * Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)) *
      (Real.log (Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)))) ^ 2)
  else if lam < 0 then
    robbinsConstant / (2 * (-lam) * Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))) *
      (Real.log (Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))))) ^ 2)
  else 0

theorem robbinsPrior_def (m₀ lam : ℝ) :
    robbinsPrior m₀ lam =
      if 0 < lam then
        robbinsConstant / (2 * lam * Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)) *
          (Real.log (Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)))) ^ 2)
      else if lam < 0 then
        robbinsConstant / (2 * (-lam) * Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))) *
          (Real.log (Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))))) ^ 2)
      else 0 := by rfl

theorem robbinsPrior_of_pos {m₀ lam : ℝ} (hlam : 0 < lam) :
    robbinsPrior m₀ lam =
      robbinsConstant / (2 * lam * Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)) *
        (Real.log (Real.log (6.6 * Real.exp 1 / ((1 - m₀) * lam)))) ^ 2) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hlam hn

theorem robbinsPrior_of_neg {m₀ lam : ℝ} (hlam : lam < 0) :
    robbinsPrior m₀ lam =
      robbinsConstant / (2 * (-lam) * Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))) *
        (Real.log (Real.log (6.6 * Real.exp 1 / (m₀ * (-lam))))) ^ 2) := by
  rw [robbinsPrior_def, ite_eq_right_iff.mpr fun hpos ↦ absurd hlam (not_lt.mpr hpos.le)]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hlam hn

@[simp]
theorem robbinsPrior_zero (m₀ : ℝ) : robbinsPrior m₀ 0 = 0 := by
  simp [robbinsPrior_def]

/-- Modified Robbins mixture wealth `W_n` on `I_{m₀}`. -/
@[expose]
noncomputable def robbinsMixtureWealth (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) : ℝ :=
  mixtureWealth (robbinsPrior m₀) X m₀ n

theorem robbinsMixtureWealth_def (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ) :
    robbinsMixtureWealth X m₀ n = mixtureWealth (robbinsPrior m₀) X m₀ n := by rfl

/-! ### Elementary logarithm and calculus bounds -/

/-- `1 < ln (6.6 e)` and `0 < ln ln (6.6 e)`. -/
theorem one_lt_log_six_point_six_mul_exp : 1 < Real.log (6.6 * Real.exp 1) := by
  have h1 : (1 : ℝ) < Real.log 6.6 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
  linarith

theorem robbinsConstant_pos : 0 < robbinsConstant :=
  Real.log_pos one_lt_log_six_point_six_mul_exp

/-- `ln (1 - x) ≤ -x` for all `x < 1`. -/
theorem log_one_sub_le {x : ℝ} (hx : x < 1) : Real.log (1 - x) ≤ -x := by
  have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hx)
  linarith

/-- `ln (1 - x) ≥ -x - x^2` for all `|x| ≤ 1 / 2`. -/
theorem log_one_sub_ge_sub_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  have hx' := abs_le.mp hx
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt f (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd := ((hasDerivAt_id t).const_sub 1).log ht1
    refine ((hd.add (hasDerivAt_id t)).add ((hasDerivAt_id t).pow 2)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [ht1]; ring
  rcases le_total 0 x with hx0 | hx0
  · have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact (ContinuousOn.add (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])
          continuous_id.continuousOn).add (continuous_id.pow 2).continuousOn
      · intro t ht
        have ht' := interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht
        exact (hderiv t ⟨by linarith [ht'.1], ht'.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht
        rw [(hderiv t ⟨by linarith [ht'.1], ht'.2.le⟩).deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have h12t : 0 ≤ 1 - 2 * t := by linarith [ht'.2]
        exact div_nonneg (mul_nonneg ht'.1.le h12t) h1t.le
    have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx'.2⟩ hx0
    simp only [f, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    linarith
  · have hanti : AntitoneOn f (Set.Icc (-(1 / 2)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0) ?_ ?_ ?_
      · exact (ContinuousOn.add (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])
          continuous_id.continuousOn).add (continuous_id.pow 2).continuousOn
      · intro t ht
        have ht' := interior_Icc (a := -(1 / 2 : ℝ)) (b := 0) ▸ ht
        exact (hderiv t ⟨ht'.1.le, by linarith [ht'.2]⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_Icc (a := -(1 / 2 : ℝ)) (b := 0) ▸ ht
        rw [(hderiv t ⟨ht'.1.le, by linarith [ht'.2]⟩).deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have h12t : 0 ≤ 1 - 2 * t := by linarith [ht'.2]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht'.2.le h12t) h1t.le
    have h0 : f 0 ≤ f x := hanti ⟨hx'.1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    simp only [f, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    linarith

/-- `ln (1 - x) ≤ -x - x^2 / 4` for all `x ∈ [-1, 1)`. -/
theorem log_one_sub_le_sub_sq_quarter {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 4 := by
  let g : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 4 - Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Ico (-1 : ℝ) 1,
      HasDerivAt g (t * (1 + t) / (2 * (1 - t))) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd := ((hasDerivAt_id t).const_sub 1).log ht1
    refine ((((hasDerivAt_id t).neg).sub
      (((hasDerivAt_id t).pow 2).div_const 4)).sub hd).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [ht1]; ring
  have hcont : ContinuousOn g (Set.Ico (-1) 1) :=
    ((continuous_id.neg.sub ((continuous_id.pow 2).div_const 4)).continuousOn).sub
      (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun t ht ↦ by
        linarith [ht.2])
  rcases le_total 0 x with hx0 | hx0
  · have hmono : MonotoneOn g (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (hcont.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) ?_ ?_
      · intro t ht
        have ht' := interior_Ico (a := (0 : ℝ)) (b := 1) ▸ ht
        exact (hderiv t ⟨by linarith [ht'.1], ht'.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_Ico (a := (0 : ℝ)) (b := 1) ▸ ht
        rw [(hderiv t ⟨by linarith [ht'.1], ht'.2⟩).deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have h1pt : 0 ≤ 1 + t := by linarith [ht'.1]
        exact div_nonneg (mul_nonneg ht'.1.le h1pt) (by linarith)
    have h0 : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx2⟩ hx0
    simp only [g, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, Real.log_one] at h0
    linarith
  · have hanti : AntitoneOn g (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (hcont.mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) ?_ ?_
      · intro t ht
        have ht' := interior_Icc (a := (-1 : ℝ)) (b := 0) ▸ ht
        exact (hderiv t ⟨ht'.1.le, by linarith [ht'.2]⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_Icc (a := (-1 : ℝ)) (b := 0) ▸ ht
        rw [(hderiv t ⟨ht'.1.le, by linarith [ht'.2]⟩).deriv]
        have h1pt : 0 ≤ 1 + t := by linarith [ht'.1]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht'.2.le h1pt)
          (by linarith [ht'.2])
    have h0 : g 0 ≤ g x := hanti ⟨hx1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    simp only [g, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, Real.log_one] at h0
    linarith

/-- `ln (1 + t) ≤ t * (6 + t) / (6 + 4 * t)` for all `t ≥ 0`. -/
theorem log_one_add_le_rational {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (6 + t) / (6 + 4 * t) := by
  let g : ℝ → ℝ := fun u ↦ u * (6 + u) / (6 + 4 * u) - Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (4 * u ^ 3 / ((6 + 4 * u) ^ 2 * (1 + u))) u := by
    intro u hu
    have hu0 : (0 : ℝ) ≤ u := hu
    have h1 : 6 + 4 * u ≠ 0 := by linarith
    have h2 : 1 + u ≠ 0 := by linarith
    have hd_num : HasDerivAt (fun x : ℝ ↦ x * (6 + x)) (1 * (6 + u) + u * 1) u :=
      (hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_add 6)
    have hd_den : HasDerivAt (fun x : ℝ ↦ 6 + 4 * x) 4 u := by
      simpa using ((hasDerivAt_id' u).const_mul 4).const_add 6
    have hd1 := hd_num.div hd_den h1
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id' u).const_add 1).log h2
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1, h2]; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuous_id.mul (continuous_const.add continuous_id)).continuousOn.div
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun u hu ↦ by
            have hu0 : (0 : ℝ) ≤ u := hu
            linarith
      · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          fun u hu ↦ by
            have hu0 : (0 : ℝ) ≤ u := hu
            linarith
    · intro u hu
      have hu' : u ∈ Set.Ici (0 : ℝ) := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
      exact (hderiv u hu').differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ici (0 : ℝ) := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
      have hu0 : (0 : ℝ) ≤ u := hu'
      rw [(hderiv u hu').deriv]
      positivity
  have h0 : g 0 ≤ g t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [g, zero_mul, mul_zero, add_zero, zero_div, Real.log_one, sub_zero] at h0
  linarith

/-- `√x ≤ (x - 1) / ln x` for all `x > 1`. -/
theorem sqrt_le_sub_one_div_log {x : ℝ} (hx : 1 < x) :
    Real.sqrt x ≤ (x - 1) / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [le_div_iff₀ hlog]
  let u := Real.log x / 2
  have hu : 0 < u := div_pos hlog two_pos
  have hxu : x = Real.exp (2 * u) := by
    rw [show 2 * u = Real.log x by ring, Real.exp_log (zero_lt_one.trans hx)]
  have hsqrt : Real.sqrt x = Real.exp u := by
    rw [hxu, show 2 * u = u + u by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos u).le]
  rw [hsqrt, hxu, show Real.log (Real.exp (2 * u)) = 2 * u by rw [Real.log_exp]]
  let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine ((h1.sub h2).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
    ring
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have hexp_sq : Real.exp t + Real.exp (-t) - 2 = Real.exp (-t) * (Real.exp t - 1) ^ 2 := by
      have hmul : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul2 : Real.exp (-t) * (Real.exp t) ^ 2 = Real.exp t := by
        calc Real.exp (-t) * (Real.exp t) ^ 2 = (Real.exp (-t) * Real.exp t) * Real.exp t := by
              ring
          _ = Real.exp t := by rw [hmul, one_mul]
      linear_combination -hmul2 + 2 * hmul
    rw [hexp_sq]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hf0 : f 0 ≤ f u := hmono hu.le
  simp only [f, Real.exp_zero, neg_zero, sub_self, mul_zero] at hf0
  have hmul_le : 2 * u * Real.exp u ≤ (Real.exp u - Real.exp (-u)) * Real.exp u :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le
  have hsimp : (Real.exp u - Real.exp (-u)) * Real.exp u = Real.exp (2 * u) - 1 := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show u + u = 2 * u by ring]
  linarith

/-- `ln u ≤ u ^ 2 / 4` for all `0 < u`. -/
theorem log_le_sq_div_four {u : ℝ} (hu : 0 < u) : Real.log u ≤ u ^ 2 / 4 := by
  have hu2 : 0 < u ^ 2 / 2 := by positivity
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h1 : Real.log (u ^ 2) ≤ u ^ 2 / 2 := by
    calc Real.log (u ^ 2) = Real.log (2 * (u ^ 2 / 2)) := by ring_nf
      _ = Real.log 2 + Real.log (u ^ 2 / 2) := Real.log_mul two_ne_zero hu2.ne'
      _ ≤ Real.log 2 + (u ^ 2 / 2 - 1) := by linarith [Real.log_le_sub_one_of_pos hu2]
      _ ≤ u ^ 2 / 2 := by linarith
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  linarith

private lemma neg_two_log_one_sub_sub_nonpos {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    (0 ≤ u → -2 * Real.log (1 - u) - u * (2 - u) / (1 - u) ≤ 0) ∧
      (u ≤ 0 → 0 ≤ -2 * Real.log (1 - u) - u * (2 - u) / (1 - u)) := by
  let ψ : ℝ → ℝ := fun t ↦ -2 * Real.log (1 - t) - t * (2 - t) / (1 - t)
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ (-(t ^ 2 / (1 - t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s ↦ -2 * Real.log (1 - s)) (-2 * (-1 / (1 - t))) t := by
      simpa using (((hasDerivAt_id' t).const_sub 1).log ht1).const_mul (-2)
    have hd2 : HasDerivAt (fun s ↦ s * (2 - s) / (1 - s))
        (((1 * (2 - t) + t * (-1)) * (1 - t) - t * (2 - t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 2)).div
        ((hasDerivAt_id' t).const_sub 1) ht1
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [ht1]; ring
  have hanti : AntitoneOn ψ (Set.Ioo (-1) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.mul continuousOn_const
          (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
            fun t ht ↦ by linarith [ht.2])
      · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.div
          (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ by linarith [ht.2]
    · intro t ht
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using ht
      exact (hderiv t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using ht
      rw [(hderiv t ht').deriv]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  exact ⟨fun hu0 ↦ hψ0 ▸ hanti h0mem hu hu0, fun hu0 ↦ hψ0 ▸ hanti hu h0mem hu0⟩

/-- `ln (1 - λ x) ≥ -λ x + x^2 (ln (1 - |λ|) + |λ|)` for `|λ| < 1` and `|x| ≤ 1`. -/
theorem log_one_sub_ge_linear_add_sq {lam x : ℝ} (hlam : |lam| < 1) (hx : |x| ≤ 1) :
    -lam * x + x ^ 2 * (Real.log (1 - |lam|) + |lam|) ≤ Real.log (1 - lam * x) := by
  by_cases h0 : lam = 0 ∨ x = 0
  · rcases h0 with rfl | rfl <;> simp
  push Not at h0
  set a := |lam|
  have ha0 : 0 < a := abs_pos.mpr h0.1
  have ha1 : a < 1 := hlam
  set u := lam * x
  have hu0 : u ≠ 0 := mul_ne_zero h0.1 h0.2
  have hua : |u| ≤ a := by
    calc |u| = |lam| * |x| := abs_mul lam x
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hx ha0.le
      _ = a := mul_one a
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (hua.trans_lt ha1)
  let φ : ℝ → ℝ := fun t ↦ (Real.log (1 - t) + t) / t ^ 2
  have hφ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, t ≠ 0 →
      HasDerivAt φ ((-2 * Real.log (1 - t) - t * (2 - t) / (1 - t)) / t ^ 3) t := by
    intro t ht ht0
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 - s) + s) (-1 / (1 - t) + 1) t :=
      (((hasDerivAt_id' t).const_sub 1).log ht1).add (hasDerivAt_id' t)
    refine (hd1.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [ht0, ht1]; ring
  have hφ_cont_pos : ContinuousOn φ (Set.Ioc 0 a) := by
    refine ContinuousOn.div ?_ (continuous_id.pow 2).continuousOn fun t ht ↦
      pow_ne_zero 2 ht.1.ne'
    exact (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ by simp only [Pi.sub_apply, id_eq]; linarith [ht.2, ha1]).add
      continuous_id.continuousOn
  have hφ_anti_pos : AntitoneOn φ (Set.Ioc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 a) hφ_cont_pos ?_ ?_
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 a := by simpa [interior_Ioc] using ht
      exact (hφ_deriv t ⟨by linarith [ht'.1], ht'.2.trans ha1⟩
        ht'.1.ne').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 a := by simpa [interior_Ioc] using ht
      have ht_mem : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht'.1], ht'.2.trans ha1⟩
      rw [(hφ_deriv t ht_mem ht'.1.ne').deriv]
      exact div_nonpos_of_nonpos_of_nonneg ((neg_two_log_one_sub_sub_nonpos ht_mem).1 ht'.1.le)
        (pow_nonneg ht'.1.le 3)
  have hφ_le : φ a ≤ φ u := by
    rcases lt_or_gt_of_ne hu0 with huneg | hupos
    · have hhalf_le : -(1 / 2 : ℝ) ≤ φ u := by
        have hlog_neg : -u - u ^ 2 / 2 ≤ Real.log (1 - u) := by
          let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
          have hgd : ∀ t ∈ Set.Icc u 0, HasDerivAt g (-(t ^ 2 / (1 - t))) t := by
            intro t ht
            have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
            refine ((((hasDerivAt_id' t).const_sub 1).log ht1).add (hasDerivAt_id' t) |>.add
              ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
            field_simp [ht1]; ring
          have hganti : AntitoneOn g (Set.Icc u 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
            · exact ((ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
                fun t ht ↦ by simp only [Pi.sub_apply, id_eq]; linarith [ht.2]).add
                continuous_id.continuousOn).add ((continuous_id.pow 2).div_const 2).continuousOn
            · intro t ht
              have ht' : t ∈ Set.Ioo u 0 := by simpa [interior_Icc] using ht
              exact (hgd t ⟨ht'.1.le, ht'.2.le⟩).differentiableAt.differentiableWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo u 0 := by simpa [interior_Icc] using ht
              rw [(hgd t ⟨ht'.1.le, ht'.2.le⟩).deriv]
              exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith [ht'.2]))
          have hg0 := hganti ⟨le_rfl, huneg.le⟩ ⟨huneg.le, le_rfl⟩ huneg.le
          simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_div] at hg0
          linarith
        have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
        rw [show φ u = (Real.log (1 - u) + u) / u ^ 2 from rfl, le_div_iff₀ hu2_pos]
        linarith
      have hle_half : φ a ≤ -(1 / 2 : ℝ) := by
        have hlog_pos : Real.log (1 - a) ≤ -a - a ^ 2 / 2 := by
          let g : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 2 - Real.log (1 - t)
          have hgd : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (t ^ 2 / (1 - t)) t := by
            intro t ht
            have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
            refine ((((hasDerivAt_id' t).neg).sub ((hasDerivAt_pow 2 t).div_const 2)).sub
              (((hasDerivAt_id' t).const_sub 1).log ht1)).congr_deriv ?_
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
            field_simp [ht1]; ring
          have hgmono : MonotoneOn g (Set.Ico 0 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
            · exact ((continuous_id.neg.sub ((continuous_id.pow 2).div_const 2)).continuousOn).sub
                (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun t ht ↦ by
                  linarith [ht.2])
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 1 := by simpa [interior_Ico] using ht
              exact (hgd t ⟨ht'.1.le, ht'.2⟩).differentiableAt.differentiableWithinAt
            · intro t ht
              have ht' : t ∈ Set.Ioo 0 1 := by simpa [interior_Ico] using ht
              rw [(hgd t ⟨ht'.1.le, ht'.2⟩).deriv]
              exact div_nonneg (sq_nonneg _) (by linarith [ht'.2])
          have hg0 := hgmono ⟨le_rfl, zero_lt_one⟩ ⟨ha0.le, ha1⟩ ha0.le
          simp only [g, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_div, sub_zero, Real.log_one] at hg0
          linarith
        have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha0.ne'
        rw [show φ a = (Real.log (1 - a) + a) / a ^ 2 from rfl, div_le_iff₀ ha2_pos]
        linarith
      exact hle_half.trans hhalf_le
    · exact hφ_anti_pos ⟨hupos, (le_abs_self u).trans hua⟩ ⟨ha0, le_rfl⟩
        ((le_abs_self u).trans hua)
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
  have hmul : (Real.log (1 - a) + a) / a ^ 2 * u ^ 2 ≤ Real.log (1 - u) + u :=
    (le_div_iff₀ hu2_pos).mp hφ_le
  have hxeq : u ^ 2 / a ^ 2 = x ^ 2 := by
    have : a ^ 2 = lam ^ 2 := sq_abs lam
    rw [this, show u = lam * x from rfl, mul_pow,
      mul_div_cancel_left₀ _ (sq_pos_of_ne_zero h0.1).ne']
  rw [div_mul_comm, hxeq, mul_comm (x ^ 2)] at hmul
  linarith

/-! ### Per-round e-variable multiplicative decomposition of a nonnegative martingale -/

/-- Per-round e-variable `E_{n+1} = (M_{n+1} / M_n) 1_{M_n > 0}` (with `0/0 := 0`) from
Section 2 (`Bounded_CR_content_revised.tex:71–72`), indexed by `n : ℕ` so that `perRoundEVar M n`
represents the multiplicative factor from time `n` to `n + 1`. -/
@[expose]
noncomputable def perRoundEVar {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < M n ω then M (n + 1) ω / M n ω else 0

theorem perRoundEVar_def {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    perRoundEVar M n ω = if 0 < M n ω then M (n + 1) ω / M n ω else 0 := by rfl

theorem perRoundEVar_nonneg {Ω : Type*} {M : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hM : 0 ≤ M (n + 1) ω) : 0 ≤ perRoundEVar M n ω := by
  rw [perRoundEVar_def]
  split_ifs with h
  · exact div_nonneg hM h.le
  · exact le_rfl

/-- Absorption at zero for a nonnegative martingale: if `M` is a test martingale under `P`, then
`M n ω = 0 → M (n + 1) ω = 0` holds `P`-almost surely. -/
theorem ae_eq_zero_succ_of_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (n : ℕ) :
    ∀ᵐ ω ∂P, M n ω = 0 → M (n + 1) ω = 0 := by
  set s : Set Ω := {ω | M n ω ≤ 0}
  have hs_F : MeasurableSet[ℱ n] s :=
    measurableSet_le (hM.stronglyAdapted n).measurable measurable_const
  have hs_mΩ : MeasurableSet s := ℱ.le n s hs_F
  have hMn_zero_on : M n =ᵐ[P.restrict s] 0 := by
    filter_upwards [ae_restrict_of_ae (hM.ae_nonneg n), ae_restrict_mem hs_mΩ] with ω hnn hle
    exact le_antisymm hle hnn
  have hint_zero : ∫ ω in s, M (n + 1) ω ∂P = 0 := by
    rw [← hM.martingale.setIntegral_eq (Nat.le_succ n) hs_F,
      setIntegral_congr_ae hs_mΩ (by
        filter_upwards [hM.ae_nonneg n] with ω hnn hmem
        exact le_antisymm hmem hnn)]
    simp
  have hMsucc_zero : M (n + 1) =ᵐ[P.restrict s] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (hM.ae_nonneg (n + 1)))
      (hM.integrable (n + 1)).integrableOn).mp hint_zero
  have hMsucc_imp : ∀ᵐ ω ∂P, ω ∈ s → M (n + 1) ω = 0 :=
    (ae_restrict_iff' hs_mΩ).mp hMsucc_zero
  filter_upwards [hMsucc_imp] with ω hω h0
  exact hω (le_of_eq h0)

/-- Multiplicative e-variable decomposition (`Bounded_CR_content_revised.tex:71–72`): for any test
martingale `M` with `M 0 =ᵐ[P] 1`, `M n = ∏_{i < n} E_{i+1}` holds `P`-almost surely for every
`n : ℕ`. -/
theorem ae_prod_perRoundEVar_eq_of_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [SigmaFiniteFiltration P ℱ]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (n : ℕ) :
    ∀ᵐ ω ∂P, (∏ i ∈ Finset.range n, perRoundEVar M i ω) = M n ω := by
  induction n with
  | zero =>
    filter_upwards [hM0] with ω h0
    simp [h0]
  | succ k ih =>
    filter_upwards [ih, hM.ae_nonneg k, ae_eq_zero_succ_of_isTestMartingale hM k] with
      ω hprod hnn habs
    rw [Finset.prod_range_succ, hprod, perRoundEVar_def]
    split_ifs with hpos
    · exact mul_div_cancel₀ _ hpos.ne'
    · have hk0 : M k ω = 0 := le_antisymm (not_lt.mp hpos) hnn
      rw [habs hk0, mul_zero]

private lemma setLIntegral_ofReal_perRoundEVar_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (perRoundEVar M n ω) ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (if 0 < M n ω then (1 : ℝ) else 0) ∂P := by
  have hMn_meas : Measurable[ℱ n] (M n) := (hM.stronglyAdapted n).measurable
  have hMsucc_meas : Measurable (M (n + 1)) :=
    ((hM.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1))).measurable
  let A : ℕ → Set Ω := fun k ↦ {ω | ((k + 1 : ℕ) : ℝ)⁻¹ ≤ M n ω}
  have hA_F (k : ℕ) : MeasurableSet[ℱ n] (A k) :=
    measurableSet_le measurable_const hMn_meas
  let g : ℕ → Ω → ℝ := fun k ω ↦ if ω ∈ A k then (M n ω)⁻¹ else 0
  have hg_eq_ind (k : ℕ) : g k = (A k).indicator (fun ω ↦ (M n ω)⁻¹) := by
    ext ω
    by_cases h : ω ∈ A k <;> simp [g, h]
  have hg_sm (k : ℕ) : StronglyMeasurable[ℱ n] (g k) := by
    rw [hg_eq_ind k]
    exact hMn_meas.inv.stronglyMeasurable.indicator (hA_F k)
  have hg_bound (k : ℕ) (ω : Ω) : ‖g k ω‖ ≤ (k + 1 : ℕ) := by
    by_cases h : ω ∈ A k
    · have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hpos : 0 < M n ω := hkpos.trans_le h
      simp only [g, h, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_le_comm₀ hpos (by positivity)).mpr h
    · simp only [g, h, ↓reduceIte, norm_zero]
      positivity
  have hfk_int (k : ℕ) : Integrable (fun ω ↦ g k ω * M (n + 1) ω) P := by
    refine ((hM.integrable (n + 1)).norm.const_mul ((k + 1 : ℕ) : ℝ)).mono'
      (((hg_sm k).mono (ℱ.le n)).aestronglyMeasurable.mul
        (hM.integrable (n + 1)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg_bound k ω) (norm_nonneg _)
  have hstep (k : ℕ) :
      ∫⁻ ω in s, ENNReal.ofReal (g k ω * M (n + 1) ω) ∂P =
        ∫⁻ ω in s, ENNReal.ofReal (if ω ∈ A k then (1 : ℝ) else 0) ∂P := by
    have hnn_lhs : 0 ≤ᵐ[P.restrict s] fun ω ↦ g k ω * M (n + 1) ω := by
      filter_upwards [ae_restrict_of_ae (hM.ae_nonneg (n + 1))] with ω hnn
      by_cases h : ω ∈ A k
      · have hpos : 0 < M n ω :=
          (inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).trans_le h
        simp only [g, h, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) hnn
      · simp [g, h]
    have hnn_rhs : 0 ≤ᵐ[P.restrict s] fun ω ↦ if ω ∈ A k then (1 : ℝ) else 0 :=
      Eventually.of_forall fun ω ↦ by
        change (0 : ℝ) ≤ if ω ∈ A k then (1 : ℝ) else 0
        split_ifs <;> norm_num
    have hrhs_int : IntegrableOn (fun ω ↦ if ω ∈ A k then (1 : ℝ) else 0) s P := by
      have : (fun ω ↦ if ω ∈ A k then (1 : ℝ) else 0) = (A k).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : ω ∈ A k <;> simp [h]
      rw [this]
      exact ((integrable_const (1 : ℝ)).indicator (ℱ.le n _ (hA_F k))).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal (hfk_int k).integrableOn hnn_lhs,
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int hnn_rhs]
    congr 1
    have hpull :=
      condExp_mul_of_stronglyMeasurable_left (hg_sm k) (hfk_int k) (hM.integrable (n + 1))
    rw [← setIntegral_condExp (ℱ.le n) (hfk_int k) hs]
    refine setIntegral_congr_ae (ℱ.le n s hs) ?_
    filter_upwards [hpull, hM.martingale.condExp_ae_eq (Nat.le_succ n)] with ω hp hm _
    change P[g k * M (n + 1) | ℱ n] ω = _
    rw [hp, Pi.mul_apply, hm]
    by_cases h : ω ∈ A k
    · have hpos : 0 < M n ω :=
        (inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).trans_le h
      simp [g, h, inv_mul_cancel₀ hpos.ne']
    · simp [g, h]
  have hA_mono : Monotone A := by
    intro i j hij ω hω
    have hle : ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ((i + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact hle.trans hω
  have hsup_lhs : ∀ᵐ ω ∂P.restrict s,
      ENNReal.ofReal (perRoundEVar M n ω) =
        ⨆ k : ℕ, ENNReal.ofReal (g k ω * M (n + 1) ω) := by
    filter_upwards [ae_restrict_of_ae (hM.ae_nonneg (n + 1))] with ω _
    rw [perRoundEVar_def]
    by_cases hpos : 0 < M n ω
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn]
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M n ω)⁻¹
      have hmem₀ : ω ∈ A k₀ := by
        have hk0_pos : (0 : ℝ) < (k₀ + 1 : ℕ) := by positivity
        have hlt : (M n ω)⁻¹ < (k₀ + 1 : ℕ) := hk₀.trans (by norm_cast; omega)
        exact (inv_le_comm₀ hpos hk0_pos).mp hlt.le
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · refine le_iSup_of_le k₀ ?_
        simp only [g, hmem₀, ↓reduceIte, div_eq_inv_mul, le_rfl]
      · by_cases hmem : ω ∈ A k
        · simp only [g, hmem, ↓reduceIte, div_eq_inv_mul, le_rfl]
        · simp only [g, hmem, ↓reduceIte, zero_mul, ENNReal.ofReal_zero, zero_le]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hpos, ENNReal.ofReal_zero]
      symm
      refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
      have hnot : ω ∉ A k := fun hmem ↦
        hpos ((inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).trans_le hmem)
      simp [g, hnot]
  have hsup_rhs : ∀ ω, ENNReal.ofReal (if 0 < M n ω then (1 : ℝ) else 0) =
      ⨆ k : ℕ, ENNReal.ofReal (if ω ∈ A k then (1 : ℝ) else 0) := by
    intro ω
    by_cases hpos : 0 < M n ω
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn]
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M n ω)⁻¹
      have hmem₀ : ω ∈ A k₀ := by
        have hk0_pos : (0 : ℝ) < (k₀ + 1 : ℕ) := by positivity
        have hlt : (M n ω)⁻¹ < (k₀ + 1 : ℕ) := hk₀.trans (by norm_cast; omega)
        exact (inv_le_comm₀ hpos hk0_pos).mp hlt.le
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · refine le_iSup_of_le k₀ ?_
        simp [hmem₀]
      · split_ifs <;> simp
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hpos, ENNReal.ofReal_zero]
      symm
      refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
      have hnot : ω ∉ A k := fun hmem ↦
        hpos ((inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).trans_le hmem)
      simp [hnot]
  have hmeas_lhs (k : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (g k ω * M (n + 1) ω) :=
    (((hg_sm k).mono (ℱ.le n)).measurable.mul hMsucc_meas).ennreal_ofReal
  have hmeas_rhs (k : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (if ω ∈ A k then (1 : ℝ) else 0) := by
    have hfun : (fun ω ↦ ENNReal.ofReal (if ω ∈ A k then (1 : ℝ) else 0)) =
        fun ω ↦ ENNReal.ofReal ((A k).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; by_cases h : ω ∈ A k <;> simp [h]
    rw [hfun]
    exact (measurable_const.indicator (ℱ.le n _ (hA_F k))).ennreal_ofReal
  have hmono_lhs : Monotone fun k ω ↦ ENNReal.ofReal (g k ω * M (n + 1) ω) := by
    intro i j hij ω
    by_cases hi : ω ∈ A i
    · have hj : ω ∈ A j := hA_mono hij hi
      simp [g, hi, hj]
    · simp only [g, hi, ↓reduceIte, zero_mul, ENNReal.ofReal_zero, zero_le]
  have hmono_rhs : Monotone fun k ω ↦ ENNReal.ofReal (if ω ∈ A k then (1 : ℝ) else 0) := by
    intro i j hij ω
    by_cases hi : ω ∈ A i
    · have hj : ω ∈ A j := hA_mono hij hi
      simp [hi, hj]
    · simp [hi]
  rw [lintegral_congr_ae hsup_lhs, lintegral_iSup hmeas_lhs hmono_lhs,
    lintegral_congr hsup_rhs, lintegral_iSup hmeas_rhs hmono_rhs]
  exact iSup_congr hstep

/-- Every per-round factor `perRoundEVar M n` of a test martingale `M` on a finite measure space
is `P`-integrable. -/
theorem integrable_perRoundEVar_of_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (n : ℕ) :
    Integrable (perRoundEVar M n) P := by
  have hmeas : Measurable (perRoundEVar M n) := by
    have h1 : Measurable (M n) := ((hM.stronglyAdapted n).mono (ℱ.le n)).measurable
    have h2 : Measurable (M (n + 1)) :=
      ((hM.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1))).measurable
    have hset : MeasurableSet {ω | 0 < M n ω} := measurableSet_lt measurable_const h1
    have : perRoundEVar M n = {ω | 0 < M n ω}.indicator (fun ω ↦ M (n + 1) ω / M n ω) := by
      ext ω
      by_cases h : 0 < M n ω <;> simp [perRoundEVar_def, h]
    rw [this]
    exact (h2.div h1).indicator hset
  have hnn : 0 ≤ᵐ[P] perRoundEVar M n := by
    filter_upwards [hM.ae_nonneg (n + 1)] with ω hω using perRoundEVar_nonneg hω
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn, ← setLIntegral_univ,
    setLIntegral_ofReal_perRoundEVar_eq hM n MeasurableSet.univ]
  refine ne_of_lt ((lintegral_mono (g := fun _ ↦ (1 : ENNReal)) fun ω ↦ ?_).trans_lt ?_)
  · split_ifs <;> simp
  · rw [setLIntegral_univ, lintegral_const, one_mul]
    exact measure_lt_top P Set.univ

/-- Conditional expectation of the per-round e-variable (`Bounded_CR_content_revised.tex:71–72`):
for any test martingale `M` on a finite measure space,
`P[perRoundEVar M n | ℱ n] =ᵐ[P] fun ω ↦ if 0 < M n ω then 1 else 0`. -/
theorem condExp_perRoundEVar_ae_eq_of_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (n : ℕ) :
    P[perRoundEVar M n | ℱ n] =ᵐ[P] fun ω ↦ if 0 < M n ω then 1 else 0 := by
  have hint := integrable_perRoundEVar_of_isTestMartingale hM n
  have hMn_meas : Measurable[ℱ n] (M n) := (hM.stronglyAdapted n).measurable
  have hset_F : MeasurableSet[ℱ n] {ω | 0 < M n ω} := measurableSet_lt measurable_const hMn_meas
  have hsm_rhs : StronglyMeasurable[ℱ n] (fun ω ↦ if 0 < M n ω then (1 : ℝ) else 0) := by
    have : (fun ω ↦ if 0 < M n ω then (1 : ℝ) else 0) =
        {ω | 0 < M n ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : 0 < M n ω <;> simp [h]
    rw [this]
    exact stronglyMeasurable_const.indicator hset_F
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hint ?_ ?_
    hsm_rhs.aestronglyMeasurable).symm
  · intro s _ _
    exact (((integrable_const (1 : ℝ)).indicator (ℱ.le n _ hset_F)).congr
      (Eventually.of_forall fun ω ↦ by by_cases h : 0 < M n ω <;> simp [h])).integrableOn
  · intro s hs _
    have hnn_lhs : 0 ≤ᵐ[P.restrict s] perRoundEVar M n := by
      filter_upwards [ae_restrict_of_ae (hM.ae_nonneg (n + 1))] with ω hω using
        perRoundEVar_nonneg hω
    have hnn_rhs : 0 ≤ᵐ[P.restrict s] fun ω ↦ if 0 < M n ω then (1 : ℝ) else 0 :=
      Eventually.of_forall fun ω ↦ by
        change (0 : ℝ) ≤ if 0 < M n ω then (1 : ℝ) else 0
        split_ifs <;> norm_num
    have hint_rhs : IntegrableOn (fun ω ↦ if 0 < M n ω then (1 : ℝ) else 0) s P :=
      (((integrable_const (1 : ℝ)).indicator (ℱ.le n _ hset_F)).congr
        (Eventually.of_forall fun ω ↦ by by_cases h : 0 < M n ω <;> simp [h])).integrableOn
    have hof := setLIntegral_ofReal_perRoundEVar_eq hM n hs
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn_lhs,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs] at hof
    exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_lhs)
      (integral_nonneg_of_ae hnn_rhs)).mp hof).symm

/-- Each per-round factor `perRoundEVar M n` of a test martingale `M` is a conditional e-variable:
`P[perRoundEVar M n | ℱ n] ≤ᵐ[P] 1`. -/
theorem condExp_perRoundEVar_le_one_of_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hM : IsTestMartingale M ℱ P) (n : ℕ) :
    P[perRoundEVar M n | ℱ n] ≤ᵐ[P] 1 := by
  filter_upwards [condExp_perRoundEVar_ae_eq_of_isTestMartingale hM n] with ω hω
  rw [hω]
  change (if 0 < M n ω then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

end Papers.arxiv_2604_20172
