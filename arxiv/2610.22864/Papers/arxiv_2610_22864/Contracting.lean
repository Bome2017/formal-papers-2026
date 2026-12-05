module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiao Liu, Lijian Lu, Mingzheng Wang, "The
   Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization",
   arXiv:2610.22864 (v1), https://arxiv.org/abs/2610.22864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Platform Data Contracting, Credibility, and Threat Discipline

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
sequential data-contracting protocol, platform data-value decomposition, limited implementation
credibility, implementation-cost microfoundation, and conditional unilateral-information threat
bound from Hexiao Liu, Lijian Lu, and Mingzheng Wang, *The Source of Data Value: Consumer
Disclosure, Access Design, and Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

* **Four-state revenues & sequential contracting**:
  `Papers.arxiv_2610_22864.FourStateRevenues`,
  `Papers.arxiv_2610_22864.salesRevenueEffect`,
  `Papers.arxiv_2610_22864.competitionThreatEffect`,
  `Papers.arxiv_2610_22864.FeeSchedule`,
  `Papers.arxiv_2610_22864.seller2AcceptsAfterAccept`,
  `Papers.arxiv_2610_22864.seller2AcceptsAfterReject`,
  `Papers.arxiv_2610_22864.seller1RejectionPayoff`,
  `Papers.arxiv_2610_22864.seller1Accepts`,
  `Papers.arxiv_2610_22864.IsFullImplementationSchedule`,
  `Papers.arxiv_2610_22864.IsTightImplementationSchedule`,
  `Papers.arxiv_2610_22864.fullImplFees`,
  `Papers.arxiv_2610_22864.lemma_seller_adoption_fees`.
* **Platform data value decomposition**:
  `Papers.arxiv_2610_22864.platformCommissionValue`,
  `Papers.arxiv_2610_22864.platformMonetizationValue`,
  `Papers.arxiv_2610_22864.platformDataValue`,
  `Papers.arxiv_2610_22864.prop_platform_data_value`.
* **Limited implementation credibility**:
  `Papers.arxiv_2610_22864.credibilityWeight`,
  `Papers.arxiv_2610_22864.seller1LimitedRejectionPayoff`,
  `Papers.arxiv_2610_22864.seller1LimitedAccepts`,
  `Papers.arxiv_2610_22864.IsLimitedImplementationSchedule`,
  `Papers.arxiv_2610_22864.limitedCredibilityFees`,
  `Papers.arxiv_2610_22864.limitedDataValue`,
  `Papers.arxiv_2610_22864.prop_limited_commitment`.
* **Credibility microfoundation**:
  `Papers.arxiv_2610_22864.continuationLoss`,
  `Papers.arxiv_2610_22864.endogenousCredibility`,
  `Papers.arxiv_2610_22864.netPlatformDataValue`,
  `Papers.arxiv_2610_22864.prop_credibility_microfoundation`.
* **Conditional bound on threat value**:
  `Papers.arxiv_2610_22864.usableUnilateralInfo`,
  `Papers.arxiv_2610_22864.integrableOn_of_measurable_mem_Icc`,
  `Papers.arxiv_2610_22864.prop_threat_discipline`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):

* Section 2.1:
  `FourStateRevenues`, `salesRevenueEffect`, `competitionThreatEffect`, `FeeSchedule`,
  `seller2AcceptsAfterAccept`, `seller2AcceptsAfterReject`, `seller1RejectionPayoff`,
  `seller1Accepts`, `IsFullImplementationSchedule`, `IsTightImplementationSchedule`,
  `fullImplFees`, `lemma_seller_adoption_fees`.
* Section 2.1:
  `platformCommissionValue`, `platformMonetizationValue`, `platformDataValue`,
  `prop_platform_data_value`.
* Section 2.1:
  `credibilityWeight`, `seller1LimitedRejectionPayoff`, `seller1LimitedAccepts`,
  `IsLimitedImplementationSchedule`, `limitedCredibilityFees`, `limitedDataValue`,
  `prop_limited_commitment`.
* Appendix EC.2.1:
  `continuationLoss`, `endogenousCredibility`, `netPlatformDataValue`,
  `prop_credibility_microfoundation`.
* Appendix EC.2.2:
  `usableUnilateralInfo`, `integrableOn_of_measurable_mem_Icc`, `prop_threat_discipline`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory ProbabilityTheory

/-! ### Four-state revenues and sequential contracting -/

/-- Gross product revenues of each seller across the four adoption configurations. -/
@[ext]
structure FourStateRevenues where
  /-- Gross revenue of each seller when neither seller adopts (`R_N`). -/
  rN : ℝ
  /-- Gross revenue of each seller when both sellers adopt (`R_B`). -/
  rB : ℝ
  /-- Gross revenue of the sole adopting seller under exclusive access (`R_I`). -/
  rI : ℝ
  /-- Gross revenue of the nonadopting rival under exclusive access (`R_U`). -/
  rU : ℝ

/-- Bilateral sales-revenue effect `G = R_B - R_N`. -/
def salesRevenueEffect (R : FourStateRevenues) : ℝ := R.rB - R.rN

@[simp]
lemma salesRevenueEffect_def (R : FourStateRevenues) :
    salesRevenueEffect R = R.rB - R.rN := by rfl

/-- Competition-threat effect `T = R_N - R_U`. -/
def competitionThreatEffect (R : FourStateRevenues) : ℝ := R.rN - R.rU

@[simp]
lemma competitionThreatEffect_def (R : FourStateRevenues) :
    competitionThreatEffect R = R.rN - R.rU := by rfl

/-- History-dependent sequential data-service fee schedule offered by the platform. -/
@[ext]
structure FeeSchedule where
  /-- Access fee charged to the first offeree (`F_1`). -/
  f1 : ℝ
  /-- Access fee charged to the second offeree after the first accepts (`F_{2|AC}`). -/
  f2AC : ℝ
  /-- Access fee charged to the second offeree after the first rejects (`F_{2|RE}`). -/
  f2RE : ℝ

/-- Participation predicate for the second offeree after the first offeree accepts. -/
def seller2AcceptsAfterAccept (R : FourStateRevenues) (γ f2AC : ℝ) : Prop :=
  (1 - γ) * R.rU ≤ (1 - γ) * R.rB - f2AC

@[simp]
lemma seller2AcceptsAfterAccept_iff (R : FourStateRevenues) (γ f2AC : ℝ) :
    seller2AcceptsAfterAccept R γ f2AC ↔ (1 - γ) * R.rU ≤ (1 - γ) * R.rB - f2AC := by rfl

/-- Participation predicate for the second offeree after the first offeree rejects. -/
def seller2AcceptsAfterReject (R : FourStateRevenues) (γ f2RE : ℝ) : Prop :=
  (1 - γ) * R.rN ≤ (1 - γ) * R.rI - f2RE

@[simp]
lemma seller2AcceptsAfterReject_iff (R : FourStateRevenues) (γ f2RE : ℝ) :
    seller2AcceptsAfterReject R γ f2RE ↔ (1 - γ) * R.rN ≤ (1 - γ) * R.rI - f2RE := by rfl

/-- Continuation net profit obtained by the first offeree upon rejecting under `f2RE`. -/
noncomputable def seller1RejectionPayoff (R : FourStateRevenues) (γ f2RE : ℝ) : ℝ :=
  by classical exact
    if seller2AcceptsAfterReject R γ f2RE then (1 - γ) * R.rU else (1 - γ) * R.rN

lemma seller1RejectionPayoff_of_accept (R : FourStateRevenues) (γ f2RE : ℝ)
    (h : seller2AcceptsAfterReject R γ f2RE) :
    seller1RejectionPayoff R γ f2RE = (1 - γ) * R.rU := by
  classical
  simp only [seller1RejectionPayoff, h, ↓reduceIte]

lemma seller1RejectionPayoff_of_reject (R : FourStateRevenues) (γ f2RE : ℝ)
    (h : ¬ seller2AcceptsAfterReject R γ f2RE) :
    seller1RejectionPayoff R γ f2RE = (1 - γ) * R.rN := by
  classical
  simp only [seller1RejectionPayoff, h, ↓reduceIte]

/-- Participation predicate for the first offeree under fee schedule `F` and commission `γ`. -/
def seller1Accepts (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) : Prop :=
  by classical exact
    seller1RejectionPayoff R γ F.f2RE ≤
      (if seller2AcceptsAfterAccept R γ F.f2AC then (1 - γ) * R.rB else (1 - γ) * R.rI) - F.f1

lemma seller1Accepts_of_accept (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule)
    (h : seller2AcceptsAfterAccept R γ F.f2AC) :
    seller1Accepts R γ F ↔ seller1RejectionPayoff R γ F.f2RE ≤ (1 - γ) * R.rB - F.f1 := by
  classical
  simp only [seller1Accepts, h, ↓reduceIte]

lemma seller1Accepts_of_reject (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule)
    (h : ¬ seller2AcceptsAfterAccept R γ F.f2AC) :
    seller1Accepts R γ F ↔ seller1RejectionPayoff R γ F.f2RE ≤ (1 - γ) * R.rI - F.f1 := by
  classical
  simp only [seller1Accepts, h, ↓reduceIte]

/-- Predicate stating that fee schedule `F` induces acceptance at every stage of the game. -/
def IsFullImplementationSchedule (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) : Prop :=
  seller1Accepts R γ F ∧
    seller2AcceptsAfterAccept R γ F.f2AC ∧
    seller2AcceptsAfterReject R γ F.f2RE

@[simp]
lemma isFullImplementationSchedule_iff (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) :
    IsFullImplementationSchedule R γ F ↔
      seller1Accepts R γ F ∧
        seller2AcceptsAfterAccept R γ F.f2AC ∧
        seller2AcceptsAfterReject R γ F.f2RE := by rfl

/-- Predicate stating that all three sequential participation constraints bind with equality. -/
def IsTightImplementationSchedule (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule) : Prop :=
  by classical exact
    seller1RejectionPayoff R γ F.f2RE =
        (if seller2AcceptsAfterAccept R γ F.f2AC then (1 - γ) * R.rB else (1 - γ) * R.rI) -
          F.f1 ∧
      (1 - γ) * R.rU = (1 - γ) * R.rB - F.f2AC ∧
      (1 - γ) * R.rN = (1 - γ) * R.rI - F.f2RE

lemma isTightImplementationSchedule_of_accept (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule)
    (h : seller2AcceptsAfterAccept R γ F.f2AC) :
    IsTightImplementationSchedule R γ F ↔
      seller1RejectionPayoff R γ F.f2RE = (1 - γ) * R.rB - F.f1 ∧
        (1 - γ) * R.rU = (1 - γ) * R.rB - F.f2AC ∧
        (1 - γ) * R.rN = (1 - γ) * R.rI - F.f2RE := by
  classical
  simp only [IsTightImplementationSchedule, h, ↓reduceIte]

lemma isTightImplementationSchedule_of_reject (R : FourStateRevenues) (γ : ℝ) (F : FeeSchedule)
    (h : ¬ seller2AcceptsAfterAccept R γ F.f2AC) :
    IsTightImplementationSchedule R γ F ↔
      seller1RejectionPayoff R γ F.f2RE = (1 - γ) * R.rI - F.f1 ∧
        (1 - γ) * R.rU = (1 - γ) * R.rB - F.f2AC ∧
        (1 - γ) * R.rN = (1 - γ) * R.rI - F.f2RE := by
  classical
  simp only [IsTightImplementationSchedule, h, ↓reduceIte]

/-- Full-implementation fee schedule extracting the entire joint bilateral and threat surplus. -/
def fullImplFees (R : FourStateRevenues) (γ : ℝ) : FeeSchedule :=
  ⟨(1 - γ) * (salesRevenueEffect R + competitionThreatEffect R),
   (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R),
   (1 - γ) * (R.rI - R.rN)⟩

@[simp]
lemma fullImplFees_f1 (R : FourStateRevenues) (γ : ℝ) :
    (fullImplFees R γ).f1 = (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R) := by rfl

@[simp]
lemma fullImplFees_f2AC (R : FourStateRevenues) (γ : ℝ) :
    (fullImplFees R γ).f2AC =
      (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R) := by rfl

@[simp]
lemma fullImplFees_f2RE (R : FourStateRevenues) (γ : ℝ) :
    (fullImplFees R γ).f2RE = (1 - γ) * (R.rI - R.rN) := by rfl

/-- Under full commitment, `fullImplFees R γ` induces full implementation, binds all three
sequential participation constraints, is the unique tight schedule, and leaves each seller net
profit `(1 - γ) * R.rU`. -/
theorem lemma_seller_adoption_fees (R : FourStateRevenues) (γ : ℝ) :
    IsFullImplementationSchedule R γ (fullImplFees R γ) ∧
    IsTightImplementationSchedule R γ (fullImplFees R γ) ∧
    (∀ F : FeeSchedule, IsTightImplementationSchedule R γ F → F = fullImplFees R γ) ∧
    ((1 - γ) * R.rB - (fullImplFees R γ).f1 = (1 - γ) * R.rU ∧
     (1 - γ) * R.rB - (fullImplFees R γ).f2AC = (1 - γ) * R.rU) := by
  have h_ac : seller2AcceptsAfterAccept R γ (fullImplFees R γ).f2AC := by
    rw [seller2AcceptsAfterAccept_iff, fullImplFees_f2AC, salesRevenueEffect_def,
      competitionThreatEffect_def]
    exact le_of_eq (by ring)
  have h_re : seller2AcceptsAfterReject R γ (fullImplFees R γ).f2RE := by
    rw [seller2AcceptsAfterReject_iff, fullImplFees_f2RE]
    exact le_of_eq (by ring)
  have h_s1_eq :
      seller1RejectionPayoff R γ (fullImplFees R γ).f2RE =
        (1 - γ) * R.rB - (fullImplFees R γ).f1 := by
    rw [seller1RejectionPayoff_of_accept R γ _ h_re, fullImplFees_f1,
      salesRevenueEffect_def, competitionThreatEffect_def]
    ring
  refine ⟨⟨(seller1Accepts_of_accept R γ _ h_ac).mpr (le_of_eq h_s1_eq), h_ac, h_re⟩,
    (isTightImplementationSchedule_of_accept R γ _ h_ac).mpr ⟨h_s1_eq, ?_, ?_⟩, ?_, ?_⟩
  · rw [fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; ring
  · rw [fullImplFees_f2RE]; ring
  · intro F hF
    by_cases hF_ac : seller2AcceptsAfterAccept R γ F.f2AC
    · obtain ⟨h1, h2, h3⟩ := (isTightImplementationSchedule_of_accept R γ F hF_ac).mp hF
      have hF_re : seller2AcceptsAfterReject R γ F.f2RE := le_of_eq h3
      rw [seller1RejectionPayoff_of_accept R γ F.f2RE hF_re] at h1
      ext
      · rw [fullImplFees_f1, salesRevenueEffect_def, competitionThreatEffect_def]; linarith
      · rw [fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; linarith
      · rw [fullImplFees_f2RE]; linarith
    · obtain ⟨_, h2, _⟩ := (isTightImplementationSchedule_of_reject R γ F hF_ac).mp hF
      exact False.elim (hF_ac (le_of_eq h2))
  · constructor
    · rw [fullImplFees_f1, salesRevenueEffect_def, competitionThreatEffect_def]; ring
    · rw [fullImplFees_f2AC, salesRevenueEffect_def, competitionThreatEffect_def]; ring

/-! ### Platform data value decomposition -/

/-- Commission-based component `2 * γ * G` of platform data value. -/
def platformCommissionValue (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  2 * γ * salesRevenueEffect R

@[simp]
lemma platformCommissionValue_def (R : FourStateRevenues) (γ : ℝ) :
    platformCommissionValue R γ = 2 * γ * salesRevenueEffect R := by rfl

/-- Fee-monetization component `2 * (1 - γ) * G + 2 * (1 - γ) * T` of platform data value. -/
def platformMonetizationValue (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  2 * (1 - γ) * salesRevenueEffect R + 2 * (1 - γ) * competitionThreatEffect R

@[simp]
lemma platformMonetizationValue_def (R : FourStateRevenues) (γ : ℝ) :
    platformMonetizationValue R γ =
      2 * (1 - γ) * salesRevenueEffect R + 2 * (1 - γ) * competitionThreatEffect R := by rfl

/-- Total incremental platform profit `V_data = 2 * G + 2 * (1 - γ) * T`. -/
def platformDataValue (R : FourStateRevenues) (γ : ℝ) : ℝ :=
  2 * salesRevenueEffect R + 2 * (1 - γ) * competitionThreatEffect R

@[simp]
lemma platformDataValue_def (R : FourStateRevenues) (γ : ℝ) :
    platformDataValue R γ =
      2 * salesRevenueEffect R + 2 * (1 - γ) * competitionThreatEffect R := by rfl

/-- Under full implementation, incremental platform profit equals `platformDataValue R γ`,
decomposes into `platformCommissionValue R γ + platformMonetizationValue R γ`, and is nonnegative
if and only if `0 ≤ salesRevenueEffect R + (1 - γ) * competitionThreatEffect R`. -/
theorem prop_platform_data_value (R : FourStateRevenues) (γ : ℝ) :
    (2 * γ * R.rB + ((fullImplFees R γ).f1 + (fullImplFees R γ).f2AC)) - 2 * γ * R.rN =
        platformDataValue R γ ∧
      platformDataValue R γ = platformCommissionValue R γ + platformMonetizationValue R γ ∧
      (0 ≤ platformDataValue R γ ↔
        0 ≤ salesRevenueEffect R + (1 - γ) * competitionThreatEffect R) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fullImplFees_f1, fullImplFees_f2AC, platformDataValue_def, salesRevenueEffect_def,
      competitionThreatEffect_def]
    ring
  · simp only [platformDataValue_def, platformCommissionValue_def, platformMonetizationValue_def,
      salesRevenueEffect_def, competitionThreatEffect_def]
    ring
  · have h_eq :
        platformDataValue R γ =
          2 * (salesRevenueEffect R + (1 - γ) * competitionThreatEffect R) := by
      rw [platformDataValue_def]; ring
    rw [h_eq]
    exact mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)

/-! ### Limited implementation credibility -/

/-- Effective credibility weight `ξ(η)` on the rejection continuation: `1` when `R_N ≤ R_I`,
and `η` when `R_I < R_N`. -/
noncomputable def credibilityWeight (R : FourStateRevenues) (η : ℝ) : ℝ :=
  if R.rI ≥ R.rN then 1 else η

lemma credibilityWeight_def (R : FourStateRevenues) (η : ℝ) :
    credibilityWeight R η = if R.rI ≥ R.rN then 1 else η := by rfl

@[simp]
lemma credibilityWeight_of_le {R : FourStateRevenues} (h : R.rN ≤ R.rI) (η : ℝ) :
    credibilityWeight R η = 1 := by
  rw [credibilityWeight_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

@[simp]
lemma credibilityWeight_of_lt {R : FourStateRevenues} (h : R.rI < R.rN) (η : ℝ) :
    credibilityWeight R η = η := by
  rw [credibilityWeight_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le_of_gt h h')

/-- Expected rejection payoff of the first offeree under perceived subsidy credibility `η`. -/
noncomputable def seller1LimitedRejectionPayoff (R : FourStateRevenues) (γ η f2RE : ℝ) : ℝ :=
  by classical exact
    if seller2AcceptsAfterReject R γ f2RE then
      (1 - γ) * (credibilityWeight R η * R.rU + (1 - credibilityWeight R η) * R.rN)
    else
      (1 - γ) * R.rN

lemma seller1LimitedRejectionPayoff_of_accept (R : FourStateRevenues) (γ η f2RE : ℝ)
    (h : seller2AcceptsAfterReject R γ f2RE) :
    seller1LimitedRejectionPayoff R γ η f2RE =
      (1 - γ) * (credibilityWeight R η * R.rU + (1 - credibilityWeight R η) * R.rN) := by
  classical
  simp only [seller1LimitedRejectionPayoff, h, ↓reduceIte]

/-- Participation predicate for the first offeree under perceived subsidy credibility `η`. -/
def seller1LimitedAccepts (R : FourStateRevenues) (γ η : ℝ) (F : FeeSchedule) : Prop :=
  by classical exact
    seller1LimitedRejectionPayoff R γ η F.f2RE ≤
      (if seller2AcceptsAfterAccept R γ F.f2AC then (1 - γ) * R.rB else (1 - γ) * R.rI) - F.f1

lemma seller1LimitedAccepts_of_accept (R : FourStateRevenues) (γ η : ℝ) (F : FeeSchedule)
    (h : seller2AcceptsAfterAccept R γ F.f2AC) :
    seller1LimitedAccepts R γ η F ↔
      seller1LimitedRejectionPayoff R γ η F.f2RE ≤ (1 - γ) * R.rB - F.f1 := by
  classical
  simp only [seller1LimitedAccepts, h, ↓reduceIte]

/-- Bilateral adoption implementation predicate under limited subsidy credibility `η`. -/
def IsLimitedImplementationSchedule (R : FourStateRevenues) (γ η : ℝ) (F : FeeSchedule) : Prop :=
  seller1LimitedAccepts R γ η F ∧
    seller2AcceptsAfterAccept R γ F.f2AC ∧
    seller2AcceptsAfterReject R γ F.f2RE

@[simp]
lemma isLimitedImplementationSchedule_iff (R : FourStateRevenues) (γ η : ℝ) (F : FeeSchedule) :
    IsLimitedImplementationSchedule R γ η F ↔
      seller1LimitedAccepts R γ η F ∧
        seller2AcceptsAfterAccept R γ F.f2AC ∧
        seller2AcceptsAfterReject R γ F.f2RE := by rfl

/-- Fee schedule under limited implementation credibility `η`. -/
noncomputable def limitedCredibilityFees (R : FourStateRevenues) (γ η : ℝ) : FeeSchedule :=
  ⟨(1 - γ) * (salesRevenueEffect R + credibilityWeight R η * competitionThreatEffect R),
   (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R),
   (1 - γ) * (R.rI - R.rN)⟩

@[simp]
lemma limitedCredibilityFees_f1 (R : FourStateRevenues) (γ η : ℝ) :
    (limitedCredibilityFees R γ η).f1 =
      (1 - γ) * (salesRevenueEffect R + credibilityWeight R η * competitionThreatEffect R) := by
  rfl

@[simp]
lemma limitedCredibilityFees_f2AC (R : FourStateRevenues) (γ η : ℝ) :
    (limitedCredibilityFees R γ η).f2AC =
      (1 - γ) * (salesRevenueEffect R + competitionThreatEffect R) := by rfl

@[simp]
lemma limitedCredibilityFees_f2RE (R : FourStateRevenues) (γ η : ℝ) :
    (limitedCredibilityFees R γ η).f2RE = (1 - γ) * (R.rI - R.rN) := by rfl

/-- Platform data value `V_data(η) = 2 * G + (1 + ξ(η)) * (1 - γ) * T` under limited
implementation credibility `η`. -/
noncomputable def limitedDataValue (R : FourStateRevenues) (γ η : ℝ) : ℝ :=
  2 * salesRevenueEffect R + (1 + credibilityWeight R η) * (1 - γ) * competitionThreatEffect R

@[simp]
lemma limitedDataValue_def (R : FourStateRevenues) (γ η : ℝ) :
    limitedDataValue R γ η =
      2 * salesRevenueEffect R +
        (1 + credibilityWeight R η) * (1 - γ) * competitionThreatEffect R := by rfl

/-- Under limited implementation credibility `η`, `limitedCredibilityFees R γ η` induces bilateral
adoption and binds the first offeree's participation constraint; `limitedDataValue R γ η` equals
incremental commission plus access fees; and in the subsidy region `R.rI < R.rN` with `γ < 1`,
`limitedDataValue R γ` is monotone in `η` when `0 ≤ T` and strictly antitone when `T < 0`. -/
theorem prop_limited_commitment (R : FourStateRevenues) (γ η : ℝ) :
    (IsLimitedImplementationSchedule R γ η (limitedCredibilityFees R γ η) ∧
     seller1LimitedRejectionPayoff R γ η (limitedCredibilityFees R γ η).f2RE =
       (1 - γ) * R.rB - (limitedCredibilityFees R γ η).f1) ∧
    (limitedDataValue R γ η =
       (2 * γ * R.rB +
         ((limitedCredibilityFees R γ η).f1 + (limitedCredibilityFees R γ η).f2AC)) -
         2 * γ * R.rN ∧
     limitedDataValue R γ η =
       2 * salesRevenueEffect R +
         (1 + credibilityWeight R η) * (1 - γ) * competitionThreatEffect R) ∧
    (R.rI < R.rN → γ < 1 →
      (0 ≤ competitionThreatEffect R → Monotone (fun η' ↦ limitedDataValue R γ η')) ∧
      (competitionThreatEffect R < 0 → StrictAnti (fun η' ↦ limitedDataValue R γ η'))) := by
  have h_ac : seller2AcceptsAfterAccept R γ (limitedCredibilityFees R γ η).f2AC := by
    rw [seller2AcceptsAfterAccept_iff, limitedCredibilityFees_f2AC, salesRevenueEffect_def,
      competitionThreatEffect_def]
    exact le_of_eq (by ring)
  have h_re : seller2AcceptsAfterReject R γ (limitedCredibilityFees R γ η).f2RE := by
    rw [seller2AcceptsAfterReject_iff, limitedCredibilityFees_f2RE]
    exact le_of_eq (by ring)
  have h_s1_eq :
      seller1LimitedRejectionPayoff R γ η (limitedCredibilityFees R γ η).f2RE =
        (1 - γ) * R.rB - (limitedCredibilityFees R γ η).f1 := by
    rw [seller1LimitedRejectionPayoff_of_accept R γ η _ h_re, limitedCredibilityFees_f1,
      salesRevenueEffect_def, competitionThreatEffect_def]
    ring
  refine ⟨⟨⟨(seller1LimitedAccepts_of_accept R γ η _ h_ac).mpr (le_of_eq h_s1_eq), h_ac, h_re⟩,
    h_s1_eq⟩, ⟨?_, limitedDataValue_def R γ η⟩, ?_⟩
  · rw [limitedDataValue_def, limitedCredibilityFees_f1, limitedCredibilityFees_f2AC,
      salesRevenueEffect_def, competitionThreatEffect_def]
    ring
  · intro h_sub hγ
    have h1mc : 0 < 1 - γ := sub_pos.mpr hγ
    refine ⟨?_, ?_⟩
    · intro hT η₁ η₂ hη
      simp only [limitedDataValue_def, credibilityWeight_of_lt h_sub]
      have h_mul :
          (1 + η₁) * ((1 - γ) * competitionThreatEffect R) ≤
            (1 + η₂) * ((1 - γ) * competitionThreatEffect R) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h1mc.le hT)
      linarith
    · intro hT η₁ η₂ hη
      simp only [limitedDataValue_def, credibilityWeight_of_lt h_sub]
      have h_mul :
          (1 + η₂) * ((1 - γ) * competitionThreatEffect R) <
            (1 + η₁) * ((1 - γ) * competitionThreatEffect R) :=
        mul_lt_mul_of_neg_right (by linarith) (mul_neg_of_pos_of_neg h1mc hT)
      linarith

/-! ### Credibility microfoundation -/

/-- Platform's continuation-profit loss `ΔL = R_N - R_I + γ * T + a + K` from honoring the
rejection-contingent exclusive-access subsidy. -/
def continuationLoss (R : FourStateRevenues) (γ a K : ℝ) : ℝ :=
  R.rN - R.rI + γ * competitionThreatEffect R + a + K

@[simp]
lemma continuationLoss_def (R : FourStateRevenues) (γ a K : ℝ) :
    continuationLoss R γ a K = R.rN - R.rI + γ * competitionThreatEffect R + a + K := by rfl

/-- Endogenous subsidy credibility `η = 1 - Φ(ΔL)` induced by reneging-penalty cumulative
distribution function `Φ`. -/
def endogenousCredibility (R : FourStateRevenues) (Φ : ℝ → ℝ) (γ a K : ℝ) : ℝ :=
  1 - Φ (continuationLoss R γ a K)

@[simp]
lemma endogenousCredibility_def (R : FourStateRevenues) (Φ : ℝ → ℝ) (γ a K : ℝ) :
    endogenousCredibility R Φ γ a K = 1 - Φ (continuationLoss R γ a K) := by rfl

/-- Net platform data value `V_data(η) - 2a - K` accounting for per-seller operating cost `a`,
fixed activation cost `K`, and endogenous credibility `η = 1 - Φ(ΔL)`. -/
noncomputable def netPlatformDataValue (R : FourStateRevenues) (Φ : ℝ → ℝ) (γ a K : ℝ) : ℝ :=
  limitedDataValue R γ (endogenousCredibility R Φ γ a K) - 2 * a - K

lemma netPlatformDataValue_def (R : FourStateRevenues) (Φ : ℝ → ℝ) (γ a K : ℝ) :
    netPlatformDataValue R Φ γ a K =
      limitedDataValue R γ (endogenousCredibility R Φ γ a K) - 2 * a - K := by rfl

@[simp]
lemma netPlatformDataValue_of_lt {R : FourStateRevenues} (h : R.rI < R.rN) (Φ : ℝ → ℝ)
    (γ a K : ℝ) :
    netPlatformDataValue R Φ γ a K =
      2 * salesRevenueEffect R +
        (1 + endogenousCredibility R Φ γ a K) * (1 - γ) * competitionThreatEffect R -
        2 * a - K := by
  rw [netPlatformDataValue_def, limitedDataValue_def, credibilityWeight_of_lt h]

private lemma density_nonneg_of_isCdf {Φ φ : ℝ → ℝ} [hΦ : IsCdf Φ]
    (hΦ_deriv : ∀ x, HasDerivAt Φ (φ x) x) (x : ℝ) : 0 ≤ φ x := by
  rw [← (hΦ_deriv x).deriv]
  exact hΦ.monotone.deriv_nonneg

private lemma hasDerivAt_netPlatformDataValue_a {R : FourStateRevenues} (h_sub : R.rI < R.rN)
    (Φ φ : ℝ → ℝ) (hΦ : ∀ x, HasDerivAt Φ (φ x) x) (γ a K : ℝ) :
    HasDerivAt (fun a' ↦ netPlatformDataValue R Φ γ a' K)
      (-(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 2) a := by
  have hL :
      HasDerivAt (fun a' ↦ R.rN - R.rI + γ * competitionThreatEffect R + a' + K) 1 a :=
    ((hasDerivAt_id a).const_add (R.rN - R.rI + γ * competitionThreatEffect R)).add_const K
  have hΦL :
      HasDerivAt (fun a' ↦ Φ (continuationLoss R γ a' K))
        (φ (continuationLoss R γ a K) * 1) a :=
    (hΦ (continuationLoss R γ a K)).comp a hL
  have h_full :=
    (((hΦL.const_sub 1).const_add 1).mul_const
      ((1 - γ) * competitionThreatEffect R)).const_add (2 * salesRevenueEffect R) |>.sub
      ((hasDerivAt_id a).const_mul 2) |>.sub_const K
  convert h_full using 1
  · ext a'
    simp only [netPlatformDataValue_of_lt h_sub, endogenousCredibility_def, continuationLoss_def,
      Pi.sub_apply, id_eq]
    ring
  · ring

private lemma hasDerivAt_netPlatformDataValue_K {R : FourStateRevenues} (h_sub : R.rI < R.rN)
    (Φ φ : ℝ → ℝ) (hΦ : ∀ x, HasDerivAt Φ (φ x) x) (γ a K : ℝ) :
    HasDerivAt (fun K' ↦ netPlatformDataValue R Φ γ a K')
      (-(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 1) K := by
  have hL :
      HasDerivAt (fun K' ↦ R.rN - R.rI + γ * competitionThreatEffect R + a + K') 1 K :=
    (hasDerivAt_id K).const_add (R.rN - R.rI + γ * competitionThreatEffect R + a)
  have hΦL :
      HasDerivAt (fun K' ↦ Φ (continuationLoss R γ a K'))
        (φ (continuationLoss R γ a K) * 1) K :=
    (hΦ (continuationLoss R γ a K)).comp K hL
  have h_full :=
    (((hΦL.const_sub 1).const_add 1).mul_const
      ((1 - γ) * competitionThreatEffect R)).const_add (2 * salesRevenueEffect R) |>.sub_const
      (2 * a) |>.sub (hasDerivAt_id K)
  convert h_full using 1
  · ext K'
    simp only [netPlatformDataValue_of_lt h_sub, endogenousCredibility_def, continuationLoss_def,
      Pi.sub_apply, id_eq]
    ring
  · ring

private lemma hasDerivAt_netPlatformDataValue_gamma {R : FourStateRevenues} (h_sub : R.rI < R.rN)
    (Φ φ : ℝ → ℝ) (hΦ : ∀ x, HasDerivAt Φ (φ x) x) (γ a K : ℝ) :
    HasDerivAt (fun γ' ↦ netPlatformDataValue R Φ γ' a K)
      (-(1 + endogenousCredibility R Φ γ a K) * competitionThreatEffect R -
        (1 - γ) * competitionThreatEffect R ^ 2 * φ (continuationLoss R γ a K)) γ := by
  have hL :
      HasDerivAt (fun γ' ↦ R.rN - R.rI + γ' * competitionThreatEffect R + a + K)
        (competitionThreatEffect R) γ := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id γ).mul_const (competitionThreatEffect R)).const_add
        (R.rN - R.rI)).add_const a |>.add_const K
  have hΦL :
      HasDerivAt (fun γ' ↦ Φ (continuationLoss R γ' a K))
        (φ (continuationLoss R γ a K) * competitionThreatEffect R) γ :=
    (hΦ (continuationLoss R γ a K)).comp γ hL
  have h1 :
      HasDerivAt (fun γ' ↦ 1 + endogenousCredibility R Φ γ' a K)
        (-(φ (continuationLoss R γ a K) * competitionThreatEffect R)) γ :=
    (hΦL.const_sub 1).const_add 1
  have h2 :
      HasDerivAt (fun γ' ↦ (1 - γ') * competitionThreatEffect R)
        (-competitionThreatEffect R) γ := by
    simpa only [neg_one_mul, id_eq] using
      ((hasDerivAt_id γ).const_sub 1).mul_const (competitionThreatEffect R)
  have h_full :=
    ((h1.mul h2).const_add (2 * salesRevenueEffect R)).sub_const (2 * a + K)
  convert h_full using 1
  · ext γ'
    simp only [netPlatformDataValue_of_lt h_sub, endogenousCredibility_def, continuationLoss_def,
      Pi.mul_apply]
    ring
  · simp only [endogenousCredibility_def, continuationLoss_def]
    ring

/-- Comparative statics of net platform data value in the subsidy region `R.rI < R.rN` under a
cumulative distribution function `Φ` (`[IsCdf Φ]`) with continuous density `φ` (`HasDerivAt Φ`)
and commission `γ < 1`: when `0 < T`, net data value strictly decreases in `a`, `K`, and
`γ ∈ [0, 1)` and weakly increases under first-order stochastic dominance shifts of the reneging
penalty; when `T < 0`, marginal comparative statics with respect to `a`, `K`, and `γ` follow the
exact density thresholds and first-order stochastic dominance shifts weakly decrease data value. -/
theorem prop_credibility_microfoundation (R : FourStateRevenues) (Φ φ : ℝ → ℝ) [hΦ : IsCdf Φ]
    (hΦ_deriv : ∀ x, HasDerivAt Φ (φ x) x) (h_sub : R.rI < R.rN) {γ : ℝ} (hγ1 : γ < 1)
    (a K : ℝ) :
    (HasDerivAt (fun a' ↦ netPlatformDataValue R Φ γ a' K)
       (-(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 2) a ∧
     HasDerivAt (fun K' ↦ netPlatformDataValue R Φ γ a K')
       (-(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 1) K ∧
     HasDerivAt (fun γ' ↦ netPlatformDataValue R Φ γ' a K)
       (-(1 + endogenousCredibility R Φ γ a K) * competitionThreatEffect R -
         (1 - γ) * competitionThreatEffect R ^ 2 * φ (continuationLoss R γ a K)) γ) ∧
    (0 < competitionThreatEffect R →
      StrictAnti (fun a' ↦ netPlatformDataValue R Φ γ a' K) ∧
      StrictAnti (fun K' ↦ netPlatformDataValue R Φ γ a K') ∧
      StrictAntiOn (fun γ' ↦ netPlatformDataValue R Φ γ' a K) (Set.Ico 0 1) ∧
      (∀ (μ₁ μ₂ : Measure ℝ), (∀ x, cdf μ₂ x ≤ cdf μ₁ x) →
        netPlatformDataValue R (cdf μ₁) γ a K ≤ netPlatformDataValue R (cdf μ₂) γ a K)) ∧
    (competitionThreatEffect R < 0 →
      (0 ≤ deriv (fun a' ↦ netPlatformDataValue R Φ γ a' K) a ↔
        2 / ((1 - γ) * |competitionThreatEffect R|) ≤ φ (continuationLoss R γ a K)) ∧
      (0 ≤ deriv (fun K' ↦ netPlatformDataValue R Φ γ a K') K ↔
        1 / ((1 - γ) * |competitionThreatEffect R|) ≤ φ (continuationLoss R γ a K)) ∧
      (0 ≤ deriv (fun γ' ↦ netPlatformDataValue R Φ γ' a K) γ ↔
        φ (continuationLoss R γ a K) ≤
          (1 + endogenousCredibility R Φ γ a K) /
            ((1 - γ) * |competitionThreatEffect R|)) ∧
      (∀ (μ₁ μ₂ : Measure ℝ), (∀ x, cdf μ₂ x ≤ cdf μ₁ x) →
        netPlatformDataValue R (cdf μ₂) γ a K ≤ netPlatformDataValue R (cdf μ₁) γ a K)) := by
  have ha_deriv := hasDerivAt_netPlatformDataValue_a h_sub Φ φ hΦ_deriv γ a K
  have hK_deriv := hasDerivAt_netPlatformDataValue_K h_sub Φ φ hΦ_deriv γ a K
  have hγ_deriv := hasDerivAt_netPlatformDataValue_gamma h_sub Φ φ hΦ_deriv γ a K
  have h1mc : 0 < 1 - γ := sub_pos.mpr hγ1
  have hφ_nonneg : ∀ x, 0 ≤ φ x := density_nonneg_of_isCdf hΦ_deriv
  refine ⟨⟨ha_deriv, hK_deriv, hγ_deriv⟩, ?_, ?_⟩
  · intro hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine strictAnti_of_hasDerivAt_neg
        (fun a' ↦ hasDerivAt_netPlatformDataValue_a h_sub Φ φ hΦ_deriv γ a' K) fun a' ↦ ?_
      have h_prod :
          0 ≤ (1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a' K) :=
        mul_nonneg (mul_nonneg h1mc.le hT.le) (hφ_nonneg _)
      linarith
    · refine strictAnti_of_hasDerivAt_neg
        (fun K' ↦ hasDerivAt_netPlatformDataValue_K h_sub Φ φ hΦ_deriv γ a K') fun K' ↦ ?_
      have h_prod :
          0 ≤ (1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K') :=
        mul_nonneg (mul_nonneg h1mc.le hT.le) (hφ_nonneg _)
      linarith
    · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1)
        (fun γ' _ ↦
          (hasDerivAt_netPlatformDataValue_gamma h_sub Φ φ hΦ_deriv γ' a
            K).continuousAt.continuousWithinAt)
        (fun γ' _ ↦
          (hasDerivAt_netPlatformDataValue_gamma h_sub Φ φ hΦ_deriv γ' a K).hasDerivWithinAt)
        fun γ' hγ' ↦ ?_
      rw [interior_Ico] at hγ'
      have h1mγ' : 0 < 1 - γ' := sub_pos.mpr hγ'.2
      have h_eta : 1 ≤ 1 + endogenousCredibility R Φ γ' a K := by
        rw [endogenousCredibility_def]
        linarith [hΦ.le_one (continuationLoss R γ' a K)]
      have h_term1 :
          competitionThreatEffect R ≤
            (1 + endogenousCredibility R Φ γ' a K) * competitionThreatEffect R :=
        le_mul_of_one_le_left hT.le h_eta
      have h_term2 :
          0 ≤ (1 - γ') * competitionThreatEffect R ^ 2 * φ (continuationLoss R γ' a K) :=
        mul_nonneg (mul_nonneg h1mγ'.le (sq_nonneg _)) (hφ_nonneg _)
      linarith
    · intro μ₁ μ₂ h_fosd
      simp only [netPlatformDataValue_of_lt h_sub, endogenousCredibility_def]
      have h_mul :
          (1 + (1 - cdf μ₁ (continuationLoss R γ a K))) * ((1 - γ) * competitionThreatEffect R) ≤
            (1 + (1 - cdf μ₂ (continuationLoss R γ a K))) * ((1 - γ) * competitionThreatEffect R) :=
        mul_le_mul_of_nonneg_right (by linarith [h_fosd (continuationLoss R γ a K)])
          (mul_nonneg h1mc.le hT.le)
      linarith
  · intro hT
    have hTabs : 0 < |competitionThreatEffect R| := abs_pos.mpr (ne_of_lt hT)
    have hc : 0 < (1 - γ) * |competitionThreatEffect R| := mul_pos h1mc hTabs
    have h_abs_eq : |competitionThreatEffect R| = -competitionThreatEffect R := abs_of_neg hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha_deriv.deriv]
      have h_rew :
          -(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 2 =
            φ (continuationLoss R γ a K) * ((1 - γ) * |competitionThreatEffect R|) - 2 := by
        rw [h_abs_eq]; ring
      rw [h_rew, sub_nonneg, div_le_iff₀ hc]
    · rw [hK_deriv.deriv]
      have h_rew :
          -(1 - γ) * competitionThreatEffect R * φ (continuationLoss R γ a K) - 1 =
            φ (continuationLoss R γ a K) * ((1 - γ) * |competitionThreatEffect R|) - 1 := by
        rw [h_abs_eq]; ring
      rw [h_rew, sub_nonneg, div_le_iff₀ hc]
    · rw [hγ_deriv.deriv]
      have h_rew :
          -(1 + endogenousCredibility R Φ γ a K) * competitionThreatEffect R -
              (1 - γ) * competitionThreatEffect R ^ 2 * φ (continuationLoss R γ a K) =
            ((1 + endogenousCredibility R Φ γ a K) -
              φ (continuationLoss R γ a K) * ((1 - γ) * |competitionThreatEffect R|)) *
              |competitionThreatEffect R| := by
        rw [h_abs_eq]; ring
      rw [h_rew, mul_nonneg_iff_of_pos_right hTabs, sub_nonneg, le_div_iff₀ hc]
    · intro μ₁ μ₂ h_fosd
      simp only [netPlatformDataValue_of_lt h_sub, endogenousCredibility_def]
      have h_mul :
          (1 + (1 - cdf μ₂ (continuationLoss R γ a K))) * ((1 - γ) * competitionThreatEffect R) ≤
            (1 + (1 - cdf μ₁ (continuationLoss R γ a K))) * ((1 - γ) * competitionThreatEffect R) :=
        mul_le_mul_of_nonpos_right (by linarith [h_fosd (continuationLoss R γ a K)])
          (mul_nonpos_of_nonneg_of_nonpos h1mc.le hT.le)
      linarith

/-! ### Conditional bound on threat value -/

/-- Quality-weighted usable unilateral information `β = ∫ θ in Ω, q θ ∂μ`. -/
noncomputable def usableUnilateralInfo {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (Ω : Set Θ) (q : Θ → ℝ) : ℝ :=
  ∫ θ in Ω, q θ ∂μ

@[simp]
lemma usableUnilateralInfo_def {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (Ω : Set Θ) (q : Θ → ℝ) :
    usableUnilateralInfo μ Ω q = ∫ θ in Ω, q θ ∂μ := by rfl

/-- Bounded measurable signal quality `q : Θ → [0, 1]` is integrable on every subset under any
finite measure (in particular any probability measure), safeguarding `usableUnilateralInfo`
against Bochner integral junk-zero totalization. -/
theorem integrableOn_of_measurable_mem_Icc {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] (Ω : Set Θ)
    {q : Θ → ℝ} (hq_meas : Measurable q) (hq_range : ∀ θ, q θ ∈ Set.Icc 0 1) :
    IntegrableOn q Ω μ := by
  refine Integrable.integrableOn ?_
  refine Integrable.mono' (integrable_const (1 : ℝ)) hq_meas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hq_range θ).1]
    exact (hq_range θ).2

/-- Conditional Lipschitz bound and elimination characterization for the competition-threat effect
`rN - rU Ω q` on a probability space `(Θ, μ)` in terms of usable unilateral information
`usableUnilateralInfo μ Ω q`. -/
theorem prop_threat_discipline {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (rN L : ℝ) (hL : 0 ≤ L) (rU : Set Θ → (Θ → ℝ) → ℝ)
    (Ω : Set Θ) (hΩ : MeasurableSet Ω)
    (q : Θ → ℝ) (hq_meas : Measurable q) (hq_range : ∀ θ, q θ ∈ Set.Icc 0 1)
    (h_empty : rU ∅ (fun _ ↦ 0) = rN)
    (h_le : rU Ω q ≤ rN)
    (h_lip : ∀ Ω₁ q₁ Ω₂ q₂,
      MeasurableSet Ω₁ → Measurable q₁ → (∀ θ, q₁ θ ∈ Set.Icc 0 1) →
      MeasurableSet Ω₂ → Measurable q₂ → (∀ θ, q₂ θ ∈ Set.Icc 0 1) →
      |rU Ω₁ q₁ - rU Ω₂ q₂| ≤
        L * ∫ θ, |q₁ θ * Ω₁.indicator 1 θ - q₂ θ * Ω₂.indicator 1 θ| ∂μ) :
    IntegrableOn q Ω μ ∧
    (0 ≤ rN - rU Ω q ∧ rN - rU Ω q ≤ L * usableUnilateralInfo μ Ω q) ∧
    (usableUnilateralInfo μ Ω q = 0 → rN - rU Ω q = 0) ∧
    ((∀ Ω' q', MeasurableSet Ω' → Measurable q' → (∀ θ, q' θ ∈ Set.Icc 0 1) →
        0 < usableUnilateralInfo μ Ω' q' → rU Ω' q' < rN) →
      (rN - rU Ω q = 0 ↔ usableUnilateralInfo μ Ω q = 0)) := by
  have h_int : IntegrableOn q Ω μ := integrableOn_of_measurable_mem_Icc μ Ω hq_meas hq_range
  have h_nonneg : 0 ≤ rN - rU Ω q := sub_nonneg.mpr h_le
  have h_bound : rN - rU Ω q ≤ L * usableUnilateralInfo μ Ω q := by
    have h_lip0 := h_lip ∅ (fun _ ↦ 0) Ω q MeasurableSet.empty measurable_const
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) hΩ hq_meas hq_range
    rw [h_empty, abs_of_nonneg h_nonneg] at h_lip0
    have h_int_eq :
        (∫ θ, |(0 : ℝ) * (∅ : Set Θ).indicator 1 θ - q θ * Ω.indicator 1 θ| ∂μ) =
          usableUnilateralInfo μ Ω q := by
      rw [usableUnilateralInfo_def, ← integral_indicator hΩ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      by_cases hθ : θ ∈ Ω
      · simp [hθ, abs_of_nonneg (hq_range θ).1]
      · simp [hθ]
    exact h_lip0.trans (mul_le_mul_of_nonneg_left (le_of_eq h_int_eq) hL)
  have h_suff : usableUnilateralInfo μ Ω q = 0 → rN - rU Ω q = 0 := by
    intro h0
    have h_le0 : rN - rU Ω q ≤ 0 := by
      calc
        rN - rU Ω q ≤ L * usableUnilateralInfo μ Ω q := h_bound
        _ = 0 := by rw [h0, mul_zero]
    exact le_antisymm h_le0 h_nonneg
  refine ⟨h_int, ⟨h_nonneg, h_bound⟩, h_suff, fun h_strict ↦ ⟨?_, h_suff⟩⟩
  intro h_zero
  have h_info_nonneg : 0 ≤ usableUnilateralInfo μ Ω q :=
    setIntegral_nonneg hΩ fun θ _ ↦ (hq_range θ).1
  by_contra h_ne
  have h_pos : 0 < usableUnilateralInfo μ Ω q := lt_of_le_of_ne h_info_nonneg (Ne.symm h_ne)
  have h_lt : rU Ω q < rN := h_strict Ω q hΩ hq_meas hq_range h_pos
  linarith

end Papers.arxiv_2610_22864

end
