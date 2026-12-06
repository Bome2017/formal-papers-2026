module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Order.Partition.Finpartition

/-!
# Core Definitions for Thermodynamic Intelligence and Recursive Self-Simulation

This module formalizes the foundational trajectory-space definitions of `arXiv:2606.20231v1`:
finite-resolution rare-valid trajectory sets over finite measurable partitions, level-relative and
`\delta`-scale rare-valid probability lift (thermodynamic intelligence), simulated policy lift and
supremal intelligence potential, rare-valid self-simulation fidelity and error, and the stabilized
logarithmic and double-logarithmic calibration scales.

## Main declarations

* `Papers.«arxiv-2606.20231».IsFiniteResolutionRareValidSet`: rare-valid event formed as a union of
  valid cells of a finite measurable partition with prescribed passive probability mass `\delta`.
* `Papers.«arxiv-2606.20231».IsSubNormalizedRareValidSet`: finite-partition relaxation allowing
  passive probability mass at most `\delta`.
* `Papers.«arxiv-2606.20231».rareValidLift`: fractional probability lift
  `(P(V) - P₀(V)) / P₀(V)` of a rare-valid trajectory set `V` relative to baseline law `P₀`.
* `Papers.«arxiv-2606.20231».HasAsymptoticLift`: right-hand limit of `\delta`-scale rare-valid lift
  as `\delta \to 0⁺`.
* `Papers.«arxiv-2606.20231».intelligencePotential`: supremal simulated rare-valid lift across an
  admissible simulated policy set.
* `Papers.«arxiv-2606.20231».rvFidelity` and `Papers.«arxiv-2606.20231».rvError`: rare-valid
  self-simulation fidelity `P₀(A ∩ V) / P₀(V)` and complementary error `1 - rvFidelity`.
* `Papers.«arxiv-2606.20231».logLiftScale` and `Papers.«arxiv-2606.20231».compressedScale`:
  logarithmic scale `L = \log₁₀(I + 1)` and double-logarithmic scale `\Lambda = \log₁₀(L + 1)`.

## Source correspondence

* Section II (`sec:selfmodeling`), Eqs. `eq:level_delta_k`, `eq:level_relative_lift`,
  `eq:realized_level_intelligence`, `eq:potential_intelligence_policy`,
  `eq:potential_intelligence_sup`, `eq:rv_fidelity`, and `eq:rv_error` (`main.tex:171-259`).
* Section III (`sec:definition`), Definitions 1 and 2, Eq. `eq:Idelta`, and passive/deterministic
  calibrations (`main.tex:362-398`).
* Appendix C (`app:numerical_scales`), Eqs. `eq:appendix_L_def`, `eq:appendix_lambda_def`,
  `eq:appendix_constant_lift`, and `eq:appendix_sequential_lift` (`main.tex:1782-1840`).
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory Set Filter

/-! ### Finite-resolution rare-valid sets -/

section FiniteResolution

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a finite measurable partition `P_η` of `Set.univ`, the real measure of any union of a
subcollection `S ⊆ P_η.parts` equals the sum of the real cell measures. -/
theorem finpartition_measureReal_biUnion (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    (P_η : Finpartition (Set.univ : Set Ω)) (hmeas : ∀ C ∈ P_η.parts, MeasurableSet C)
    {S : Finset (Set Ω)} (hS : S ⊆ P_η.parts) :
    P₀.real (⋃ C ∈ S, C) = ∑ C ∈ S, P₀.real C := by
  have hdisj : (S : Set (Set Ω)).PairwiseDisjoint id :=
    P_η.supIndep.pairwiseDisjoint.subset (Finset.coe_subset.2 hS)
  have hS_meas : ∀ C ∈ S, MeasurableSet C := fun C hC ↦ hmeas C (hS hC)
  have hm := measure_biUnion_finset hdisj hS_meas (μ := P₀)
  simpa [measureReal_def, ENNReal.toReal_sum (fun C _ ↦ measure_ne_top P₀ C)] using
    congrArg ENNReal.toReal hm

/-- A set `V_δ` is a rare-valid set at finite observational resolution `P_η` with exact passive
mass `δ` if all partition cells are measurable, `V_δ` is a union of valid partition cells contained
in `V`, and `P₀.real V_δ = δ`. -/
@[nolint defsWithUnderscore]
def IsFiniteResolutionRareValidSet (P₀ : Measure Ω) (P_η : Finpartition (Set.univ : Set Ω))
    (V V_δ : Set Ω) (δ : ℝ) : Prop :=
  (∀ C ∈ P_η.parts, MeasurableSet C) ∧
    (∃ S ⊆ P_η.parts, (∀ C ∈ S, C ⊆ V) ∧ V_δ = ⋃ C ∈ S, C) ∧
    P₀.real V_δ = δ

@[simp]
theorem isFiniteResolutionRareValidSet_iff (P₀ : Measure Ω)
    (P_η : Finpartition (Set.univ : Set Ω)) (V V_δ : Set Ω) (δ : ℝ) :
    IsFiniteResolutionRareValidSet P₀ P_η V V_δ δ ↔
      (∀ C ∈ P_η.parts, MeasurableSet C) ∧
        (∃ S ⊆ P_η.parts, (∀ C ∈ S, C ⊆ V) ∧ V_δ = ⋃ C ∈ S, C) ∧
        P₀.real V_δ = δ := by
  rfl

/-- Finite-partition relaxation of a rare-valid set allowing passive probability mass at most `δ`
when exact normalization is not attained on a discrete partition. -/
@[nolint defsWithUnderscore]
def IsSubNormalizedRareValidSet (P₀ : Measure Ω) (P_η : Finpartition (Set.univ : Set Ω))
    (V V_δ : Set Ω) (δ : ℝ) : Prop :=
  (∀ C ∈ P_η.parts, MeasurableSet C) ∧
    (∃ S ⊆ P_η.parts, (∀ C ∈ S, C ⊆ V) ∧ V_δ = ⋃ C ∈ S, C) ∧
    P₀.real V_δ ≤ δ

@[simp]
theorem isSubNormalizedRareValidSet_iff (P₀ : Measure Ω)
    (P_η : Finpartition (Set.univ : Set Ω)) (V V_δ : Set Ω) (δ : ℝ) :
    IsSubNormalizedRareValidSet P₀ P_η V V_δ δ ↔
      (∀ C ∈ P_η.parts, MeasurableSet C) ∧
        (∃ S ⊆ P_η.parts, (∀ C ∈ S, C ⊆ V) ∧ V_δ = ⋃ C ∈ S, C) ∧
        P₀.real V_δ ≤ δ := by
  rfl

/-- Every exact-mass finite-resolution rare-valid set satisfies the sub-normalized condition. -/
theorem IsFiniteResolutionRareValidSet.isSubNormalized {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsFiniteResolutionRareValidSet P₀ P_η V V_δ δ) :
    IsSubNormalizedRareValidSet P₀ P_η V V_δ δ :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-- Every finite-resolution rare-valid set is contained in the ambient valid trajectory set `V`. -/
theorem IsSubNormalizedRareValidSet.subset_valid {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsSubNormalizedRareValidSet P₀ P_η V V_δ δ) : V_δ ⊆ V := by
  rcases h.2.1 with ⟨S, _, hSV, rfl⟩
  exact iUnion₂_subset hSV

/-- Every exact-mass finite-resolution rare-valid set is contained in `V`. -/
theorem IsFiniteResolutionRareValidSet.subset_valid {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsFiniteResolutionRareValidSet P₀ P_η V V_δ δ) : V_δ ⊆ V :=
  h.isSubNormalized.subset_valid

/-- Every finite-resolution rare-valid set is measurable. -/
theorem IsSubNormalizedRareValidSet.measurableSet {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsSubNormalizedRareValidSet P₀ P_η V V_δ δ) : MeasurableSet V_δ := by
  rcases h.2.1 with ⟨S, hS, _, rfl⟩
  exact S.measurableSet_biUnion fun C hC ↦ h.1 C (hS hC)

/-- Every exact-mass finite-resolution rare-valid set is measurable. -/
theorem IsFiniteResolutionRareValidSet.measurableSet {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsFiniteResolutionRareValidSet P₀ P_η V V_δ δ) : MeasurableSet V_δ :=
  h.isSubNormalized.measurableSet

/-- Baseline mass identity for an exact-mass finite-resolution rare-valid set. -/
theorem IsFiniteResolutionRareValidSet.measureReal_eq {P₀ : Measure Ω}
    {P_η : Finpartition (Set.univ : Set Ω)} {V V_δ : Set Ω} {δ : ℝ}
    (h : IsFiniteResolutionRareValidSet P₀ P_η V V_δ δ) : P₀.real V_δ = δ :=
  h.2.2

end FiniteResolution

/-! ### Rare-valid lift and thermodynamic intelligence -/

section RareValidLift

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fractional probability lift (thermodynamic intelligence at scale `δ = P₀.real V`) induced by a
trajectory law `P` on a rare-valid set `V` relative to a passive baseline law `P₀`, defined as
`(P.real V - P₀.real V) / P₀.real V`. -/
@[nolint defsWithUnderscore]
noncomputable def rareValidLift (P P₀ : Measure Ω) (V : Set Ω) : ℝ :=
  (P.real V - P₀.real V) / P₀.real V

theorem rareValidLift_def (P P₀ : Measure Ω) (V : Set Ω) :
    rareValidLift P P₀ V = (P.real V - P₀.real V) / P₀.real V := by
  rfl

/-- Ratio form `(P(V) / P₀(V)) - 1` of rare-valid lift when `P₀.real V ≠ 0`. -/
theorem rareValidLift_eq_div_sub_one (P P₀ : Measure Ω) {V : Set Ω} (hδ : P₀.real V ≠ 0) :
    rareValidLift P P₀ V = P.real V / P₀.real V - 1 := by
  rw [rareValidLift_def, sub_div, div_self hδ]

/-- Multiplicative amplification identity `1 + I_δ = P(V) / P₀(V)`. -/
theorem one_add_rareValidLift (P P₀ : Measure Ω) {V : Set Ω} (hδ : P₀.real V ≠ 0) :
    1 + rareValidLift P P₀ V = P.real V / P₀.real V := by
  rw [rareValidLift_eq_div_sub_one P P₀ hδ, add_sub_cancel]

/-- Multiplicative amplification identity `I_δ + 1 = P(V) / P₀(V)`. -/
theorem rareValidLift_add_one (P P₀ : Measure Ω) {V : Set Ω} (hδ : P₀.real V ≠ 0) :
    rareValidLift P P₀ V + 1 = P.real V / P₀.real V := by
  rw [rareValidLift_eq_div_sub_one P P₀ hδ, sub_add_cancel]

/-- Induced rare-valid probability mass expressed in terms of baseline mass and lift:
`P(V) = P₀(V) * (1 + I_δ)`. -/
theorem measureReal_eq_mul_one_add_rareValidLift (P P₀ : Measure Ω) {V : Set Ω}
    (hδ : P₀.real V ≠ 0) :
    P.real V = P₀.real V * (1 + rareValidLift P P₀ V) := by
  rw [one_add_rareValidLift P P₀ hδ, mul_div_cancel₀ _ hδ]

/-- Relative to its own baseline dynamics `P = P₀`, rare-valid lift vanishes identically. -/
@[simp]
theorem rareValidLift_self (P₀ : Measure Ω) (V : Set Ω) :
    rareValidLift P₀ P₀ V = 0 := by
  simp [rareValidLift_def]

/-- When `P₀.real V = δ`, rare-valid lift equals `(P.real V - δ) / δ`. -/
theorem rareValidLift_of_measureReal_eq (P P₀ : Measure Ω) {V : Set Ω} {δ : ℝ}
    (hδ : P₀.real V = δ) :
    rareValidLift P P₀ V = (P.real V - δ) / δ := by
  rw [rareValidLift_def, hδ]

/-- Deterministic rare-valid realization (`P.real V = 1`) at baseline mass `δ` achieves lift
`(1 - δ) / δ`. -/
theorem rareValidLift_of_measureReal_eq_one {P P₀ : Measure Ω} {V : Set Ω} {δ : ℝ}
    (hP : P.real V = 1) (hP₀ : P₀.real V = δ) :
    rareValidLift P P₀ V = (1 - δ) / δ := by
  rw [rareValidLift_def, hP, hP₀]

/-- Set-integral representation `I_δ = δ⁻¹ * (∫_V 1 dP - ∫_V 1 dP₀)` of rare-valid lift. -/
theorem rareValidLift_eq_setIntegral_sub (P P₀ : Measure Ω) {V : Set Ω} {δ : ℝ}
    (hP₀ : P₀.real V = δ) :
    rareValidLift P P₀ V =
      (1 / δ) * ((∫ _ in V, (1 : ℝ) ∂P) - ∫ _ in V, (1 : ℝ) ∂P₀) := by
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    rareValidLift_of_measureReal_eq P P₀ hP₀, hP₀, one_div_mul_eq_div]

/-- Radon–Nikodym integral representation `I_δ = P₀(V)⁻¹ * ∫_V (dP/dP₀ - 1) dP₀` when `P ≪ P₀`. -/
theorem rareValidLift_eq_setIntegral_rnDeriv (P P₀ : Measure Ω) [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] (V : Set Ω) (hac : P ≪ P₀) :
    rareValidLift P P₀ V =
      (1 / P₀.real V) * ∫ ω in V, ((P.rnDeriv P₀ ω).toReal - 1) ∂P₀ := by
  have hint_rn : IntegrableOn (fun ω ↦ (P.rnDeriv P₀ ω).toReal) V P₀ :=
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := P₀)).integrableOn
  have hint_one : IntegrableOn (fun _ : Ω ↦ (1 : ℝ)) V P₀ := integrableOn_const
  have hPV : ∫ ω in V, (P.rnDeriv P₀ ω).toReal ∂P₀ = P.real V := by
    have h1 := Measure.setLIntegral_rnDeriv hac V
    rw [measureReal_def, ← h1]
    exact integral_toReal (Measure.measurable_rnDeriv P P₀).aemeasurable.restrict
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top P P₀))
  rw [integral_sub hint_rn hint_one, hPV, setIntegral_const, smul_eq_mul, mul_one,
    rareValidLift_def, one_div_mul_eq_div]

/-- Rare-valid lift is bounded below by `-1` whenever the baseline mass is positive. -/
theorem neg_one_le_rareValidLift (P P₀ : Measure Ω) {V : Set Ω} (hδ : 0 < P₀.real V) :
    -1 ≤ rareValidLift P P₀ V := by
  rw [rareValidLift_eq_div_sub_one P P₀ hδ.ne']
  have hnn : 0 ≤ P.real V / P₀.real V := div_nonneg measureReal_nonneg hδ.le
  linarith

/-- Under any probability measure `P`, rare-valid lift is at most `(1 - P₀.real V) / P₀.real V`. -/
theorem rareValidLift_le_one_sub_div (P P₀ : Measure Ω) [IsProbabilityMeasure P] {V : Set Ω}
    (hδ : 0 < P₀.real V) :
    rareValidLift P P₀ V ≤ (1 - P₀.real V) / P₀.real V := by
  rw [rareValidLift_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right measureReal_le_one _) hδ.le

/-- Asymptotic thermodynamic intelligence `I(P; P₀, V) = lim_{δ → 0⁺} I_δ(P; P₀, V_δ)` for a
resolution-indexed family `V_fam` of rare-valid sets. -/
@[nolint defsWithUnderscore]
def HasAsymptoticLift (P P₀ : Measure Ω) (V_fam : ℝ → Set Ω) (I : ℝ) : Prop :=
  Tendsto (fun δ ↦ rareValidLift P P₀ (V_fam δ)) (nhdsWithin 0 (Ioi 0)) (nhds I)

@[simp]
theorem hasAsymptoticLift_iff (P P₀ : Measure Ω) (V_fam : ℝ → Set Ω) (I : ℝ) :
    HasAsymptoticLift P P₀ V_fam I ↔
      Tendsto (fun δ ↦ rareValidLift P P₀ (V_fam δ)) (nhdsWithin 0 (Ioi 0)) (nhds I) := by
  rfl

/-! ### Intelligence potential over simulated policy classes -/

/-- Supremal simulated rare-valid lift `sup_{π ∈ S} I_δ(P_sim π; P₀, V)` across a simulated policy
class `S`. -/
@[nolint defsWithUnderscore]
noncomputable def intelligencePotential {Pol : Type*} (P_sim : Pol → Measure Ω) (S : Set Pol)
    (P₀ : Measure Ω) (V : Set Ω) : ℝ :=
  sSup ((fun π ↦ rareValidLift (P_sim π) P₀ V) '' S)

theorem intelligencePotential_def {Pol : Type*} (P_sim : Pol → Measure Ω) (S : Set Pol)
    (P₀ : Measure Ω) (V : Set Ω) :
    intelligencePotential P_sim S P₀ V =
      sSup ((fun π ↦ rareValidLift (P_sim π) P₀ V) '' S) := by
  rfl

/-- If every simulated policy in `S` induces a probability measure and `0 < P₀.real V`, then the
set of simulated lifts across `S` is bounded above by `(1 - P₀.real V) / P₀.real V`. -/
theorem bddAbove_image_rareValidLift {Pol : Type*} (P_sim : Pol → Measure Ω) (S : Set Pol)
    (P₀ : Measure Ω) {V : Set Ω} (hprob : ∀ π ∈ S, IsProbabilityMeasure (P_sim π))
    (hδ : 0 < P₀.real V) :
    BddAbove ((fun π ↦ rareValidLift (P_sim π) P₀ V) '' S) := by
  refine ⟨(1 - P₀.real V) / P₀.real V, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  have _ := hprob π hπ
  exact rareValidLift_le_one_sub_div (P_sim π) P₀ hδ

/-- Any policy `π ∈ S` in a probability-measure policy class has simulated lift at most the
intelligence potential. -/
theorem rareValidLift_le_intelligencePotential {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (P₀ : Measure Ω) {V : Set Ω} {π : Pol} (hπ : π ∈ S)
    (hprob : ∀ π' ∈ S, IsProbabilityMeasure (P_sim π')) (hδ : 0 < P₀.real V) :
    rareValidLift (P_sim π) P₀ V ≤ intelligencePotential P_sim S P₀ V :=
  le_csSup (bddAbove_image_rareValidLift P_sim S P₀ hprob hδ) ⟨π, hπ, rfl⟩

/-- Upper-bound characterization of `intelligencePotential` on a nonempty bounded policy class. -/
theorem intelligencePotential_le_iff {Pol : Type*} (P_sim : Pol → Measure Ω) {S : Set Pol}
    (hS : S.Nonempty) (P₀ : Measure Ω) (V : Set Ω)
    (hbdd : BddAbove ((fun π ↦ rareValidLift (P_sim π) P₀ V) '' S)) (B : ℝ) :
    intelligencePotential P_sim S P₀ V ≤ B ↔
      ∀ π ∈ S, rareValidLift (P_sim π) P₀ V ≤ B := by
  rw [intelligencePotential_def, csSup_le_iff hbdd (hS.image _), forall_mem_image]

/-! ### Rare-valid self-simulation fidelity and error -/

/-- Rare-valid self-simulation fidelity `Φ = P₀(A ∩ V) / P₀(V)`, measuring the baseline fraction
of the rare-valid set `V` covered by the targetable set `A`. -/
@[nolint defsWithUnderscore]
noncomputable def rvFidelity (P₀ : Measure Ω) (V A : Set Ω) : ℝ :=
  P₀.real (A ∩ V) / P₀.real V

theorem rvFidelity_def (P₀ : Measure Ω) (V A : Set Ω) :
    rvFidelity P₀ V A = P₀.real (A ∩ V) / P₀.real V := by
  rfl

/-- Rare-valid self-simulation error `ε^RV = 1 - Φ`. -/
@[nolint defsWithUnderscore]
noncomputable def rvError (P₀ : Measure Ω) (V A : Set Ω) : ℝ :=
  1 - rvFidelity P₀ V A

theorem rvError_def (P₀ : Measure Ω) (V A : Set Ω) :
    rvError P₀ V A = 1 - rvFidelity P₀ V A := by
  rfl

@[simp]
theorem one_sub_rvFidelity (P₀ : Measure Ω) (V A : Set Ω) :
    1 - rvFidelity P₀ V A = rvError P₀ V A := by
  rfl

@[simp]
theorem rvFidelity_add_rvError (P₀ : Measure Ω) (V A : Set Ω) :
    rvFidelity P₀ V A + rvError P₀ V A = 1 :=
  add_sub_cancel _ _

@[simp]
theorem rvFidelity_empty (P₀ : Measure Ω) (V : Set Ω) :
    rvFidelity P₀ V ∅ = 0 := by
  simp [rvFidelity_def]

@[simp]
theorem rvFidelity_self (P₀ : Measure Ω) {V : Set Ω} (hδ : P₀.real V ≠ 0) :
    rvFidelity P₀ V V = 1 := by
  rw [rvFidelity_def, inter_self, div_self hδ]

@[simp]
theorem rvFidelity_univ (P₀ : Measure Ω) {V : Set Ω} (hδ : P₀.real V ≠ 0) :
    rvFidelity P₀ V Set.univ = 1 := by
  rw [rvFidelity_def, univ_inter, div_self hδ]

/-- Rare-valid fidelity is always nonnegative. -/
theorem rvFidelity_nonneg (P₀ : Measure Ω) (V A : Set Ω) :
    0 ≤ rvFidelity P₀ V A :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- Under any finite baseline measure `P₀`, rare-valid fidelity is at most `1`. -/
theorem rvFidelity_le_one (P₀ : Measure Ω) [IsFiniteMeasure P₀] (V A : Set Ω) :
    rvFidelity P₀ V A ≤ 1 := by
  rw [rvFidelity_def]
  by_cases hδ : P₀.real V = 0
  · simp [hδ]
  · have hpos : 0 < P₀.real V := lt_of_le_of_ne measureReal_nonneg (Ne.symm hδ)
    exact (div_le_one hpos).2 (measureReal_mono inter_subset_right)

/-- Rare-valid simulation error is nonnegative under any finite baseline measure. -/
theorem rvError_nonneg (P₀ : Measure Ω) [IsFiniteMeasure P₀] (V A : Set Ω) :
    0 ≤ rvError P₀ V A :=
  sub_nonneg.2 (rvFidelity_le_one P₀ V A)

/-- Rare-valid simulation error is at most `1`. -/
theorem rvError_le_one (P₀ : Measure Ω) (V A : Set Ω) :
    rvError P₀ V A ≤ 1 :=
  sub_le_self 1 (rvFidelity_nonneg P₀ V A)

/-- Baseline mass of the true-positive region `A ∩ V` equals `P₀.real V * rvFidelity P₀ V A`. -/
theorem measureReal_inter_eq_mul_rvFidelity (P₀ : Measure Ω) {V A : Set Ω}
    (hδ : P₀.real V ≠ 0) :
    P₀.real (A ∩ V) = P₀.real V * rvFidelity P₀ V A := by
  rw [rvFidelity_def, mul_div_cancel₀ _ hδ]

/-- Baseline mass of `V ∩ A` equals `P₀.real V * rvFidelity P₀ V A`. -/
theorem measureReal_inter_comm_eq_mul_rvFidelity (P₀ : Measure Ω) {V A : Set Ω}
    (hδ : P₀.real V ≠ 0) :
    P₀.real (V ∩ A) = P₀.real V * rvFidelity P₀ V A := by
  rw [inter_comm, measureReal_inter_eq_mul_rvFidelity P₀ hδ]

/-- Baseline mass of the missed rare-valid region `V \ A` equals
`P₀.real V * (1 - rvFidelity P₀ V A)`. -/
theorem measureReal_diff_eq_mul_one_sub_rvFidelity (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {V A : Set Ω} (hA : MeasurableSet A) (hδ : P₀.real V ≠ 0) :
    P₀.real (V \ A) = P₀.real V * (1 - rvFidelity P₀ V A) := by
  have hpart : P₀.real (V ∩ A) + P₀.real (V \ A) = P₀.real V := by
    have hm := measure_inter_add_sdiff V hA (μ := P₀)
    have hto := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _)] at hto
    exact hto
  rw [measureReal_inter_comm_eq_mul_rvFidelity P₀ hδ] at hpart
  linarith

/-- Perfect rare-valid fidelity `rvFidelity P₀ V A = 1` holds if and only if the missed valid set
`V \ A` has baseline measure zero. -/
theorem rvFidelity_eq_one_iff (P₀ : Measure Ω) [IsFiniteMeasure P₀] {V A : Set Ω}
    (hA : MeasurableSet A) (hδ : 0 < P₀.real V) :
    rvFidelity P₀ V A = 1 ↔ P₀ (V \ A) = 0 := by
  have hdiff := measureReal_diff_eq_mul_one_sub_rvFidelity P₀ hA hδ.ne'
  constructor
  · intro h1
    have h0 : P₀.real (V \ A) = 0 := by
      rw [hdiff, h1, sub_self, mul_zero]
    exact (measureReal_eq_zero_iff (μ := P₀)).1 h0
  · intro h0
    have h0' : P₀.real (V \ A) = 0 := by simp [measureReal_def, h0]
    rw [h0'] at hdiff
    rcases mul_eq_zero.1 hdiff.symm with hV0 | hsub
    · exact absurd hV0 hδ.ne'
    · linarith

/-- Zero rare-valid fidelity `rvFidelity P₀ V A = 0` holds if and only if `A ∩ V` has baseline
measure zero. -/
theorem rvFidelity_eq_zero_iff (P₀ : Measure Ω) [IsFiniteMeasure P₀] {V A : Set Ω}
    (hδ : 0 < P₀.real V) :
    rvFidelity P₀ V A = 0 ↔ P₀ (A ∩ V) = 0 := by
  rw [rvFidelity_def, div_eq_zero_iff]
  simp [hδ.ne', measureReal_eq_zero_iff]

end RareValidLift

/-! ### Logarithmic and compressed double-logarithmic scales -/

section Scales

/-- Single-logarithmic rare-valid lift scale `L = log₁₀(I + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def logLiftScale (I : ℝ) : ℝ :=
  Real.logb 10 (I + 1)

theorem logLiftScale_def (I : ℝ) :
    logLiftScale I = Real.logb 10 (I + 1) := by
  rfl

/-- Stabilized double-logarithmic scale `Λ = log₁₀(log₁₀(I + 1) + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def compressedScale (I : ℝ) : ℝ :=
  Real.logb 10 (logLiftScale I + 1)

theorem compressedScale_def (I : ℝ) :
    compressedScale I = Real.logb 10 (logLiftScale I + 1) := by
  rfl

@[simp]
theorem logLiftScale_zero : logLiftScale 0 = 0 := by
  simp [logLiftScale_def]

@[simp]
theorem compressedScale_zero : compressedScale 0 = 0 := by
  simp [compressedScale_def]

/-- Nonnegativity of `logLiftScale I` for `0 ≤ I`. -/
theorem logLiftScale_nonneg {I : ℝ} (hI : 0 ≤ I) : 0 ≤ logLiftScale I :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- Nonnegativity of `compressedScale I` for `0 ≤ I`. -/
theorem compressedScale_nonneg {I : ℝ} (hI : 0 ≤ I) : 0 ≤ compressedScale I :=
  Real.logb_nonneg (by norm_num) (by linarith [logLiftScale_nonneg hI])

/-- Strict monotonicity of `L = log₁₀(I + 1)` on `(-1, ∞)`. -/
theorem strictMonoOn_logLiftScale : StrictMonoOn logLiftScale (Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  rw [logLiftScale_def, logLiftScale_def]
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10))
    (by simp only [mem_Ioi] at hx ⊢; linarith)
    (by simp only [mem_Ioi] at hy ⊢; linarith)
    (by linarith)

/-- Strict monotonicity of `Λ = log₁₀(log₁₀(I + 1) + 1)` on `[0, ∞)`. -/
theorem strictMonoOn_compressedScale : StrictMonoOn compressedScale (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioi (-1 : ℝ) := by simp only [mem_Ici, mem_Ioi] at hx ⊢; linarith
  have hy' : y ∈ Ioi (-1 : ℝ) := by simp only [mem_Ici, mem_Ioi] at hy ⊢; linarith
  have hL : logLiftScale x < logLiftScale y := strictMonoOn_logLiftScale hx' hy' hxy
  have hLx : 0 ≤ logLiftScale x := logLiftScale_nonneg hx
  rw [compressedScale_def, compressedScale_def]
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10))
    (by simp only [mem_Ioi]; linarith)
    (by simp only [mem_Ioi]; linarith)
    (by linarith)

/-- For constant amplification `I = α - 1`, `logLiftScale (α - 1) = log₁₀ α`. -/
theorem logLiftScale_sub_one (α : ℝ) :
    logLiftScale (α - 1) = Real.logb 10 α := by
  rw [logLiftScale_def, sub_add_cancel]

/-- Compounded sequential control over `s` stages with positive factors `α j > 0` satisfies
`logLiftScale ((∏ j ∈ s, α j) - 1) = ∑ j ∈ s, log₁₀ (α j)`. -/
theorem logLiftScale_prod_sub_one {ι : Type*} (s : Finset ι) {α : ι → ℝ}
    (hα : ∀ j ∈ s, 0 < α j) :
    logLiftScale ((∏ j ∈ s, α j) - 1) = ∑ j ∈ s, Real.logb 10 (α j) := by
  classical
  rw [logLiftScale_sub_one]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 0 < α a := hα a (Finset.mem_insert_self a s)
    have hs_pos : ∀ j ∈ s, 0 < α j := fun j hj ↦ hα j (Finset.mem_insert_of_mem hj)
    have hprod_pos : 0 < ∏ j ∈ s, α j := Finset.prod_pos hs_pos
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Real.logb_mul ha_pos.ne' hprod_pos.ne', ih hs_pos]

/-- Binary sequential control across `m` stages (`I + 1 = 2^m`) satisfies
`logLiftScale (2^m - 1) = m * log₁₀ 2`. -/
theorem logLiftScale_two_pow_sub_one (m : ℕ) :
    logLiftScale ((2 : ℝ) ^ m - 1) = (m : ℝ) * Real.logb 10 2 := by
  have h := logLiftScale_prod_sub_one (Finset.range m) (α := fun _ ↦ (2 : ℝ))
    (fun _ _ ↦ by positivity)
  simpa using h

end Scales

end Papers.arxiv_2606_20231
