module

/- Source paper attribution (adapted work):
   Adapted from: Alban Kryeziu, Stuart X. Zhu, and Evrim Ursavas, "From Product Evidence to
   Access Rights: Auditing and Routing Non-Firm Grid Connections", arXiv:2610.15510,
   https://arxiv.org/abs/2610.15510. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_15510.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Aggregation-Aware PTDF Province-Mapping Certificate

Formalization of the aggregation-aware PTDF error bound, concrete 1-Lipschitz branch-stress
aggregators, the province-mapping certificate (`thm:province_mapping_certificate`), slack-bus
invariance on balanced injections, and the conditional `2 |X_{nt}|` unresolved-mass envelope.

## Main declarations

- **PTDF aggregation and mapping error**: `reconstructedInjection`, `avgProvincePTDF`,
  `ptdfDispersion`, `hourMappingError`, `branchStress`, `signedBranchStress`, `loadingScore`.
- **Consistency, mass envelopes, and flow bounds**: `IsProvinceConsistent`,
  `isProvinceConsistent_iff_assignmentMatrix_mulVec`, `IsValidUnresolvedEnvelope`,
  `IsValidTotalMassEnvelope`, `abs_ptdf_sub_le_of_unresolvedEnvelope`,
  `abs_ptdf_sub_le_of_totalMassEnvelope`,
  `dist_branchStress_le_hourMappingError_of_unresolvedEnvelope`,
  `abs_loadingScore_sub_le_of_unresolvedEnvelope`, `abs_loadingScore_sub_le_of_totalMassEnvelope`.
- **Concrete 1-Lipschitz aggregators**: `maxBranchStress`, `lipschitzWith_one_maxBranchStress`,
  `orderStatBranchStress`, `lipschitzWith_one_orderStatBranchStress`, `weightedBranchStress`,
  `lipschitzWith_one_weightedBranchStress`.
- **Certificate and slack/envelope properties**: `calendarStructuralValue`,
  `IsStructuralCalendarFeasible`, `structuralOracle`, `structuralRetainedRatio`,
  `submittedMappingError`, `oracleMappingError`, `calendarStructuralValue_sub_le_E0`,
  `structuralOracle_le_add_EK`, `province_mapping_certificate`,
  `province_mapping_certificate_of_totalMass`, `aggregation_robust_of_certificate`,
  `province_mapping_certificate_slack_invariant`, `ptdfDispersion_ofSusceptanceNetwork_eq`,
  `isValidUnresolvedEnvelope_two_abs_of_sameSign`,
  `not_isValidUnresolvedEnvelope_two_abs_offsetting_witness`,
  `province_mapping_certificate_nonvacuous_witness`.

## Source correspondence

Corresponds to `MAIN.tex` (`arXiv:2610.15510`):
- : `reconstructedInjection`, `avgProvincePTDF`, `ptdfDispersion`,
  `hourMappingError`, `branchStress`, `signedBranchStress`, `loadingScore`,
  `abs_ptdf_sub_le_of_unresolvedEnvelope`, `abs_ptdf_sub_le_of_totalMassEnvelope`,
  `abs_loadingScore_sub_le_of_unresolvedEnvelope`, `abs_loadingScore_sub_le_of_totalMassEnvelope`.
-  (`p95` loading): `maxBranchStress`, `orderStatBranchStress`,
  `weightedBranchStress`, and their `LipschitzWith 1` theorems.
- , :
  `calendarStructuralValue`, `IsStructuralCalendarFeasible`, `structuralOracle`,
  `structuralRetainedRatio`, `submittedMappingError`, `oracleMappingError`,
  `calendarStructuralValue_sub_le_E0`, `structuralOracle_le_add_EK`,
  `province_mapping_certificate`, `province_mapping_certificate_of_totalMass`,
  `aggregation_robust_of_certificate` (omitting redundant `0 \le \widetilde G_t`).
- Conditional `2 |X_{nt}|` envelope and balanced slack invariance:
  `province_mapping_certificate_slack_invariant`, `ptdfDispersion_ofSusceptanceNetwork_eq`,
  `isValidUnresolvedEnvelope_two_abs_of_sameSign`,
  `not_isValidUnresolvedEnvelope_two_abs_offsetting_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2610_15510

/-! ### 1. PTDF aggregation, dispersion, and branch-stress mapping -/

section PTDFDefinitions

variable {ℬ 𝒩 ℒ : Type*}

/-- Reconstructed balanced bus injection `\widetilde x_t = W X_t + c_t`. -/
def reconstructedInjection [Fintype 𝒩] (net : PTDFNetwork ℬ 𝒩 ℒ) (X : 𝒩 → ℝ) (c : ℬ → ℝ) :
    ℬ → ℝ := net.weights *ᵥ X + c

lemma reconstructedInjection_def [Fintype 𝒩] (net : PTDFNetwork ℬ 𝒩 ℒ) (X : 𝒩 → ℝ) (c : ℬ → ℝ) :
    reconstructedInjection net X c = net.weights *ᵥ X + c := rfl

@[simp, grind =]
lemma reconstructedInjection_apply [Fintype 𝒩]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (X : 𝒩 → ℝ) (c : ℬ → ℝ) (b : ℬ) :
    reconstructedInjection net X c b = (net.weights *ᵥ X) b + c b := rfl

/-- Weight-averaged province PTDF `\bar P_{\ell n} = \sum_{b \in \mathcal B_n} W_{bn} P_{\ell b}`.
-/
def avgProvincePTDF [Fintype ℬ] [DecidableEq 𝒩] (net : PTDFNetwork ℬ 𝒩 ℒ) (ℓ : ℒ) (n : 𝒩) : ℝ :=
  ∑ b ∈ net.provinceBuses n, net.weights b n * net.ptdf ℓ b

lemma avgProvincePTDF_def [Fintype ℬ] [DecidableEq 𝒩] (net : PTDFNetwork ℬ 𝒩 ℒ) (ℓ : ℒ) (n : 𝒩) :
    avgProvincePTDF net ℓ n = ∑ b ∈ net.provinceBuses n, net.weights b n * net.ptdf ℓ b := rfl

/-- Within-province PTDF dispersion `\delta_{\ell n} = \max_{b \in \mathcal B_n} |P_{\ell b} -
\bar P_{\ell n}|`. -/
def ptdfDispersion [Fintype ℬ] [DecidableEq 𝒩]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (ℓ : ℒ) (n : 𝒩) : ℝ :=
  (net.provinceBuses n).sup' (net.provinceBuses_nonempty_of_wellPosed hwell n)
    fun b ↦ |net.ptdf ℓ b - avgProvincePTDF net ℓ n|

lemma ptdfDispersion_def [Fintype ℬ] [DecidableEq 𝒩]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (ℓ : ℒ) (n : 𝒩) :
    ptdfDispersion net hwell ℓ n =
      (net.provinceBuses n).sup' (net.provinceBuses_nonempty_of_wellPosed hwell n)
        fun b ↦ |net.ptdf ℓ b - avgProvincePTDF net ℓ n| := rfl

/-- Every bus PTDF deviation inside province `n` is bounded by `ptdfDispersion net hwell ℓ n`. -/
theorem abs_sub_avgProvincePTDF_le [Fintype ℬ] [DecidableEq 𝒩]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (ℓ : ℒ) (n : 𝒩) {b : ℬ}
    (hb : b ∈ net.provinceBuses n) :
    |net.ptdf ℓ b - avgProvincePTDF net ℓ n| ≤ ptdfDispersion net hwell ℓ n :=
  Finset.le_sup' (fun b ↦ |net.ptdf ℓ b - avgProvincePTDF net ℓ n|) hb

/-- Within-province PTDF dispersion is always nonnegative. -/
theorem ptdfDispersion_nonneg [Fintype ℬ] [DecidableEq 𝒩]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (ℓ : ℒ) (n : 𝒩) :
    0 ≤ ptdfDispersion net hwell ℓ n := by
  obtain ⟨b, hb⟩ := net.provinceBuses_nonempty_of_wellPosed hwell n
  exact (abs_nonneg _).trans (abs_sub_avgProvincePTDF_le net hwell ℓ n hb)

/-- Hourly mapping error bound `\epsilon_t = \max_{\ell \in \mathcal L} (\sum_n \delta_{\ell n}
\widehat M_{nt} + |P_{\ell \cdot} c_t|) / \bar f_\ell`. -/
noncomputable def hourMappingError [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (Mhat : 𝒩 → ℝ) (c : ℬ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ℓ : ℒ ↦
    (∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ|) / net.rating ℓ

lemma hourMappingError_def [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (Mhat : 𝒩 → ℝ) (c : ℬ → ℝ) :
    hourMappingError net hwell Mhat c = Finset.univ.sup' Finset.univ_nonempty fun ℓ : ℒ ↦
      (∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ|) / net.rating ℓ := rfl

/-- Each branch's normalized error contribution is bounded by `hourMappingError`. -/
theorem div_le_hourMappingError [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) (Mhat : 𝒩 → ℝ) (c : ℬ → ℝ) (ℓ : ℒ) :
    (∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ|) / net.rating ℓ ≤
      hourMappingError net hwell Mhat c :=
  Finset.le_sup' (fun ℓ : ℒ ↦ (∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n +
    |(net.ptdf *ᵥ c) ℓ|) / net.rating ℓ) (Finset.mem_univ ℓ)

/-- Hourly mapping error is nonnegative whenever the mass envelope `Mhat` is nonnegative. -/
theorem hourMappingError_nonneg [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    (net : PTDFNetwork ℬ 𝒩 ℒ) (hwell : net.IsWellPosed) {Mhat : 𝒩 → ℝ}
    (hM : ∀ n, 0 ≤ Mhat n) (c : ℬ → ℝ) : 0 ≤ hourMappingError net hwell Mhat c := by
  obtain ⟨ℓ⟩ := ‹Nonempty ℒ›
  have hnum : 0 ≤ ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ| :=
    add_nonneg
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (ptdfDispersion_nonneg net hwell ℓ n) (hM n))
      (abs_nonneg _)
  exact (div_nonneg hnum (((PTDFNetwork.isWellPosed_iff net).mp hwell).1 ℓ).le).trans
    (div_le_hourMappingError net hwell Mhat c ℓ)

/-- Unsigned normalized branch stress `|(P *ᵥ x) ℓ| / \bar f_\ell` on branch `ℓ`. -/
noncomputable def branchStress [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (ℓ : ℒ) : ℝ :=
  |(net.ptdf *ᵥ x) ℓ| / net.rating ℓ

lemma branchStress_def [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) :
    branchStress net x = fun ℓ ↦ |(net.ptdf *ᵥ x) ℓ| / net.rating ℓ := rfl

@[simp, grind =]
lemma branchStress_apply [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (ℓ : ℒ) :
    branchStress net x ℓ = |(net.ptdf *ᵥ x) ℓ| / net.rating ℓ := rfl

/-- Unsigned branch stress is nonnegative on any well-posed network. -/
theorem branchStress_nonneg [Fintype ℬ] {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed)
    (x : ℬ → ℝ) (ℓ : ℒ) : 0 ≤ branchStress net x ℓ :=
  div_nonneg (abs_nonneg _) (((PTDFNetwork.isWellPosed_iff net).mp hwell).1 ℓ).le

/-- Signed normalized branch stress `(P *ᵥ x) ℓ / \bar f_\ell` on branch `ℓ`. -/
noncomputable def signedBranchStress [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (ℓ : ℒ) :
    ℝ := (net.ptdf *ᵥ x) ℓ / net.rating ℓ

lemma signedBranchStress_def [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) :
    signedBranchStress net x = fun ℓ ↦ (net.ptdf *ᵥ x) ℓ / net.rating ℓ := rfl

@[simp, grind =]
lemma signedBranchStress_apply [Fintype ℬ] (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (ℓ : ℒ) :
    signedBranchStress net x ℓ = (net.ptdf *ᵥ x) ℓ / net.rating ℓ := rfl

/-- Taking the absolute value of `signedBranchStress` recovers `branchStress` on a well-posed
network. -/
theorem abs_signedBranchStress_eq_branchStress [Fintype ℬ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) (x : ℬ → ℝ) (ℓ : ℒ) :
    |signedBranchStress net x ℓ| = branchStress net x ℓ := by
  have hrat : 0 ≤ net.rating ℓ := (((PTDFNetwork.isWellPosed_iff net).mp hwell).1 ℓ).le
  rw [signedBranchStress_apply, branchStress_apply, abs_div, abs_of_nonneg hrat]

/-- Structural loading score `Φ (branchStress net x)` produced by branch-stress aggregator `Φ`. -/
noncomputable def loadingScore [Fintype ℬ]
    (Φ : (ℒ → ℝ) → ℝ) (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) : ℝ := Φ (branchStress net x)

lemma loadingScore_def [Fintype ℬ] (Φ : (ℒ → ℝ) → ℝ) (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) :
    loadingScore Φ net x = Φ (branchStress net x) := rfl

end PTDFDefinitions

/-! ### 2. Province consistency, mass envelopes, and branch-flow error bounds -/

section FlowErrorBounds

variable {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [DecidableEq 𝒩]

/-- Bus injections `x` are consistent with province totals `X` if
`\sum_{b \in \mathcal B_n} x_b = X_n` for every province `n`. -/
def IsProvinceConsistent (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X : 𝒩 → ℝ) : Prop :=
  ∀ n, ∑ b ∈ net.provinceBuses n, x b = X n

lemma isProvinceConsistent_def (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X : 𝒩 → ℝ) :
    IsProvinceConsistent net x X = (∀ n, ∑ b ∈ net.provinceBuses n, x b = X n) := rfl

@[simp, grind =]
lemma isProvinceConsistent_iff (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X : 𝒩 → ℝ) :
    IsProvinceConsistent net x X ↔ ∀ n, ∑ b ∈ net.provinceBuses n, x b = X n := Iff.rfl

/-- Province consistency is equivalent to the zonal assignment-matrix equation
`ElectricalNetwork.assignmentMatrix net.prov *ᵥ x = X`. -/
theorem isProvinceConsistent_iff_assignmentMatrix_mulVec
    (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X : 𝒩 → ℝ) :
    IsProvinceConsistent net x X ↔ ElectricalNetwork.assignmentMatrix net.prov *ᵥ x = X := by
  rw [isProvinceConsistent_iff, funext_iff]
  exact forall_congr' fun n ↦ by rw [net.assignmentMatrix_mulVec_eq_sum_provinceBuses x n]

/-- Under province consistency, the total bus injection equals the total province injection. -/
theorem sum_eq_sum_of_isProvinceConsistent [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    {x : ℬ → ℝ} {X : 𝒩 → ℝ} (hcons : IsProvinceConsistent net x X) :
    ∑ b : ℬ, x b = ∑ n : 𝒩, X n := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ℬ))
    (t := (Finset.univ : Finset 𝒩)) (g := net.prov) (fun _ _ ↦ Finset.mem_univ _) x
  rw [← hfib]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← net.provinceBuses_def n]; exact (isProvinceConsistent_iff net x X).mp hcons n

/-- Unresolved within-province mass envelope:
`\sum_{b \in \mathcal B_n} |x_b - W_{bn} X_n| \le \widehat M_n` for every province `n`. -/
def IsValidUnresolvedEnvelope (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X Mhat : 𝒩 → ℝ) : Prop :=
  ∀ n, ∑ b ∈ net.provinceBuses n, |x b - net.weights b n * X n| ≤ Mhat n

lemma isValidUnresolvedEnvelope_def (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X Mhat : 𝒩 → ℝ) :
    IsValidUnresolvedEnvelope net x X Mhat =
      (∀ n, ∑ b ∈ net.provinceBuses n, |x b - net.weights b n * X n| ≤ Mhat n) := rfl

@[simp, grind =]
lemma isValidUnresolvedEnvelope_iff (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (X Mhat : 𝒩 → ℝ) :
    IsValidUnresolvedEnvelope net x X Mhat ↔
      ∀ n, ∑ b ∈ net.provinceBuses n, |x b - net.weights b n * X n| ≤ Mhat n := Iff.rfl

/-- Any valid unresolved mass envelope is nonnegative at every province. -/
theorem IsValidUnresolvedEnvelope.nonneg {net : PTDFNetwork ℬ 𝒩 ℒ} {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ}
    (h : IsValidUnresolvedEnvelope net x X Mhat) (n : 𝒩) : 0 ≤ Mhat n :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h n)

/-- Total within-province injection mass envelope:
`\sum_{b \in \mathcal B_n} |x_b| \le \widehat M_n` for every province `n`. -/
def IsValidTotalMassEnvelope (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (Mhat : 𝒩 → ℝ) : Prop :=
  ∀ n, ∑ b ∈ net.provinceBuses n, |x b| ≤ Mhat n

lemma isValidTotalMassEnvelope_def (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (Mhat : 𝒩 → ℝ) :
    IsValidTotalMassEnvelope net x Mhat = (∀ n, ∑ b ∈ net.provinceBuses n, |x b| ≤ Mhat n) := rfl

@[simp, grind =]
lemma isValidTotalMassEnvelope_iff (net : PTDFNetwork ℬ 𝒩 ℒ) (x : ℬ → ℝ) (Mhat : 𝒩 → ℝ) :
    IsValidTotalMassEnvelope net x Mhat ↔ ∀ n, ∑ b ∈ net.provinceBuses n, |x b| ≤ Mhat n := Iff.rfl

/-- Any valid total-mass envelope is nonnegative at every province. -/
theorem IsValidTotalMassEnvelope.nonneg {net : PTDFNetwork ℬ 𝒩 ℒ} {x : ℬ → ℝ} {Mhat : 𝒩 → ℝ}
    (h : IsValidTotalMassEnvelope net x Mhat) (n : 𝒩) : 0 ≤ Mhat n :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h n)

private lemma sum_provinceBuses_weights_eq_one {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) (n : 𝒩) : ∑ b ∈ net.provinceBuses n, net.weights b n = 1 := by
  have hwp := (PTDFNetwork.isWellPosed_iff net).mp hwell
  have htot := hwp.2.2.2 n
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : ℬ ↦ net.prov b = n)] at htot
  have hzero : ∑ b ∈ Finset.univ.filter (fun b : ℬ ↦ ¬ net.prov b = n), net.weights b n = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hwp.2.1 b n (Finset.mem_filter.mp hb).2
  rw [← net.provinceBuses_def n] at htot; linarith

private lemma weights_mulVec_apply_of_mem [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) (X : 𝒩 → ℝ) {b : ℬ} {n : 𝒩} (hb : b ∈ net.provinceBuses n) :
    (net.weights *ᵥ X) b = net.weights b n * X n := by
  have hprov : net.prov b = n := (PTDFNetwork.mem_provinceBuses_iff net n b).mp hb
  have hwp := (PTDFNetwork.isWellPosed_iff net).mp hwell
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single n (fun m _ hm ↦ ?_) (by simp)
  rw [hwp.2.1 b m (by rw [hprov]; exact hm.symm), zero_mul]

private lemma ptdf_sub_weights_mulVec_apply [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X : 𝒩 → ℝ}
    (hcons : IsProvinceConsistent net x X) (ℓ : ℒ) :
    (net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ (net.weights *ᵥ X)) ℓ =
      ∑ n : 𝒩, ∑ b ∈ net.provinceBuses n, (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * x b := by
  have hfib : ∀ z : ℬ → ℝ, (net.ptdf *ᵥ z) ℓ =
      ∑ n : 𝒩, ∑ b ∈ net.provinceBuses n, net.ptdf ℓ b * z b := fun z ↦ by
    have hf := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ℬ))
      (t := (Finset.univ : Finset 𝒩)) (g := net.prov) (fun _ _ ↦ Finset.mem_univ _)
      (fun b ↦ net.ptdf ℓ b * z b)
    simpa only [Matrix.mulVec, dotProduct, ← net.provinceBuses_def] using hf.symm
  rw [hfib x, hfib (net.weights *ᵥ X), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hw : ∑ b ∈ net.provinceBuses n, net.ptdf ℓ b * (net.weights *ᵥ X) b =
      avgProvincePTDF net ℓ n * X n := by
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [weights_mulVec_apply_of_mem hwell X hb],
      avgProvincePTDF_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hX : avgProvincePTDF net ℓ n * X n =
      ∑ b ∈ net.provinceBuses n, avgProvincePTDF net ℓ n * x b := by
    rw [← (isProvinceConsistent_iff net x X).mp hcons n, Finset.mul_sum]
  rw [hw, hX, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma ptdf_sub_weights_mulVec_apply_unresolved [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X : 𝒩 → ℝ}
    (hcons : IsProvinceConsistent net x X) (ℓ : ℒ) :
    (net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ (net.weights *ᵥ X)) ℓ = ∑ n : 𝒩, ∑ b ∈ net.provinceBuses n,
      (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * (x b - net.weights b n * X n) := by
  rw [ptdf_sub_weights_mulVec_apply hwell hcons ℓ]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hzero : ∑ b ∈ net.provinceBuses n,
      (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * (net.weights b n * X n) = 0 := by
    have hsep : ∑ b ∈ net.provinceBuses n,
        (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * (net.weights b n * X n) =
        (∑ b ∈ net.provinceBuses n, net.weights b n * net.ptdf ℓ b) * X n -
          avgProvincePTDF net ℓ n * (∑ b ∈ net.provinceBuses n, net.weights b n) * X n := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsep, ← avgProvincePTDF_def, sum_provinceBuses_weights_eq_one hwell n]; ring
  rw [← sub_zero (∑ b ∈ net.provinceBuses n, (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * x b),
    ← hzero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma abs_sum_provinceBuses_dispersion_le [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {y : 𝒩 → ℬ → ℝ} {Mhat : 𝒩 → ℝ}
    (hy : ∀ n, ∑ b ∈ net.provinceBuses n, |y n b| ≤ Mhat n) (ℓ : ℒ) :
    |∑ n : 𝒩, ∑ b ∈ net.provinceBuses n, (net.ptdf ℓ b - avgProvincePTDF net ℓ n) * y n b| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ b ∈ net.provinceBuses n, |(net.ptdf ℓ b - avgProvincePTDF net ℓ n) * y n b| ≤
      ptdfDispersion net hwell ℓ n * ∑ b ∈ net.provinceBuses n, |y n b| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub_avgProvincePTDF_le net hwell ℓ n hb) (abs_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_left (hy n) (ptdfDispersion_nonneg net hwell ℓ n))

private lemma abs_ptdf_sub_reconstructed_helper [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    {hwell : net.IsWellPosed} {Mhat : 𝒩 → ℝ} (X : 𝒩 → ℝ) (c : ℬ → ℝ) (x : ℬ → ℝ) (ℓ : ℒ)
    (hdiff : |(net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ (net.weights *ᵥ X)) ℓ| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n) :
    |(net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ reconstructedInjection net X c) ℓ| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ| := by
  have hrecon : (net.ptdf *ᵥ reconstructedInjection net X c) ℓ =
      (net.ptdf *ᵥ (net.weights *ᵥ X)) ℓ + (net.ptdf *ᵥ c) ℓ := by
    rw [reconstructedInjection_def, Matrix.mulVec_add, Pi.add_apply]
  rw [hrecon, ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add_left hdiff _)

/-- Branch-flow reconstruction error bound under a valid unresolved mass envelope. -/
theorem abs_ptdf_sub_le_of_unresolvedEnvelope [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidUnresolvedEnvelope net x X Mhat)
    (ℓ : ℒ) :
    |(net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ reconstructedInjection net X c) ℓ| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ| :=
  abs_ptdf_sub_reconstructed_helper X c x ℓ
    (by rw [ptdf_sub_weights_mulVec_apply_unresolved hwell hcons ℓ]
        exact abs_sum_provinceBuses_dispersion_le hwell henv ℓ)

/-- Branch-flow reconstruction error bound under a valid total within-province mass envelope. -/
theorem abs_ptdf_sub_le_of_totalMassEnvelope [Fintype 𝒩] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidTotalMassEnvelope net x Mhat)
    (ℓ : ℒ) :
    |(net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ reconstructedInjection net X c) ℓ| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ| :=
  abs_ptdf_sub_reconstructed_helper X c x ℓ
    (by rw [ptdf_sub_weights_mulVec_apply hwell hcons ℓ]
        exact abs_sum_provinceBuses_dispersion_le hwell henv ℓ)

private lemma dist_branchStress_le_of_branch_bound [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ]
    {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed) {x y : ℬ → ℝ}
    {Mhat : 𝒩 → ℝ} (hM : ∀ n, 0 ≤ Mhat n) (c : ℬ → ℝ)
    (hflow : ∀ ℓ : ℒ, |(net.ptdf *ᵥ x) ℓ - (net.ptdf *ᵥ y) ℓ| ≤
      ∑ n : 𝒩, ptdfDispersion net hwell ℓ n * Mhat n + |(net.ptdf *ᵥ c) ℓ|) :
    dist (branchStress net x) (branchStress net y) ≤ hourMappingError net hwell Mhat c := by
  rw [dist_pi_le_iff (hourMappingError_nonneg net hwell hM c)]
  intro ℓ
  have hrat : 0 < net.rating ℓ := ((PTDFNetwork.isWellPosed_iff net).mp hwell).1 ℓ
  rw [Real.dist_eq, branchStress_apply, branchStress_apply, ← sub_div, abs_div, abs_of_pos hrat]
  exact (div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans (hflow ℓ))
    hrat.le).trans (div_le_hourMappingError net hwell Mhat c ℓ)

/-- Branch-stress sup-norm distance bound under a valid unresolved mass envelope. -/
theorem dist_branchStress_le_hourMappingError_of_unresolvedEnvelope
    [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidUnresolvedEnvelope net x X Mhat) :
    dist (branchStress net x) (branchStress net (reconstructedInjection net X c)) ≤
      hourMappingError net hwell Mhat c :=
  dist_branchStress_le_of_branch_bound hwell henv.nonneg c
    (abs_ptdf_sub_le_of_unresolvedEnvelope hwell hcons henv)

/-- Branch-stress sup-norm distance bound under a valid total-mass envelope. -/
theorem dist_branchStress_le_hourMappingError_of_totalMassEnvelope
    [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidTotalMassEnvelope net x Mhat) :
    dist (branchStress net x) (branchStress net (reconstructedInjection net X c)) ≤
      hourMappingError net hwell Mhat c :=
  dist_branchStress_le_of_branch_bound hwell henv.nonneg c
    (abs_ptdf_sub_le_of_totalMassEnvelope hwell hcons henv)

/-- Signed branch-stress sup-norm distance bound under a valid unresolved mass envelope. -/
theorem dist_signedBranchStress_le_hourMappingError_of_unresolvedEnvelope
    [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidUnresolvedEnvelope net x X Mhat) :
    dist (signedBranchStress net x) (signedBranchStress net (reconstructedInjection net X c)) ≤
      hourMappingError net hwell Mhat c := by
  rw [dist_pi_le_iff (hourMappingError_nonneg net hwell henv.nonneg c)]
  intro ℓ
  have hrat : 0 < net.rating ℓ := ((PTDFNetwork.isWellPosed_iff net).mp hwell).1 ℓ
  rw [Real.dist_eq, signedBranchStress_apply, signedBranchStress_apply, ← sub_div, abs_div,
    abs_of_pos hrat]
  exact (div_le_div_of_nonneg_right
    (abs_ptdf_sub_le_of_unresolvedEnvelope hwell hcons henv ℓ) hrat.le).trans
    (div_le_hourMappingError net hwell Mhat c ℓ)

omit [DecidableEq 𝒩] in
private lemma abs_loadingScore_sub_le_of_dist [Fintype ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ) {x y : ℬ → ℝ} {ε : ℝ}
    (hdist : dist (branchStress net x) (branchStress net y) ≤ ε) :
    |loadingScore Φ net x - loadingScore Φ net y| ≤ ε := by
  rw [loadingScore_def, loadingScore_def, ← Real.dist_eq]
  have h := hΦ.dist_le_mul (branchStress net x) (branchStress net y)
  simp only [NNReal.coe_one, one_mul] at h
  exact h.trans hdist

/-- Hourly structural loading score perturbation bound `|G_t - \widetilde G_t| \le \epsilon_t`
under a 1-Lipschitz aggregator `Φ` and a valid unresolved within-province mass envelope. -/
theorem abs_loadingScore_sub_le_of_unresolvedEnvelope
    [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ)
    {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidUnresolvedEnvelope net x X Mhat) :
    |loadingScore Φ net x - loadingScore Φ net (reconstructedInjection net X c)| ≤
      hourMappingError net hwell Mhat c :=
  abs_loadingScore_sub_le_of_dist hΦ
    (dist_branchStress_le_hourMappingError_of_unresolvedEnvelope hwell hcons henv)

/-- Hourly structural loading score perturbation bound `|G_t - \widetilde G_t| \le \epsilon_t`
under a 1-Lipschitz aggregator `Φ` and a valid total within-province mass envelope. -/
theorem abs_loadingScore_sub_le_of_totalMassEnvelope
    [Fintype 𝒩] [Fintype ℒ] [Nonempty ℒ] {net : PTDFNetwork ℬ 𝒩 ℒ}
    (hwell : net.IsWellPosed) {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ)
    {x : ℬ → ℝ} {X Mhat : 𝒩 → ℝ} {c : ℬ → ℝ}
    (hcons : IsProvinceConsistent net x X) (henv : IsValidTotalMassEnvelope net x Mhat) :
    |loadingScore Φ net x - loadingScore Φ net (reconstructedInjection net X c)| ≤
      hourMappingError net hwell Mhat c :=
  abs_loadingScore_sub_le_of_dist hΦ
    (dist_branchStress_le_hourMappingError_of_totalMassEnvelope hwell hcons henv)

end FlowErrorBounds

/-! ### 3. Concrete 1-Lipschitz branch-stress aggregators -/

section ConcreteAggregators

variable {ℒ : Type*} [Fintype ℒ]

/-- Maximum branch-stress aggregator `\max_{\ell \in \mathcal L} u_\ell`. -/
def maxBranchStress [Nonempty ℒ] (u : ℒ → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty u

lemma maxBranchStress_def [Nonempty ℒ] (u : ℒ → ℝ) :
    maxBranchStress u = Finset.univ.sup' Finset.univ_nonempty u := rfl

/-- Every coordinate `u ℓ` is at most `maxBranchStress u`. -/
theorem le_maxBranchStress [Nonempty ℒ] (u : ℒ → ℝ) (ℓ : ℒ) : u ℓ ≤ maxBranchStress u :=
  Finset.le_sup' u (Finset.mem_univ ℓ)

/-- Maximum branch stress is nonnegative whenever all branch stresses are nonnegative. -/
theorem maxBranchStress_nonneg [Nonempty ℒ] {u : ℒ → ℝ} (hu : ∀ ℓ, 0 ≤ u ℓ) :
    0 ≤ maxBranchStress u := by
  obtain ⟨ℓ⟩ := ‹Nonempty ℒ›; exact (hu ℓ).trans (le_maxBranchStress u ℓ)

private lemma coord_le_add_dist {u v : ℒ → ℝ} (ℓ : ℒ) : u ℓ ≤ v ℓ + dist u v := by
  have hcoord : dist (u ℓ) (v ℓ) ≤ dist u v := (dist_pi_le_iff dist_nonneg).mp le_rfl ℓ
  rw [Real.dist_eq] at hcoord; linarith [le_abs_self (u ℓ - v ℓ)]

/-- `maxBranchStress` is 1-Lipschitz with respect to the sup metric on `ℒ → ℝ`. -/
theorem lipschitzWith_one_maxBranchStress [Nonempty ℒ] :
    LipschitzWith 1 (maxBranchStress (ℒ := ℒ)) := by
  refine LipschitzWith.of_le_add fun u v ↦ ?_
  rw [maxBranchStress_def]
  exact Finset.sup'_le _ _ fun ℓ _ ↦
    (coord_le_add_dist ℓ).trans (add_le_add (le_maxBranchStress v ℓ) le_rfl)

private lemma powersetCard_univ_nonempty {m : ℕ} (hle : m ≤ Fintype.card ℒ) :
    ((Finset.univ : Finset ℒ).powersetCard m).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr
    (Finset.powersetCard_eq_empty.not.mpr (by simpa using hle.not_gt))

omit [Fintype ℒ] in
private lemma card_pos_of_mem_powersetCard {m : ℕ} (hm : 1 ≤ m) {s S : Finset ℒ}
    (hS : S ∈ s.powersetCard m) : S.Nonempty :=
  Finset.card_pos.mp ((Nat.lt_of_lt_of_le Nat.zero_lt_one hm).trans_eq
    (Finset.mem_powersetCard.mp hS).2.symm)

/-- `m`-th smallest order-statistic branch-stress aggregator
`\min_{|S| = m} \max_{\ell \in S} u_\ell` (for `1 \le m \le |\mathcal L|`), capturing empirical
quantiles such as `p95`. -/
def orderStatBranchStress (m : ℕ) (hm : 1 ≤ m) (hle : m ≤ Fintype.card ℒ) (u : ℒ → ℝ) : ℝ :=
  ((Finset.univ : Finset ℒ).powersetCard m).attach.inf'
    (Finset.attach_nonempty_iff.mpr
      (Finset.nonempty_iff_ne_empty.mpr
        (Finset.powersetCard_eq_empty.not.mpr (by simpa using hle.not_gt))))
    fun S ↦ S.1.sup'
      (Finset.card_pos.mp ((Nat.lt_of_lt_of_le Nat.zero_lt_one hm).trans_eq
        (Finset.mem_powersetCard.mp S.2).2.symm)) u

lemma orderStatBranchStress_def (m : ℕ) (hm : 1 ≤ m) (hle : m ≤ Fintype.card ℒ) (u : ℒ → ℝ) :
    orderStatBranchStress m hm hle u =
      ((Finset.univ : Finset ℒ).powersetCard m).attach.inf'
        (Finset.attach_nonempty_iff.mpr
          (Finset.nonempty_iff_ne_empty.mpr
            (Finset.powersetCard_eq_empty.not.mpr (by simpa using hle.not_gt))))
        fun S ↦ S.1.sup'
          (Finset.card_pos.mp ((Nat.lt_of_lt_of_le Nat.zero_lt_one hm).trans_eq
            (Finset.mem_powersetCard.mp S.2).2.symm)) u := rfl

/-- `orderStatBranchStress` is nonnegative whenever all branch stresses are nonnegative. -/
theorem orderStatBranchStress_nonneg {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ Fintype.card ℒ)
    {u : ℒ → ℝ} (hu : ∀ ℓ, 0 ≤ u ℓ) : 0 ≤ orderStatBranchStress m hm hle u := by
  rw [orderStatBranchStress_def]
  refine Finset.le_inf' _ _ fun S _ ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := card_pos_of_mem_powersetCard hm S.2
  exact (hu ℓ).trans (Finset.le_sup' u hℓ)

/-- `orderStatBranchStress m hm hle` is 1-Lipschitz with respect to the sup metric on `ℒ → ℝ`. -/
theorem lipschitzWith_one_orderStatBranchStress {m : ℕ} (hm : 1 ≤ m) (hle : m ≤ Fintype.card ℒ) :
    LipschitzWith 1 (orderStatBranchStress (ℒ := ℒ) m hm hle) := by
  refine LipschitzWith.of_le_add fun u v ↦ ?_
  rw [orderStatBranchStress_def, orderStatBranchStress_def]
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (powersetCard_univ_nonempty hle))
    fun S ↦ S.1.sup' (card_pos_of_mem_powersetCard hm S.2) v
  refine (Finset.inf'_le (fun T : {T : Finset ℒ // T ∈ (Finset.univ : Finset ℒ).powersetCard m} ↦
    T.1.sup' (card_pos_of_mem_powersetCard hm T.2) u) hSmem).trans ?_
  rw [hSeq]
  exact Finset.sup'_le _ _ fun ℓ hℓ ↦
    (coord_le_add_dist ℓ).trans (add_le_add (Finset.le_sup' v hℓ) le_rfl)

/-- Weighted linear branch-stress aggregator `\sum_{\ell \in \mathcal L} w_\ell u_\ell`. -/
def weightedBranchStress (w : ℒ → ℝ) (u : ℒ → ℝ) : ℝ := ∑ ℓ : ℒ, w ℓ * u ℓ

lemma weightedBranchStress_def (w u : ℒ → ℝ) :
    weightedBranchStress w u = ∑ ℓ : ℒ, w ℓ * u ℓ := rfl

/-- Weighted branch stress is nonnegative whenever weights and stresses are nonnegative. -/
theorem weightedBranchStress_nonneg {w u : ℒ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) (hu : ∀ ℓ, 0 ≤ u ℓ) :
    0 ≤ weightedBranchStress w u := by
  rw [weightedBranchStress_def]; exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hw ℓ) (hu ℓ)

/-- Any nonnegative sub-convex weighted combination (`0 \le w_\ell`, `\sum_\ell w_\ell \le 1`)
is 1-Lipschitz with respect to the sup metric on `ℒ → ℝ`. -/
theorem lipschitzWith_one_weightedBranchStress {w : ℒ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ)
    (hsum : ∑ ℓ : ℒ, w ℓ ≤ 1) : LipschitzWith 1 (weightedBranchStress w) := by
  refine LipschitzWith.of_le_add fun u v ↦ ?_
  rw [weightedBranchStress_def, weightedBranchStress_def, ← sub_le_iff_le_add',
    ← Finset.sum_sub_distrib]
  calc ∑ ℓ : ℒ, (w ℓ * u ℓ - w ℓ * v ℓ)
      = ∑ ℓ : ℒ, w ℓ * (u ℓ - v ℓ) := Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ ≤ ∑ ℓ : ℒ, w ℓ * dist u v :=
        Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (coord_le_add_dist ℓ)) (hw ℓ)
    _ = (∑ ℓ : ℒ, w ℓ) * dist u v := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * dist u v := mul_le_mul_of_nonneg_right hsum dist_nonneg
    _ = dist u v := one_mul _

end ConcreteAggregators

/-! ### 4. Structural calendar value, oracle, error budgets, and Theorem 1 -/

section Certificate

variable {ℋ 𝒬 : Type*} [Fintype ℋ]

/-- Structural loading value `V(w; G) = \sum_t G_t w_t` of canonical calendar `w` under hourly
loading score `G`. -/
def calendarStructuralValue (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (w : CanonicalCell 𝒬 → ℝ) (G : ℋ → ℝ) : ℝ := ∑ t : ℋ, G t * liftCalendar q φ w t

lemma calendarStructuralValue_def (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (w : CanonicalCell 𝒬 → ℝ) (G : ℋ → ℝ) :
    calendarStructuralValue q φ w G = ∑ t : ℋ, G t * liftCalendar q φ w t := rfl

/-- Admissible single-direction canonical binary calendar domain `\mathcal W^K_{nyd}` with annual
occupancy budget `K`. -/
def IsStructuralCalendarFeasible [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec w ∧ ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ)

lemma isStructuralCalendarFeasible_def [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) :
    IsStructuralCalendarFeasible q φ K w = (UnitCommitment.IsBinaryVec w ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ)) := rfl

@[simp, grind =]
lemma isStructuralCalendarFeasible_iff [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) :
    IsStructuralCalendarFeasible q φ K w ↔ UnitCommitment.IsBinaryVec w ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ) := Iff.rfl

/-- The identically zero canonical calendar belongs to `\mathcal W^K_{nyd}`. -/
theorem isStructuralCalendarFeasible_zero [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) : IsStructuralCalendarFeasible q φ K 0 :=
  ⟨fun _ ↦ Or.inl rfl, by simp [Nat.cast_nonneg]⟩

private lemma liftCalendar_nonneg_of_feasible [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ} {w : CanonicalCell 𝒬 → ℝ}
    (hw : IsStructuralCalendarFeasible q φ K w) (t : ℋ) : 0 ≤ liftCalendar q φ w t := by
  rw [liftCalendar_apply]
  rcases (UnitCommitment.isBinaryVec_iff w).mp hw.1 (q t, φ t) with h0 | h1 <;> simp [*]

/-- Any jointly feasible Stage-A calendar pair yields structurally feasible import and export
directional calendars under `K = annualBudget α (Fintype.card ℋ)`. -/
theorem isStructuralCalendarFeasible_of_joint [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {α : ℝ} {zImp zExp : CanonicalCell 𝒬 → ℝ}
    (hfeas : IsJointCalendarFeasible q φ α zImp zExp) :
    IsStructuralCalendarFeasible q φ (annualBudget α (Fintype.card ℋ)) zImp ∧
      IsStructuralCalendarFeasible q φ (annualBudget α (Fintype.card ℋ)) zExp := by
  have hnonneg : ∀ (z : CanonicalCell 𝒬 → ℝ), UnitCommitment.IsBinaryVec z → ∀ j, 0 ≤ z j :=
    fun z hz j ↦ by rcases (UnitCommitment.isBinaryVec_iff z).mp hz j with h0 | h1 <;> simp [*]
  refine ⟨⟨hfeas.1, le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (hnonneg zExp hfeas.2.1 j)) (Nat.cast_nonneg _)) hfeas.2.2.2⟩,
    ⟨hfeas.2.1, le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hnonneg zImp hfeas.1 j)) (Nat.cast_nonneg _)) hfeas.2.2.2⟩⟩

/-- The structural feasible calendar domain `\mathcal W^K_{nyd}` is finite. -/
theorem finite_isStructuralCalendarFeasible [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) :
    {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w}.Finite :=
  UnitCommitment.finite_isBinaryVec.subset fun _ hw ↦ hw.1

/-- Structural oracle value `V^\star_K(G) = \max_{w \in \mathcal W^K_{nyd}} V(w; G)`. -/
noncomputable def structuralOracle [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (G : ℋ → ℝ) : ℝ :=
  sSup ((fun w ↦ calendarStructuralValue q φ w G) ''
    {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w})

lemma structuralOracle_def [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (G : ℋ → ℝ) :
    structuralOracle q φ K G = sSup ((fun w ↦ calendarStructuralValue q φ w G) ''
      {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w}) := rfl

private lemma bddAbove_image_feasible [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (f : (CanonicalCell 𝒬 → ℝ) → ℝ) :
    BddAbove (f '' {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w}) :=
  ((finite_isStructuralCalendarFeasible q φ K).image f).bddAbove

private lemma nonempty_image_feasible [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (f : (CanonicalCell 𝒬 → ℝ) → ℝ) :
    (f '' {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w}).Nonempty :=
  ⟨f 0, 0, isStructuralCalendarFeasible_zero q φ K, rfl⟩

/-- Any feasible calendar achieves structural loading value at most `structuralOracle`. -/
theorem calendarStructuralValue_le_structuralOracle [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ} {w : CanonicalCell 𝒬 → ℝ}
    (hw : IsStructuralCalendarFeasible q φ K w) (G : ℋ → ℝ) :
    calendarStructuralValue q φ w G ≤ structuralOracle q φ K G := by
  rw [structuralOracle_def]; exact le_csSup (bddAbove_image_feasible q φ K _) ⟨w, hw, rfl⟩

/-- Upper bound criterion for `structuralOracle`. -/
theorem structuralOracle_le [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ} {G : ℋ → ℝ} {C : ℝ}
    (hC : ∀ w, IsStructuralCalendarFeasible q φ K w → calendarStructuralValue q φ w G ≤ C) :
    structuralOracle q φ K G ≤ C := by
  rw [structuralOracle_def]; refine csSup_le (nonempty_image_feasible q φ K _) ?_
  rintro _ ⟨w, hw, rfl⟩; exact hC w hw

/-- Structural retained-value ratio `\rho_K(w; G) = V(w; G) / V^\star_K(G)`. -/
noncomputable def structuralRetainedRatio [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) (G : ℋ → ℝ) : ℝ :=
  calendarStructuralValue q φ w G / structuralOracle q φ K G

lemma structuralRetainedRatio_def [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) (G : ℋ → ℝ) :
    structuralRetainedRatio q φ K w G =
      calendarStructuralValue q φ w G / structuralOracle q φ K G := rfl

/-- Submitted-calendar mapping error budget `E_0 = \sum_t \epsilon_t w^0_t`. -/
def submittedMappingError (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (w0 : CanonicalCell 𝒬 → ℝ) (eps : ℋ → ℝ) : ℝ := ∑ t : ℋ, eps t * liftCalendar q φ w0 t

lemma submittedMappingError_def (q : ℋ → 𝒬) (φ : ℋ → Fin 168)
    (w0 : CanonicalCell 𝒬 → ℝ) (eps : ℋ → ℝ) :
    submittedMappingError q φ w0 eps = ∑ t : ℋ, eps t * liftCalendar q φ w0 t := rfl

/-- Oracle mapping error budget `E_K = \max_{w \in \mathcal W^K_{nyd}} \sum_t \epsilon_t w_t`. -/
noncomputable def oracleMappingError [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (eps : ℋ → ℝ) : ℝ :=
  sSup ((fun w ↦ ∑ t : ℋ, eps t * liftCalendar q φ w t) ''
    {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w})

lemma oracleMappingError_def [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (eps : ℋ → ℝ) :
    oracleMappingError q φ K eps = sSup ((fun w ↦ ∑ t : ℋ, eps t * liftCalendar q φ w t) ''
      {w : CanonicalCell 𝒬 → ℝ | IsStructuralCalendarFeasible q φ K w}) := rfl

/-- `oracleMappingError` is nonnegative (the zero calendar is always feasible). -/
theorem oracleMappingError_nonneg [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (eps : ℋ → ℝ) : 0 ≤ oracleMappingError q φ K eps := by
  rw [oracleMappingError_def]
  refine le_csSup (bddAbove_image_feasible q φ K _) ⟨0, isStructuralCalendarFeasible_zero q φ K, ?_⟩
  simp [liftCalendar_apply]

/-- Submitted calendar value loss bound: `V(w^0; \widetilde G) - V(w^0; G) \le E_0` whenever
`|G_t - \widetilde G_t| \le \epsilon_t` for every physical hour `t`. -/
theorem calendarStructuralValue_sub_le_E0 [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ} {w0 : CanonicalCell 𝒬 → ℝ}
    (hw0 : IsStructuralCalendarFeasible q φ K w0) {G Gtilde eps : ℋ → ℝ}
    (heps : ∀ t, |G t - Gtilde t| ≤ eps t) :
    calendarStructuralValue q φ w0 Gtilde - calendarStructuralValue q φ w0 G ≤
      submittedMappingError q φ w0 eps := by
  rw [calendarStructuralValue_def, calendarStructuralValue_def, submittedMappingError_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hdiff : Gtilde t - G t ≤ eps t := by
    have h := heps t; rw [abs_sub_comm] at h; exact (le_abs_self _).trans h
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right hdiff (liftCalendar_nonneg_of_feasible hw0 t)

/-- Structural oracle perturbation upper bound: `V^\star_K(G) \le V^\star_K(\widetilde G) + E_K`
whenever `|G_t - \widetilde G_t| \le \epsilon_t` for every physical hour `t`. -/
theorem structuralOracle_le_add_EK [Fintype 𝒬] [DecidableEq 𝒬]
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) {G Gtilde eps : ℋ → ℝ}
    (heps : ∀ t, |G t - Gtilde t| ≤ eps t) :
    structuralOracle q φ K G ≤ structuralOracle q φ K Gtilde + oracleMappingError q φ K eps := by
  refine structuralOracle_le fun w hw ↦ ?_
  have hsum : calendarStructuralValue q φ w G ≤
      calendarStructuralValue q φ w Gtilde + ∑ t : ℋ, eps t * liftCalendar q φ w t := by
    rw [calendarStructuralValue_def, calendarStructuralValue_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hgt : G t ≤ Gtilde t + eps t := by linarith [le_abs_self (G t - Gtilde t), heps t]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hgt (liftCalendar_nonneg_of_feasible hw t)
  have hE : ∑ t : ℋ, eps t * liftCalendar q φ w t ≤ oracleMappingError q φ K eps := by
    rw [oracleMappingError_def]; exact le_csSup (bddAbove_image_feasible q φ K _) ⟨w, hw, rfl⟩
  exact hsum.trans (add_le_add (calendarStructuralValue_le_structuralOracle hw Gtilde) hE)

private theorem province_mapping_certificate_of_bound [Fintype 𝒬] [DecidableEq 𝒬]
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ} {w0 : CanonicalCell 𝒬 → ℝ}
    (hw0 : IsStructuralCalendarFeasible q φ K w0) {G Gtilde eps : ℋ → ℝ}
    (heps : ∀ t, |G t - Gtilde t| ≤ eps t) (hG : ∀ t, 0 ≤ G t)
    (hVG : 0 < structuralOracle q φ K G) (hVGtilde : 0 < structuralOracle q φ K Gtilde) :
    max ((structuralRetainedRatio q φ K w0 Gtilde * structuralOracle q φ K Gtilde -
        submittedMappingError q φ w0 eps) /
      (structuralOracle q φ K Gtilde + oracleMappingError q φ K eps)) 0 ≤
      structuralRetainedRatio q φ K w0 G := by
  have hsub := calendarStructuralValue_sub_le_E0 hw0 heps
  have horc := structuralOracle_le_add_EK q φ K heps
  have hEK := oracleMappingError_nonneg q φ K eps
  have hden : 0 < structuralOracle q φ K Gtilde + oracleMappingError q φ K eps := by linarith
  have hV0G : 0 ≤ calendarStructuralValue q φ w0 G := by
    rw [calendarStructuralValue_def]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hG t) (liftCalendar_nonneg_of_feasible hw0 t)
  have hratio_nonneg : 0 ≤ structuralRetainedRatio q φ K w0 G := by
    rw [structuralRetainedRatio_def]; exact div_nonneg hV0G hVG.le
  refine max_le ?_ hratio_nonneg
  have hcancel : structuralRetainedRatio q φ K w0 Gtilde * structuralOracle q φ K Gtilde =
      calendarStructuralValue q φ w0 Gtilde := by
    rw [structuralRetainedRatio_def, div_mul_cancel₀ _ hVGtilde.ne']
  rw [hcancel, structuralRetainedRatio_def]
  by_cases hnum : 0 ≤ calendarStructuralValue q φ w0 Gtilde - submittedMappingError q φ w0 eps
  · exact (div_le_div_of_nonneg_left hnum hVG horc).trans
      (div_le_div_of_nonneg_right (by linarith) hVG.le)
  · push Not at hnum; exact (div_nonpos_of_nonpos_of_nonneg hnum.le hden.le).trans hratio_nonneg

/-- **Aggregation-aware province-mapping certificate**:
under a well-posed PTDF network, 1-Lipschitz aggregator `Φ`, province consistency, valid
unresolved mass envelope `Mhat`, feasible submitted calendar `w0`, nonnegative structural score
`G`, and positive oracle values, the true retained-value ratio satisfies
`\eqref{eq:province_mapping_bound}`. (Generalizes the source by omitting redundant
`0 \le \widetilde G`.) -/
theorem province_mapping_certificate
    {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    [Fintype 𝒬] [DecidableEq 𝒬]
    {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed) {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ)
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ)
    {x : ℋ → ℬ → ℝ} {X Mhat : ℋ → 𝒩 → ℝ} {c : ℋ → ℬ → ℝ}
    (hcons : ∀ t, IsProvinceConsistent net (x t) (X t))
    (henv : ∀ t, IsValidUnresolvedEnvelope net (x t) (X t) (Mhat t))
    {w0 : CanonicalCell 𝒬 → ℝ} (hw0 : IsStructuralCalendarFeasible q φ K w0)
    (hG : ∀ t, 0 ≤ loadingScore Φ net (x t))
    (hVG : 0 < structuralOracle q φ K (fun t ↦ loadingScore Φ net (x t)))
    (hVGtilde : 0 < structuralOracle q φ K
      (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t)))) :
    max ((structuralRetainedRatio q φ K w0
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) *
          structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) -
        submittedMappingError q φ w0 (fun t ↦ hourMappingError net hwell (Mhat t) (c t))) /
        (structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) +
          oracleMappingError q φ K (fun t ↦ hourMappingError net hwell (Mhat t) (c t)))) 0 ≤
      structuralRetainedRatio q φ K w0 (fun t ↦ loadingScore Φ net (x t)) :=
  province_mapping_certificate_of_bound hw0
    (fun t ↦ abs_loadingScore_sub_le_of_unresolvedEnvelope hwell hΦ (hcons t) (henv t))
    hG hVG hVGtilde

/-- Variant of `province_mapping_certificate` using a valid total within-province mass envelope. -/
theorem province_mapping_certificate_of_totalMass
    {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    [Fintype 𝒬] [DecidableEq 𝒬]
    {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed) {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ)
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ)
    {x : ℋ → ℬ → ℝ} {X Mhat : ℋ → 𝒩 → ℝ} {c : ℋ → ℬ → ℝ}
    (hcons : ∀ t, IsProvinceConsistent net (x t) (X t))
    (henv : ∀ t, IsValidTotalMassEnvelope net (x t) (Mhat t))
    {w0 : CanonicalCell 𝒬 → ℝ} (hw0 : IsStructuralCalendarFeasible q φ K w0)
    (hG : ∀ t, 0 ≤ loadingScore Φ net (x t))
    (hVG : 0 < structuralOracle q φ K (fun t ↦ loadingScore Φ net (x t)))
    (hVGtilde : 0 < structuralOracle q φ K
      (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t)))) :
    max ((structuralRetainedRatio q φ K w0
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) *
          structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) -
        submittedMappingError q φ w0 (fun t ↦ hourMappingError net hwell (Mhat t) (c t))) /
        (structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) +
          oracleMappingError q φ K (fun t ↦ hourMappingError net hwell (Mhat t) (c t)))) 0 ≤
      structuralRetainedRatio q φ K w0 (fun t ↦ loadingScore Φ net (x t)) :=
  province_mapping_certificate_of_bound hw0
    (fun t ↦ abs_loadingScore_sub_le_of_totalMassEnvelope hwell hΦ (hcons t) (henv t))
    hG hVG hVGtilde

/-- Aggregation-robustness conclusion at threshold `\rho_{\mathrm{PTDF}}`: whenever the certificate
right-hand side in `province_mapping_certificate` is at least `ρPTDF`, the true structural
retained-value ratio satisfies `ρPTDF ≤ \rho_K(w^0; G)`. -/
theorem aggregation_robust_of_certificate
    {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype 𝒩] [Fintype ℒ] [DecidableEq 𝒩] [Nonempty ℒ]
    [Fintype 𝒬] [DecidableEq 𝒬]
    {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed) {Φ : (ℒ → ℝ) → ℝ} (hΦ : LipschitzWith 1 Φ)
    (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ)
    {x : ℋ → ℬ → ℝ} {X Mhat : ℋ → 𝒩 → ℝ} {c : ℋ → ℬ → ℝ}
    (hcons : ∀ t, IsProvinceConsistent net (x t) (X t))
    (henv : ∀ t, IsValidUnresolvedEnvelope net (x t) (X t) (Mhat t))
    {w0 : CanonicalCell 𝒬 → ℝ} (hw0 : IsStructuralCalendarFeasible q φ K w0)
    (hG : ∀ t, 0 ≤ loadingScore Φ net (x t))
    (hVG : 0 < structuralOracle q φ K (fun t ↦ loadingScore Φ net (x t)))
    (hVGtilde : 0 < structuralOracle q φ K
      (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))))
    {ρPTDF : ℝ}
    (hcert : ρPTDF ≤ max ((structuralRetainedRatio q φ K w0
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) *
          structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) -
        submittedMappingError q φ w0 (fun t ↦ hourMappingError net hwell (Mhat t) (c t))) /
        (structuralOracle q φ K
            (fun t ↦ loadingScore Φ net (reconstructedInjection net (X t) (c t))) +
          oracleMappingError q φ K (fun t ↦ hourMappingError net hwell (Mhat t) (c t)))) 0) :
    ρPTDF ≤ structuralRetainedRatio q φ K w0 (fun t ↦ loadingScore Φ net (x t)) :=
  hcert.trans (province_mapping_certificate hwell hΦ q φ K hcons henv hw0 hG hVG hVGtilde)

end Certificate

/-! ### 5. Slack-bus invariance and conditional `2 |X_{nt}|` envelope properties -/

section SlackAndEnvelope

/-- Slack-bus invariance on balanced injections: when `net₁` and `net₂` come from the same
susceptance network at two nonsingular slack buses `s₁` and `s₂`, and both `x t` and
`reconstructedInjection` are balanced (`\sum_b \cdot = 0`), then `branchStress`, `loadingScore`,
and `structuralRetainedRatio` are identical under `s₁` and `s₂`. -/
theorem province_mapping_certificate_slack_invariant
    {ℬ 𝒩 ℒ ℋ 𝒬 : Type*} [Fintype ℬ] [Fintype ℒ] [DecidableEq ℬ] [DecidableEq ℒ]
    [Fintype 𝒩] [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬]
    (fromNode toNode : ℒ → ℬ) (b : ℒ → ℝ) (s₁ s₂ : ℬ)
    (prov : ℬ → 𝒩) (rating : ℒ → ℝ) (weights : Matrix ℬ 𝒩 ℝ)
    (hdet₁ : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) s₁).det)
    (hdet₂ : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) s₂).det)
    (Φ : (ℒ → ℝ) → ℝ) (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (K : ℕ) (w0 : CanonicalCell 𝒬 → ℝ)
    {x : ℋ → ℬ → ℝ} {X : ℋ → 𝒩 → ℝ} {c : ℋ → ℬ → ℝ} (hbal_x : ∀ t, ∑ v : ℬ, x t v = 0)
    (hbal_recon : ∀ t, ∑ v : ℬ, reconstructedInjection
      (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₁ prov rating weights)
      (X t) (c t) v = 0) :
    let net₁ := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₁ prov rating weights
    let net₂ := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₂ prov rating weights
    (∀ t, branchStress net₁ (x t) = branchStress net₂ (x t)) ∧
      (∀ t, branchStress net₁ (reconstructedInjection net₁ (X t) (c t)) =
        branchStress net₂ (reconstructedInjection net₂ (X t) (c t))) ∧
      (∀ t, loadingScore Φ net₁ (x t) = loadingScore Φ net₂ (x t)) ∧
      (∀ t, loadingScore Φ net₁ (reconstructedInjection net₁ (X t) (c t)) =
        loadingScore Φ net₂ (reconstructedInjection net₂ (X t) (c t))) ∧
      structuralRetainedRatio q φ K w0 (fun t ↦ loadingScore Φ net₁ (x t)) =
        structuralRetainedRatio q φ K w0 (fun t ↦ loadingScore Φ net₂ (x t)) ∧
      structuralRetainedRatio q φ K w0
          (fun t ↦ loadingScore Φ net₁ (reconstructedInjection net₁ (X t) (c t))) =
        structuralRetainedRatio q φ K w0
          (fun t ↦ loadingScore Φ net₂ (reconstructedInjection net₂ (X t) (c t))) := by
  intro net₁ net₂
  have hbs_x : ∀ t, branchStress net₁ (x t) = branchStress net₂ (x t) := fun t ↦ by
    ext ℓ
    have hflow := congrFun
      (ElectricalNetwork.slackReducedPTDF_mulVec_eq_of_sum_eq_zero hdet₁ hdet₂ (hbal_x t)) ℓ
    simp only [branchStress_apply, net₁, net₂, PTDFNetwork.ofSusceptanceNetwork_ptdf,
      PTDFNetwork.ofSusceptanceNetwork_rating, hflow]
  have hrecon_eq : ∀ t,
      reconstructedInjection net₁ (X t) (c t) = reconstructedInjection net₂ (X t) (c t) :=
    fun t ↦ by simp only [reconstructedInjection_def, net₁, net₂,
      PTDFNetwork.ofSusceptanceNetwork_weights]
  have hbs_r : ∀ t, branchStress net₁ (reconstructedInjection net₁ (X t) (c t)) =
      branchStress net₂ (reconstructedInjection net₂ (X t) (c t)) := fun t ↦ by
    ext ℓ
    have hflow := congrFun
      (ElectricalNetwork.slackReducedPTDF_mulVec_eq_of_sum_eq_zero hdet₁ hdet₂ (hbal_recon t)) ℓ
    rw [branchStress_apply, branchStress_apply, ← hrecon_eq t]
    simp only [net₁, net₂, PTDFNetwork.ofSusceptanceNetwork_ptdf,
      PTDFNetwork.ofSusceptanceNetwork_rating, hflow]
  have hG : (fun t ↦ loadingScore Φ net₁ (x t)) = fun t ↦ loadingScore Φ net₂ (x t) :=
    funext fun t ↦ by simp only [loadingScore_def, hbs_x t]
  have hGt : (fun t ↦ loadingScore Φ net₁ (reconstructedInjection net₁ (X t) (c t))) =
      fun t ↦ loadingScore Φ net₂ (reconstructedInjection net₂ (X t) (c t)) :=
    funext fun t ↦ by simp only [loadingScore_def, hbs_r t]
  exact ⟨hbs_x, hbs_r, fun t ↦ congrFun hG t, fun t ↦ congrFun hGt t,
    by rw [hG], by rw [hGt]⟩

private lemma ptdf_sub_avg_ofSusceptance {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype ℒ]
    [DecidableEq ℬ] [DecidableEq ℒ] [DecidableEq 𝒩]
    (fromNode toNode : ℒ → ℬ) (b : ℒ → ℝ) (k : ℬ)
    (prov : ℬ → 𝒩) (rating : ℒ → ℝ) (weights : Matrix ℬ 𝒩 ℝ)
    (hwell :
      (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b k prov rating weights).IsWellPosed)
    (ℓ : ℒ) (n : 𝒩) (b₀ : ℬ) :
    (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b k prov rating weights).ptdf ℓ b₀ -
      avgProvincePTDF
        (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b k prov rating weights) ℓ n =
      ∑ v : ℬ, (if prov v = n then weights v n else 0) *
        (ElectricalNetwork.slackReducedPTDF fromNode toNode b k ℓ b₀ -
          ElectricalNetwork.slackReducedPTDF fromNode toNode b k ℓ v) := by
  set netk := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b k prov rating weights
  have hsumk : ∑ v : ℬ, (if prov v = n then weights v n else 0) = 1 := by
    have h1 := sum_provinceBuses_weights_eq_one hwell n
    rw [PTDFNetwork.provinceBuses_def, Finset.sum_filter] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : prov v = n <;> simp [hv, netk, PTDFNetwork.ofSusceptanceNetwork_prov,
      PTDFNetwork.ofSusceptanceNetwork_weights]
  have havg : avgProvincePTDF netk ℓ n =
      ∑ v : ℬ, (if prov v = n then weights v n else 0) *
        ElectricalNetwork.slackReducedPTDF fromNode toNode b k ℓ v := by
    rw [avgProvincePTDF_def, PTDFNetwork.provinceBuses_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : prov v = n <;> simp [hv, netk, PTDFNetwork.ofSusceptanceNetwork_prov,
      PTDFNetwork.ofSusceptanceNetwork_weights, PTDFNetwork.ofSusceptanceNetwork_ptdf]
  rw [PTDFNetwork.ofSusceptanceNetwork_ptdf, havg]
  have hmul : ElectricalNetwork.slackReducedPTDF fromNode toNode b k ℓ b₀ =
      (∑ v : ℬ, if prov v = n then weights v n else 0) *
        ElectricalNetwork.slackReducedPTDF fromNode toNode b k ℓ b₀ := by rw [hsumk, one_mul]
  nth_rw 1 [hmul]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Within-province PTDF dispersion `\delta_{\ell n}` is invariant under changing the nonsingular
slack bus of a well-posed susceptance network. -/
theorem ptdfDispersion_ofSusceptanceNetwork_eq
    {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [Fintype ℒ] [DecidableEq ℬ] [DecidableEq ℒ] [DecidableEq 𝒩]
    (fromNode toNode : ℒ → ℬ) (b : ℒ → ℝ) (s₁ s₂ : ℬ)
    (prov : ℬ → 𝒩) (rating : ℒ → ℝ) (weights : Matrix ℬ 𝒩 ℝ)
    (hwell₁ :
      (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₁ prov rating weights).IsWellPosed)
    (hwell₂ :
      (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₂ prov rating weights).IsWellPosed)
    (hdet₁ : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) s₁).det)
    (hdet₂ : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) s₂).det)
    (ℓ : ℒ) (n : 𝒩) :
    ptdfDispersion (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₁ prov rating weights)
        hwell₁ ℓ n =
      ptdfDispersion (PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₂ prov rating weights)
        hwell₂ ℓ n := by
  set net₁ := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₁ prov rating weights
  set net₂ := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b s₂ prov rating weights
  have hmem : ∀ b₀, b₀ ∈ net₁.provinceBuses n ↔ b₀ ∈ net₂.provinceBuses n := fun b₀ ↦ by
    simp only [PTDFNetwork.mem_provinceBuses_iff, net₁, net₂, PTDFNetwork.ofSusceptanceNetwork_prov]
  have hdiff : ∀ b₀, net₁.ptdf ℓ b₀ - avgProvincePTDF net₁ ℓ n =
      net₂.ptdf ℓ b₀ - avgProvincePTDF net₂ ℓ n := fun b₀ ↦ by
    rw [ptdf_sub_avg_ofSusceptance fromNode toNode b s₁ prov rating weights hwell₁ ℓ n b₀,
      ptdf_sub_avg_ofSusceptance fromNode toNode b s₂ prov rating weights hwell₂ ℓ n b₀]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : b₀ = v
    · subst hv; simp
    · rw [ElectricalNetwork.slackReducedPTDF_bilateral_eq hdet₁ hdet₂ hv ℓ]
  rw [ptdfDispersion_def, ptdfDispersion_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b₀ hb₀ ↦ ?_
    rw [hdiff b₀]; exact Finset.le_sup' (fun b ↦ |net₂.ptdf ℓ b - avgProvincePTDF net₂ ℓ n|)
      ((hmem b₀).mp hb₀)
  · refine Finset.sup'_le _ _ fun b₀ hb₀ ↦ ?_
    rw [← hdiff b₀]; exact Finset.le_sup' (fun b ↦ |net₁.ptdf ℓ b - avgProvincePTDF net₁ ℓ n|)
      ((hmem b₀).mpr hb₀)

/-- Conditional validity of the implemented `2 |X_{nt}|` envelope: when all bus injections inside
each province share the same sign (no offsetting within-province injections),
`IsValidUnresolvedEnvelope` holds automatically for `Mhat n = 2 * |X n|`. -/
theorem isValidUnresolvedEnvelope_two_abs_of_sameSign
    {ℬ 𝒩 ℒ : Type*} [Fintype ℬ] [DecidableEq 𝒩]
    {net : PTDFNetwork ℬ 𝒩 ℒ} (hwell : net.IsWellPosed) {x : ℬ → ℝ} {X : 𝒩 → ℝ}
    (hcons : IsProvinceConsistent net x X)
    (hsame : ∀ n, (∀ b ∈ net.provinceBuses n, 0 ≤ x b) ∨
      (∀ b ∈ net.provinceBuses n, x b ≤ 0)) :
    IsValidUnresolvedEnvelope net x X (fun n ↦ 2 * |X n|) := by
  intro n
  have hsum_abs : ∑ b ∈ net.provinceBuses n, |x b| = |X n| := by
    have hX := (isProvinceConsistent_iff net x X).mp hcons n
    rcases hsame n with hpos | hneg
    · rw [Finset.sum_congr rfl fun b hb ↦ abs_of_nonneg (hpos b hb), hX,
        abs_of_nonneg (hX ▸ Finset.sum_nonneg hpos)]
    · rw [Finset.sum_congr rfl fun b hb ↦ abs_of_nonpos (hneg b hb),
        Finset.sum_neg_distrib, hX, abs_of_nonpos (hX ▸ Finset.sum_nonpos hneg)]
  have hwp := (PTDFNetwork.isWellPosed_iff net).mp hwell
  calc ∑ b ∈ net.provinceBuses n, |x b - net.weights b n * X n|
      ≤ ∑ b ∈ net.provinceBuses n, (|x b| + |net.weights b n * X n|) :=
        Finset.sum_le_sum fun b _ ↦ abs_sub _ _
    _ = (∑ b ∈ net.provinceBuses n, |x b|) +
          (∑ b ∈ net.provinceBuses n, net.weights b n) * |X n| := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (hwp.2.2.1 b n)]
    _ = 2 * |X n| := by rw [hsum_abs, sum_provinceBuses_weights_eq_one hwell n]; ring

/-- Counterexample witness showing `2 |X_{nt}|` fails to envelope unresolved mass when
offsetting within-province injections exist (`x = ![10, -9]`, `X = 1`, resolved mass `19 > 2`). -/
theorem not_isValidUnresolvedEnvelope_two_abs_offsetting_witness :
    let net : PTDFNetwork (Fin 2) (Fin 1) (Fin 1) :=
      { prov := fun _ ↦ 0
        ptdf := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
        rating := fun _ ↦ 1
        weights := Matrix.of fun _ _ ↦ (1 / 2 : ℝ) }
    let x : Fin 2 → ℝ := ![10, -9]
    let X : Fin 1 → ℝ := fun _ ↦ 1
    net.IsWellPosed ∧ IsProvinceConsistent net x X ∧
      ¬ IsValidUnresolvedEnvelope net x X (fun n ↦ 2 * |X n|) := by
  intro net x X
  refine ⟨?_, ?_, ?_⟩
  · rw [PTDFNetwork.isWellPosed_iff]
    refine ⟨fun _ ↦ zero_lt_one, fun _ n hne ↦ by fin_cases n; simp [net] at hne,
      fun _ _ ↦ by simp [net], fun _ ↦ by simp [net]⟩
  · intro n; fin_cases n
    rw [PTDFNetwork.provinceBuses_def, Finset.sum_filter, Fin.sum_univ_two]
    simp [net, x, X]; norm_num
  · intro h
    have h0 := h 0
    have huniv : (Finset.univ : Finset (Fin 2)).filter (fun b : Fin 2 ↦ net.prov b = 0) =
        Finset.univ := by ext b; simp [net]
    rw [PTDFNetwork.provinceBuses_def, huniv, Fin.sum_univ_two] at h0
    simp [net, x, X] at h0; norm_num at h0

/-- Intended-domain positive non-vacuity witness for `province_mapping_certificate` on a
three-bus, two-province, three-branch triangle network with `maxBranchStress`. -/
theorem province_mapping_certificate_nonvacuous_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let b : Fin 3 → ℝ := fun _ ↦ 1
    let prov : Fin 3 → Fin 2 := ![0, 0, 1]
    let rating : Fin 3 → ℝ := fun _ ↦ 1
    let weights : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun v n ↦
      if n = 0 then (if v = 2 then 0 else (1 / 2 : ℝ)) else (if v = 2 then 1 else 0)
    let net := PTDFNetwork.ofSusceptanceNetwork fromNode toNode b 0 prov rating weights
    let x : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![0, 3, 0]
    let X : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![3, 0]
    let Mhat : Fin 1 → Fin 2 → ℝ := fun t n ↦ 2 * |X t n|
    let c : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 0
    let q : Fin 1 → Fin 1 := fun _ ↦ 0
    let φ : Fin 1 → Fin 168 := fun _ ↦ 0
    let w0 : CanonicalCell (Fin 1) → ℝ := fun j ↦ if j = (0, 0) then 1 else 0
    net.IsWellPosed ∧ LipschitzWith 1 (maxBranchStress (ℒ := Fin 3)) ∧
      (∀ t, IsProvinceConsistent net (x t) (X t)) ∧
      (∀ t, IsValidUnresolvedEnvelope net (x t) (X t) (Mhat t)) ∧
      IsStructuralCalendarFeasible q φ 1 w0 ∧
      (∀ t, 0 ≤ loadingScore (maxBranchStress (ℒ := Fin 3)) net (x t)) ∧
      0 < structuralOracle q φ 1
        (fun t ↦ loadingScore (maxBranchStress (ℒ := Fin 3)) net (x t)) ∧
      0 < structuralOracle q φ 1
        (fun t ↦ loadingScore (maxBranchStress (ℒ := Fin 3)) net
          (reconstructedInjection net (X t) (c t))) := by
  intro fromNode toNode b prov rating weights net x X Mhat c q φ w0
  have hwell : net.IsWellPosed := by
    rw [PTDFNetwork.isWellPosed_iff]
    refine ⟨fun _ ↦ zero_lt_one, fun v n hne ↦ ?_, fun v n ↦ ?_, fun n ↦ ?_⟩
    · fin_cases v <;> fin_cases n <;> simp_all [net, prov, weights]
    · fin_cases v <;> fin_cases n <;> simp [net, weights]
    · fin_cases n
      · simp [net, weights, Fin.sum_univ_three]; norm_num
      · simp [net, weights]
  have hcons : ∀ t, IsProvinceConsistent net (x t) (X t) := fun t n ↦ by
    rw [PTDFNetwork.provinceBuses_def, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases n <;> simp [net, prov, x, X]
  have henv : ∀ t, IsValidUnresolvedEnvelope net (x t) (X t) (Mhat t) :=
    fun t ↦ isValidUnresolvedEnvelope_two_abs_of_sameSign hwell (hcons t) fun n ↦ by
      left; intro v _; fin_cases v <;> simp [x]
  have hw0 : IsStructuralCalendarFeasible q φ 1 w0 := by
    refine ⟨fun j ↦ by by_cases hj : j = (0, 0) <;> simp [w0, hj], ?_⟩
    have hsum : ∑ j : CanonicalCell (Fin 1), (cellOccupancy q φ j : ℝ) * w0 j =
        (cellOccupancy q φ (0, 0) : ℝ) := by
      rw [Finset.sum_eq_single (0, 0) (fun j _ hj ↦ by simp [w0, hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [w0]
    rw [hsum, cellOccupancy_def]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hG : ∀ t, 0 ≤ loadingScore (maxBranchStress (ℒ := Fin 3)) net (x t) :=
    fun t ↦ maxBranchStress_nonneg fun ℓ ↦ branchStress_nonneg hwell _ ℓ
  have hpos_of : ∀ (y : Fin 3 → ℝ), 0 < |(net.ptdf *ᵥ y) 0| →
      0 < structuralOracle q φ 1 (fun _ ↦ loadingScore (maxBranchStress (ℒ := Fin 3)) net y) :=
    fun y hflow ↦ by
      have hst : 0 < branchStress net y 0 := by
        rw [branchStress_apply]; exact div_pos hflow zero_lt_one
      have hbs : 0 < loadingScore (maxBranchStress (ℒ := Fin 3)) net y := by
        rw [loadingScore_def]; exact hst.trans_le (le_maxBranchStress _ 0)
      have hval : calendarStructuralValue q φ w0
          (fun _ ↦ loadingScore (maxBranchStress (ℒ := Fin 3)) net y) =
          loadingScore (maxBranchStress (ℒ := Fin 3)) net y := by
        simp only [calendarStructuralValue_def, liftCalendar_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, q, φ, w0, ite_true, mul_one]
      exact (hval ▸ hbs).trans_le (calendarStructuralValue_le_structuralOracle hw0 _)
  have hptdf00 : net.ptdf 0 0 = 0 := by
    rw [PTDFNetwork.ofSusceptanceNetwork_ptdf]
    exact ElectricalNetwork.slackReducedPTDF_col_slack ..
  have hptdf01 : net.ptdf 0 1 = -(2 / 3 : ℝ) := by
    rw [PTDFNetwork.ofSusceptanceNetwork_ptdf]
    exact ElectricalNetwork.triangle_slackReducedPTDF_witness.2.1
  have hflow_x : 0 < |(net.ptdf *ᵥ x 0) 0| := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hptdf00, hptdf01]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, zero_add, x]
    norm_num
  have hflow_recon : 0 < |(net.ptdf *ᵥ reconstructedInjection net (X 0) (c 0)) 0| := by
    have hr1 : reconstructedInjection net (X 0) (c 0) 1 = 3 / 2 := by
      simp only [reconstructedInjection_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, net, weights, X, c]
      norm_num
    have hr2 : reconstructedInjection net (X 0) (c 0) 2 = 0 := by
      simp only [reconstructedInjection_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, net, weights, X, c]
      norm_num
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hptdf00, hptdf01, hr1, hr2]
    norm_num
  exact ⟨hwell, lipschitzWith_one_maxBranchStress, hcons, henv, hw0, hG,
    hpos_of (x 0) hflow_x, hpos_of (reconstructedInjection net (X 0) (c 0)) hflow_recon⟩

end SlackAndEnvelope

end Papers.arxiv_2610_15510
