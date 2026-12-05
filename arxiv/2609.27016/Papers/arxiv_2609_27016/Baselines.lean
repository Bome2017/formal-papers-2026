module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheyl Khalilpourazari, Hossein Hashemi
   Doulabi, "Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability
   Distributions", arXiv:2609.27016, https://arxiv.org/abs/2609.27016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27016.EnhancedModel
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter Hierarchies, Enhanced Equivalence, and Bailey Baselines

Formalizes the SA0–SA4 unpunctuality and NS0–NS4 no-show parameter averaging hierarchies
(Sections 4.1.2–4.1.3), show-up rate scaling (Section 4.2.7), enhanced optimal-value
equivalence, Bailey and Modified Bailey baseline dominance (Section 4.2.2), and an explicit
joint non-vacuity witness satisfying all standing hypotheses of `enhanced_model_validity`.

## Main declarations

- **SA0–SA4 and NS0–NS4 parameter hierarchies**: `avgTraffic`, `avgPatientMean`, `sa4Mean`,
  `sa3Mean`, `sa2Mean`, `sa1Mean`, `sa3Mean_sa4Mean`, `sa2Mean_sa4Mean`, `sa1Mean_sa4Mean`,
  `ns4Prob`, `ns3Prob`, `ns2Prob`, `ns1Prob`, `ns3Prob_ns4Prob`, `ns2Prob_ns4Prob`,
  `ns1Prob_ns4Prob`, `scaledNoShowProb`, `scaledNoShowProb_mem_Icc`, `scaledNoShowProb_antitone`.
- **Enhanced optimization equivalence**: `isGLB_enhObjective_iff`,
  `sInf_enhObjective_eq_sInf_enhExpectedTotalCost`, `finite_isHorizonFeasibleEnhanced`,
  `exists_optimal_enhanced_solution`.
- **Bailey and Modified Bailey baselines**: `baileySchedule`, `modifiedBaileySchedule`,
  `modifiedBaileySchedule_same`, `enhObjective_optimal_le_expectedTotalCost`,
  `enhObjective_optimal_le_bailey`, `enhObjective_optimal_le_modifiedBailey`.
- **Joint non-vacuity witness**: `enhWitnessMeas`, `enhWitnessAttend`, `enhWitnessInform`,
  `enhWitnessArr`, `enhWitnessDur`, `enhWitnessSched`, and
  `enhanced_model_joint_nonvacuity`.

## Source correspondence

Corresponds to Sections 3.2–3.3 (`POMS_Template_V1.tex`, lines 328–375), Sections 4.1.2–4.1.3
(`lines 509–560`, Equations (16)–(18), `\label{eq.17}`–`\label{eq.19}`), Section 4.2.2
(`lines 640–655`), and Section 4.2.7 (`lines 955–960`) of `arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory

/-! ### Enhanced Optimization Equivalence and Optimal Attainment -/

section EnhancedEquivalence

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {θ L αp αd αo : ℝ} {M : ℕ} {tMin : Fin n → ℕ} {π : Fin n → ℕ → ℝ} {πInfo : ℝ}
  {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}

/-- Greatest-lower-bound equivalence between the enhanced state-variable model and expected
total scheduling cost over horizon-feasible schedules. -/
theorem isGLB_enhObjective_iff [NeZero n] (hθ : 0 < θ) (hL : 0 ≤ L)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : ∀ x : Fin n → ℕ, (∀ p, x p ∈ apptSlots M tMin p) →
      iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) (v : ℝ) :
    IsGLB ((fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        enhObjective θ L αp αd αo M tMin μ π noShow inform a d q.2) ''
        {q | IsFeasibleEnhanced θ M tMin μ π πInfo a d q.1 q.2}) v ↔
      IsGLB ((fun x : Fin n → ℕ ↦ enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x) ''
        {x | IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x}) v := by
  rw [enhObjective_image_eq_enhExpectedTotalCost_image hθ hL hns hinf ha hd hpi hpiInfo h_indep_inf
    h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns]

/-- Optimal value equality between the enhanced state-variable model and minimizing
`enhExpectedTotalCost` over horizon-feasible schedules. -/
theorem sInf_enhObjective_eq_sInf_enhExpectedTotalCost [NeZero n] (hθ : 0 < θ) (hL : 0 ≤ L)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : ∀ x : Fin n → ℕ, (∀ p, x p ∈ apptSlots M tMin p) →
      iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    sInf ((fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        enhObjective θ L αp αd αo M tMin μ π noShow inform a d q.2) ''
        {q | IsFeasibleEnhanced θ M tMin μ π πInfo a d q.1 q.2}) =
      sInf ((fun x : Fin n → ℕ ↦ enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x) ''
        {x | IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x}) :=
  congrArg sInf (enhObjective_image_eq_enhExpectedTotalCost_image hθ hL hns hinf ha hd hpi hpiInfo
    h_indep_inf h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns)

/-- The set of horizon-feasible schedules under enhanced dynamics is finite. -/
theorem finite_isHorizonFeasibleEnhanced (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) :
    {x : Fin n → ℕ | IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x}.Finite :=
  (Set.Finite.pi fun p ↦ (apptSlots M tMin p).finite_toSet).subset fun _ hx p _ ↦
    ((isHorizonFeasibleEnhanced_def ..).mp hx).1 p

/-- Whenever a horizon-feasible schedule exists, the enhanced model and expected-cost minimization
attain their common global minimum at a matching optimal solution. -/
theorem exists_optimal_enhanced_solution [NeZero n] (hθ : 0 < θ) (hL : 0 ≤ L)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : ∀ x : Fin n → ℕ, (∀ p, x p ∈ apptSlots M tMin p) →
      iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0)
    (h_nonempty : ∃ x, IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x) :
    ∃ x₀ : Fin n → ℕ,
      IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x₀ ∧
      IsFeasibleEnhanced θ M tMin μ π πInfo a d (scheduleToW x₀)
        (enhScheduleToZ θ x₀ noShow inform a d μ) ∧
      (∀ x, IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x →
        enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x₀ ≤
          enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x) ∧
      (∀ w z, IsFeasibleEnhanced θ M tMin μ π πInfo a d w z →
        enhObjective θ L αp αd αo M tMin μ π noShow inform a d
            (enhScheduleToZ θ x₀ noShow inform a d μ) ≤
          enhObjective θ L αp αd αo M tMin μ π noShow inform a d z) ∧
      enhObjective θ L αp αd αo M tMin μ π noShow inform a d
          (enhScheduleToZ θ x₀ noShow inform a d μ) =
        enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x₀ := by
  have hfin := finite_isHorizonFeasibleEnhanced θ M tMin μ noShow inform a d
  have hne : hfin.toFinset.Nonempty := by
    rcases h_nonempty with ⟨x, hx⟩; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  rcases hfin.toFinset.exists_min_image (enhExpectedTotalCost θ L αp αd αo μ noShow inform a d)
    hne with ⟨x₀, hx₀_mem, hmin⟩
  have hx₀ := hfin.mem_toFinset.mp hx₀_mem
  have hx₀_slot : ∀ p : Fin n, x₀ p ∈ apptSlots M tMin p :=
    ((isHorizonFeasibleEnhanced_def ..).mp hx₀).1
  have hfeas₀ := isFeasibleEnhanced_scheduleToWZ hθ hx₀ hns hinf ha hd hpi hpiInfo h_indep_inf
    h_indep_ad (h_indep_seq x₀ hx₀_slot) h_a_grid h_d_grid h_tMin_ns
  have heq₀ := enhObjective_enhScheduleToZ_eq (αp := αp) (αd := αd) (αo := αo) hθ hL hx₀ hns hinf
    ha hd hpi (h_indep_seq x₀ hx₀_slot) h_a_grid h_d_grid h_tMin_ns
  refine ⟨x₀, hx₀, hfeas₀, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx), fun w z hfeas ↦ ?_,
    heq₀⟩
  obtain ⟨x, ⟨hx, _, _, hobj⟩, _⟩ := enhanced_model_validity hθ hL hfeas hns hinf ha hd hpi
    hpiInfo h_indep_inf h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns
  rw [heq₀, hobj]
  exact hmin x (hfin.mem_toFinset.mpr hx)

end EnhancedEquivalence

/-! ### SA0–SA4, NS0–NS4 Averaging Hierarchy and Show-Up Scaling (Sections 4.1.2–4.1.3, 4.2.7) -/

section ParameterHierarchy

variable {n : ℕ}

/-- Average traffic index `ᾱ = (∑_{t ∈ T} α_t) / |T|` across all time slots in `T`. -/
noncomputable def avgTraffic (M : ℕ) (α : ℕ → ℝ) : ℝ := (∑ t ∈ timeGrid M, α t) / (M + 1 : ℝ)
lemma avgTraffic_def (M : ℕ) (α : ℕ → ℝ) :
    avgTraffic M α = (∑ t ∈ timeGrid M, α t) / (M + 1 : ℝ) := by rfl

/-- Average baseline patient unpunctuality `μ̄' = (∑_{i ∈ I} μ'_i) / |I|` across patients. -/
noncomputable def avgPatientMean (μBase : Fin n → ℝ) : ℝ := (∑ i : Fin n, μBase i) / (n : ℝ)
lemma avgPatientMean_def (μBase : Fin n → ℝ) :
    avgPatientMean μBase = (∑ i : Fin n, μBase i) / (n : ℝ) := by rfl

/-- Level SA4 patient-and-time-dependent mean unpunctuality adjusted by the traffic ratio
`α_t / ᾱ` with sensitivity `β`. -/
noncomputable def sa4Mean (M : ℕ) (μBase : Fin n → ℝ) (β : ℝ) (α : ℕ → ℝ) (i : Fin n) (t : ℕ) :
    ℝ :=
  μBase i + β * (avgPatientMean μBase * (α t / avgTraffic M α) - avgPatientMean μBase)
lemma sa4Mean_def (M : ℕ) (μBase : Fin n → ℝ) (β : ℝ) (α : ℕ → ℝ) (i : Fin n) (t : ℕ) :
    sa4Mean M μBase β α i t =
      μBase i + β * (avgPatientMean μBase * (α t / avgTraffic M α) - avgPatientMean μBase) := by
  rfl

/-- Level SA3 patient-dependent unpunctuality mean obtained by averaging over `T`. -/
noncomputable def sa3Mean (M : ℕ) (μMat : Fin n → ℕ → ℝ) (i : Fin n) : ℝ :=
  (∑ t ∈ timeGrid M, μMat i t) / (M + 1 : ℝ)
lemma sa3Mean_def (M : ℕ) (μMat : Fin n → ℕ → ℝ) (i : Fin n) :
    sa3Mean M μMat i = (∑ t ∈ timeGrid M, μMat i t) / (M + 1 : ℝ) := by rfl

/-- Level SA2 time-dependent unpunctuality mean obtained by averaging over patients `I`. -/
noncomputable def sa2Mean (μMat : Fin n → ℕ → ℝ) (t : ℕ) : ℝ := (∑ i : Fin n, μMat i t) / (n : ℝ)
lemma sa2Mean_def (μMat : Fin n → ℕ → ℝ) (t : ℕ) :
    sa2Mean μMat t = (∑ i : Fin n, μMat i t) / (n : ℝ) := by rfl

/-- Level SA1 uniform unpunctuality mean obtained by averaging over both `I` and `T`. -/
noncomputable def sa1Mean (M : ℕ) (μMat : Fin n → ℕ → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ t ∈ timeGrid M, μMat i t) / ((n : ℝ) * (M + 1 : ℝ))
lemma sa1Mean_def (M : ℕ) (μMat : Fin n → ℕ → ℝ) :
    sa1Mean M μMat = (∑ i : Fin n, ∑ t ∈ timeGrid M, μMat i t) / ((n : ℝ) * (M + 1 : ℝ)) := by rfl

/-- Averaging `sa4Mean` over all time slots `T` recovers the baseline patient mean `μ'_i`. -/
theorem sa3Mean_sa4Mean (M : ℕ) (μBase : Fin n → ℝ) (β : ℝ) {α : ℕ → ℝ}
    (hα : avgTraffic M α ≠ 0) (i : Fin n) : sa3Mean M (sa4Mean M μBase β α) i = μBase i := by
  have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
  have hsumα : ∑ t ∈ timeGrid M, α t = avgTraffic M α * (M + 1 : ℝ) := by
    rw [avgTraffic_def, div_mul_cancel₀ _ hM1]
  have hsum : ∑ t ∈ timeGrid M, sa4Mean M μBase β α i t = (M + 1 : ℝ) * μBase i := by
    simp only [sa4Mean_def, Finset.sum_add_distrib, Finset.sum_const, card_timeGrid, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
      hsumα, mul_div_cancel_left₀ _ hα]
    ring
  rw [sa3Mean_def, hsum, mul_div_cancel_left₀ _ hM1]

/-- Averaging `sa4Mean` over all patients `I` yields the time-dependent SA2 mean. -/
theorem sa2Mean_sa4Mean [NeZero n] (M : ℕ) (μBase : Fin n → ℝ) (β : ℝ) (α : ℕ → ℝ) (t : ℕ) :
    sa2Mean (sa4Mean M μBase β α) t =
      avgPatientMean μBase +
        β * (avgPatientMean μBase * (α t / avgTraffic M α) - avgPatientMean μBase) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [sa2Mean_def, sa4Mean_def, avgPatientMean_def, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hn]

/-- Averaging `sa4Mean` over both patients `I` and time slots `T` recovers `avgPatientMean`. -/
theorem sa1Mean_sa4Mean (M : ℕ) (μBase : Fin n → ℝ) (β : ℝ) {α : ℕ → ℝ}
    (hα : avgTraffic M α ≠ 0) : sa1Mean M (sa4Mean M μBase β α) = avgPatientMean μBase := by
  have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
  rw [sa1Mean_def, avgPatientMean_def]
  have hrow : ∀ i : Fin n, ∑ t ∈ timeGrid M, sa4Mean M μBase β α i t = (M + 1 : ℝ) * μBase i := by
    intro i; have h := sa3Mean_sa4Mean M μBase β hα i; rw [sa3Mean_def, div_eq_iff hM1] at h
    linarith
  simp_rw [hrow, ← Finset.mul_sum]; rw [mul_comm (M + 1 : ℝ), mul_div_mul_right _ _ hM1]

/-- Level NS4 additive patient-and-time-dependent no-show probability `π'_i + π''_t`. -/
def ns4Prob (πPat : Fin n → ℝ) (πTime : ℕ → ℝ) (i : Fin n) (t : ℕ) : ℝ := πPat i + πTime t
lemma ns4Prob_def (πPat : Fin n → ℝ) (πTime : ℕ → ℝ) (i : Fin n) (t : ℕ) :
    ns4Prob πPat πTime i t = πPat i + πTime t := by rfl

/-- Level NS3 patient-dependent no-show probability averaged over time slots `T`. -/
noncomputable def ns3Prob (M : ℕ) (π : Fin n → ℕ → ℝ) (i : Fin n) : ℝ :=
  (∑ t ∈ timeGrid M, π i t) / (M + 1 : ℝ)
lemma ns3Prob_def (M : ℕ) (π : Fin n → ℕ → ℝ) (i : Fin n) :
    ns3Prob M π i = (∑ t ∈ timeGrid M, π i t) / (M + 1 : ℝ) := by rfl

/-- Level NS2 time-dependent no-show probability averaged over patients `I`. -/
noncomputable def ns2Prob (π : Fin n → ℕ → ℝ) (t : ℕ) : ℝ := (∑ i : Fin n, π i t) / (n : ℝ)
lemma ns2Prob_def (π : Fin n → ℕ → ℝ) (t : ℕ) :
    ns2Prob π t = (∑ i : Fin n, π i t) / (n : ℝ) := by rfl

/-- Level NS1 uniform no-show probability averaged over both `I` and `T`. -/
noncomputable def ns1Prob (M : ℕ) (π : Fin n → ℕ → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ t ∈ timeGrid M, π i t) / ((n : ℝ) * (M + 1 : ℝ))
lemma ns1Prob_def (M : ℕ) (π : Fin n → ℕ → ℝ) :
    ns1Prob M π = (∑ i : Fin n, ∑ t ∈ timeGrid M, π i t) / ((n : ℝ) * (M + 1 : ℝ)) := by rfl

/-- Averaging `ns4Prob` over `T` yields `π'_i + avg(π'')`. -/
theorem ns3Prob_ns4Prob (M : ℕ) (πPat : Fin n → ℝ) (πTime : ℕ → ℝ) (i : Fin n) :
    ns3Prob M (ns4Prob πPat πTime) i = πPat i + (∑ t ∈ timeGrid M, πTime t) / (M + 1 : ℝ) := by
  have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
  simp only [ns3Prob_def, ns4Prob_def, Finset.sum_add_distrib, Finset.sum_const, card_timeGrid,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_div, mul_div_cancel_left₀ _ hM1]

/-- Averaging `ns4Prob` over `I` yields `avg(π') + π''_t`. -/
theorem ns2Prob_ns4Prob [NeZero n] (πPat : Fin n → ℝ) (πTime : ℕ → ℝ) (t : ℕ) :
    ns2Prob (ns4Prob πPat πTime) t = (∑ i : Fin n, πPat i) / (n : ℝ) + πTime t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [ns2Prob_def, ns4Prob_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]

/-- Averaging `ns4Prob` over both `I` and `T` yields `avg(π') + avg(π'')`. -/
theorem ns1Prob_ns4Prob [NeZero n] (M : ℕ) (πPat : Fin n → ℝ) (πTime : ℕ → ℝ) :
    ns1Prob M (ns4Prob πPat πTime) =
      (∑ i : Fin n, πPat i) / (n : ℝ) + (∑ t ∈ timeGrid M, πTime t) / (M + 1 : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
  simp only [ns1Prob_def, ns4Prob_def, Finset.sum_add_distrib, Finset.sum_const, card_timeGrid,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← Finset.mul_sum, add_div]
  rw [mul_comm (M + 1 : ℝ), mul_div_mul_right _ _ hM1, mul_div_mul_left _ _ hn]

/-- Show-up rate scaling `π^{scaled}_{p t} = (1 - α) * π_{p t}` for proportional show-up
changes. -/
def scaledNoShowProb (α : ℝ) (π : Fin n → ℕ → ℝ) (p : Fin n) (t : ℕ) : ℝ := (1 - α) * π p t
lemma scaledNoShowProb_def (α : ℝ) (π : Fin n → ℕ → ℝ) (p : Fin n) (t : ℕ) :
    scaledNoShowProb α π p t = (1 - α) * π p t := by rfl
@[simp] lemma scaledNoShowProb_zero (π : Fin n → ℕ → ℝ) (p : Fin n) (t : ℕ) :
    scaledNoShowProb 0 π p t = π p t := by simp [scaledNoShowProb_def]

/-- Range preservation for `scaledNoShowProb`. -/
theorem scaledNoShowProb_mem_Icc {α : ℝ} {π : Fin n → ℕ → ℝ} {p : Fin n} {t : ℕ}
    (hα : α ≤ 1) (hπ0 : 0 ≤ π p t) (hπ1 : (1 - α) * π p t ≤ 1) :
    0 ≤ scaledNoShowProb α π p t ∧ scaledNoShowProb α π p t ≤ 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr hα) hπ0, hπ1⟩

/-- Monotonicity of `scaledNoShowProb`: increasing `α` lowers no-show probability. -/
theorem scaledNoShowProb_antitone {α₁ α₂ : ℝ} {π : Fin n → ℕ → ℝ} {p : Fin n} {t : ℕ}
    (hπ0 : 0 ≤ π p t) (hα : α₁ ≤ α₂) :
    scaledNoShowProb α₂ π p t ≤ scaledNoShowProb α₁ π p t :=
  mul_le_mul_of_nonneg_right (by linarith) hπ0

end ParameterHierarchy

/-! ### Bailey and Modified Bailey Baseline Schedules & Optimality Dominance (Section 4.2.2) -/

section BaileyBaselines

variable {n : ℕ}

/-- Fixed-interval Bailey appointment schedule: first two patients at slot `0`, followed by
constant spacing `dSlots`. -/
def baileySchedule (dSlots : ℕ) (p : Fin n) : ℕ := (p.1 - 1) * dSlots
lemma baileySchedule_def (dSlots : ℕ) (p : Fin n) :
    baileySchedule dSlots p = (p.1 - 1) * dSlots := by rfl
@[simp] lemma baileySchedule_zero [NeZero n] (dSlots : ℕ) :
    baileySchedule dSlots (0 : Fin n) = 0 := by simp [baileySchedule_def]
lemma baileySchedule_one (dSlots : ℕ) (h : 1 < n) :
    baileySchedule dSlots ⟨1, h⟩ = 0 := by simp [baileySchedule_def]
lemma baileySchedule_step (dSlots : ℕ) {k : ℕ} (h1 : k + 1 < n) (h2 : k + 2 < n) :
    baileySchedule dSlots ⟨k + 2, h2⟩ = baileySchedule dSlots ⟨k + 1, h1⟩ + dSlots := by
  simp only [baileySchedule_def, Nat.add_sub_cancel]; rw [show k + 2 - 1 = k + 1 by omega]; ring
lemma baileySchedule_mono (dSlots : ℕ) : Monotone (baileySchedule (n := n) dSlots) :=
  fun _ _ hpq ↦ Nat.mul_le_mul_right dSlots (Nat.sub_le_sub_right hpq 1)

/-- Alternating-interval Modified Bailey schedule `(d1, d2)`: first two patients at slot `0`,
followed by alternating gaps `d1, d2, d1, d2, ...`. -/
def modifiedBaileySchedule (d1 d2 : ℕ) (p : Fin n) : ℕ :=
  if p.1 ≤ 1 then 0 else (p.1 / 2) * d1 + ((p.1 - 1) / 2) * d2
lemma modifiedBaileySchedule_def (d1 d2 : ℕ) (p : Fin n) :
    modifiedBaileySchedule d1 d2 p =
      if p.1 ≤ 1 then 0 else (p.1 / 2) * d1 + ((p.1 - 1) / 2) * d2 := by rfl
@[simp] lemma modifiedBaileySchedule_zero [NeZero n] (d1 d2 : ℕ) :
    modifiedBaileySchedule d1 d2 (0 : Fin n) = 0 := by simp [modifiedBaileySchedule_def]
lemma modifiedBaileySchedule_one (d1 d2 : ℕ) (h : 1 < n) :
    modifiedBaileySchedule d1 d2 ⟨1, h⟩ = 0 := by simp [modifiedBaileySchedule_def]

/-- When `d1 = d2`, `modifiedBaileySchedule` reduces identically to `baileySchedule`. -/
theorem modifiedBaileySchedule_same (dSlots : ℕ) (p : Fin n) :
    modifiedBaileySchedule dSlots dSlots p = baileySchedule dSlots p := by
  simp only [modifiedBaileySchedule_def, baileySchedule_def]
  split_ifs with h
  · rw [show p.1 - 1 = 0 by omega, zero_mul]
  · rw [← add_mul]; congr 1; omega

lemma modifiedBaileySchedule_mono (d1 d2 : ℕ) :
    Monotone (modifiedBaileySchedule (n := n) d1 d2) := fun _ _ hpq ↦ by
  simp only [modifiedBaileySchedule_def]
  split_ifs with hp hq hq
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add (Nat.mul_le_mul_right d1 (Nat.div_le_div_right hpq))
      (Nat.mul_le_mul_right d2 (Nat.div_le_div_right (Nat.sub_le_sub_right hpq 1)))

section OptimalityDominance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {θ L αp αd αo : ℝ} {M : ℕ} {tMin : Fin n → ℕ} {π : Fin n → ℕ → ℝ} {πInfo : ℝ}
  {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}
  {zOpt : Fin (n + 1) → ℕ → Option ℕ → ℝ}
  (hθ : 0 < θ) (hL : 0 ≤ L)
  (hopt : ∀ w z, IsFeasibleEnhanced θ M tMin μ π πInfo a d w z →
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d zOpt ≤
      enhObjective θ L αp αd αo M tMin μ π noShow inform a d z)
  (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
  (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
  (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
  (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
  (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
  (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
  (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
  (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
  (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0)

include hθ hL hopt hns hinf ha hd hpi hpiInfo h_indep_inf h_indep_ad
  h_a_grid h_d_grid h_tMin_ns

/-- Optimality dominance theorem: any optimal feasible solution of the enhanced state-variable
model achieves total objective cost no greater than `enhExpectedTotalCost` of any
horizon-feasible schedule `x`. -/
theorem enhObjective_optimal_le_expectedTotalCost {x : Fin n → ℕ}
    (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x)
    (h_indep_seq : iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ) :
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d zOpt ≤
      enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x := by
  have hfeas := isFeasibleEnhanced_scheduleToWZ hθ hx hns hinf ha hd hpi hpiInfo
    h_indep_inf h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns
  have hcost := enhObjective_enhScheduleToZ_eq (αp := αp) (αd := αd) (αo := αo)
    hθ hL hx hns hinf ha hd hpi h_indep_seq h_a_grid h_d_grid h_tMin_ns
  rw [← hcost]; exact hopt (scheduleToW x) (enhScheduleToZ θ x noShow inform a d μ) hfeas

/-- Optimality dominance over fixed-interval Bailey schedules. -/
theorem enhObjective_optimal_le_bailey (dSlots : ℕ)
    (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d (baileySchedule dSlots))
    (h_indep_seq : iIndepFun (fun p ↦
      enhStepRV noShow inform a d p (baileySchedule dSlots p)) μ) :
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d zOpt ≤
      enhExpectedTotalCost θ L αp αd αo μ noShow inform a d (baileySchedule dSlots) :=
  enhObjective_optimal_le_expectedTotalCost hθ hL hopt hns hinf ha hd hpi hpiInfo
    h_indep_inf h_indep_ad h_a_grid h_d_grid h_tMin_ns hx h_indep_seq

/-- Optimality dominance over alternating-interval Modified Bailey schedules. -/
theorem enhObjective_optimal_le_modifiedBailey (d1 d2 : ℕ)
    (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d (modifiedBaileySchedule d1 d2))
    (h_indep_seq : iIndepFun (fun p ↦ enhStepRV noShow inform a d p
      (modifiedBaileySchedule d1 d2 p)) μ) :
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d zOpt ≤
      enhExpectedTotalCost θ L αp αd αo μ noShow inform a d (modifiedBaileySchedule d1 d2) :=
  enhObjective_optimal_le_expectedTotalCost hθ hL hopt hns hinf ha hd hpi hpiInfo
    h_indep_inf h_indep_ad h_a_grid h_d_grid h_tMin_ns hx h_indep_seq

end OptimalityDominance

end BaileyBaselines

/-! ### Joint Non-Vacuity Witness for Enhanced Validity -/

section JointNonVacuity

open scoped ENNReal

/-- Product sample space for a two-patient enhanced session:
`ω.1` gives `(arr₀, dur₀)` for patient 1 (who always attends; reminder bit unused on `false`),
and `ω.2` gives `(noShow₁, inform₁, dur₁)` for patient 2, yielding mutually independent
patient stages. -/
abbrev EnhWitnessOmega : Type := (Bool × Bool) × (Bool × Bool × Bool)

/-- Uniform probability measure on `EnhWitnessOmega` (`32` equiprobable atoms). -/
noncomputable def enhWitnessMeas : Measure EnhWitnessOmega :=
  Measure.uniformOfFinset (Finset.univ : Finset EnhWitnessOmega)

lemma enhWitnessMeas_def :
    enhWitnessMeas = Measure.uniformOfFinset (Finset.univ : Finset EnhWitnessOmega) := by rfl

/-- `enhWitnessMeas` is a probability measure. -/
theorem isProbabilityMeasure_enhWitnessMeas : IsProbabilityMeasure enhWitnessMeas := by
  refine ⟨?_⟩
  classical
  rw [enhWitnessMeas_def, Measure.uniformOfFinset_apply, Finset.card_univ]
  have hcard : (Fintype.card EnhWitnessOmega : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa using ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

/-- Minimum service durations `t^{min} = (1, 0)`, so patient 1 takes at least `10` minutes and
patient 2 may miss (`t^{min}_1 = 0`). -/
def enhWitnessTMin : Fin 2 → ℕ := ![1, 0]

@[simp] lemma enhWitnessTMin_zero : enhWitnessTMin 0 = 1 := by rfl
@[simp] lemma enhWitnessTMin_one : enhWitnessTMin 1 = 0 := by rfl

/-- No-show probabilities `π(0, t) = 0` and `π(1, t) = 1 / 2`. -/
noncomputable def enhWitnessPi : Fin 2 → ℕ → ℝ := ![fun _ ↦ 0, fun _ ↦ 1 / 2]

@[simp] lemma enhWitnessPi_zero (t : ℕ) : enhWitnessPi 0 t = 0 := by rfl
@[simp] lemma enhWitnessPi_one (t : ℕ) : enhWitnessPi 1 t = 1 / 2 := by rfl

/-- Attendance-failure indicators: patient 1 always attends (`false`), patient 2 misses w.p.
`1 / 2` (`ω.2.1`). -/
def enhWitnessAttend : Fin 2 → ℕ → EnhWitnessOmega → Bool :=
  ![fun _ _ ↦ false, fun _ ω ↦ ω.2.1]

@[simp] lemma enhWitnessAttend_zero (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessAttend 0 t ω = false := by rfl

@[simp] lemma enhWitnessAttend_one (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessAttend 1 t ω = ω.2.1 := by rfl

/-- Reminder-notification indicators: patient 1 has dummy `ω.1.1` (true w.p. `1 / 2`), patient 2
has `ω.2.2.1` (true w.p. `1 / 2`). -/
def enhWitnessInform : Fin 2 → ℕ → EnhWitnessOmega → Bool :=
  ![fun _ ω ↦ ω.1.1, fun _ ω ↦ ω.2.2.1]

@[simp] lemma enhWitnessInform_zero (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessInform 0 t ω = ω.1.1 := by rfl

@[simp] lemma enhWitnessInform_one (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessInform 1 t ω = ω.2.2.1 := by rfl

/-- Arrival perturbations: patient 1 arrives `-10` or `0` minutes early (`ω.1.1`), patient 2
is punctual (`0`). -/
def enhWitnessArr : Fin 2 → ℕ → EnhWitnessOmega → ℝ :=
  ![fun _ ω ↦ if ω.1.1 then 0 else -10, fun _ _ ↦ 0]

@[simp] lemma enhWitnessArr_zero (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessArr 0 t ω = if ω.1.1 then 0 else -10 := by rfl

@[simp] lemma enhWitnessArr_one (t : ℕ) (ω : EnhWitnessOmega) :
    enhWitnessArr 1 t ω = 0 := by rfl

/-- Service durations: patient 1 takes `10` or `20` minutes (`ω.1.2`), patient 2 takes `10` or
`20` minutes when present (`ω.2.2.2`). -/
def enhWitnessDur : Fin 2 → EnhWitnessOmega → ℝ :=
  ![fun ω ↦ if ω.1.2 then 20 else 10, fun ω ↦ if ω.2.2.2 then 20 else 10]

@[simp] lemma enhWitnessDur_zero (ω : EnhWitnessOmega) :
    enhWitnessDur 0 ω = if ω.1.2 then 20 else 10 := by rfl

@[simp] lemma enhWitnessDur_one (ω : EnhWitnessOmega) :
    enhWitnessDur 1 ω = if ω.2.2.2 then 20 else 10 := by rfl

/-- Horizon-feasible schedule `x = (0, 1)` (`0` and `10` minutes under grid step `θ = 10`). -/
def enhWitnessSched : Fin 2 → ℕ := ![0, 1]

@[simp] lemma enhWitnessSched_zero : enhWitnessSched 0 = 0 := by rfl
@[simp] lemma enhWitnessSched_one : enhWitnessSched 1 = 1 := by rfl

private lemma enhWitnessMeas_real_eq (s : Set EnhWitnessOmega) [DecidablePred (· ∈ s)] :
    enhWitnessMeas.real s =
      ((Finset.univ.filter (fun ω : EnhWitnessOmega ↦ ω ∈ s)).card : ℝ) / 32 := by
  classical
  rw [Measure.real, enhWitnessMeas_def, Measure.uniformOfFinset_apply, Finset.card_univ,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    show (Fintype.card EnhWitnessOmega : ℝ) = 32 by norm_num]
  congr 2
  exact congrArg Finset.card (by ext ω; simp)

private lemma indepFun_of_enhWitnessMeas_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : (Bool × Bool) → α) (g : (Bool × Bool × Bool) → β) :
    IndepFun (fun ω : EnhWitnessOmega ↦ f ω.1) (fun ω : EnhWitnessOmega ↦ g ω.2)
      enhWitnessMeas := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  have : IsProbabilityMeasure enhWitnessMeas := isProbabilityMeasure_enhWitnessMeas
  have h1 : ∀ s : Set EnhWitnessOmega,
      enhWitnessMeas s = ENNReal.ofReal (enhWitnessMeas.real s) := fun s ↦
    (ofReal_measureReal (measure_ne_top enhWitnessMeas s)).symm
  rw [h1, h1, h1, ← ENNReal.ofReal_mul measureReal_nonneg]
  congr 1
  rw [enhWitnessMeas_real_eq, enhWitnessMeas_real_eq, enhWitnessMeas_real_eq]
  let SA : Finset (Bool × Bool) := Finset.univ.filter (fun u ↦ f u ∈ A)
  let SB : Finset (Bool × Bool × Bool) := Finset.univ.filter (fun v ↦ g v ∈ B)
  have hAB : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ f ω.1) ⁻¹' A ∩ (fun ω ↦ g ω.2) ⁻¹' B)) = SA ×ˢ SB := by
    ext ⟨u, v⟩; simp [SA, SB]
  have hA : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ f ω.1) ⁻¹' A)) = SA ×ˢ (Finset.univ : Finset (Bool × Bool × Bool)) := by
    ext ⟨u, v⟩; simp [SA]
  have hB : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ g ω.2) ⁻¹' B)) = (Finset.univ : Finset (Bool × Bool)) ×ˢ SB := by
    ext ⟨u, v⟩; simp [SB]
  rw [hAB, hA, hB, Finset.card_product, Finset.card_product, Finset.card_product,
    show (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 by rfl,
    show (Finset.univ : Finset (Bool × Bool)).card = 4 by rfl]
  push_cast; ring

private lemma indepFun_snd_coord {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Bool → α) (g : (Bool × Bool) → β) :
    IndepFun (fun ω : EnhWitnessOmega ↦ f ω.2.1) (fun ω : EnhWitnessOmega ↦ g ω.2.2)
      enhWitnessMeas := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  have : IsProbabilityMeasure enhWitnessMeas := isProbabilityMeasure_enhWitnessMeas
  have h1 : ∀ s : Set EnhWitnessOmega,
      enhWitnessMeas s = ENNReal.ofReal (enhWitnessMeas.real s) := fun s ↦
    (ofReal_measureReal (measure_ne_top enhWitnessMeas s)).symm
  rw [h1, h1, h1, ← ENNReal.ofReal_mul measureReal_nonneg]
  congr 1
  rw [enhWitnessMeas_real_eq, enhWitnessMeas_real_eq, enhWitnessMeas_real_eq]
  let SA : Finset Bool := Finset.univ.filter (fun b ↦ f b ∈ A)
  let SB : Finset (Bool × Bool) := Finset.univ.filter (fun w ↦ g w ∈ B)
  let e : EnhWitnessOmega ≃ (Bool × Bool) × Bool × (Bool × Bool) :=
    ⟨fun ω ↦ (ω.1, ω.2.1, ω.2.2), fun p ↦ (p.1, p.2.1, p.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hAB : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ f ω.2.1) ⁻¹' A ∩ (fun ω ↦ g ω.2.2) ⁻¹' B)).card =
      ((Finset.univ : Finset (Bool × Bool)) ×ˢ (SA ×ˢ SB)).card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_inter_iff,
        Set.mem_preimage, true_and] at hω
      simp [e, SA, SB, hω.1, hω.2]
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, SA, SB, Finset.mem_filter] at hp
      simp [e, hp.1, hp.2]
  have hA : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ f ω.2.1) ⁻¹' A)).card =
      ((Finset.univ : Finset (Bool × Bool)) ×ˢ
        (SA ×ˢ (Finset.univ : Finset (Bool × Bool)))).card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
        true_and] at hω
      simp [e, SA, hω]
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, SA, Finset.mem_filter] at hp
      simp [e, hp]
  have hB : (Finset.univ.filter (fun ω : EnhWitnessOmega ↦
      ω ∈ (fun ω ↦ g ω.2.2) ⁻¹' B)).card =
      ((Finset.univ : Finset (Bool × Bool)) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ SB)).card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
        true_and] at hω
      simp [e, SB, hω]
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, SB, Finset.mem_filter] at hp
      simp [e, hp]
  rw [hAB, hA, hB, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, Finset.card_product,
    show (Finset.univ : Finset (Bool × Bool)).card = 4 by rfl,
    show (Finset.univ : Finset Bool).card = 2 by rfl]
  push_cast; ring

/-- Joint non-vacuity witness: all hypotheses of `enhanced_model_validity`,
`exists_optimal_enhanced_solution`, and `enhObjective_optimal_le_expectedTotalCost` hold
simultaneously on a concrete two-patient session with non-trivial no-shows (`π_2 = 1 / 2`),
reminders (`π^{info} = 1 / 2`), arrival perturbations (`{-10, 0}`), and stochastic service
durations (`{10, 20}`), yielding a matching optimal schedule and objective value. -/
theorem enhanced_model_joint_nonvacuity :
    ∃ x₀ : Fin 2 → ℕ,
      IsHorizonFeasibleEnhanced 10 4 enhWitnessTMin enhWitnessMeas
        enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x₀ ∧
      IsFeasibleEnhanced 10 4 enhWitnessTMin enhWitnessMeas enhWitnessPi (1 / 2)
        enhWitnessArr enhWitnessDur (scheduleToW x₀)
        (enhScheduleToZ 10 x₀ enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur
          enhWitnessMeas) ∧
      (∀ x, IsHorizonFeasibleEnhanced 10 4 enhWitnessTMin enhWitnessMeas
          enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x →
        enhExpectedTotalCost 10 30 1 2 3 enhWitnessMeas
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x₀ ≤
          enhExpectedTotalCost 10 30 1 2 3 enhWitnessMeas
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x) ∧
      (∀ w z, IsFeasibleEnhanced 10 4 enhWitnessTMin enhWitnessMeas enhWitnessPi (1 / 2)
          enhWitnessArr enhWitnessDur w z →
        enhObjective 10 30 1 2 3 4 enhWitnessTMin enhWitnessMeas enhWitnessPi
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur
            (enhScheduleToZ 10 x₀ enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur
              enhWitnessMeas) ≤
          enhObjective 10 30 1 2 3 4 enhWitnessTMin enhWitnessMeas enhWitnessPi
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur z) ∧
      enhObjective 10 30 1 2 3 4 enhWitnessTMin enhWitnessMeas enhWitnessPi
          enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur
          (enhScheduleToZ 10 x₀ enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur
            enhWitnessMeas) =
        enhExpectedTotalCost 10 30 1 2 3 enhWitnessMeas
          enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x₀ := by
  have : IsProbabilityMeasure enhWitnessMeas := isProbabilityMeasure_enhWitnessMeas
  have hθ : (0 : ℝ) < 10 := by norm_num
  have hL : (0 : ℝ) ≤ 30 := by norm_num
  have hns : ∀ p t, Measurable (enhWitnessAttend p t) := fun _ _ ↦ measurable_of_countable _
  have hinf : ∀ p t, Measurable (enhWitnessInform p t) := fun _ _ ↦ measurable_of_countable _
  have ha : ∀ p t, Measurable (enhWitnessArr p t) := fun _ _ ↦ measurable_of_countable _
  have hd : ∀ p, Measurable (enhWitnessDur p) := fun _ ↦ measurable_of_countable _
  have hpi : ∀ p t, enhWitnessMeas.real {ω | enhWitnessAttend p t ω = true} = enhWitnessPi p t := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t
      have h0 : {ω : EnhWitnessOmega | enhWitnessAttend 0 t ω = true} = ∅ := by ext ω; simp
      rw [h0, measureReal_empty, enhWitnessPi_zero]
    · intro t
      have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
      have hset : {ω : EnhWitnessOmega | enhWitnessAttend 1 t ω = true} = {ω | ω.2.1 = true} := by
        ext ω; simp
      have hcard : (Finset.univ.filter
          (fun ω : EnhWitnessOmega ↦ ω ∈ ({ω | ω.2.1 = true} : Set EnhWitnessOmega))).card =
          16 := by decide
      rw [h1, hset, enhWitnessMeas_real_eq, hcard, enhWitnessPi_one]; norm_num
  have hpiInfo : ∀ p t, enhWitnessMeas.real {ω | enhWitnessInform p t ω = true} = 1 / 2 := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t
      have hset : {ω : EnhWitnessOmega | enhWitnessInform 0 t ω = true} =
          {ω | ω.1.1 = true} := by ext ω; simp
      have hcard : (Finset.univ.filter
          (fun ω : EnhWitnessOmega ↦ ω ∈ ({ω | ω.1.1 = true} : Set EnhWitnessOmega))).card =
          16 := by decide
      rw [hset, enhWitnessMeas_real_eq, hcard]; norm_num
    · intro t
      have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
      have hset : {ω : EnhWitnessOmega | enhWitnessInform 1 t ω = true} =
          {ω | ω.2.2.1 = true} := by ext ω; simp
      have hcard : (Finset.univ.filter
          (fun ω : EnhWitnessOmega ↦ ω ∈ ({ω | ω.2.2.1 = true} : Set EnhWitnessOmega))).card =
          16 := by decide
      rw [h1, hset, enhWitnessMeas_real_eq, hcard]; norm_num
  have h_indep_inf : ∀ p t,
      IndepFun (enhWitnessAttend p t) (enhWitnessInform p t) enhWitnessMeas := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t; rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
      by_cases hf : false ∈ A
      · have hA : enhWitnessAttend 0 t ⁻¹' A = Set.univ := by ext ω; simp [hf]
        rw [hA, Set.univ_inter, measure_univ, one_mul]
      · have hA : enhWitnessAttend 0 t ⁻¹' A = ∅ := by ext ω; simp [hf]
        rw [hA, Set.empty_inter, measure_empty, zero_mul]
    · intro t; exact indepFun_snd_coord (fun b ↦ b) (fun w ↦ w.1)
  have h_indep_ad : ∀ p t,
      IndepFun (enhWitnessAttend p t) (fun ω ↦ (enhWitnessArr p t ω, enhWitnessDur p ω))
        enhWitnessMeas := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t; rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
      by_cases hf : false ∈ A
      · have hA : enhWitnessAttend 0 t ⁻¹' A = Set.univ := by ext ω; simp [hf]
        rw [hA, Set.univ_inter, measure_univ, one_mul]
      · have hA : enhWitnessAttend 0 t ⁻¹' A = ∅ := by ext ω; simp [hf]
        rw [hA, Set.empty_inter, measure_empty, zero_mul]
    · intro t; exact indepFun_snd_coord (fun b ↦ b) (fun w ↦ ((0 : ℝ), if w.2 then 20 else 10))
  have h_indep_seq : ∀ x : Fin 2 → ℕ, (∀ p, x p ∈ apptSlots 4 enhWitnessTMin p) →
      iIndepFun (fun p ↦ enhStepRV enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur p
        (x p)) enhWitnessMeas := by
    intro x _; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      have h0eq : enhStepRV enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur 0 (x 0) =
          fun ω ↦ (false, ω.1.1, (if ω.1.1 then (0 : ℝ) else -10), if ω.1.2 then 20 else 10) := by
        funext ω; rw [enhStepRV_def]; simp
      have h1eq : enhStepRV enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur 1 (x 1) =
          fun ω ↦ (ω.2.1, ω.2.2.1, (0 : ℝ), if ω.2.2.2 then 20 else 10) := by
        funext ω; rw [enhStepRV_def]; simp
      have h01 : IndepFun
          (enhStepRV enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur 0 (x 0))
          (enhStepRV enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur 1 (x 1))
          enhWitnessMeas := by
        rw [h0eq, h1eq]
        exact indepFun_of_enhWitnessMeas_prod
          (fun u ↦ (false, u.1, (if u.1 then (0 : ℝ) else -10), if u.2 then 20 else 10))
          (fun v ↦ (v.1, v.2.1, (0 : ℝ), if v.2.2 then 20 else 10))
      simpa [Set.biInter_insert, Set.biInter_singleton] using
        (indepFun_iff_measure_inter_preimage_eq_mul.mp h01) (sets 0) (sets 1)
          (hsets 0 h0) (hsets 1 h1)
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hS]
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hS]
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hS, measure_univ]
  have h_a_grid : ∀ p t, ∀ᵐ ω ∂enhWitnessMeas, ∃ z : ℤ, enhWitnessArr p t ω = 10 * (z : ℝ) := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t; filter_upwards with ω
      by_cases h : ω.1.1
      · exact ⟨0, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    · intro t; filter_upwards with ω; exact ⟨0, by simp⟩
  have h_d_grid : ∀ p, ∀ᵐ ω ∂enhWitnessMeas,
      ∃ k : ℕ, enhWitnessTMin p ≤ k ∧ enhWitnessDur p ω = gridTime 10 k := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · filter_upwards with ω
      by_cases h : ω.1.2
      · exact ⟨2, by simp, by simp [h, gridTime_def]; norm_num⟩
      · exact ⟨1, by simp, by simp [h, gridTime_def]⟩
    · filter_upwards with ω
      by_cases h : ω.2.2.2
      · exact ⟨2, by simp, by simp [h, gridTime_def]; norm_num⟩
      · exact ⟨1, by simp, by simp [h, gridTime_def]⟩
  have h_tMin_ns : ∀ p t, t ∈ apptSlots 4 enhWitnessTMin p → enhWitnessPi p t ≠ 0 →
      enhWitnessTMin p = 0 := by
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
    · intro t _ hne; simp at hne
    · intro t _ _; rfl
  have h_nonempty : ∃ x, IsHorizonFeasibleEnhanced 10 4 enhWitnessTMin enhWitnessMeas
      enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur x := by
    refine ⟨enhWitnessSched, (isHorizonFeasibleEnhanced_def ..).mpr ⟨?_, ?_⟩⟩
    · refine Fin.cases (by simp) (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
      have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
      rw [h1, mem_apptSlots_of_pos 4 enhWitnessTMin (by decide : 0 < (1 : Fin 2).1),
        show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide, Finset.sum_singleton]
      simp
    · refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q)
      · have hemp : {ω | gridTime 10 4 < enhFinishTime 10 enhWitnessSched
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur (0 : Fin 2).succ ω} =
            ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            gridTime_def]
          have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
          rw [enhFinishTime_succ, h0, enhFinishTime_zero, enhWitnessSched_zero,
            enhWitnessAttend_zero, enhWitnessArr_zero, enhWitnessDur_zero, enhStepFinishTime_false,
            gridTime_zero, zero_add]
          split_ifs <;> norm_num
        rw [hemp, measureReal_empty]
      · have h1fin : (Fin.succ 0 : Fin 2) = 1 := rfl
        have hemp : {ω | gridTime 10 4 < enhFinishTime 10 enhWitnessSched
            enhWitnessAttend enhWitnessInform enhWitnessArr enhWitnessDur (1 : Fin 2).succ ω} =
            ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            gridTime_def]
          have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
          have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
          have h1s : (0 : Fin 2).succ = (1 : Fin 3) := rfl
          have hstep0 : enhFinishTime 10 enhWitnessSched enhWitnessAttend enhWitnessInform
              enhWitnessArr enhWitnessDur (1 : Fin 3) ω ≤ 20 := by
            rw [← h1s, enhFinishTime_succ, h0, enhFinishTime_zero, enhWitnessSched_zero,
              enhWitnessAttend_zero, enhWitnessArr_zero, enhWitnessDur_zero,
              enhStepFinishTime_false, gridTime_zero, zero_add]
            split_ifs <;> norm_num
          rw [enhFinishTime_succ, h1, enhWitnessSched_one, enhWitnessAttend_one,
            enhWitnessInform_one, enhWitnessArr_one, enhWitnessDur_one, enhStepFinishTime_def,
            gridTime_def]
          norm_num
          split_ifs with hns hinf hd1
          · linarith
          · exact le_trans (max_le (by norm_num) hstep0) (by norm_num)
          · have hmax : max 10
                (enhFinishTime 10 enhWitnessSched enhWitnessAttend enhWitnessInform
                  enhWitnessArr enhWitnessDur (1 : Fin 3) ω) ≤ 20 :=
              max_le (by norm_num) hstep0
            linarith
          · have hmax : max 10
                (enhFinishTime 10 enhWitnessSched enhWitnessAttend enhWitnessInform
                  enhWitnessArr enhWitnessDur (1 : Fin 3) ω) ≤ 20 :=
              max_le (by norm_num) hstep0
            linarith
        rw [h1fin, hemp, measureReal_empty]
  exact exists_optimal_enhanced_solution (αp := 1) (αd := 2) (αo := 3) hθ hL hns hinf ha hd hpi
    hpiInfo h_indep_inf h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns h_nonempty

end JointNonVacuity

end Papers.arxiv_2609_27016
