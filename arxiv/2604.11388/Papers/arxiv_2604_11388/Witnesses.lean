module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.PDSRelated
public import Papers.arxiv_2604_11388.PrecedencePMSSC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses on Non-Degenerate Instances

Provides unconditional, non-degenerate joint-hypothesis witnesses on `m = 2` parallel machines,
`|U| = 3` elements (`Fin 3`), and `|S| = 3` overlapping sets (`Fin 3`) exercising every headline
theorem of the formalization:

* `nonvacuity_pmssc_all_regimes`: instantiates `corollary_pmssc_approx` (and hence
  `theorem_pmssc_approx`, `proposition_pds_approx`, `pds_unit_cost_approx`,
  `theorem_pds_identical_approx`, `lemma_pds_related_approx`, `theorem_pds_unrelated_approx`)
  across unit-cost, identical, related (distinct speeds `![2, 1]`), and unrelated regimes.
* `nonvacuity_pmc_approx`: instantiates `proposition_pmc_approx_fpt` and
  `proposition_pmc_approx_poly` on a 2-machine `PMCInstance` with distinct budgets `![2, 3]` and
  `pmcOpt = 3`.
* `nonvacuity_precedence_approx`: instantiates `theorem_pcdst_approx` and
  `corollary_prec_pmssc_approx` on a 2-machine branching DAG `0 → 1, 0 → 2` over `Fin 3`,
  together with an explicit feasible covering schedule `σ` with `precScheduleCost ≤ 4`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset Cslib.Algorithms.Lean.Scheduling.Precedence

private theorem overlappingSets_covers :
    let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    ∀ u ∈ (Finset.univ : Finset (Fin 3)),
      ∃ s ∈ (Finset.univ : Finset (Fin 3)), u ∈ sets s := by
  intro sets u _
  fin_cases u
  · exact ⟨0, Finset.mem_univ 0, by decide⟩
  · exact ⟨0, Finset.mem_univ 0, by decide⟩
  · exact ⟨1, Finset.mem_univ 1, by decide⟩

private theorem refSchedule_feasible (cost : Fin 3 → Fin 2 → ℝ)
    (hpos : ∀ s ∈ (Finset.univ : Finset (Fin 3)), ∀ j : Fin 2, 0 < cost s j) :
    let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let ref : Schedule (Fin 3) 2 := fun j ↦ if j = 0 then [0] else [1]
    IsFeasibleSchedule
      ⟨Finset.univ, Finset.univ, sets, cost, fun _ _ ↦ Finset.subset_univ _, hpos⟩ ref := by
  intro sets ref
  rw [isFeasibleSchedule_iff]
  refine ⟨isValidSchedule_iff.mpr fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
  apply Finset.Subset.antisymm (fun _ hu ↦ (mem_scheduleCoverage.mp hu).2)
  intro u hu
  rw [mem_scheduleCoverage]
  refine ⟨?_, hu⟩
  fin_cases u
  · exact ⟨0, 0, by simp [ref], by dsimp only; decide⟩
  · exact ⟨0, 0, by simp [ref], by dsimp only; decide⟩
  · exact ⟨1, 1, by simp [ref], by dsimp only; decide⟩

/-- **Joint non-vacuity witness for Theorem 3.1, Proposition 3.3, Corollary 3.4, and Section 4**:
On `m = 2` parallel machines, `|U| = 3`, `|S| = 3`, with overlapping sets
`![{0, 1}, {1, 2}, {0, 2}]`, non-uniform base costs `![2, 4, 6]`, distinct speeds `![2, 1]`, and
`ε = 1 / 10`, all four regimes (unit cost, identical, related, unrelated) satisfy the hypotheses of
`corollary_pmssc_approx` and admit genuine feasible schedules bounded against the concrete feasible
reference schedule `fun j ↦ if j = 0 then [0] else [1]`. -/
theorem nonvacuity_pmssc_all_regimes :
    let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let ref : Schedule (Fin 3) 2 := fun j ↦ if j = 0 then [0] else [1]
    let instUnit : PMSSCInstance (Fin 3) (Fin 3) 2 :=
      ⟨Finset.univ, Finset.univ, sets, fun _ _ ↦ 1,
        fun _ _ ↦ Finset.subset_univ _, fun _ _ _ ↦ one_pos⟩
    let baseCost : Fin 3 → ℝ := ![2, 4, 6]
    let speed : Fin 2 → ℝ := ![2, 1]
    let instId : PMSSCInstance (Fin 3) (Fin 3) 2 :=
      ⟨Finset.univ, Finset.univ, sets, fun s _ ↦ baseCost s,
        fun _ _ ↦ Finset.subset_univ _, fun s _ _ ↦ by fin_cases s <;> norm_num [baseCost]⟩
    let instRel : PMSSCInstance (Fin 3) (Fin 3) 2 :=
      ⟨Finset.univ, Finset.univ, sets, fun s j ↦ baseCost s / speed j,
        fun _ _ ↦ Finset.subset_univ _, fun s _ j ↦ by
          fin_cases s <;> fin_cases j <;> norm_num [baseCost, speed]⟩
    let instUnrel : PMSSCInstance (Fin 3) (Fin 3) 2 :=
      ⟨Finset.univ, Finset.univ, sets, fun s j ↦ ((s.val + 1) * (j.val + 1) : ℝ),
        fun _ _ ↦ Finset.subset_univ _, fun s _ j ↦ by positivity⟩
    (∃ π, IsFeasibleSchedule instUnit π ∧
      scheduleCost instUnit π ≤
        (4 * Real.exp 1 / (Real.exp 1 - 1) + 1 / 10) * scheduleCost instUnit ref) ∧
    (∃ π, IsFeasibleSchedule instId π ∧
      scheduleCost instId π ≤
        (8 * Real.exp 1 / (Real.exp 1 - 1) + 1 / 10) * scheduleCost instId ref) ∧
    (∃ π, IsFeasibleSchedule instRel π ∧
      scheduleCost instRel π ≤
        (8 * Real.exp 1 / (Real.exp 1 - 1) + 1 / 10) * scheduleCost instRel ref) ∧
    (∃ π, IsFeasibleSchedule instUnrel π ∧
      scheduleCost instUnrel π ≤
        (4 / pdsUnrelatedRatio 2) * scheduleCost instUnrel ref) := by
  dsimp only
  let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  let baseCost : Fin 3 → ℝ := ![2, 4, 6]
  let speed : Fin 2 → ℝ := ![2, 1]
  let instUnit : PMSSCInstance (Fin 3) (Fin 3) 2 :=
    ⟨Finset.univ, Finset.univ, sets, fun _ _ ↦ 1,
      fun _ _ ↦ Finset.subset_univ _, fun _ _ _ ↦ one_pos⟩
  let instId : PMSSCInstance (Fin 3) (Fin 3) 2 :=
    ⟨Finset.univ, Finset.univ, sets, fun s _ ↦ baseCost s,
      fun _ _ ↦ Finset.subset_univ _, fun s _ _ ↦ by fin_cases s <;> norm_num [baseCost]⟩
  let instRel : PMSSCInstance (Fin 3) (Fin 3) 2 :=
    ⟨Finset.univ, Finset.univ, sets, fun s j ↦ baseCost s / speed j,
      fun _ _ ↦ Finset.subset_univ _, fun s _ j ↦ by
        fin_cases s <;> fin_cases j <;> norm_num [baseCost, speed]⟩
  let instUnrel : PMSSCInstance (Fin 3) (Fin 3) 2 :=
    ⟨Finset.univ, Finset.univ, sets, fun s j ↦ ((s.val + 1) * (j.val + 1) : ℝ),
      fun _ _ ↦ Finset.subset_univ _, fun s _ j ↦ by positivity⟩
  have h1 := (corollary_pmssc_approx instUnit (by norm_num) overlappingSets_covers).1
    (isUnitCost_iff.mpr fun _ _ _ ↦ rfl) (1 / 10) (by norm_num)
  have h2 := (corollary_pmssc_approx instId (by norm_num) overlappingSets_covers).2.1
    baseCost (isIdenticalMachines_iff.mpr fun _ _ _ ↦ rfl) (1 / 10) (by norm_num)
  have h3 := (corollary_pmssc_approx instRel (by norm_num) overlappingSets_covers).2.2.1
    baseCost speed (isRelatedMachines_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [speed],
      fun s _ ↦ by fin_cases s <;> norm_num [baseCost], fun _ _ _ ↦ rfl⟩) (1 / 10) (by norm_num)
  have h4 := (corollary_pmssc_approx instUnrel (by norm_num) overlappingSets_covers).2.2.2.1
  obtain ⟨π1, hπ1f, hπ1c⟩ := h1
  obtain ⟨π2, hπ2f, hπ2c⟩ := h2
  obtain ⟨π3, hπ3f, hπ3c⟩ := h3
  obtain ⟨π4, hπ4f, hπ4c⟩ := h4
  refine ⟨⟨π1, hπ1f, hπ1c _ (refSchedule_feasible _ _)⟩,
    ⟨π2, hπ2f, hπ2c _ (refSchedule_feasible _ _)⟩,
    ⟨π3, hπ3f, hπ3c _ (refSchedule_feasible _ _)⟩,
    ⟨π4, hπ4f, hπ4c _ (refSchedule_feasible _ _)⟩⟩

/-- **Joint non-vacuity witness for Proposition 4.2 (`PMC`)**:
On `m = 2` machines with distinct budgets `![2, 3]`, `|U| = 3`, `|S| = 3`, and `pmcOpt = 3`, both
`proposition_pmc_approx_fpt` (`ε = 1/10, μ = 1/5`) and `proposition_pmc_approx_poly` (`ε = 1/10`)
produce feasible assignments achieving at least `(9/10) * (1 - 1/e) * 3` covered elements. -/
theorem nonvacuity_pmc_approx :
    let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let inst : PMCInstance (Fin 3) (Fin 3) 2 := {
      elems := Finset.univ
      family := Finset.univ
      sets := sets
      cost := fun s j ↦ ((s.val + 1 : ℝ) / (j.val + 1 : ℝ))
      budget := ![2, 3]
      sets_subset := fun _ _ ↦ Finset.subset_univ _
      cost_nonneg := fun _ _ _ ↦ by positivity
      budget_pos := fun j ↦ by fin_cases j <;> norm_num
    }
    pmcOpt inst = 3 ∧
    (∃ F, IsFeasiblePMC inst (1 + 1 / 5) F ∧
      (1 - 1 / 10 : ℝ) * (1 - Real.exp (-1)) * 3 ≤
        ((assignmentCoverage inst.sets F inst.elems).card : ℝ)) ∧
    (∃ F, IsFeasiblePMC inst (pmcPolySlack 2) F ∧
      (1 - 1 / 10 : ℝ) * (1 - Real.exp (-1)) * 3 ≤
        ((assignmentCoverage inst.sets F inst.elems).card : ℝ)) := by
  let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  let inst : PMCInstance (Fin 3) (Fin 3) 2 := {
    elems := Finset.univ
    family := Finset.univ
    sets := sets
    cost := fun s j ↦ ((s.val + 1 : ℝ) / (j.val + 1 : ℝ))
    budget := ![2, 3]
    sets_subset := fun _ _ ↦ Finset.subset_univ _
    cost_nonneg := fun _ _ _ ↦ by positivity
    budget_pos := fun j ↦ by fin_cases j <;> norm_num
  }
  have hopt : pmcOpt inst = 3 := by
    apply le_antisymm
    · obtain ⟨F, -, hF⟩ := exists_pmcOpt_assignment inst
      rw [← hF]
      exact (Finset.card_le_card (assignmentCoverage_subset _ _ _)).trans (by decide)
    · let F0 : Assignment (Fin 3) 2 := fun j ↦ if j = 0 then {0} else {1}
      have hfeas : IsFeasiblePMC inst 1 F0 := by
        rw [isFeasiblePMC_iff]
        refine ⟨fun _ ↦ Finset.subset_univ _, fun j ↦ ?_⟩
        rw [machineCost_eq_sum]
        fin_cases j <;> simp [F0, inst]
      have hcov3 : (assignmentCoverage inst.sets F0 inst.elems).card = 3 := by
        have hEq : assignmentCoverage inst.sets F0 inst.elems = Finset.univ := by
          apply Finset.Subset.antisymm (Finset.subset_univ _)
          intro u hu
          rw [mem_assignmentCoverage]
          refine ⟨?_, hu⟩
          fin_cases u
          · exact ⟨0, 0, by simp [F0], by decide⟩
          · exact ⟨0, 0, by simp [F0], by decide⟩
          · exact ⟨1, 1, by simp [F0], by decide⟩
        rw [hEq]; decide
      calc (3 : ℕ) = (assignmentCoverage inst.sets F0 inst.elems).card := hcov3.symm
        _ ≤ pmcOpt inst := le_pmcOpt hfeas
  obtain ⟨F1, hF1f, hF1c⟩ := proposition_pmc_approx_fpt inst (ε := 1 / 10) (μ := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨F2, hF2f, hF2c⟩ := proposition_pmc_approx_poly inst (ε := 1 / 10)
    (by norm_num) (by norm_num)
  rw [hopt] at hF1c hF2c
  exact ⟨hopt, ⟨F1, hF1f, by simpa using hF1c⟩, ⟨F2, hF2f, by simpa using hF2c⟩⟩

/-- **Joint non-vacuity witness for Section 6 (`theorem_pcdst_approx` and
`corollary_prec_pmssc_approx`)**:
On `m = 2` parallel machines, `|U| = 3`, `|S| = 3`, with nontrivial branching DAG `0 → 1, 0 → 2`,
both Theorem 6.1 and Corollary 6.2 are jointly inhabited together with a concrete feasible covering
schedule `σ` of `precScheduleCost ≤ 4`. -/
theorem nonvacuity_precedence_approx :
    let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let prec : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)
    (∃ F : PrecAssignment (Fin 3) 2 prec Finset.univ, F.subset.Nonempty ∧
      ∀ G : PrecAssignment (Fin 3) 2 prec Finset.univ, G.subset.Nonempty →
        (1 / ((3 : ℝ) ^ ((2 : ℝ) / 3))) * G.density sets Finset.univ ≤
          F.density sets Finset.univ) ∧
    (∃ σ : PrecAssignment (Fin 3) 2 prec Finset.univ,
      familyCoverage sets σ.subset Finset.univ = Finset.univ ∧
      precScheduleCost sets Finset.univ σ ≤ 4) ∧
    (∃ π : PrecAssignment (Fin 3) 2 prec Finset.univ,
      familyCoverage sets π.subset Finset.univ = Finset.univ ∧
      ∀ σ : PrecAssignment (Fin 3) 2 prec Finset.univ,
        familyCoverage sets σ.subset Finset.univ = Finset.univ →
        precScheduleCost sets Finset.univ π ≤
          4 * ((3 : ℝ) ^ ((2 : ℝ) / 3)) * precScheduleCost sets Finset.univ σ) := by
  let sets : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  let prec : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)
  have hwf : WellFounded prec := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val wellFounded_lt)
    intro a b hab
    change a.val < b.val
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h1 := theorem_pcdst_approx 2 (by norm_num) prec hwf sets Finset.univ
    (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ 0⟩
  have h2 := corollary_prec_pmssc_approx 2 (by norm_num) prec hwf sets
    (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) overlappingSets_covers
  have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by norm_num
  rw [hcard] at h1 h2
  let sub : Finset (Fin 3) := {0, 1}
  have hsub_cl : ∀ s ∈ sub, ∀ t ∈ (Finset.univ : Finset (Fin 3)), prec t s → t ∈ sub := by
    intro s _ t _ hts
    rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  let st : { s // s ∈ sub } → ℕ := fun s ↦ if s.1 = 0 then 0 else 1
  have hfeas : IsFeasible 2 (fun a b : { s // s ∈ sub } ↦ prec a.1 b.1) (fun _ ↦ 1) st := by
    refine ⟨fun a b hab ↦ ?_, fun t ↦ ?_⟩
    · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [st, ha, hb]
    · exact (Finset.card_le_univ _).trans (by
        have : Fintype.card { s // s ∈ sub } = 2 := by rw [Fintype.card_coe]; decide
        omega)
  let σ₀ : PrecAssignment (Fin 3) 2 prec Finset.univ :=
    ⟨sub, Finset.subset_univ _, hsub_cl, st, hfeas⟩
  have hσ₀_cov : familyCoverage sets σ₀.subset Finset.univ = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro u hu
    rw [mem_familyCoverage]
    refine ⟨?_, hu⟩
    fin_cases u
    · exact ⟨0, by dsimp only [σ₀, sub]; decide, by decide⟩
    · exact ⟨0, by dsimp only [σ₀, sub]; decide, by decide⟩
    · exact ⟨1, by dsimp only [σ₀, sub]; decide, by decide⟩
  have hσ₀_cost : precScheduleCost sets Finset.univ σ₀ ≤ 4 := by
    rw [precScheduleCost_eq_sum]
    have h0 : precCoveringTime sets σ₀ 0 ≤ 1 :=
      precCoveringTime_le_of_mem (F := σ₀) ⟨0, by dsimp only [σ₀, sub]; decide⟩ (by dsimp; decide)
    have h1u : precCoveringTime sets σ₀ 1 ≤ 1 :=
      precCoveringTime_le_of_mem (F := σ₀) ⟨0, by dsimp only [σ₀, sub]; decide⟩ (by dsimp; decide)
    have h2u : precCoveringTime sets σ₀ 2 ≤ 2 :=
      precCoveringTime_le_of_mem (F := σ₀) ⟨1, by dsimp only [σ₀, sub]; decide⟩ (by dsimp; decide)
    rw [Fin.sum_univ_three]
    have h0r : (precCoveringTime sets σ₀ 0 : ℝ) ≤ 1 := by exact_mod_cast h0
    have h1r : (precCoveringTime sets σ₀ 1 : ℝ) ≤ 1 := by exact_mod_cast h1u
    have h2r : (precCoveringTime sets σ₀ 2 : ℝ) ≤ 2 := by exact_mod_cast h2u
    linarith
  exact ⟨h1, ⟨σ₀, hσ₀_cov, hσ₀_cost⟩, h2⟩

end Papers.arxiv_2604_11388
