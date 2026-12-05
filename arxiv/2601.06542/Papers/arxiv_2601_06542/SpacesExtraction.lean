module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.SpacesTiling

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Gap Decomposition and SPACES Tiling Extraction

Extraction of ordered SPACES gap decompositions (`IsGapDecomposition`) and valid SPACES tilings
(`IsSpacesTiling`) from arbitrary fully feasible schedule-and-trajectory pairs `(σ, p)`
(`IsFullFeasible`) for Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek
(*Resource-constrained Project Scheduling with Time-of-Use Energy Tariffs and Machine States: A
Logic-based Benders Decomposition Approach*, Section 3, `arXiv:2601.06542v2`):

1. **Ordered gap decompositions**: `Papers.arxiv_2601_06542.IsGapDecomposition`, partitioning all
   horizon intervals outside energy-intensive task processing windows into strictly ordered
   disjoint intervals `(a, b)` (`0 ≤ a < b ≤ h`) with finite optimal SPACES segment costs.
2. **Trajectory-to-gap extraction**:
   `Papers.arxiv_2601_06542.exists_gapDecomposition_of_isFullFeasible`, proving that every
   `IsFullFeasible I σ p` admits a gap decomposition whose SPACES-reoptimized energy cost never
   exceeds `p.energyCost I.energyCost`.
3. **Full-feasibility-to-tiling completeness**:
   `Papers.arxiv_2601_06542.exists_spacesTiling_of_isFullFeasible`, building a concrete binary
   tiling `(x, z)` satisfying `IsSpacesTiling I x z` with `x j (σ j + 1) = 1` for every
   energy-intensive task `j` and `spacesTilingTEC I x z ≤ p.energyCost I.energyCost`.

## Main declarations

- **Gap decompositions**: `Papers.arxiv_2601_06542.IsGapDecomposition`,
  `Papers.arxiv_2601_06542.exists_gapDecomposition_of_isFullFeasible`.
- **SPACES tiling extraction**: `Papers.arxiv_2601_06542.exists_spacesTiling_of_isFullFeasible`.

## Source correspondence

Corresponds to the completeness direction of the SPACES preprocessing in
`main_arxiv.tex`, Section 3 (`\eqref{eq:ilp_machine_states}` and
`\eqref{eq:ilp_obj}`, lines 486 and 492) and Section 5.1.1 (line 782).

## Source formalization notes

None (uses consistent outer/inner indexing in `IsSpacesTiling`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

section GapExtraction

variable {Task Res : Type*} [Fintype Task]

/-- Ordered list of disjoint gap intervals `(a, b)` (`0 ≤ a < b ≤ I.horizon`) partitioning the
intervals not occupied by energy-intensive tasks, with finite SPACES segment costs. -/
def IsGapDecomposition (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (gaps : List (ℕ × ℕ)) : Prop :=
  gaps.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ ab ∈ gaps, ab.1 < ab.2 ∧ ab.2 ≤ I.horizon ∧ spacesSegCost I ab.1 ab.2 ≠ ⊤) ∧
    ∀ i ∈ Finset.Icc 1 I.horizon,
      (∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ↔
        ∀ ab ∈ gaps, ¬ (ab.1 + 1 ≤ i ∧ i ≤ ab.2)

lemma isGapDecomposition_def (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (gaps : List (ℕ × ℕ)) :
    IsGapDecomposition I σ gaps =
      (gaps.Pairwise (fun a b ↦ a.2 < b.1) ∧
        (∀ ab ∈ gaps, ab.1 < ab.2 ∧ ab.2 ≤ I.horizon ∧ spacesSegCost I ab.1 ab.2 ≠ ⊤) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ↔
            ∀ ab ∈ gaps, ¬ (ab.1 + 1 ≤ i ∧ i ≤ ab.2)) := rfl

@[simp, grind =]
lemma isGapDecomposition_iff {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {gaps : List (ℕ × ℕ)} :
    IsGapDecomposition I σ gaps ↔
      gaps.Pairwise (fun a b ↦ a.2 < b.1) ∧
        (∀ ab ∈ gaps, ab.1 < ab.2 ∧ ab.2 ≤ I.horizon ∧ spacesSegCost I ab.1 ab.2 ≠ ⊤) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ↔
            ∀ ab ∈ gaps, ¬ (ab.1 + 1 ≤ i ∧ i ≤ ab.2) :=
  Iff.rfl

private lemma exists_gapDecomposition_aux {I : RCPSPTOUInstance Task Res}
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {σ : Task → ℕ} (hfeas : IsRCPSPFeasible I σ) :
    ∀ (d k : ℕ), I.horizon - k = d → k ≤ I.horizon →
      (∀ j ∈ energyTasksFinset I, k ≤ σ j ∨ σ j + I.procTime j ≤ k) →
      ∀ (pRem : StatePath I.diagram (spacesStateAt I.horizon k) k .off I.horizon),
        (k = 0 → k < I.horizon → pRem.startsOff) →
        (k < I.horizon → pRem.endsOff) →
        (∀ j ∈ energyTasksFinset I, k ≤ σ j →
          ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), pRem.isProcInterval i) →
        ∃ gaps : List (ℕ × ℕ),
          gaps.Pairwise (fun a b ↦ a.2 < b.1) ∧
          (∀ ab ∈ gaps, k ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ I.horizon ∧
            spacesSegCost I ab.1 ab.2 ≠ ⊤) ∧
          (∀ j ∈ energyTasksFinset I, σ j = k → ∀ ab ∈ gaps, k + I.procTime j ≤ ab.1) ∧
          (∀ i ∈ Finset.Icc (k + 1) I.horizon,
            (∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j) ↔
              ∀ ab ∈ gaps, ¬ (ab.1 + 1 ≤ i ∧ i ≤ ab.2)) ∧
          (∑ j ∈ (energyTasksFinset I).filter (fun j ↦ k ≤ σ j), jobEnergyCost I j (σ j)) +
            (gaps.map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum ≤
              pRem.energyCost I.energyCost := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd hk hclean pRem hk_start hk_end hp_proc
    by_cases hkh : k = I.horizon
    · subst hkh
      have hemp : (energyTasksFinset I).filter (fun j ↦ I.horizon ≤ σ j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hge
        have hhor := hfeas.within_horizon j
        have hp := I.procTime_pos j
        omega
      refine ⟨[], List.Pairwise.nil, (fun _ hmem ↦ nomatch hmem),
        (fun j _ hsk _ hmem ↦ nomatch hmem), fun i hi ↦ ?_, ?_⟩
      · have : False := by simp only [Finset.mem_Icc] at hi; omega
        exact this.elim
      · rw [hemp, Finset.sum_empty, List.map_nil, List.sum_nil, add_zero]
        have hlen : pRem.energyCost I.energyCost = 0 := by
          rw [StatePath.energyCost_eq_sum_intervals]
          have hemp_i : Finset.Icc (I.horizon + 1) I.horizon = ∅ := by
            ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp_i, Finset.sum_empty]
        rw [hlen]
    · have hk_lt : k < I.horizon := lt_of_le_of_ne hk hkh
      by_cases hstart : ∃ j₀ ∈ energyTasksFinset I, σ j₀ = k
      · obtain ⟨j₀, hj₀, hσ₀⟩ := hstart
        have hp₀ := I.procTime_pos j₀
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          have hs_off := hk_start hk_eq0 (hk_eq0 ▸ hk_lt)
          simp only [StatePath.startsOff_iff] at hs_off
          have hp1 := hp_proc j₀ hj₀ (by omega) (k + 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp only [StatePath.isProcInterval_iff] at hp1
          have htr1 : pRem.transAt (k + 1) = (.proc, .proc) := hp1.2.2
          rw [hs_off.2] at htr1
          cases htr1
        let k' : ℕ := k + I.procTime j₀
        have hk'_le : k' ≤ I.horizon := by
          have := hfeas.within_horizon j₀
          dsimp [k']; omega
        have hk'_lt : k' < I.horizon := by
          by_contra hge
          have hk'_eq : k' = I.horizon := by omega
          have hp_end := hp_proc j₀ hj₀ (by omega) I.horizon
            (Finset.mem_Icc.mpr ⟨by dsimp [k'] at hk'_eq; omega, by dsimp [k'] at hk'_eq; omega⟩)
          have he := hk_end hk_lt
          simp only [StatePath.endsOff_iff, StatePath.isProcInterval_iff] at he hp_end
          rw [he.2] at hp_end
          cases hp_end.2.2
        have htr_k' : pRem.transAt k' = (.proc, .proc) := by
          have hp_k' := hp_proc j₀ hj₀ (by omega) k'
            (Finset.mem_Icc.mpr ⟨by dsimp [k']; omega, by dsimp [k']; omega⟩)
          exact hp_k'.2.2
        obtain ⟨pL, pR, hcost_split, htrL, htrR⟩ :=
          statePath_split_proc_exact hproc pRem k' (by dsimp [k']; omega) hk'_lt.le htr_k'
        have hpL_cost : pL.energyCost I.energyCost = jobEnergyCost I j₀ (σ j₀) := by
          rw [StatePath.energyCost_eq_sum_intervals, jobEnergyCost_def, hσ₀]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him := Finset.mem_Icc.mp hi
          have htr_i : pL.transAt i = (.proc, .proc) := by
            rw [htrL i him.2]
            have hk'_def : k' = k + I.procTime j₀ := rfl
            exact (hp_proc j₀ hj₀ (by omega) i
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2
          rw [htr_i, TransitionDiagram.procPower_def]
        have hdisj_task : ∀ j ∈ energyTasksFinset I, j ≠ j₀ →
            k ≤ σ j → k' ≤ σ j := by
          intro j hj hne hge
          by_contra hlt
          have hσj_lt : σ j < k' := by omega
          have hi_hor : σ j + 1 ∈ horizonSet I.horizon := by
            rw [mem_horizonSet]
            have := hfeas.within_horizon j; have := I.procTime_pos j; omega
          have hj_act : j ∈ activeTasksAt I σ (σ j + 1) := by
            rw [mem_activeTasksAt]; have := I.procTime_pos j; omega
          have hj₀_act : j₀ ∈ activeTasksAt I σ (σ j + 1) := by
            rw [mem_activeTasksAt]; dsimp [k'] at hσj_lt; omega
          have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
          have hj₀_set : j₀ ∈ energyTasks I := (mem_energyTasksFinset I).mp hj₀
          exact hne (hfeas.eq_of_mem_activeTasksAt hi_hor hj_set hj₀_set hj_act hj₀_act)
        have hclean' : ∀ j ∈ energyTasksFinset I, k' ≤ σ j ∨ σ j + I.procTime j ≤ k' := by
          intro j hj
          rcases hclean j hj with hge | hle
          · by_cases hjj₀ : j = j₀
            · subst hjj₀; right; dsimp [k']; omega
            · exact Or.inl (hdisj_task j hj hjj₀ hge)
          · right; dsimp [k']; omega
        let pR' : StatePath I.diagram (spacesStateAt I.horizon k') k' .off I.horizon :=
          statePathCast (spacesStateAt_interior (by dsimp [k']; omega) hk'_lt).symm rfl pR
        have hpR'_end : k' < I.horizon → pR'.endsOff := fun _ ↦ by
          dsimp only [pR']
          rw [statePathCast_endsOff, StatePath.endsOff_iff]
          refine ⟨hk'_lt, ?_⟩
          rw [htrR I.horizon (by omega) le_rfl]
          exact (hk_end hk_lt).2
        have hpR'_proc : ∀ j ∈ energyTasksFinset I, k' ≤ σ j →
            ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), pR'.isProcInterval i := by
          intro j hj hge i hi
          have him := Finset.mem_Icc.mp hi
          have hrem := hp_proc j hj (by dsimp [k'] at hge; omega) i hi
          dsimp only [pR']
          rw [statePathCast_isProcInterval, StatePath.isProcInterval_iff]
          refine ⟨by omega, hrem.2.1, ?_⟩
          rw [htrR i (by omega) hrem.2.1]
          exact hrem.2.2
        have hd' : I.horizon - k' < d := by dsimp [k']; omega
        obtain ⟨gapsR, hpairR, hbndR, htaskR, hcovR, hcostR⟩ :=
          ih (I.horizon - k') hd' k' rfl hk'_lt.le hclean' pR'
            (fun hk'0 _ ↦ by dsimp [k'] at hk'0; omega) hpR'_end hpR'_proc
        refine ⟨gapsR, hpairR, fun ab hab ↦ ?_, fun j hj hsk ab hab ↦ ?_, fun i hi ↦ ?_, ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hbndR ab hab
          exact ⟨by dsimp [k'] at h1; omega, h2, h3, h4⟩
        · have hi_hor : k + 1 ∈ horizonSet I.horizon := by
            rw [mem_horizonSet]; omega
          have hj_act : j ∈ activeTasksAt I σ (k + 1) := by
            rw [mem_activeTasksAt]; have := I.procTime_pos j; omega
          have hj₀_act : j₀ ∈ activeTasksAt I σ (k + 1) := by
            rw [mem_activeTasksAt]; omega
          have hjj₀ : j = j₀ :=
            hfeas.eq_of_mem_activeTasksAt hi_hor ((mem_energyTasksFinset I).mp hj)
              ((mem_energyTasksFinset I).mp hj₀) hj_act hj₀_act
          subst hjj₀
          have hge := (hbndR ab hab).1
          dsimp [k'] at hge
          exact hge
        · have him := Finset.mem_Icc.mp hi
          by_cases hik' : i ≤ k'
          · constructor
            · intro _ ab hab
              have hge := (hbndR ab hab).1
              omega
            · intro _
              exact ⟨j₀, hj₀, by omega, by dsimp [k'] at hik'; omega⟩
          · have hk'1 : i ∈ Finset.Icc (k' + 1) I.horizon := Finset.mem_Icc.mpr ⟨by omega, him.2⟩
            exact hcovR i hk'1
        · have hfilt_eq : (energyTasksFinset I).filter (fun j ↦ k ≤ σ j) =
              insert j₀ ((energyTasksFinset I).filter (fun j ↦ k' ≤ σ j)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hj, hge⟩
              by_cases hjj₀ : j = j₀
              · exact Or.inl hjj₀
              · exact Or.inr ⟨hj, hdisj_task j hj hjj₀ hge⟩
            · rintro (rfl | ⟨hj, hge⟩)
              · exact ⟨hj₀, by omega⟩
              · exact ⟨hj, by dsimp [k'] at hge; omega⟩
          have hj₀_not : j₀ ∉ (energyTasksFinset I).filter (fun j ↦ k' ≤ σ j) := by
            simp only [Finset.mem_filter, not_and]
            intro _; dsimp [k']; omega
          have hpR'_cost : pR'.energyCost I.energyCost = pR.energyCost I.energyCost :=
            statePathCast_energyCost I.energyCost _ _ pR
          rw [hfilt_eq, Finset.sum_insert hj₀_not, hcost_split I.energyCost, hpL_cost]
          rw [hpR'_cost] at hcostR
          linarith
      · push Not at hstart
        let laterTasks : Finset Task := (energyTasksFinset I).filter (fun j ↦ k < σ j)
        by_cases hlater : laterTasks.Nonempty
        · let k' : ℕ := laterTasks.inf' hlater σ
          obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hlater σ
          have hj₁_in : j₁ ∈ energyTasksFinset I := (Finset.mem_filter.mp hj₁_mem).1
          have hk_lt_σ1 : k < σ j₁ := (Finset.mem_filter.mp hj₁_mem).2
          have hk_lt_k' : k < k' := by dsimp [k']; rw [hj₁_eq]; exact hk_lt_σ1
          have hk'_eq_σ1 : σ j₁ = k' := hj₁_eq.symm
          have hp₁ := I.procTime_pos j₁
          have hk'_lt : k' < I.horizon := by
            have := hfeas.within_horizon j₁
            omega
          have hno_cover : ∀ j ∈ energyTasksFinset I, k' ≤ σ j ∨ σ j + I.procTime j ≤ k := by
            intro j hj
            rcases hclean j hj with hge | hle
            · have hk_lt_j : k < σ j := lt_of_le_of_ne hge (hstart j hj).symm
              left
              exact Finset.inf'_le σ (Finset.mem_filter.mpr ⟨hj, hk_lt_j⟩)
            · right; exact hle
          have htr_next : pRem.transAt (k' + 1) = (.proc, .proc) := by
            have hp_k1 := hp_proc j₁ hj₁_in (by omega) (k' + 1)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact hp_k1.2.2
          obtain ⟨seg0, pR, hcost_split, htrL, htrR⟩ :=
            statePath_split_proc_next hproc pRem k' hk_lt_k'.le hk'_lt htr_next
          let seg : StatePath I.diagram (spacesStateAt I.horizon k) k
              (spacesStateAt I.horizon k') k' :=
            statePathCast rfl (spacesStateAt_interior (by omega) hk'_lt).symm seg0
          have hseg_adm : SpacesSegAdmissible I.diagram I.horizon k k' seg := by
            refine ⟨fun hk0 ↦ ?_, fun hk'h ↦ absurd hk'h hk'_lt.ne⟩
            dsimp only [seg]
            rw [statePathCast_startsOff, StatePath.startsOff_iff]
            refine ⟨hk_lt_k', ?_⟩
            rw [htrL (k + 1) (by omega)]
            have hs := hk_start hk0 (hk0 ▸ hk_lt)
            simp only [StatePath.startsOff_iff] at hs
            simpa [hk0] using hs.2
          have hseg_ne_top : spacesSegCost I k k' ≠ ⊤ :=
            (spacesSegCost_ne_top_iff I).mpr ⟨seg, hseg_adm⟩
          have hseg_le : spacesSegCostReal I k k' ≤ seg0.energyCost I.energyCost := by
            have h := spacesSegCostReal_le_energyCost I seg hseg_adm
            simpa [seg, statePathCast_energyCost] using h
          have hclean' : ∀ j ∈ energyTasksFinset I, k' ≤ σ j ∨ σ j + I.procTime j ≤ k' := by
            intro j hj
            rcases hno_cover j hj with hge | hle
            · exact Or.inl hge
            · exact Or.inr (hle.trans hk_lt_k'.le)
          let pR' : StatePath I.diagram (spacesStateAt I.horizon k') k' .off I.horizon :=
            statePathCast (spacesStateAt_interior (by omega) hk'_lt).symm rfl pR
          have hpR'_end : k' < I.horizon → pR'.endsOff := fun _ ↦ by
            dsimp only [pR']
            rw [statePathCast_endsOff, StatePath.endsOff_iff]
            refine ⟨hk'_lt, ?_⟩
            rw [htrR I.horizon (by omega) le_rfl]
            exact (hk_end hk_lt).2
          have hpR'_proc : ∀ j ∈ energyTasksFinset I, k' ≤ σ j →
              ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), pR'.isProcInterval i := by
            intro j hj hge i hi
            have him := Finset.mem_Icc.mp hi
            have hrem := hp_proc j hj (by omega) i hi
            dsimp only [pR']
            rw [statePathCast_isProcInterval, StatePath.isProcInterval_iff]
            refine ⟨by omega, hrem.2.1, ?_⟩
            rw [htrR i (by omega) hrem.2.1]
            exact hrem.2.2
          have hd' : I.horizon - k' < d := by omega
          obtain ⟨gapsR, hpairR, hbndR, htaskR, hcovR, hcostR⟩ :=
            ih (I.horizon - k') hd' k' rfl hk'_lt.le hclean' pR' (fun hk'0 _ ↦ by omega)
              hpR'_end hpR'_proc
          refine ⟨(k, k') :: gapsR, ?_, ?_, ?_, ?_, ?_⟩
          · refine List.pairwise_cons.mpr ⟨fun ab hab ↦ ?_, hpairR⟩
            have hlt := htaskR j₁ hj₁_in hk'_eq_σ1 ab hab
            dsimp only
            omega
          · intro ab hab
            rcases List.mem_cons.mp hab with rfl | habR
            · exact ⟨le_rfl, hk_lt_k', hk'_lt.le, hseg_ne_top⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hbndR ab habR
              exact ⟨hk_lt_k'.le.trans h1, h2, h3, h4⟩
          · intro j hj hsk
            exact absurd hsk (hstart j hj)
          · intro i hi
            have him := Finset.mem_Icc.mp hi
            by_cases hik' : i ≤ k'
            · constructor
              · rintro ⟨j, hj, hi1, hi2⟩
                rcases hno_cover j hj with hge | hle
                · omega
                · omega
              · intro hnone
                exact absurd ⟨him.1, hik'⟩
                  (hnone (k, k') List.mem_cons_self)
            · have hi_rhs : i ∈ Finset.Icc (k' + 1) I.horizon :=
                Finset.mem_Icc.mpr ⟨by omega, him.2⟩
              constructor
              · intro hex ab hab
                rcases List.mem_cons.mp hab with rfl | habR
                · dsimp only; omega
                · exact (hcovR i hi_rhs).mp hex ab habR
              · intro hnone
                exact (hcovR i hi_rhs).mpr fun ab habR ↦
                  hnone ab (List.mem_cons_of_mem _ habR)
          · have hfilt_eq : (energyTasksFinset I).filter (fun j ↦ k ≤ σ j) =
                (energyTasksFinset I).filter (fun j ↦ k' ≤ σ j) := by
              ext j
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hj, hge⟩
                rcases hno_cover j hj with hge' | hle
                · exact ⟨hj, hge'⟩
                · have hp := I.procTime_pos j; omega
              · rintro ⟨hj, hge'⟩
                exact ⟨hj, by omega⟩
            have hpR'_cost : pR'.energyCost I.energyCost = pR.energyCost I.energyCost :=
              statePathCast_energyCost I.energyCost _ _ pR
            rw [hpR'_cost] at hcostR
            rw [hfilt_eq, List.map_cons, List.sum_cons, hcost_split I.energyCost]
            linarith
        · have hemp_later : laterTasks = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlater
          have hno_task_ge : ∀ j ∈ energyTasksFinset I, σ j + I.procTime j ≤ k := by
            intro j hj
            rcases hclean j hj with hge | hle
            · have hk_lt_j : k < σ j := lt_of_le_of_ne hge (hstart j hj).symm
              have hmem : j ∈ laterTasks := Finset.mem_filter.mpr ⟨hj, hk_lt_j⟩
              rw [hemp_later] at hmem
              exact absurd hmem (Finset.notMem_empty _)
            · exact hle
          let segEnd : StatePath I.diagram (spacesStateAt I.horizon k) k
              (spacesStateAt I.horizon I.horizon) I.horizon :=
            statePathCast rfl (spacesStateAt_horizon I.horizon).symm pRem
          have hadm : SpacesSegAdmissible I.diagram I.horizon k I.horizon segEnd := by
            refine ⟨fun hk0 ↦ ?_, fun _ ↦ ?_⟩
            · dsimp only [segEnd]
              rw [statePathCast_startsOff]
              exact hk_start hk0 (hk0 ▸ hk_lt)
            · dsimp only [segEnd]
              rw [statePathCast_endsOff]
              exact hk_end hk_lt
          have hseg_ne_top : spacesSegCost I k I.horizon ≠ ⊤ :=
            (spacesSegCost_ne_top_iff I).mpr ⟨segEnd, hadm⟩
          have hseg_le : spacesSegCostReal I k I.horizon ≤ pRem.energyCost I.energyCost := by
            have h := spacesSegCostReal_le_energyCost I segEnd hadm
            simpa [segEnd, statePathCast_energyCost] using h
          have hemp_filt : (energyTasksFinset I).filter (fun j ↦ k ≤ σ j) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hj hge
            have := hno_task_ge j hj
            have := I.procTime_pos j
            omega
          refine ⟨[(k, I.horizon)], List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
          · intro ab hab
            rw [List.mem_singleton.mp hab]
            exact ⟨le_rfl, hk_lt, le_rfl, hseg_ne_top⟩
          · intro j hj hsk
            exact absurd hsk (hstart j hj)
          · intro i hi
            have him := Finset.mem_Icc.mp hi
            constructor
            · rintro ⟨j, hj, hi1, hi2⟩
              have := hno_task_ge j hj
              omega
            · intro hnone
              exact absurd ⟨him.1, him.2⟩ (hnone (k, I.horizon) (List.mem_singleton_self _))
          · rw [hemp_filt, Finset.sum_empty, List.map_singleton, List.sum_singleton, zero_add]
            exact hseg_le

/-- **Gap decomposition extraction**: every fully feasible schedule-and-trajectory pair
`(σ, p)` (`IsFullFeasible I σ p`) with `T(proc, proc) = 1` admits an ordered SPACES gap
decomposition `gaps : List (ℕ × ℕ)` satisfying `IsGapDecomposition I σ gaps` whose
SPACES-reoptimized total energy cost is at most `p.energyCost I.energyCost`, while every
energy-intensive task `j` satisfies `1 ≤ σ j` and `σ j + I.procTime j < I.horizon`. -/
theorem exists_gapDecomposition_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    (∀ j ∈ energyTasksFinset I, 1 ≤ σ j ∧ σ j + I.procTime j < I.horizon) ∧
      ∃ gaps : List (ℕ × ℕ),
        IsGapDecomposition I σ gaps ∧
        (∑ j ∈ energyTasksFinset I, jobEnergyCost I j (σ j)) +
          (gaps.map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum ≤
            p.energyCost I.energyCost := by
  have hpos : 0 < I.horizon := hfeas.2.1.1
  have hbounds : ∀ j ∈ energyTasksFinset I, 1 ≤ σ j ∧ σ j + I.procTime j < I.horizon := by
    intro j hj
    have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
    have hp := I.procTime_pos j
    have hhor := hfeas.1.within_horizon j
    have h1 : 1 ≤ σ j := by
      by_contra h0
      have hs0 : σ j = 0 := by omega
      have hproc1 := hfeas.2.2.2 j hj_set 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hs_off := hfeas.2.1
      simp only [StatePath.startsOff_iff, StatePath.isProcInterval_iff, zero_add] at hs_off hproc1
      rw [hs_off.2] at hproc1
      cases hproc1.2.2
    have h2 : σ j + I.procTime j < I.horizon := by
      by_contra hge
      have hend : σ j + I.procTime j = I.horizon := by omega
      have hprocH := hfeas.2.2.2 j hj_set I.horizon
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have he_off := hfeas.2.2.1
      simp only [StatePath.endsOff_iff, StatePath.isProcInterval_iff] at he_off hprocH
      rw [he_off.2] at hprocH
      cases hprocH.2.2
    exact ⟨h1, h2⟩
  let p0 : StatePath I.diagram (spacesStateAt I.horizon 0) 0 .off I.horizon :=
    statePathCast (spacesStateAt_zero I.horizon).symm rfl p
  have hp0_start : 0 = 0 → 0 < I.horizon → p0.startsOff := fun _ _ ↦ by
    dsimp only [p0]; rw [statePathCast_startsOff]; exact hfeas.2.1
  have hp0_end : 0 < I.horizon → p0.endsOff := fun _ ↦ by
    dsimp only [p0]; rw [statePathCast_endsOff]; exact hfeas.2.2.1
  have hp0_proc : ∀ j ∈ energyTasksFinset I, 0 ≤ σ j →
      ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), p0.isProcInterval i := fun j hj _ i hi ↦ by
    dsimp only [p0]; rw [statePathCast_isProcInterval]
    exact hfeas.2.2.2 j ((mem_energyTasksFinset I).mp hj) i hi
  obtain ⟨gaps, hpair, hbnd, _, hcov, hcost⟩ :=
    exists_gapDecomposition_aux hproc hfeas.1 I.horizon 0 (Nat.sub_zero I.horizon) (Nat.zero_le _)
      (fun _ _ ↦ Or.inl (Nat.zero_le _)) p0 hp0_start hp0_end hp0_proc
  have hfilt : (energyTasksFinset I).filter (fun j ↦ 0 ≤ σ j) = energyTasksFinset I := by
    ext j; simp
  have hp0_cost : p0.energyCost I.energyCost = p.energyCost I.energyCost :=
    statePathCast_energyCost I.energyCost _ _ p
  rw [hfilt, hp0_cost] at hcost
  refine ⟨hbounds, gaps, ⟨hpair, fun ab hab ↦ ?_, fun i hi ↦ ?_⟩, hcost⟩
  · obtain ⟨_, h2, h3, h4⟩ := hbnd ab hab
    exact ⟨h2, h3, h4⟩
  · have hi' : i ∈ Finset.Icc (0 + 1) I.horizon := hi
    exact hcov i hi'

private lemma list_nodup_of_pairwise_lt {gaps : List (ℕ × ℕ)}
    (hpair : gaps.Pairwise (fun a b ↦ a.2 < b.1))
    (hlt : ∀ ab ∈ gaps, ab.1 < ab.2) : gaps.Nodup := by
  induction gaps with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih hpair.2 fun ab hab ↦ hlt ab (List.mem_cons_of_mem _ hab)⟩
    have h1 := hpair.1 a ha
    have h2 := hlt a (List.mem_cons_self)
    omega

private lemma disjoint_gap_intervals {gaps : List (ℕ × ℕ)}
    (hpair : gaps.Pairwise (fun a b ↦ a.2 < b.1))
    {ab₁ ab₂ : ℕ × ℕ} (h1 : ab₁ ∈ gaps) (h2 : ab₂ ∈ gaps) {i : ℕ}
    (hi1 : ab₁.1 + 1 ≤ i ∧ i ≤ ab₁.2) (hi2 : ab₂.1 + 1 ≤ i ∧ i ≤ ab₂.2) :
    ab₁ = ab₂ := by
  induction gaps with
  | nil => cases h1
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · have := hpair.1 ab₂ h2'; omega
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · have := hpair.1 ab₁ h1'; omega
      · exact ih hpair.2 h1' h2'

/-- **SPACES tiling completeness theorem**: from any fully feasible schedule-and-trajectory pair
`(σ, p)` (`IsFullFeasible I σ p`) with `T(proc, proc) = 1`, there exists a valid SPACES tiling
`(x, z)` satisfying `IsSpacesTiling I x z` such that `x j i = 1 ↔ i = σ j + 1` for every
energy-intensive task `j` and `spacesTilingTEC I x z ≤ p.energyCost I.energyCost`. -/
theorem exists_spacesTiling_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsSpacesTiling I x z ∧
      (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1) ∧
      spacesTilingTEC I x z ≤ p.energyCost I.energyCost := by
  classical
  obtain ⟨hbounds, gaps, hgap, hcost⟩ :=
    exists_gapDecomposition_of_isFullFeasible I hproc hfeas
  let x : Task → ℕ → ℝ := fun j i ↦ if i = σ j + 1 then 1 else 0
  let z : ℕ → ℕ → ℝ := fun l m ↦ if (l - 1, m - 1) ∈ gaps then 1 else 0
  have hx_bin : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i) :=
    fun _ _ _ _ ↦ Optimization.isBinary_ite _
  have hx_sum : ∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1 := by
    intro j hj
    have hmem : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
      have ⟨h1, h2⟩ := hbounds j hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (σ j + 1)]
    · simp [x]
    · intro i _ hne; simp [x, hne]
    · intro hnot; exact absurd hmem hnot
  have hx_bnd : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x j i = 1 → 2 ≤ i ∧ i + I.procTime j ≤ I.horizon := by
    intro j hj i _ hxi
    have hieq : i = σ j + 1 := by
      dsimp only [x] at hxi
      split_ifs at hxi with h
      · exact h
      · norm_num at hxi
    have ⟨h1, h2⟩ := hbounds j hj
    subst hieq
    exact ⟨by omega, by omega⟩
  have hz_bin : ∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      IsBinary (z l m) :=
    fun _ _ _ _ ↦ Optimization.isBinary_ite _
  have hz_adm : ∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤ := by
    intro l _ m _ hzm
    have hmem : (l - 1, m - 1) ∈ gaps := by
      dsimp only [z] at hzm
      split_ifs at hzm with h
      · exact h
      · norm_num at hzm
    exact (hgap.2.1 (l - 1, m - 1) hmem).2.2
  have hcov : ∀ i ∈ Finset.Icc 1 I.horizon,
      (∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
        ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1 := by
    intro i hi
    have him := Finset.mem_Icc.mp hi
    have hi_hor : i ∈ horizonSet I.horizon := (mem_horizonSet).mpr him
    have hx_row : ∀ j ∈ energyTasksFinset I,
        ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' =
          if σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j then 1 else 0 := by
      intro j _
      have hp := I.procTime_pos j
      have hin : σ j + 1 ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i ↔
          σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j := by
        simp only [Finset.mem_Icc, max_le_iff]; omega
      split_ifs with hwin
      · rw [Finset.sum_eq_single (σ j + 1)]
        · simp [x]
        · intro i' _ hne; simp [x, hne]
        · intro hnot; exact absurd (hin.mpr hwin) hnot
      · refine Finset.sum_eq_zero fun i' hi' ↦ ?_
        have hne : i' ≠ σ j + 1 := fun heq ↦ hwin (hin.mp (heq ▸ hi'))
        simp [x, hne]
    by_cases hcov_j : ∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j
    · obtain ⟨j₀, hj₀, h1, h2⟩ := hcov_j
      have huniq : ∀ j ∈ energyTasksFinset I,
          σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j → j = j₀ := fun j hj ⟨ha, hb⟩ ↦ by
        exact hfeas.1.eq_of_mem_activeTasksAt hi_hor ((mem_energyTasksFinset I).mp hj)
          ((mem_energyTasksFinset I).mp hj₀) ((mem_activeTasksAt I σ).mpr ⟨ha, hb⟩)
          ((mem_activeTasksAt I σ).mpr ⟨h1, h2⟩)
      have hsum_x : ∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 1 := by
        rw [Finset.sum_eq_single j₀]
        · rw [hx_row j₀ hj₀]; simp [h1, h2]
        · intro j hj hne
          rw [hx_row j hj]
          split_ifs with h
          · exact absurd (huniq j hj h) hne
          · rfl
        · intro hnot; exact absurd hj₀ hnot
      have hno_gap := (hgap.2.2 i hi).mp ⟨j₀, hj₀, h1, h2⟩
      have hsum_z : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ ?_
        have hlm := Finset.mem_Icc.mp hl
        have hmm := Finset.mem_Icc.mp hm
        dsimp only [z]
        split_ifs with hmem
        · exact absurd ⟨by omega, by omega⟩ (hno_gap (l - 1, m - 1) hmem)
        · rfl
      rw [hsum_x, hsum_z, add_zero]
    · have hsum_x : ∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hx_row j hj]
        split_ifs with h
        · exact absurd ⟨j, hj, h⟩ hcov_j
        · rfl
      have hex_gap : ∃ ab ∈ gaps, ab.1 + 1 ≤ i ∧ i ≤ ab.2 := by
        by_contra hnone; push Not at hnone
        exact hcov_j ((hgap.2.2 i hi).mpr fun ab hab ⟨h1, h2⟩ ↦
          Nat.not_le_of_lt (hnone ab hab h1) h2)
      obtain ⟨ab₀, hab₀_mem, hab₀_1, hab₀_2⟩ := hex_gap
      have hab₀_bnd := hgap.2.1 ab₀ hab₀_mem
      have huniq_lm : ∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
          (l - 1, m - 1) ∈ gaps → l = ab₀.1 + 1 ∧ m = ab₀.2 + 1 := by
        intro l hl m hm hmem
        have hlm := Finset.mem_Icc.mp hl
        have hmm := Finset.mem_Icc.mp hm
        have heq := disjoint_gap_intervals hgap.1 hmem hab₀_mem
          ⟨by omega, by omega⟩ ⟨hab₀_1, hab₀_2⟩
        have hb := hgap.2.1 (l - 1, m - 1) hmem
        have h1 : l - 1 = ab₀.1 := congrArg Prod.fst heq
        have h2 : m - 1 = ab₀.2 := congrArg Prod.snd heq
        omega
      have hl₀_mem : ab₀.1 + 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm₀_mem : ab₀.2 + 1 ∈ Finset.Icc (i + 1) (I.horizon + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_z : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1 := by
        rw [Finset.sum_eq_single (ab₀.1 + 1)]
        · rw [Finset.sum_eq_single (ab₀.2 + 1)]
          · simp [z, hab₀_mem]
          · intro m hm hne
            dsimp only [z]
            split_ifs with hmem
            · exact absurd (huniq_lm _ hl₀_mem m hm hmem).2 hne
            · rfl
          · intro hnot; exact absurd hm₀_mem hnot
        · intro l hl hne
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          dsimp only [z]
          split_ifs with hmem
          · exact absurd (huniq_lm l hl m hm hmem).1 hne
          · rfl
        · intro hnot; exact absurd hl₀_mem hnot
      rw [hsum_x, hsum_z, zero_add]
  have htec : spacesTilingTEC I x z ≤ p.energyCost I.energyCost := by
    rw [spacesTilingTEC_def]
    have hsum_j : ∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
        jobEnergyCost I j (i - 1) * x j i =
        ∑ j ∈ energyTasksFinset I, jobEnergyCost I j (σ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmem : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
        have ⟨h1, h2⟩ := hbounds j hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (σ j + 1)]
      · simp [x]
      · intro i _ hne; simp [x, hne]
      · intro hnot; exact absurd hmem hnot
    have hnodup : gaps.Nodup :=
      list_nodup_of_pairwise_lt hgap.1 fun ab hab ↦ (hgap.2.1 ab hab).1
    have hsum_z : ∑ l ∈ Finset.Icc 1 I.horizon,
        ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          spacesSegCostReal I (l - 1) (m - 1) * z l m =
        (gaps.map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum := by
      let S : Finset (ℕ × ℕ) :=
        (Finset.Icc 1 I.horizon).biUnion fun l ↦
          (Finset.Icc (l + 1) (I.horizon + 1)).map
            ⟨fun m ↦ (l, m), fun m₁ m₂ h ↦ (Prod.ext_iff.mp h).2⟩
      have hS_eq : ∑ l ∈ Finset.Icc 1 I.horizon,
          ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
            spacesSegCostReal I (l - 1) (m - 1) * z l m =
          ∑ lm ∈ S, spacesSegCostReal I (lm.1 - 1) (lm.2 - 1) * z lm.1 lm.2 := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_map]
          rfl
        · intro l₁ _ l₂ _ hne s hs₁ hs₂ p hp
          rcases Finset.mem_map.mp (hs₁ hp) with ⟨m₁, _, h₁⟩
          rcases Finset.mem_map.mp (hs₂ hp) with ⟨m₂, _, h₂⟩
          change (l₁, m₁) = p at h₁
          change (l₂, m₂) = p at h₂
          have heq : (l₁, m₁) = (l₂, m₂) := h₁.trans h₂.symm
          exact absurd (Prod.ext_iff.mp heq).1 hne
      let fShift : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun ab ↦ (ab.1 + 1, ab.2 + 1), fun a b h ↦ by
          dsimp only at h
          have h1 := (Prod.ext_iff.mp h).1
          have h2 := (Prod.ext_iff.mp h).2
          ext <;> omega⟩
      have hsub : gaps.toFinset.map fShift ⊆ S := by
        intro lm hlm
        rcases Finset.mem_map.mp hlm with ⟨ab, hab, rfl⟩
        have hab_mem : ab ∈ gaps := List.mem_toFinset.mp hab
        have hb := hgap.2.1 ab hab_mem
        rw [Finset.mem_biUnion]
        refine ⟨ab.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Finset.mem_map]
        exact ⟨ab.2 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      rw [hS_eq, ← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hlist : (gaps.map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum =
            ∑ ab ∈ gaps.toFinset, spacesSegCostReal I ab.1 ab.2 := by
          rw [List.sum_toFinset _ hnodup]
        rw [hlist]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hab_mem : ab ∈ gaps := List.mem_toFinset.mp hab
        change spacesSegCostReal I (ab.1 + 1 - 1) (ab.2 + 1 - 1) * z (ab.1 + 1) (ab.2 + 1) =
          spacesSegCostReal I ab.1 ab.2
        simp [z, hab_mem]
      · intro lm hlm hnot
        dsimp only [z]
        split_ifs with hmem
        · exfalso
          apply hnot
          rcases Finset.mem_biUnion.mp hlm with ⟨l, hl, hlm'⟩
          rcases Finset.mem_map.mp hlm' with ⟨m, hm, heq⟩
          have hl_m := Finset.mem_Icc.mp hl
          have hm_m := Finset.mem_Icc.mp hm
          change (l, m) = lm at heq
          subst heq
          rw [Finset.mem_map]
          refine ⟨(l - 1, m - 1), List.mem_toFinset.mpr hmem, ?_⟩
          change (l - 1 + 1, m - 1 + 1) = (l, m)
          ext <;> dsimp only <;> omega
        · rw [mul_zero]
    linarith
  refine ⟨x, z, ⟨hx_bin, hx_sum, hx_bnd, hz_bin, hz_adm, hcov⟩, ?_, htec⟩
  intro j _ i _
  by_cases h : i = σ j + 1 <;> simp [x, h]

end GapExtraction

end Papers.arxiv_2601_06542
