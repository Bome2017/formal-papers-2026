module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "Subsumption-Free
   Private-Pivot Learning in Resolvable Network-Based SAT Solving", arXiv:2609.34880,
   https://arxiv.org/abs/2609.34880, DOI: https://doi.org/10.4204/EPTCS.452.3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34880.Algorithm

/-!
# Worked Paper Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes all concrete worked examples from Sections 1 and 4 of `arXiv:2609.34880`
together with intended-domain joint non-vacuity checks for the main solver theorems:

- Example 1 (`example_intro_miniature` and `example_eliminating_distribution`): `B₁ = {1, 2}`,
  `B₂ = {3, 4}`, `C = {1, 3}`, `(G, H) = ({1, 3}, {5})`, giving `B_new = {2, 4, 5}`, old-white
  non-subsumption, and elimination of `C` from `DNF(W_t ∪ {B_new})`.
- Example 2 (`example_subsumption_free_step`): three disjoint white tails `B₁ = {1, 2}`,
  `B₂ = {3, 4}`, `B₃ = {5, 6}`, `C = {1, 3, 5}`, `(G, H) = ({1, 3}, {7, 8})`, giving
  `B_new = {2, 4, 7, 8}`.
- Example 3 (`example_falsification_condition_needed`): non-`C`-falsified mixed reach
  `({1}, {3, 4})` with `H ∩ C = {3} ≠ ∅` yields `B_new = {2, 3, 4}` subsumed by `B₂ = {3, 4}`.
- Intended-domain non-vacuity (`intended_domain_nonvacuity`): concrete satisfiable and
  unsatisfiable resolvable networks exercising white, black, mixed reaches, `DNF(W)`,
  subsumption-free private-pivot learning, and `snapshotSolver`.

## Main declarations

- `Papers.arxiv_2609_34880.example_intro_miniature`
- `Papers.arxiv_2609_34880.example_eliminating_distribution`
- `Papers.arxiv_2609_34880.example_subsumption_free_step`
- `Papers.arxiv_2609_34880.example_falsification_condition_needed`
- `Papers.arxiv_2609_34880.intended_domain_nonvacuity`

## Source correspondence

- `rn_subsumption_free_draft_v4.0.tex`, Section 1 (Example "The
  key idea in miniature"), Section 4 (Example "A subsumption-free private-pivot step", Example
  "Why the falsification condition is needed", Example "Eliminating the generating distribution").

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34880

private lemma isMinimalTransversal_of_bijection {V : Type*} [DecidableEq V]
    {W : Finset (Finset V)} {C : Finset V}
    (htr : W.IsTransversal C)
    (hpriv : ∀ c ∈ C, ∃ B ∈ W, B ∩ C = {c}) :
    W.IsMinimalTransversal C := by
  refine ⟨htr, fun C' hssub hC'tr ↦ ?_⟩
  obtain ⟨c, hcC, hcC'⟩ := Finset.not_subset.mp (fun h ↦ hssub.not_subset h)
  obtain ⟨B, hBW, hBC⟩ := hpriv c hcC
  obtain ⟨x, hx⟩ := hC'tr B hBW
  rw [Finset.mem_inter] at hx
  have hx_inter : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨hx.2, hssub.subset hx.1⟩
  rw [hBC, Finset.mem_singleton] at hx_inter
  exact hcC' (hx_inter ▸ hx.1)

/-- **Introductory Example & Eliminating the Generating Distribution (Sections 1 & 4).**
For `B₁ = {1, 2}`, `B₂ = {3, 4}`, `C = {1, 3}`, and `C`-falsified mixed reach `({1, 3}, {5})`,
private-pivot learning produces `B_new = {2, 4, 5}` disjoint from `C`, subsumed by neither `B₁`
nor `B₂`, and satisfying `C ∉ (N ∪ {(Source, B_new)}).dnf`. -/
theorem example_intro_miniature :
    let N : ResolvableNetwork (Fin 6) :=
      { subnetworks := {{1, 2}, {3, 4}, {1, 3}, {5}}
        reaches := {Reach.white {1, 2}, Reach.white {3, 4}, Reach.mixed {1, 3} {5}}
        nonempty_of_mem_subnetworks := fun S hS ↦ by revert S hS; decide
        valid_of_mem_reaches := fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · simp
          · simp
          · exact ⟨by simp, by simp, by decide⟩ }
    let C : Finset (Fin 6) := {1, 3}
    let witness : Fin 6 → Finset (Fin 6) := fun g ↦ if g = 1 then {1, 2} else {3, 4}
    let Bnew := privatePivotTail {1, 3} {5} witness
    C ∈ N.dnf ∧
    (Reach.mixed {1, 3} {5}).IsCFalsified C ∧
    (∀ g ∈ ({1, 3} : Finset (Fin 6)), witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) ∧
    Bnew = {2, 4, 5} ∧
    Bnew ∩ C = ∅ ∧
    (∀ B ∈ N.whiteTails, ¬ (Reach.white B).Subsumes (Reach.white Bnew)) := by
  intro N C witness Bnew
  have hW : N.whiteTails = {{1, 2}, {3, 4}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hwit : ∀ g ∈ ({1, 3} : Finset (Fin 6)),
      witness g ∈ N.whiteTails ∧ witness g ∩ C = {g} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rw [hW]
      exact ⟨by simp [witness], by decide⟩
    · rw [hW]
      exact ⟨by simp [witness], by decide⟩
  have hC : C ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff]
    refine isMinimalTransversal_of_bijection ?_ fun c hc ↦ ?_
    · rw [hW]
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨1, by simp [C]⟩
      · exact ⟨3, by simp [C]⟩
    · exact ⟨witness c, (hwit c hc).1, (hwit c hc).2⟩
  have hfals : (Reach.mixed {1, 3} {5}).IsCFalsified C := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨Finset.Subset.rfl, by decide⟩
  have hBnew_eq : Bnew = {2, 4, 5} := by decide
  refine ⟨hC, hfals, hwit, hBnew_eq, by decide, fun B hB ↦ ?_⟩
  exact not_white_subsumes_privatePivotTail hC (by simp [N]) hfals hwit hB

/-- **Example (Eliminating the generating distribution, Section 4).** Continuing the introductory
example, adding `B_new = {2, 4, 5}` removes `C = {1, 3}` from `DNF(W_t ∪ {B_new})`. -/
theorem example_eliminating_distribution :
    let N : ResolvableNetwork (Fin 6) :=
      { subnetworks := {{1, 2}, {3, 4}, {1, 3}, {5}}
        reaches := {Reach.white {1, 2}, Reach.white {3, 4}, Reach.mixed {1, 3} {5}}
        nonempty_of_mem_subnetworks := fun S hS ↦ by revert S hS; decide
        valid_of_mem_reaches := fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · simp
          · simp
          · exact ⟨by simp, by simp, by decide⟩ }
    let witness : Fin 6 → Finset (Fin 6) := fun g ↦ if g = 1 then {1, 2} else {3, 4}
    let Bnew := privatePivotTail {1, 3} {5} witness
    ({1, 3} : Finset (Fin 6)) ∉ (N.addWhiteTails {Bnew} (fun B hB ↦ by
      rw [Finset.mem_singleton.mp hB]
      exact privatePivotTail_nonempty (by simp) (by decide))).dnf := by
  intro N witness Bnew
  have hW : N.whiteTails = {{1, 2}, {3, 4}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hwit : ∀ g ∈ ({1, 3} : Finset (Fin 6)),
      witness g ∈ N.whiteTails ∧ witness g ∩ {1, 3} = {g} := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rw [hW]; exact ⟨by simp [witness], by decide⟩
    · rw [hW]; exact ⟨by simp [witness], by decide⟩
  have hfals : (Reach.mixed {1, 3} {5}).IsCFalsified ({1, 3} : Finset (Fin 6)) := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨Finset.Subset.rfl, by decide⟩
  exact not_mem_dnf_addWhiteTails_singleton (N := N) (C := {1, 3})
    (G := {1, 3}) (H := {5}) (witness := witness) (by simp [N]) hfals hwit

/-- **Example (A subsumption-free private-pivot step, Section 4).**
For `B₁ = {1, 2}`, `B₂ = {3, 4}`, `B₃ = {5, 6}`, `C = {1, 3, 5}`, and `({1, 3}, {7, 8})`,
private-pivot learning yields `B_new = {2, 4, 7, 8}` with `B_new ∩ C = ∅`, and no old white
reach subsumes `(Source, B_new)`. -/
theorem example_subsumption_free_step :
    let N : ResolvableNetwork (Fin 9) :=
      { subnetworks := {{1, 2}, {3, 4}, {5, 6}, {1, 3}, {7, 8}}
        reaches := {Reach.white {1, 2}, Reach.white {3, 4}, Reach.white {5, 6},
          Reach.mixed {1, 3} {7, 8}}
        nonempty_of_mem_subnetworks := fun S hS ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp
        valid_of_mem_reaches := fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact ⟨by simp, by simp, by decide⟩ }
    let C : Finset (Fin 9) := {1, 3, 5}
    let witness : Fin 9 → Finset (Fin 9) := fun g ↦
      if g = 1 then {1, 2} else if g = 3 then {3, 4} else {5, 6}
    let Bnew := privatePivotTail {1, 3} {7, 8} witness
    C ∈ N.dnf ∧
    (Reach.mixed {1, 3} {7, 8}).IsCFalsified C ∧
    Bnew = {2, 4, 7, 8} ∧
    Bnew ∩ C = ∅ ∧
    (∀ B ∈ N.whiteTails, ¬ (Reach.white B).Subsumes (Reach.white Bnew)) := by
  intro N C witness Bnew
  have hW : N.whiteTails = {{1, 2}, {3, 4}, {5, 6}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hwit3 : ∀ g ∈ C, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g} := by
    intro g hg
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · rw [hW]; exact ⟨by simp [witness], by decide⟩
    · rw [hW]; exact ⟨by simp [witness], by decide⟩
    · rw [hW]; exact ⟨by simp [witness], by decide⟩
  have hC : C ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff]
    refine isMinimalTransversal_of_bijection ?_ fun c hc ↦ ?_
    · rw [hW]
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl | rfl
      · exact ⟨1, by simp [C]⟩
      · exact ⟨3, by simp [C]⟩
      · exact ⟨5, by simp [C]⟩
    · exact ⟨witness c, (hwit3 c hc).1, (hwit3 c hc).2⟩
  have hfals : (Reach.mixed {1, 3} {7, 8}).IsCFalsified C := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨by decide, by decide⟩
  have hwit : ∀ g ∈ ({1, 3} : Finset (Fin 9)), witness g ∈ N.whiteTails ∧ witness g ∩ C = {g} :=
    fun g hg ↦ hwit3 g (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [C])
  refine ⟨hC, hfals, by decide, by decide, fun B hB ↦ ?_⟩
  exact not_white_subsumes_privatePivotTail hC (by simp [N]) hfals hwit hB

/-- **Example (Why the falsification condition is needed, Section 4).**
For `B₁ = {1, 2}`, `B₂ = {3, 4}`, `C = {1, 3}`, and the mixed reach `({1}, {3, 4})`, we have
`{1} ⊆ C` but `{3, 4} ∩ C = {3} ≠ ∅`, so the reach is not `C`-falsified. Constructing
`B_new = (B₁ ∪ {3, 4}) \ {1} = {2, 3, 4}` yields a white reach subsumed by `B₂ = {3, 4}`. -/
theorem example_falsification_condition_needed :
    let N : ResolvableNetwork (Fin 5) :=
      { subnetworks := {{1, 2}, {3, 4}, {1}}
        reaches := {Reach.white {1, 2}, Reach.white {3, 4}, Reach.mixed {1} {3, 4}}
        nonempty_of_mem_subnetworks := fun S hS ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl <;> simp
        valid_of_mem_reaches := fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · simp
          · simp
          · exact ⟨by simp, by simp, by decide⟩ }
    let C : Finset (Fin 5) := {1, 3}
    let witness : Fin 5 → Finset (Fin 5) := fun _ ↦ {1, 2}
    let Bnew := privatePivotTail {1} {3, 4} witness
    C ∈ N.dnf ∧
    ¬ (Reach.mixed {1} {3, 4}).IsCFalsified C ∧
    Bnew = {2, 3, 4} ∧
    (Reach.white {3, 4}).Subsumes (Reach.white Bnew) := by
  intro N C witness Bnew
  have hW : N.whiteTails = {{1, 2}, {3, 4}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hC : C ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff]
    refine isMinimalTransversal_of_bijection ?_ fun c hc ↦ ?_
    · rw [hW]
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨1, by simp [C]⟩
      · exact ⟨3, by simp [C]⟩
    · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [hW]; exact ⟨{1, 2}, by simp, by decide⟩
      · rw [hW]; exact ⟨{3, 4}, by simp, by decide⟩
  refine ⟨hC, ?_, by decide, ?_⟩
  · rw [Reach.isCFalsified_mixed_iff]
    intro ⟨_, hdisj⟩
    have h3 : (3 : Fin 5) ∈ ({3, 4} : Finset (Fin 5)) ∩ C := by simp [C]
    rw [hdisj] at h3
    exact Finset.notMem_empty _ h3
  · rw [Reach.white_subsumes_white_iff]
    decide

/-- **Intended-domain joint non-vacuity check.** Exhibits a concrete satisfiable resolvable
network `N_sat` (`Fin 3`, with white, mixed, and black reaches and non-unit tails) and a concrete
unit-free unsatisfiable resolvable network `N_unsat` (`Fin 4`, with no unit white or unit black
reaches, requiring mixed-reach private-pivot refinement before all token distributions become
black-blocked), verifying `toDigraph.IsLoopless` and `snapshotSolver` on both. -/
theorem intended_domain_nonvacuity :
    ∃ (Nsat : ResolvableNetwork (Fin 3)) (Nunsat : ResolvableNetwork (Fin 4)),
      Nsat.toDigraph.IsLoopless ∧
      Nsat.whiteTails.Nonempty ∧ Nsat.blackHeads.Nonempty ∧ Nsat.mixedPairs.Nonempty ∧
      Nsat.snapshotSolver = true ∧ Nsat.IsSatisfiable ∧
      Nunsat.toDigraph.IsLoopless ∧
      (∀ u : Fin 4, Reach.white {u} ∉ Nunsat.reaches ∧ Reach.black {u} ∉ Nunsat.reaches) ∧
      Nunsat.whiteTails.Nonempty ∧ Nunsat.blackHeads.Nonempty ∧ Nunsat.mixedPairs.Nonempty ∧
      Nunsat.snapshotSolver = false ∧ ¬ Nunsat.IsSatisfiable := by
  let Nsat : ResolvableNetwork (Fin 3) :=
    { subnetworks := {{0, 1}, {1, 2}, {0}, {2}}
      reaches := {Reach.white {0, 1}, Reach.mixed {0} {2}, Reach.black {1, 2}}
      nonempty_of_mem_subnetworks := fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> simp
      valid_of_mem_reaches := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · simp
        · exact ⟨by simp, by simp, by decide⟩
        · simp }
  let Nunsat : ResolvableNetwork (Fin 4) :=
    { subnetworks := {{0, 1}, {0}, {1}, {2}, {3}, {2, 3}}
      reaches := {Reach.white {0, 1}, Reach.mixed {0} {2}, Reach.mixed {0} {3},
        Reach.mixed {1} {2}, Reach.mixed {1} {3}, Reach.black {2, 3}}
      nonempty_of_mem_subnetworks := fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      valid_of_mem_reaches := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact ⟨by simp, by simp, by decide⟩
        · exact ⟨by simp, by simp, by decide⟩
        · exact ⟨by simp, by simp, by decide⟩
        · exact ⟨by simp, by simp, by decide⟩
        · simp }
  have hsat : Nsat.IsSatisfiable := by
    refine ⟨fun v ↦ v == 0 || v == 2, ResolvableNetwork.eval_eq_true_iff.mpr fun r hr ↦ ?_⟩
    simp only [Nsat, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  have hunsat : ¬ Nunsat.IsSatisfiable := by
    rintro ⟨α, hα⟩
    have h01 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.white {0, 1}) (by simp [Nunsat])
    have h02 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.mixed {0} {2}) (by simp [Nunsat])
    have h03 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.mixed {0} {3}) (by simp [Nunsat])
    have h12 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.mixed {1} {2}) (by simp [Nunsat])
    have h13 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.mixed {1} {3}) (by simp [Nunsat])
    have h23 := (ResolvableNetwork.eval_eq_true_iff.mp hα) (.black {2, 3}) (by simp [Nunsat])
    simp only [Reach.eval_white_eq_true_iff, Reach.eval_mixed_eq_true_iff,
      Reach.eval_black_eq_true_iff] at h01 h02 h03 h12 h13 h23
    obtain ⟨a, ha23, hαa⟩ := h23
    rcases h01 with ⟨b, hb01, hαb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb01 ha23
    rcases hb01 with rfl | rfl
    · have h2 := h02 (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hαb)
      have h3 := h03 (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hαb)
      obtain ⟨c₂, hc₂, hαc₂⟩ := h2
      obtain ⟨c₃, hc₃, hαc₃⟩ := h3
      rw [Finset.mem_singleton.mp hc₂] at hαc₂
      rw [Finset.mem_singleton.mp hc₃] at hαc₃
      rcases ha23 with rfl | rfl <;> simp_all
    · have h2 := h12 (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hαb)
      have h3 := h13 (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hαb)
      obtain ⟨c₂, hc₂, hαc₂⟩ := h2
      obtain ⟨c₃, hc₃, hαc₃⟩ := h3
      rw [Finset.mem_singleton.mp hc₂] at hαc₂
      rw [Finset.mem_singleton.mp hc₃] at hαc₃
      rcases ha23 with rfl | rfl <;> simp_all
  have hunitfree :
      ∀ u : Fin 4, Reach.white {u} ∉ Nunsat.reaches ∧ Reach.black {u} ∉ Nunsat.reaches := by
    intro u
    fin_cases u <;> (dsimp only [Nunsat]; decide)
  have hsat_solver : Nsat.snapshotSolver = true :=
    (ResolvableNetwork.snapshotSolver_eq_true_iff Nsat).mpr hsat
  have hunsat_solver : Nunsat.snapshotSolver = false :=
    Bool.eq_false_iff.mpr fun ht ↦
      hunsat ((ResolvableNetwork.snapshotSolver_eq_true_iff Nunsat).mp ht)
  refine ⟨Nsat, Nunsat, Nsat.toDigraph_isLoopless,
    ⟨{0, 1}, ResolvableNetwork.mem_whiteTails_iff.mpr (by simp [Nsat])⟩,
    ⟨{1, 2}, ResolvableNetwork.mem_blackHeads_iff.mpr (by simp [Nsat])⟩,
    ⟨({0}, {2}), ResolvableNetwork.mem_mixedPairs_iff.mpr (by simp [Nsat])⟩,
    hsat_solver, hsat, Nunsat.toDigraph_isLoopless, hunitfree,
    ⟨{0, 1}, ResolvableNetwork.mem_whiteTails_iff.mpr (by simp [Nunsat])⟩,
    ⟨{2, 3}, ResolvableNetwork.mem_blackHeads_iff.mpr (by simp [Nunsat])⟩,
    ⟨({0}, {2}), ResolvableNetwork.mem_mixedPairs_iff.mpr (by simp [Nunsat])⟩,
    hunsat_solver, hunsat⟩

end Papers.arxiv_2609_34880
