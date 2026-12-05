module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharareh Alipour, Ermiya Farokhnejad,
   "Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity
   Graphs", arXiv:2606.15411, https://arxiv.org/abs/2606.15411. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15411.Analysis

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Concrete Non-Vacuity and Sharpness Witnesses

This module constructs non-degenerate intended-domain witnesses verifying that all definitions
and main theorem hypotheses in `Papers.arxiv_2606_15411` are jointly inhabited and sharp:

- `hasArboricityLe_completeGraph_fin_four_two`, `not_hasArboricityLe_completeGraph_fin_four_one`,
  and `arboricity_completeGraph_fin_four`: `K_4` has arboricity exactly `2` (positive + negative
  sharpness witness for `HasArboricityLe` and `arboricity`).
- `dominationNumber_completeGraph_fin_four` and `dominationNumber_cycleGraph_four`: exact
  domination numbers `γ(K_4) = 1` and `γ(C_4) = 2`.
- `thm_main1_nonvacuous` and `thm_mainn_nonvacuous`: joint non-vacuity of all hypotheses and
  conclusions of Theorem 1.2 (`thm:main1`) and Theorem 1.1 (`thm:mainn`) on `K_4` (`Δ = 3`,
  `α = 2`, `γ = 1`) with a port numbering.
-/

public section

namespace Papers.arxiv_2606_15411

open Cslib.Distributed.LocalGraph

section ConcreteWitnesses

/-- First spanning tree of `K_4`: the path `0 — 1 — 2 — 3`. -/
private def k4Tree0 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)

/-- Second spanning tree of `K_4`: the path `2 — 0 — 3 — 1`. -/
private def k4Tree1 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

private theorem k4Tree0_isAcyclic : k4Tree0.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin 4 ↦ x.1) ?_
  simp only [k4Tree0, SimpleGraph.fromRel_adj]
  decide

private theorem k4Tree1_isAcyclic : k4Tree1.IsAcyclic := by
  let ord : Fin 4 → ℕ := ![1, 3, 0, 2]
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq ord ?_
  simp only [k4Tree1, SimpleGraph.fromRel_adj, ord]
  decide

/-- Positive witness: `K_4` decomposes into `2` edge-disjoint spanning forests. -/
theorem hasArboricityLe_completeGraph_fin_four_two :
    HasArboricityLe (⊤ : SimpleGraph (Fin 4)) 2 := by
  rw [hasArboricityLe_iff]
  refine ⟨fun i : Fin 2 ↦ if i.1 = 0 then k4Tree0 else k4Tree1, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact k4Tree0_isAcyclic
    · exact k4Tree1_isAcyclic
  · intro _
    exact le_top
  · apply le_antisymm
    · exact le_top
    · intro u v huv
      rw [SimpleGraph.iSup_adj]
      have hcases : k4Tree0.Adj u v ∨ k4Tree1.Adj u v := by
        simp only [k4Tree0, k4Tree1, SimpleGraph.fromRel_adj, SimpleGraph.top_adj] at huv ⊢
        revert u v huv
        decide
      rcases hcases with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hei hej
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · simp only [↓reduceIte, one_ne_zero, k4Tree0, k4Tree1, SimpleGraph.fromRel_adj] at hei hej
        revert u v hei hej
        decide
      · simp only [↓reduceIte, one_ne_zero, k4Tree0, k4Tree1, SimpleGraph.fromRel_adj] at hei hej
        revert u v hei hej
        decide
      · exact hij rfl

/-- Negative sharpness witness: `K_4` does not have arboricity at most `1` (it has `6 > 3`
edges). -/
theorem not_hasArboricityLe_completeGraph_fin_four_one :
    ¬ HasArboricityLe (⊤ : SimpleGraph (Fin 4)) 1 := by
  intro h
  have hbound := card_inducedEdgeFinset_le_mul_sub_one h (U := Finset.univ) Finset.univ_nonempty
  have hcard : (inducedEdgeFinset (⊤ : SimpleGraph (Fin 4)) Finset.univ).card = 6 := by
    have heq : inducedEdgeFinset (⊤ : SimpleGraph (Fin 4)) Finset.univ =
        (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
      ext e
      rw [mem_inducedEdgeFinset, SimpleGraph.mem_edgeFinset]
      simp
    rw [heq]
    decide
  rw [hcard] at hbound
  simp at hbound

/-- Exact arboricity witness: `α(K_4) = 2`. -/
theorem arboricity_completeGraph_fin_four :
    arboricity (⊤ : SimpleGraph (Fin 4)) = 2 := by
  have hle : arboricity (⊤ : SimpleGraph (Fin 4)) ≤ 2 :=
    hasArboricityLe_iff_arboricity_le.mp hasArboricityLe_completeGraph_fin_four_two
  have hgt : ¬ arboricity (⊤ : SimpleGraph (Fin 4)) ≤ 1 := by
    rw [← hasArboricityLe_iff_arboricity_le]
    exact not_hasArboricityLe_completeGraph_fin_four_one
  omega

/-- Exact domination number of `K_4`: `γ(K_4) = 1`. -/
theorem dominationNumber_completeGraph_fin_four :
    dominationNumber (⊤ : SimpleGraph (Fin 4)) = 1 := by
  have hle : dominationNumber (⊤ : SimpleGraph (Fin 4)) ≤ 1 := by
    have hdom :
        (⊤ : SimpleGraph (Fin 4)).IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro v
      by_cases hv : v = 0
      · exact Or.inl (by simp [hv])
      · exact Or.inr ⟨0, by simp, hv⟩
    exact (dominationNumber_le_card hdom).trans (by simp)
  have hge : 1 ≤ dominationNumber (⊤ : SimpleGraph (Fin 4)) := by
    obtain ⟨D, hD, hcard⟩ :=
      exists_isDominatingSet_card_eq_dominationNumber (⊤ : SimpleGraph (Fin 4))
    have hne : (D : Set (Fin 4)).Nonempty := hD.nonempty
    have hpos : 0 < D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)
    omega
  omega

/-- Exact domination number of the 4-cycle `C_4`: `γ(C_4) = 2`. -/
theorem dominationNumber_cycleGraph_four :
    dominationNumber (SimpleGraph.cycleGraph 4) = 2 := by
  have hle : dominationNumber (SimpleGraph.cycleGraph 4) ≤ 2 := by
    have hdom : (SimpleGraph.cycleGraph 4).IsDominatingSet
        (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      decide
    exact (dominationNumber_le_card hdom).trans (by decide)
  have hge : 2 ≤ dominationNumber (SimpleGraph.cycleGraph 4) := by
    obtain ⟨D, hD, hcard⟩ :=
      exists_isDominatingSet_card_eq_dominationNumber (SimpleGraph.cycleGraph 4)
    rw [← hcard]
    by_contra hlt
    have hle1 : D.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨x, hx⟩
    have hxdom : (SimpleGraph.cycleGraph 4).IsDominatingSet
        (({x} : Finset (Fin 4)) : Set (Fin 4)) :=
      hD.mono (Finset.coe_subset.mpr hx)
    have hnot : ∀ y : Fin 4, ¬ (SimpleGraph.cycleGraph 4).IsDominatingSet
        (({y} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro y
      rw [SimpleGraph.isDominatingSet_iff]
      fin_cases y <;> decide
    exact hnot x hxdom
  omega

/-- Joint non-vacuity witness for Theorem 1.2 (`thm:main1`) on `K_4` (`Δ = 3`, `α = 2`,
`β = 2`, `γ(K_4) = 1`). -/
theorem thm_main1_nonvacuous :
    ∃ (N : PortNumbering (⊤ : SimpleGraph (Fin 4))),
      let S := Finset.univ.filter fun u ↦
        (mdsProtocol 3 2).run N (fun _ ↦ ()) (4 * Nat.ceil (Real.logb 2 (3 + 1))) u = true
      (⊤ : SimpleGraph (Fin 4)).IsDominatingSet (S : Set (Fin 4)) ∧
      (S.card : ℝ) ≤ 10 * (2 : ℝ) * (2 + Real.logb 2 (3 + 1)) *
        (dominationNumber (⊤ : SimpleGraph (Fin 4)) : ℝ) := by
  obtain ⟨N⟩ := nonempty_portNumbering (⊤ : SimpleGraph (Fin 4))
  refine ⟨N, ?_⟩
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3 := by
    intro v
    simp
  simpa using mdsProtocol_main1 (Δ := 3) (β := 2) (by omega) (by norm_num)
    (⊤ : SimpleGraph (Fin 4)) N (α := 2) (by omega)
    hasArboricityLe_completeGraph_fin_four_two hdeg

/-- Joint non-vacuity witness for Theorem 1.1 (`thm:mainn`) on `K_4` (`Δ = 3`, `α = 2`,
`γ(K_4) = 1`). -/
theorem thm_mainn_nonvacuous :
    ∃ (N : PortNumbering (⊤ : SimpleGraph (Fin 4))),
      (optRounds 3 : ℝ) ≤ 20 * (Real.log 3 / Real.log (Real.log 3)) ∧
      let S := Finset.univ.filter fun u ↦
        (optMdsProtocol 3).run N (fun _ ↦ ()) (optRounds 3) u = true
      (⊤ : SimpleGraph (Fin 4)).IsDominatingSet (S : Set (Fin 4)) ∧
      (S.card : ℝ) ≤ 50 * (2 : ℝ) * (Real.log 3 / Real.log (Real.log 3)) *
        (dominationNumber (⊤ : SimpleGraph (Fin 4)) : ℝ) := by
  obtain ⟨N⟩ := nonempty_portNumbering (⊤ : SimpleGraph (Fin 4))
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3 := by
    intro v
    simp
  have hmain := optMdsProtocol_mainn (Δ := 3) le_rfl
  refine ⟨N, ?_, ?_⟩
  · simpa using hmain.1
  · simpa using hmain.2 (⊤ : SimpleGraph (Fin 4)) N (α := 2) (by omega)
      hasArboricityLe_completeGraph_fin_four_two hdeg

end ConcreteWitnesses

end Papers.arxiv_2606_15411
