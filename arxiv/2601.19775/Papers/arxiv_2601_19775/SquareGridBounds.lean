module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Papers.arxiv_2601_19775.MinimumFort
public import Papers.arxiv_2601_19775.GammaThreshold
public import Mathlib.Combinatorics.SimpleGraph.Prod

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Conditional Threshold and Square Grid Bounds

Formalizes the Section 4 conjecture corollary and square-grid refutation of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Section 4 conditional threshold**: `largeMinFortMarginalObsConjecture_four_le_marginalObs` and
  `section_4_conditional_isBetaBest` passing `SimpleGraph.LargeMinFortMarginalObsConjecture` as an
  explicit `Prop` hypothesis.
- **Square grid bounds (`P_n □ P_n`)**: `grid_powerDomMaxObs_one` (`maxObs = 6` for `4 ≤ n`),
  `grid_minFortNumber` (`minFortNumber = n` for `1 ≤ n`), `section_4_grid_counterexample`
  (`7 ≤ n`), and `section_4_not_forall_minFortNumber_le_marginalObs[_type]` refuting
  `MObs(G; i) ≥ f(G)` for general finite graphs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Section 4 Conditional Bound and `P_n □ P_n` Bounds -/

section Section4Bounds

variable {V : Type*}

/-- Conditional marginal observance bound under `SimpleGraph.LargeMinFortMarginalObsConjecture`.
-/
theorem largeMinFortMarginalObsConjecture_four_le_marginalObs
    (hconj : SimpleGraph.LargeMinFortMarginalObsConjecture) [Finite V] (G : SimpleGraph V)
    (hfort : 4 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ G.powerDomNumber) :
    4 ≤ marginalObs G i := by
  rw [marginalObs_apply]
  exact hconj.four_le_sub G hfort hi₁ hi₂

/-- **Section 4 conditional threshold**: assuming `SimpleGraph.LargeMinFortMarginalObsConjecture`,
if `4 ≤ G.minFortNumber` and `2 ≤ γ_P(G)`, then `4 ≤ marginalObs G i` for `1 ≤ i ≤ γ_P(G)`, and
any minimum power dominating set is `β`-best whenever
`max (1/4 - (f - 4)/(4(f + 4γ_P - 8))) (γ_P / n) ≤ β`. -/
theorem section_4_conditional_isBetaBest
    (hconj : SimpleGraph.LargeMinFortMarginalObsConjecture) [Fintype V] (G : SimpleGraph V)
    (hfort : 4 ≤ G.minFortNumber) (hγ : 2 ≤ G.powerDomNumber) :
    (∀ i, 1 ≤ i → i ≤ G.powerDomNumber → 4 ≤ marginalObs G i) ∧
    ∀ {β : ℝ}, max (1 / 4 - ((G.minFortNumber : ℝ) - 4) /
        (4 * ((G.minFortNumber : ℝ) + 4 * (G.powerDomNumber : ℝ) - 8)))
      ((G.powerDomNumber : ℝ) / (Fintype.card V : ℝ)) ≤ β →
      ∀ {S : Finset V}, G.IsPowerDominatingSet (S : Set V) →
        S.card = G.powerDomNumber → IsBetaBest G β S := by
  have hmobs : ∀ i, 1 ≤ i → i ≤ G.powerDomNumber → 4 ≤ marginalObs G i :=
    fun i hi₁ hi₂ ↦ largeMinFortMarginalObsConjecture_four_le_marginalObs hconj G hfort hi₁ hi₂
  refine ⟨hmobs, fun hβ S hS hcard ↦ ?_⟩
  refine isBetaBest_of_marginalObs_ge G (c := 4) (by omega) hfort hmobs hγ ?_
    (max_le_iff.mp hβ).2 hS hcard
  convert (max_le_iff.mp hβ).1 using 1
  norm_num

/-! #### Square Grid `P_n □ P_n` Single-Sensor Observability (`4 ≤ n`) -/

private def gridSwapIso (n : ℕ) :
    (pathGraph n □ pathGraph n) ≃g (pathGraph n □ pathGraph n) where
  toEquiv := Equiv.prodComm (Fin n) (Fin n)
  map_rel_iff' {u v} := by
    simp only [Equiv.prodComm_apply, boxProd_adj]
    tauto

private def gridFlipFstIso (n : ℕ) :
    (pathGraph n □ pathGraph n) ≃g (pathGraph n □ pathGraph n) where
  toEquiv := Equiv.prodCongr (TauCeti.pathGraphRevIso n).toEquiv (Equiv.refl (Fin n))
  map_rel_iff' {u v} := by
    change (pathGraph n □ pathGraph n).Adj (TauCeti.pathGraphRevIso n u.1, u.2)
      (TauCeti.pathGraphRevIso n v.1, v.2) ↔ _
    rw [boxProd_adj, boxProd_adj, (TauCeti.pathGraphRevIso n).map_rel_iff,
      (TauCeti.pathGraphRevIso n).injective.eq_iff]

private def gridFlipSndIso (n : ℕ) :
    (pathGraph n □ pathGraph n) ≃g (pathGraph n □ pathGraph n) where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin n)) (TauCeti.pathGraphRevIso n).toEquiv
  map_rel_iff' {u v} := by
    change (pathGraph n □ pathGraph n).Adj (u.1, TauCeti.pathGraphRevIso n u.2)
      (v.1, TauCeti.pathGraphRevIso n v.2) ↔ _
    rw [boxProd_adj, boxProd_adj, (TauCeti.pathGraphRevIso n).map_rel_iff,
      (TauCeti.pathGraphRevIso n).injective.eq_iff]

private lemma ncard_observed_singleton_iso {G : SimpleGraph V} (e : G ≃g G) (p : V) :
    (G.powerDomClosure {p}).ncard = (G.powerDomClosure {e p}).ncard := by
  have himg := e.powerDomClosure {p}
  rw [Set.image_singleton] at himg
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma zeroForcingStep_eq_of_forall_two_outside {G : SimpleGraph V} {B : Set V}
    (h : ∀ u ∈ B, (∀ w, G.Adj u w → w ∈ B) ∨
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ w₁ ∉ B ∧ G.Adj u w₂ ∧ w₂ ∉ B) :
    G.zeroForcingStep B = B := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep B)
  rcases (G.mem_zeroForcingStep B v).mp hv with hvB | ⟨u, hu⟩
  · exact hvB
  · exfalso
    rw [G.zeroForces_iff] at hu
    rcases h u hu.1 with hall | ⟨w₁, w₂, hne, hw₁, hw₁B, hw₂, hw₂B⟩
    · exact hu.2.1 (hall v hu.2.2.1)
    · exact hne ((hu.2.2.2 w₁ hw₁ hw₁B).trans (hu.2.2.2 w₂ hw₂ hw₂B).symm)

private lemma grid_adj_iff_val {n : ℕ} {a b : Fin n × Fin n} :
    (pathGraph n □ pathGraph n).Adj a b ↔
      (b.1.1 = a.1.1 + 1 ∧ b.2.1 = a.2.1) ∨ (b.1.1 + 1 = a.1.1 ∧ b.2.1 = a.2.1) ∨
      (b.2.1 = a.2.1 + 1 ∧ b.1.1 = a.1.1) ∨ (b.2.1 + 1 = a.2.1 ∧ b.1.1 = a.1.1) := by
  simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff]
  tauto

private lemma grid_obs_corner_le {n : ℕ} (hn : 4 ≤ n) :
    ((pathGraph n □ pathGraph n).powerDomClosure
      {((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))}).ncard ≤ 6 := by
  let G := pathGraph n □ pathGraph n
  let p00 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p20 : Fin n × Fin n := (⟨2, by omega⟩, ⟨0, by omega⟩)
  let p02 : Fin n × Fin n := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let p11 : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let Bf : Finset (Fin n × Fin n) := {p00, p10, p01}
  let B : Set (Fin n × Fin n) := (Bf : Set (Fin n × Fin n))
  have hmemB : ∀ w : Fin n × Fin n, w ∈ B ↔
      (w.1.1 = 0 ∧ w.2.1 = 0) ∨ (w.1.1 = 1 ∧ w.2.1 = 0) ∨ (w.1.1 = 0 ∧ w.2.1 = 1) := by
    intro ⟨a, b⟩
    simp [B, Bf, p00, p10, p01, Prod.ext_iff, Fin.ext_iff]
  have hsub : G.setClosedNeighborSet {p00} ⊆ B := by
    intro w hw
    rw [hmemB]
    rcases (G.mem_setClosedNeighborSet _ _).mp hw with hw0 | ⟨u, hu, huw⟩
    · rw [Set.mem_singleton_iff.mp hw0]; left; exact ⟨rfl, rfl⟩
    · rw [Set.mem_singleton_iff.mp hu, grid_adj_iff_val] at huw
      dsimp [p00] at huw
      omega
  have hzf : G.zeroForcingStep B = B := by
    refine zeroForcingStep_eq_of_forall_two_outside fun u hu ↦ ?_
    simp only [B, Bf, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · left; intro w hw
      rw [grid_adj_iff_val] at hw
      rw [hmemB]
      dsimp [p00] at hw
      omega
    · right
      refine ⟨p20, p11, by simp [p20, p11, Prod.ext_iff, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p20]; omega
      · rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p11]; omega
    · right
      refine ⟨p02, p11, by simp [p02, p11, Prod.ext_iff, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p02]; omega
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p11]; omega
  have hobs : G.powerDomClosure {p00} ⊆ B :=
    G.powerDomClosure_subset_of_zeroForcingStep_eq hsub hzf
  have hnc : (G.powerDomClosure {p00}).ncard ≤ Bf.card :=
    (Set.ncard_le_ncard hobs (Set.toFinite B)).trans_eq (Set.ncard_coe_finset Bf)
  have hBf : Bf.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  exact hnc.trans (hBf.trans (by decide))

private lemma grid_obs_nearCorner_eq {n : ℕ} (hn : 4 ≤ n) :
    ((pathGraph n □ pathGraph n).powerDomClosure
      {((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}).ncard = 6 := by
  let G := pathGraph n □ pathGraph n
  let p00 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p02 : Fin n × Fin n := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let p10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p11 : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let p20 : Fin n × Fin n := (⟨2, by omega⟩, ⟨0, by omega⟩)
  let p03 : Fin n × Fin n := (⟨0, by omega⟩, ⟨3, by omega⟩)
  let p12 : Fin n × Fin n := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let p21 : Fin n × Fin n := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let p30 : Fin n × Fin n := (⟨3, by omega⟩, ⟨0, by omega⟩)
  let Bf : Finset (Fin n × Fin n) := {p00, p01, p02, p10, p11, p20}
  let B : Set (Fin n × Fin n) := (Bf : Set (Fin n × Fin n))
  have hmemB : ∀ w : Fin n × Fin n, w ∈ B ↔
      (w.1.1 = 0 ∧ w.2.1 = 0) ∨ (w.1.1 = 0 ∧ w.2.1 = 1) ∨ (w.1.1 = 0 ∧ w.2.1 = 2) ∨
      (w.1.1 = 1 ∧ w.2.1 = 0) ∨ (w.1.1 = 1 ∧ w.2.1 = 1) ∨ (w.1.1 = 2 ∧ w.2.1 = 0) := by
    intro ⟨a, b⟩
    simp [B, Bf, p00, p01, p02, p10, p11, p20, Prod.ext_iff, Fin.ext_iff]
  have hsub1 : G.setClosedNeighborSet {p01} ⊆ B := by
    intro w hw
    rw [hmemB]
    rcases (G.mem_setClosedNeighborSet _ _).mp hw with hw0 | ⟨u, hu, huw⟩
    · rw [Set.mem_singleton_iff.mp hw0]; right; left; exact ⟨rfl, rfl⟩
    · rw [Set.mem_singleton_iff.mp hu, grid_adj_iff_val] at huw
      dsimp [p01] at huw
      omega
  have hzf : G.zeroForcingStep B = B := by
    refine zeroForcingStep_eq_of_forall_two_outside fun u hu ↦ ?_
    simp only [B, Bf, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · left; intro w hw; rw [grid_adj_iff_val] at hw; rw [hmemB]; dsimp [p00] at hw; omega
    · left; intro w hw; rw [grid_adj_iff_val] at hw; rw [hmemB]; dsimp [p01] at hw; omega
    · right
      refine ⟨p03, p12, by simp [p03, p12, Prod.ext_iff, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p03]; omega
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p12]; omega
    · left; intro w hw; rw [grid_adj_iff_val] at hw; rw [hmemB]; dsimp [p10] at hw; omega
    · right
      refine ⟨p12, p21, by simp [p12, p21, Prod.ext_iff, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p12]; omega
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p21]; omega
    · right
      refine ⟨p30, p21, by simp [p30, p21, Prod.ext_iff, Fin.ext_iff], ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p30]; omega
      · rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [p21]; omega
  have hobs_le : G.powerDomClosure {p01} ⊆ B :=
    G.powerDomClosure_subset_of_zeroForcingStep_eq hsub1 hzf
  set Obs := G.powerDomClosure {p01}
  have hp01 : p01 ∈ Obs := G.subset_powerDomClosure _ (Set.mem_singleton p01)
  have hp00 : p00 ∈ Obs := G.setClosedNeighborSet_subset_powerDomClosure _
    ((G.mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨p01, rfl, by rw [grid_adj_iff_val]; right; right; right; exact ⟨rfl, rfl⟩⟩))
  have hp02 : p02 ∈ Obs := G.setClosedNeighborSet_subset_powerDomClosure _
    ((G.mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨p01, rfl, by rw [grid_adj_iff_val]; right; right; left; exact ⟨rfl, rfl⟩⟩))
  have hp11 : p11 ∈ Obs := G.setClosedNeighborSet_subset_powerDomClosure _
    ((G.mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨p01, rfl, by rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩⟩))
  have hp10 : p10 ∈ Obs := by
    by_contra hp10_not
    have hzf10 : G.ZeroForces Obs p00 p10 := by
      refine (G.zeroForces_iff Obs p00 p10).mpr ⟨hp00, hp10_not, ?_, fun w hw hwObs ↦ ?_⟩
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [grid_adj_iff_val] at hw
        dsimp [p00] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · omega
        · have : w = p01 := Prod.ext (Fin.ext h2) (Fin.ext h1)
          exact absurd (this ▸ hp01) hwObs
        · omega
    have hstep : p10 ∈ G.zeroForcingStep Obs :=
      (G.mem_zeroForcingStep Obs p10).mpr (Or.inr ⟨p00, hzf10⟩)
    rw [G.zeroForcingStep_powerDomClosure] at hstep
    exact hp10_not hstep
  have hp20 : p20 ∈ Obs := by
    by_contra hp20_not
    have hzf20 : G.ZeroForces Obs p10 p20 := by
      refine (G.zeroForces_iff Obs p10 p20).mpr ⟨hp10, hp20_not, ?_, fun w hw hwObs ↦ ?_⟩
      · rw [grid_adj_iff_val]; left; exact ⟨rfl, rfl⟩
      · rw [grid_adj_iff_val] at hw
        dsimp [p10] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · have : w = p00 := Prod.ext (Fin.ext (by dsimp [p00]; omega)) (Fin.ext h2)
          exact absurd (this ▸ hp00) hwObs
        · have : w = p11 := Prod.ext (Fin.ext h2) (Fin.ext h1)
          exact absurd (this ▸ hp11) hwObs
        · omega
    have hstep : p20 ∈ G.zeroForcingStep Obs :=
      (G.mem_zeroForcingStep Obs p20).mpr (Or.inr ⟨p10, hzf20⟩)
    rw [G.zeroForcingStep_powerDomClosure] at hstep
    exact hp20_not hstep
  have hsub_obs : B ⊆ Obs := by
    intro w hw
    simp only [B, Bf, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have heq : Obs = B := Set.Subset.antisymm hobs_le hsub_obs
  rw [heq, Set.ncard_coe_finset]
  have h1 : p00 ∉ ({p01, p02, p10, p11, p20} : Finset _) := by
    simp [p00, p01, p02, p10, p11, p20, Prod.ext_iff, Fin.ext_iff]
  have h2 : p01 ∉ ({p02, p10, p11, p20} : Finset _) := by
    simp [p01, p02, p10, p11, p20, Prod.ext_iff, Fin.ext_iff]
  have h3 : p02 ∉ ({p10, p11, p20} : Finset _) := by
    simp [p02, p10, p11, p20, Prod.ext_iff, Fin.ext_iff]
  have h4 : p10 ∉ ({p11, p20} : Finset _) := by
    simp [p10, p11, p20, Prod.ext_iff, Fin.ext_iff]
  have h5 : p11 ∉ ({p20} : Finset _) := by
    simp [p11, p20, Prod.ext_iff, Fin.ext_iff]
  dsimp only [Bf]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem h5, Finset.card_singleton]

private lemma grid_obs_midEdge_le {n : ℕ} (hn : 4 ≤ n) {c : Fin n} (hc1 : 2 ≤ c.1)
    (hc2 : c.1 + 2 < n) :
    ((pathGraph n □ pathGraph n).powerDomClosure {((⟨0, by omega⟩ : Fin n), c)}).ncard
      ≤ 6 := by
  let G := pathGraph n □ pathGraph n
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let cp : Fin n := ⟨c.1 - 1, by omega⟩
  let cs : Fin n := ⟨c.1 + 1, by omega⟩
  let cpp : Fin n := ⟨c.1 - 2, by omega⟩
  let css : Fin n := ⟨c.1 + 2, by omega⟩
  let Bf : Finset (Fin n × Fin n) := {(r0, c), (r1, c), (r0, cp), (r0, cs)}
  let B : Set (Fin n × Fin n) := (Bf : Set (Fin n × Fin n))
  have hmemB : ∀ w : Fin n × Fin n, w ∈ B ↔
      (w.1.1 = 0 ∧ w.2.1 = c.1) ∨ (w.1.1 = 1 ∧ w.2.1 = c.1) ∨
      (w.1.1 = 0 ∧ w.2.1 = c.1 - 1) ∨ (w.1.1 = 0 ∧ w.2.1 = c.1 + 1) := by
    intro ⟨a, b⟩
    simp [B, Bf, r0, r1, cp, cs, Prod.ext_iff, Fin.ext_iff]
  have hsub : G.setClosedNeighborSet {(r0, c)} ⊆ B := by
    intro w hw
    rw [hmemB]
    rcases (G.mem_setClosedNeighborSet _ _).mp hw with hw0 | ⟨u, hu, huw⟩
    · rw [Set.mem_singleton_iff.mp hw0]; left; exact ⟨rfl, rfl⟩
    · rw [Set.mem_singleton_iff.mp hu, grid_adj_iff_val] at huw
      dsimp [r0] at huw
      omega
  have hzf : G.zeroForcingStep B = B := by
    refine zeroForcingStep_eq_of_forall_two_outside fun u hu ↦ ?_
    simp only [B, Bf, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · left; intro w hw; rw [grid_adj_iff_val] at hw; rw [hmemB]; dsimp [r0] at hw; omega
    · right
      refine ⟨(r1, cp), (r1, cs),
        fun h ↦ by simp [cp, cs, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; right; dsimp [cp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [r1, cp]; omega
      · rw [grid_adj_iff_val]; right; right; left; dsimp [cs]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [r1, cs]; omega
    · right
      refine ⟨(r0, cpp), (r1, cp),
        fun h ↦ by simp [r0, r1, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; right; dsimp [cpp, cp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [r0, cpp]; omega
      · rw [grid_adj_iff_val]; left; dsimp [r0, r1]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [r1, cp]; omega
    · right
      refine ⟨(r0, css), (r1, cs),
        fun h ↦ by simp [r0, r1, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; left; dsimp [css, cs]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [r0, css]; omega
      · rw [grid_adj_iff_val]; left; dsimp [r0, r1]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [r1, cs]; omega
  have hobs : G.powerDomClosure {(r0, c)} ⊆ B :=
    G.powerDomClosure_subset_of_zeroForcingStep_eq hsub hzf
  have hnc : (G.powerDomClosure {(r0, c)}).ncard ≤ Bf.card :=
    (Set.ncard_le_ncard hobs (Set.toFinite B)).trans_eq (Set.ncard_coe_finset Bf)
  have hBf : Bf.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  exact hnc.trans (hBf.trans (by decide))

private lemma grid_obs_interior_le {n : ℕ} (r c : Fin n) (hr1 : 1 ≤ r.1) (hr2 : r.1 + 1 < n)
    (hc1 : 1 ≤ c.1) (hc2 : c.1 + 1 < n) :
    ((pathGraph n □ pathGraph n).powerDomClosure {(r, c)}).ncard ≤ 6 := by
  let G := pathGraph n □ pathGraph n
  let rp : Fin n := ⟨r.1 - 1, by omega⟩
  let rs : Fin n := ⟨r.1 + 1, by omega⟩
  let cp : Fin n := ⟨c.1 - 1, by omega⟩
  let cs : Fin n := ⟨c.1 + 1, by omega⟩
  let Bf : Finset (Fin n × Fin n) := {(r, c), (rp, c), (rs, c), (r, cp), (r, cs)}
  let B : Set (Fin n × Fin n) := (Bf : Set (Fin n × Fin n))
  have hmemB : ∀ w : Fin n × Fin n, w ∈ B ↔
      (w.1.1 = r.1 ∧ w.2.1 = c.1) ∨ (w.1.1 = r.1 - 1 ∧ w.2.1 = c.1) ∨
      (w.1.1 = r.1 + 1 ∧ w.2.1 = c.1) ∨ (w.1.1 = r.1 ∧ w.2.1 = c.1 - 1) ∨
      (w.1.1 = r.1 ∧ w.2.1 = c.1 + 1) := by
    intro ⟨a, b⟩
    simp [B, Bf, rp, rs, cp, cs, Prod.ext_iff, Fin.ext_iff]
  have hsub : G.setClosedNeighborSet {(r, c)} ⊆ B := by
    intro w hw
    rw [hmemB]
    rcases (G.mem_setClosedNeighborSet _ _).mp hw with hw0 | ⟨u, hu, huw⟩
    · rw [Set.mem_singleton_iff.mp hw0]; left; exact ⟨rfl, rfl⟩
    · rw [Set.mem_singleton_iff.mp hu, grid_adj_iff_val] at huw
      dsimp only at huw
      omega
  have hzf : G.zeroForcingStep B = B := by
    refine zeroForcingStep_eq_of_forall_two_outside fun u hu ↦ ?_
    simp only [B, Bf, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · left; intro w hw; rw [grid_adj_iff_val] at hw; dsimp only at hw; rw [hmemB]; omega
    · right
      refine ⟨(rp, cp), (rp, cs),
        fun h ↦ by simp [cp, cs, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; right; dsimp [cp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [rp, cp]; omega
      · rw [grid_adj_iff_val]; right; right; left; dsimp [cs]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [rp, cs]; omega
    · right
      refine ⟨(rs, cp), (rs, cs),
        fun h ↦ by simp [cp, cs, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; right; right; dsimp [cp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [rs, cp]; omega
      · rw [grid_adj_iff_val]; right; right; left; dsimp [cs]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [rs, cs]; omega
    · right
      refine ⟨(rp, cp), (rs, cp),
        fun h ↦ by simp [rp, rs, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; left; dsimp [rp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [rp, cp]; omega
      · rw [grid_adj_iff_val]; left; dsimp [rs]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [rs, cp]; omega
    · right
      refine ⟨(rp, cs), (rs, cs),
        fun h ↦ by simp [rp, rs, Prod.ext_iff, Fin.ext_iff] at h, ?_, ?_, ?_, ?_⟩
      · rw [grid_adj_iff_val]; right; left; dsimp [rp]; exact ⟨by omega, rfl⟩
      · rw [hmemB]; dsimp [rp, cs]; omega
      · rw [grid_adj_iff_val]; left; dsimp [rs]; exact ⟨rfl, rfl⟩
      · rw [hmemB]; dsimp [rs, cs]; omega
  have hobs : G.powerDomClosure {(r, c)} ⊆ B :=
    G.powerDomClosure_subset_of_zeroForcingStep_eq hsub hzf
  have hnc : (G.powerDomClosure {(r, c)}).ncard ≤ Bf.card :=
    (Set.ncard_le_ncard hobs (Set.toFinite B)).trans_eq (Set.ncard_coe_finset Bf)
  have hBf : Bf.card ≤ 5 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_insert_le _ _))))))
  exact hnc.trans (hBf.trans (by decide))

private lemma grid_obs_topRow_le {n : ℕ} (hn : 4 ≤ n) (c : Fin n) :
    ((pathGraph n □ pathGraph n).powerDomClosure {((⟨0, by omega⟩ : Fin n), c)}).ncard
      ≤ 6 := by
  by_cases hc0 : c.1 = 0
  · have hc' : c = ⟨0, by omega⟩ := Fin.ext hc0
    rw [hc']; exact grid_obs_corner_le hn
  · by_cases hc1 : c.1 = 1
    · have hc' : c = ⟨1, by omega⟩ := Fin.ext hc1
      rw [hc']; exact (grid_obs_nearCorner_eq hn).le
    · by_cases hcn1 : c.1 = n - 1
      · rw [ncard_observed_singleton_iso (gridFlipSndIso n)]
        have himg : gridFlipSndIso n (⟨0, by omega⟩, c) = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
          apply Prod.ext <;> apply Fin.ext
          · simp [gridFlipSndIso]
          · simp [gridFlipSndIso, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
        rw [himg]; exact grid_obs_corner_le hn
      · by_cases hcn2 : c.1 = n - 2
        · rw [ncard_observed_singleton_iso (gridFlipSndIso n)]
          have himg : gridFlipSndIso n (⟨0, by omega⟩, c) =
              (⟨0, by omega⟩, ⟨1, by omega⟩) := by
            apply Prod.ext <;> apply Fin.ext
            · simp [gridFlipSndIso]
            · simp [gridFlipSndIso, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
          rw [himg]; exact (grid_obs_nearCorner_eq hn).le
        · exact grid_obs_midEdge_le hn (by omega) (by omega)

private lemma grid_obs_singleton_le {n : ℕ} (hn : 4 ≤ n) (p : Fin n × Fin n) :
    ((pathGraph n □ pathGraph n).powerDomClosure {p}).ncard ≤ 6 := by
  rcases p with ⟨r, c⟩
  by_cases hr0 : r.1 = 0
  · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr']; exact grid_obs_topRow_le hn c
  · by_cases hrn : r.1 = n - 1
    · rw [ncard_observed_singleton_iso (gridFlipFstIso n)]
      have himg : gridFlipFstIso n (r, c) = (⟨0, by omega⟩, c) := by
        apply Prod.ext <;> apply Fin.ext
        · simp [gridFlipFstIso, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
        · simp [gridFlipFstIso]
      rw [himg]; exact grid_obs_topRow_le hn c
    · by_cases hc0 : c.1 = 0
      · rw [ncard_observed_singleton_iso (gridSwapIso n)]
        have himg : gridSwapIso n (r, c) = (⟨0, by omega⟩, r) := by
          ext <;> simp [gridSwapIso, hc0]
        rw [himg]; exact grid_obs_topRow_le hn r
      · by_cases hcn : c.1 = n - 1
        · rw [ncard_observed_singleton_iso (gridSwapIso n)]
          have hswap : gridSwapIso n (r, c) = (c, r) := rfl
          rw [hswap, ncard_observed_singleton_iso (gridFlipFstIso n)]
          have himg : gridFlipFstIso n (c, r) = (⟨0, by omega⟩, r) := by
            apply Prod.ext <;> apply Fin.ext
            · simp [gridFlipFstIso, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
            · simp [gridFlipFstIso]
          rw [himg]; exact grid_obs_topRow_le hn r
        · exact grid_obs_interior_le r c (by omega) (by omega) (by omega) (by omega)

/-- **Section 4 single-sensor upper bound on `P_n □ P_n`**: for `4 ≤ n`,
`(pathGraph n □ pathGraph n).powerDomMaxObs 1 ≤ 6`. -/
theorem grid_powerDomMaxObs_one_le {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n □ pathGraph n).powerDomMaxObs 1 ≤ 6 := by
  rw [powerDomMaxObs_def]
  let S₀ : Finset (Fin n × Fin n) := {(⟨0, by omega⟩, ⟨1, by omega⟩)}
  refine csSup_le ⟨_, S₀, Finset.card_singleton _, rfl⟩ ?_
  rintro m ⟨S, hScard, rfl⟩
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hScard
  rw [Finset.coe_singleton]
  exact grid_obs_singleton_le hn p

/-- **Section 4 single-sensor exact bound on `P_n □ P_n`**: for `4 ≤ n`,
`(pathGraph n □ pathGraph n).powerDomMaxObs 1 = 6`. -/
theorem grid_powerDomMaxObs_one {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n □ pathGraph n).powerDomMaxObs 1 = 6 := by
  refine le_antisymm (grid_powerDomMaxObs_one_le hn) ?_
  let S₀ : Finset (Fin n × Fin n) := {(⟨0, by omega⟩, ⟨1, by omega⟩)}
  have hobs :=
    (pathGraph n □ pathGraph n).ncard_powerDomClosure_le_powerDomMaxObs S₀
  rw [Finset.card_singleton, Finset.coe_singleton] at hobs
  rw [← grid_obs_nearCorner_eq hn]
  exact hobs

/-- **Section 4 marginal observance on `P_n □ P_n`**: for `4 ≤ n`,
`marginalObs (pathGraph n □ pathGraph n) 1 = 6`. -/
theorem grid_marginalObs_one {n : ℕ} (hn : 4 ≤ n) :
    marginalObs (pathGraph n □ pathGraph n) 1 = 6 := by
  rw [marginalObs_apply, Nat.sub_self, powerDomMaxObs_zero, Nat.sub_zero]
  exact grid_powerDomMaxObs_one hn

private lemma grid_diag_isFort {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n □ pathGraph n).IsFort (Set.range (fun i : Fin n ↦ (i, i))) := by
  refine ((pathGraph n □ pathGraph n).isFort_iff _).mpr
    ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, by omega⟩, rfl⟩, ?_⟩
  rintro ⟨r, c⟩ hnot _ ⟨k, rfl⟩ hadj
  have hrc : r ≠ c := fun h ↦ hnot ⟨r, by simp [h]⟩
  rw [boxProd_adj] at hadj
  rcases hadj with ⟨hpk, hck⟩ | ⟨hpk, hrk⟩
  · dsimp only at hpk hck; subst hck
    refine ⟨(r, r), ⟨r, rfl⟩, fun h ↦ hrc (congrArg Prod.fst h), ?_⟩
    rw [boxProd_adj]; exact Or.inr ⟨hpk.symm, rfl⟩
  · dsimp only at hpk hrk; subst hrk
    refine ⟨(c, c), ⟨c, rfl⟩, fun h ↦ hrc (congrArg Prod.fst h).symm, ?_⟩
    rw [boxProd_adj]; exact Or.inl ⟨hpk.symm, rfl⟩

private lemma grid_row_zero_occupied {n : ℕ} (hn : 0 < n) {I : Set (Fin n)}
    {H : Set (Fin n × Fin n)} (hHI : ∀ p ∈ H, p.2 ∈ I) (hHne : H.Nonempty)
    (hfort : ∀ p, p ∉ H → p.2 ∈ I → ∀ y ∈ H, (pathGraph n □ pathGraph n).Adj p y →
      ∃ z ∈ H, z ≠ y ∧ (pathGraph n □ pathGraph n).Adj p z) :
    ∃ c : Fin n, (⟨0, hn⟩, c) ∈ H := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun r ↦ ∃ c : Fin n, (r, c) ∈ H
  have hR_mem : ∀ r : Fin n, r ∈ R ↔ ∃ c : Fin n, (r, c) ∈ H := fun r ↦ by simp [R]
  have hR_ne : R.Nonempty := let ⟨⟨r, c⟩, hp⟩ := hHne; ⟨r, (hR_mem r).mpr ⟨c, hp⟩⟩
  by_contra h0
  have h0' : (⟨0, hn⟩ : Fin n) ∉ R := fun h ↦ h0 ((hR_mem _).mp h)
  let r₀ : Fin n := R.min' hR_ne
  have hr₀_mem : r₀ ∈ R := Finset.min'_mem R hR_ne
  have hr₀_pos : 0 < r₀.1 := Nat.pos_of_ne_zero fun h ↦ by
    have h0eq : (⟨0, hn⟩ : Fin n) = r₀ := Fin.ext h.symm
    exact h0' (h0eq ▸ hr₀_mem)
  obtain ⟨c, hcH⟩ := (hR_mem r₀).mp hr₀_mem
  let r₁ : Fin n := ⟨r₀.1 - 1, by omega⟩
  have hr₁_not : r₁ ∉ R := fun h ↦ by
    have hle : r₀.1 ≤ r₁.1 := Finset.min'_le R r₁ h
    dsimp [r₁] at hle; omega
  have hp_not : (r₁, c) ∉ H := fun hp ↦ hr₁_not ((hR_mem r₁).mpr ⟨c, hp⟩)
  have hadj : (pathGraph n □ pathGraph n).Adj (r₁, c) (r₀, c) := by
    rw [grid_adj_iff_val]; left; dsimp [r₁]; exact ⟨by omega, rfl⟩
  obtain ⟨⟨r', c'⟩, hzH, hzne, hzad⟩ := hfort (r₁, c) hp_not (hHI (r₀, c) hcH) (r₀, c) hcH hadj
  rw [grid_adj_iff_val] at hzad; dsimp only [r₁] at hzad
  rcases hzad with ⟨hr', hc'⟩ | ⟨hr', hc'⟩ | ⟨hc', hr'⟩ | ⟨hc', hr'⟩
  · exact hzne (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hc'))
  · have hle : r₀.1 ≤ r'.1 := Finset.min'_le R r' ((hR_mem r').mpr ⟨c', hzH⟩); omega
  · have heq : r' = r₁ := Fin.ext hr'
    exact hr₁_not ((hR_mem r₁).mpr ⟨c', heq ▸ hzH⟩)
  · have heq : r' = r₁ := Fin.ext hr'
    exact hr₁_not ((hR_mem r₁).mpr ⟨c', heq ▸ hzH⟩)

private lemma grid_col_zero_occupied {n : ℕ} (hn : 0 < n) {F : Set (Fin n × Fin n)}
    (hF : (pathGraph n □ pathGraph n).IsFort F) :
    ∃ r : Fin n, (r, ⟨0, hn⟩) ∈ F := by
  have hswap : (pathGraph n □ pathGraph n).IsFort ((gridSwapIso n) '' F) :=
    (gridSwapIso n).isFort_image_iff F |>.mpr hF
  obtain ⟨r, hr⟩ := grid_row_zero_occupied hn (I := Set.univ) (fun _ _ ↦ trivial) hswap.nonempty
    fun p hp _ y hy hadj ↦ hswap.exists_ne_adj hp hy hadj
  obtain ⟨⟨r', c'⟩, hmem, heq⟩ := hr
  have h0 : c' = ⟨0, hn⟩ := Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq)
  exact ⟨r', h0 ▸ hmem⟩

private lemma half_le_ncard_of_grid_slice_fort {n : ℕ} {I : Set (Fin n)}
    {H : Set (Fin n × Fin n)} (hHI : ∀ p ∈ H, p.2 ∈ I) (hHne : H.Nonempty)
    (hfort : ∀ p, p ∉ H → p.2 ∈ I → ∀ y ∈ H, (pathGraph n □ pathGraph n).Adj p y →
      ∃ z ∈ H, z ≠ y ∧ (pathGraph n □ pathGraph n).Adj p z) :
    (n + 1) / 2 ≤ H.ncard := by
  classical
  have hn_pos : 0 < n := Fin.pos hHne.some.1
  let R : Finset (Fin n) := Finset.univ.filter fun r ↦ ∃ c : Fin n, (r, c) ∈ H
  have hR_mem : ∀ r : Fin n, r ∈ R ↔ ∃ c : Fin n, (r, c) ∈ H := fun r ↦ by simp [R]
  have h0_mem : (⟨0, hn_pos⟩ : Fin n) ∈ R :=
    (hR_mem _).mpr (grid_row_zero_occupied hn_pos hHI hHne hfort)
  have hconsec : ∀ (r : ℕ) (hr : r + 1 < n),
      (⟨r, by omega⟩ : Fin n) ∈ R ∨ (⟨r + 1, hr⟩ : Fin n) ∈ R := by
    intro r hr
    by_contra hnot
    push Not at hnot
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by
      have h0eq : (⟨0, hn_pos⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext h.symm
      exact hnot.1 (h0eq ▸ h0_mem)
    let below : Finset (Fin n) := R.filter fun x ↦ x.1 < r
    have hbelow_ne : below.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨h0_mem, hr_pos⟩⟩
    let r' : Fin n := below.max' hbelow_ne
    have hr'_flt := Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)
    obtain ⟨c, hcH⟩ := (hR_mem r').mp hr'_flt.1
    have hr'_lt : r'.1 < r := hr'_flt.2
    let r₁ : Fin n := ⟨r'.1 + 1, by omega⟩
    let r₂ : Fin n := ⟨r'.1 + 2, by omega⟩
    have hr₁_not : r₁ ∉ R := fun h ↦ by
      by_cases heq : r'.1 + 1 = r
      · have h1eq : r₁ = ⟨r, by omega⟩ := Fin.ext heq
        exact hnot.1 (h1eq ▸ h)
      · have hle : r₁.1 ≤ r'.1 :=
          Finset.le_max' below r₁ (Finset.mem_filter.mpr ⟨h, by dsimp [r₁]; omega⟩)
        dsimp [r₁] at hle; omega
    have hr₂_not : r₂ ∉ R := fun h ↦ by
      by_cases heq1 : r'.1 + 2 = r
      · have h2eq : r₂ = ⟨r, by omega⟩ := Fin.ext heq1
        exact hnot.1 (h2eq ▸ h)
      · by_cases heq2 : r'.1 + 2 = r + 1
        · have h2eq : r₂ = ⟨r + 1, hr⟩ := Fin.ext heq2
          exact hnot.2 (h2eq ▸ h)
        · have hle : r₂.1 ≤ r'.1 :=
            Finset.le_max' below r₂ (Finset.mem_filter.mpr ⟨h, by dsimp [r₂]; omega⟩)
          dsimp [r₂] at hle; omega
    have hp_not : (r₁, c) ∉ H := fun hp ↦ hr₁_not ((hR_mem r₁).mpr ⟨c, hp⟩)
    have hadj : (pathGraph n □ pathGraph n).Adj (r₁, c) (r', c) := by
      rw [grid_adj_iff_val]; right; left; dsimp [r₁]; exact ⟨rfl, rfl⟩
    obtain ⟨⟨r'', c''⟩, hzH, hzne, hzad⟩ := hfort (r₁, c) hp_not (hHI (r', c) hcH) (r', c) hcH hadj
    rw [grid_adj_iff_val] at hzad; dsimp only [r₁] at hzad
    rcases hzad with ⟨hr'', hc''⟩ | ⟨hr'', hc''⟩ | ⟨hc'', hr''⟩ | ⟨hc'', hr''⟩
    · have heq : r'' = r₂ := Fin.ext hr''
      exact hr₂_not ((hR_mem r₂).mpr ⟨c'', heq ▸ hzH⟩)
    · exact hzne (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hc''))
    · have heq : r'' = r₁ := Fin.ext hr''
      exact hr₁_not ((hR_mem r₁).mpr ⟨c'', heq ▸ hzH⟩)
    · have heq : r'' = r₁ := Fin.ext hr''
      exact hr₁_not ((hR_mem r₁).mpr ⟨c'', heq ▸ hzH⟩)
  have hhalf : (n + 1) / 2 ≤ R.card := by
    have himg : Finset.range ((n + 1) / 2) ⊆ R.image (fun r : Fin n ↦ (r.1 + 1) / 2) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_image]
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨⟨0, hn_pos⟩, h0_mem, by simp⟩
      · have h2k : 2 * k < n := by omega
        rcases hconsec (2 * k - 1) (by omega) with h1 | h2
        · refine ⟨⟨2 * k - 1, by omega⟩, h1, ?_⟩; dsimp; omega
        · have heq : (⟨2 * k - 1 + 1, by omega⟩ : Fin n) = ⟨2 * k, h2k⟩ :=
            Fin.ext (by dsimp; omega)
          refine ⟨⟨2 * k, h2k⟩, heq ▸ h2, ?_⟩; dsimp; omega
    calc (n + 1) / 2 = (Finset.range ((n + 1) / 2)).card := (Finset.card_range _).symm
      _ ≤ (R.image (fun r : Fin n ↦ (r.1 + 1) / 2)).card := Finset.card_le_card himg
      _ ≤ R.card := Finset.card_image_le
  have hR_eq : (R : Set (Fin n)) = Prod.fst '' H := by
    ext r; simp only [Finset.mem_coe, hR_mem, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨r, c, h, rfl⟩, fun ⟨a, b, h, ha⟩ ↦ ⟨b, ha ▸ h⟩⟩
  have hR_le : R.card ≤ H.ncard := by
    rw [← Set.ncard_coe_finset, hR_eq]; exact Set.ncard_image_le (Set.toFinite H)
  exact hhalf.trans hR_le

/-- **Square-grid minimum fort number**: for `1 ≤ n`,
`(pathGraph n □ pathGraph n).minFortNumber = n`. -/
theorem grid_minFortNumber {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n □ pathGraph n).minFortNumber = n := by
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  refine le_antisymm ?_ ?_
  · have hle := (pathGraph n □ pathGraph n).minFortNumber_le_of_isFort (grid_diag_isFort hn)
    have hinj : Function.Injective (fun i : Fin n ↦ (i, i)) := fun a b h ↦ congrArg Prod.fst h
    have hcard : (Set.range (fun i : Fin n ↦ (i, i))).ncard = n := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hle.trans_eq hcard
  · rw [le_minFortNumber_iff]
    intro F hF
    by_cases hall : ∀ c : Fin n, ∃ r : Fin n, (r, c) ∈ F
    · have himg : Prod.snd '' F = Set.univ := by
        ext c; simp only [Set.mem_image, Prod.exists, exists_eq_right, Set.mem_univ, iff_true]
        exact hall c
      calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        _ = (Set.univ : Set (Fin n)).ncard := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = (Prod.snd '' F).ncard := by rw [himg]
        _ ≤ F.ncard := Set.ncard_image_le (Set.toFinite F)
    · push Not at hall
      obtain ⟨c₀, hc₀⟩ := hall
      obtain ⟨r₀, hr₀⟩ := grid_col_zero_occupied hn_pos hF
      have hflip_fort : (pathGraph n □ pathGraph n).IsFort ((gridFlipSndIso n) '' F) :=
        (gridFlipSndIso n).isFort_image_iff F |>.mpr hF
      obtain ⟨r₁, ⟨r₁', c₁'⟩, hc₁'F, heq1⟩ := grid_col_zero_occupied hn_pos hflip_fort
      have hlast : (r₁, ⟨n - 1, by omega⟩) ∈ F := by
        have hfst : r₁' = r₁ := Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq1)
        have hsnd : (TauCeti.pathGraphRevIso n c₁').1 = (⟨0, hn_pos⟩ : Fin n).1 :=
          congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq1
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hsnd
        dsimp only at hsnd
        have hc₁'_eq : c₁' = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only; have := c₁'.isLt; omega)
        rwa [← hfst, ← hc₁'_eq]
      have hc₀_pos : 0 < c₀.1 := Nat.pos_of_ne_zero fun h ↦ by
        have h0eq : (⟨0, hn_pos⟩ : Fin n) = c₀ := Fin.ext h.symm
        exact hc₀ r₀ (h0eq ▸ hr₀)
      have hc₀_lt : c₀.1 < n - 1 := by
        have := c₀.isLt
        by_contra hge
        have heq : c₀ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hc₀ r₁ (heq ▸ hlast)
      let F_L : Set (Fin n × Fin n) := {p ∈ F | p.2.1 < c₀.1}
      let F_R : Set (Fin n × Fin n) := {p ∈ F | c₀.1 < p.2.1}
      have hL_half : (n + 1) / 2 ≤ F_L.ncard := by
        refine half_le_ncard_of_grid_slice_fort (I := {c : Fin n | c.1 < c₀.1})
          (fun _ hp ↦ hp.2) ⟨(r₀, ⟨0, hn_pos⟩), hr₀, hc₀_pos⟩
          fun ⟨r, c⟩ hpnot hcI y hyF hadj ↦ ?_
        obtain ⟨z, hzF, hzne, hzad⟩ := hF.exists_ne_adj (fun hp ↦ hpnot ⟨hp, hcI⟩) hyF.1 hadj
        have hzad' := grid_adj_iff_val.mp hzad
        dsimp only at hzad'; change c.1 < c₀.1 at hcI
        have hzc₀ : z.2 ≠ c₀ := fun h ↦ hc₀ z.1 (h ▸ hzF)
        have hle : z.2.1 ≤ c₀.1 := by
          rcases hzad' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        exact ⟨z, ⟨hzF, Nat.lt_of_le_of_ne hle fun h ↦ hzc₀ (Fin.ext h)⟩, hzne, hzad⟩
      have hR_half : (n + 1) / 2 ≤ F_R.ncard := by
        refine half_le_ncard_of_grid_slice_fort (I := {c : Fin n | c₀.1 < c.1})
          (fun _ hp ↦ hp.2) ⟨(r₁, ⟨n - 1, by omega⟩), hlast, hc₀_lt⟩
          fun ⟨r, c⟩ hpnot hcI y hyF hadj ↦ ?_
        obtain ⟨z, hzF, hzne, hzad⟩ := hF.exists_ne_adj (fun hp ↦ hpnot ⟨hp, hcI⟩) hyF.1 hadj
        have hzad' := grid_adj_iff_val.mp hzad
        dsimp only at hzad'; change c₀.1 < c.1 at hcI
        have hzc₀ : z.2 ≠ c₀ := fun h ↦ hc₀ z.1 (h ▸ hzF)
        have hle : c₀.1 ≤ z.2.1 := by
          rcases hzad' with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        exact ⟨z, ⟨hzF, Nat.lt_of_le_of_ne hle fun h ↦ hzc₀ (Fin.ext h.symm)⟩, hzne, hzad⟩
      have hdisj : Disjoint F_L F_R :=
        Set.disjoint_left.mpr fun p hL hR ↦ by dsimp [F_L, F_R] at hL hR; omega
      have hsub : F_L ∪ F_R ⊆ F := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      have hsum : F_L.ncard + F_R.ncard ≤ F.ncard := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      omega

/-- **Section 4 square-grid refutation (`7 ≤ n`)**: for `7 ≤ n`, `P_n □ P_n` satisfies
`1 ≤ γ_P`, `marginalObs = 6` at `i = 1`, `minFortNumber = n`, and strictly fails
`minFortNumber ≤ marginalObs _ 1`. -/
theorem section_4_grid_counterexample {n : ℕ} (hn : 7 ≤ n) :
    1 ≤ (pathGraph n □ pathGraph n).powerDomNumber ∧
      marginalObs (pathGraph n □ pathGraph n) 1 = 6 ∧
      (pathGraph n □ pathGraph n).minFortNumber = n ∧
      marginalObs (pathGraph n □ pathGraph n) 1 < (pathGraph n □ pathGraph n).minFortNumber := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hγ : 1 ≤ (pathGraph n □ pathGraph n).powerDomNumber :=
    (pathGraph n □ pathGraph n).one_le_powerDomNumber
  have hm : marginalObs (pathGraph n □ pathGraph n) 1 = 6 := grid_marginalObs_one (by omega)
  have hf : (pathGraph n □ pathGraph n).minFortNumber = n := grid_minFortNumber (by omega)
  exact ⟨hγ, hm, hf, by omega⟩

/-- **Section 4 refutation of `MObs(G; i) ≥ f(G)`**: not every finite graph satisfies
`G.minFortNumber ≤ marginalObs G i` for all `1 ≤ i ≤ γ_P(G)` (witnessed by `P_7 □ P_7`). -/
theorem section_4_not_forall_minFortNumber_le_marginalObs :
    ¬ ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber → G.minFortNumber ≤ marginalObs G i := by
  intro hall
  let G₇ : SimpleGraph (Fin (7 * 7)) :=
    (pathGraph 7 □ pathGraph 7).comap finProdFinEquiv.symm
  let iso : G₇ ≃g (pathGraph 7 □ pathGraph 7) := ⟨finProdFinEquiv.symm, Iff.rfl⟩
  have hcex := section_4_grid_counterexample (n := 7) le_rfl
  have h1 := hall (7 * 7) G₇ 1 le_rfl (iso.powerDomNumber_eq ▸ hcex.1)
  rw [iso.minFortNumber_eq, marginalObs_apply, iso.powerDomMaxObs_eq 1,
    iso.powerDomMaxObs_eq 0, ← marginalObs_apply] at h1
  omega

/-- Universe-polymorphic form of `section_4_not_forall_minFortNumber_le_marginalObs`. -/
theorem section_4_not_forall_minFortNumber_le_marginalObs_type.{u} :
    ¬ ∀ (W : Type u) [Finite W] (G : SimpleGraph W),
      ∀ i : ℕ, 1 ≤ i → i ≤ G.powerDomNumber → G.minFortNumber ≤ marginalObs G i := by
  intro hall
  let G₇ : SimpleGraph (ULift.{u} (Fin 7 × Fin 7)) :=
    (pathGraph 7 □ pathGraph 7).comap Equiv.ulift.{u}
  let iso : G₇ ≃g (pathGraph 7 □ pathGraph 7) := ⟨Equiv.ulift.{u}, Iff.rfl⟩
  have hcex := section_4_grid_counterexample (n := 7) le_rfl
  have h1 := hall (ULift.{u} (Fin 7 × Fin 7)) G₇ 1 le_rfl
    (iso.powerDomNumber_eq ▸ hcex.1)
  rw [iso.minFortNumber_eq, marginalObs_apply, iso.powerDomMaxObs_eq 1,
    iso.powerDomMaxObs_eq 0, ← marginalObs_apply] at h1
  omega


end Section4Bounds

end Papers.arxiv_2601_19775
