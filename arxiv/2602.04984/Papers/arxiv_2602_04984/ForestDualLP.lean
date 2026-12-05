module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2602_04984.ForestPolytope

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Dual of the Spanning Forest LP and Strong Duality

Formalizes the dual LP `\eqref{eq:dualLP}` from Section 2.1.1 of Ciccarelli, Furini, Hojny, and
Lübbecke (`arXiv:2602.04984v2`):

- `IsDualLPFeasible` and `dualLPObj` (`\eqref{eq:dualLP}`).
- `treeLP_weak_duality`: weak duality for arbitrary `x : V → ℝ`.
- `dualLP_canonical_opt` and `dualLP_sInf_eq_phi`: explicit optimal dual witness and
  `sInf dualLPObj = Φ(x)` for `x ∈ {0,1}^V`.
- `dualLP_sInf_eq_treeLP_sSup_of_le_one`: general strong LP duality for `x ≤ 1` via
  `LinearProgramming.StrongDuality`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2602_04984

section TreeDualLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the dual LP `\eqref{eq:dualLP}`. -/
def IsDualLPFeasible (G : SimpleGraph V) (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ) : Prop :=
  (∀ S ∈ nonemptySubsets V, 2 ≤ S.card → 0 ≤ alpha S) ∧
  (∀ e ∈ graphEdges G, ∀ w ∈ e, 0 ≤ beta e w) ∧
  (∀ e ∈ graphEdges G,
    1 ≤ ∑ S ∈ edgeSupersetSubsets e, alpha S + ∑ w ∈ e.toFinset, beta e w)

lemma isDualLPFeasible_one {G : SimpleGraph V} :
    IsDualLPFeasible G (fun _ ↦ 0) (fun _ _ ↦ 1) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ zero_le_one, fun e _ ↦ by
    have hne : e.toFinset.Nonempty := by
      induction e using Sym2.inductionOn with | _ u v =>
        exact ⟨u, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
    have hsum : (1 : ℝ) ≤ ∑ w ∈ e.toFinset, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hne.card_pos
    simpa using hsum⟩

/-- Objective function `\eqref{eq:dualLP:obj}` of the dual LP. -/
noncomputable def dualLPObj (G : SimpleGraph V) (x : V → ℝ)
    (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ) : ℝ :=
  (∑ S ∈ (nonemptySubsets V).filter (fun S ↦ 2 ≤ S.card), ((S.card : ℝ) - 1) * alpha S) +
  ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w

lemma dualLPObj_def (G : SimpleGraph V) (x : V → ℝ)
    (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ) :
    dualLPObj G x alpha beta =
      (∑ S ∈ (nonemptySubsets V).filter (fun S ↦ 2 ≤ S.card), ((S.card : ℝ) - 1) * alpha S) +
      ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w := rfl

/-- Weak duality between `IsTreeLPFeasible` and `IsDualLPFeasible` for arbitrary `x : V → ℝ`. -/
theorem treeLP_weak_duality {G : SimpleGraph V} {x : V → ℝ} {y : Sym2 V → ℝ}
    {alpha : Finset V → ℝ} {beta : Sym2 V → V → ℝ}
    (hy : IsTreeLPFeasible G x y) (hd : IsDualLPFeasible G alpha beta) :
    treeLPObj G y ≤ dualLPObj G x alpha beta := by
  have h1 : treeLPObj G y ≤
      ∑ e ∈ graphEdges G,
        (∑ S ∈ edgeSupersetSubsets e, alpha S + ∑ w ∈ e.toFinset, beta e w) * y e := by
    rw [treeLPObj_def]
    refine Finset.sum_le_sum fun e he ↦ ?_
    calc y e = 1 * y e := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hd.2.2 e he) (hy.1 e he)
  have hsplit : (∑ e ∈ graphEdges G,
        (∑ S ∈ edgeSupersetSubsets e, alpha S + ∑ w ∈ e.toFinset, beta e w) * y e) =
      (∑ e ∈ graphEdges G, ∑ S ∈ edgeSupersetSubsets e, alpha S * y e) +
      (∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, beta e w * y e) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  let S2 := (nonemptySubsets V).filter fun S ↦ 2 ≤ S.card
  have hterm1 : (∑ e ∈ graphEdges G, ∑ S ∈ edgeSupersetSubsets e, alpha S * y e) =
      ∑ S ∈ S2, alpha S * ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e := by
    calc (∑ e ∈ graphEdges G, ∑ S ∈ edgeSupersetSubsets e, alpha S * y e)
        = ∑ e ∈ graphEdges G, ∑ S ∈ S2, if e.toFinset ⊆ S then alpha S * y e else 0 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S
          simp only [S2, Finset.mem_filter, mem_edgeSupersetSubsets_iff,
            mem_nonemptySubsets_iff]
          constructor
          · intro hS
            have h2 := two_le_card_of_mem_edgeSupersetSubsets he
              (mem_edgeSupersetSubsets_iff.mpr hS)
            exact ⟨⟨hS.1, h2⟩, fun w hw ↦ hS.2 w (Sym2.mem_toFinset.mp hw)⟩
          · rintro ⟨⟨hSne, _⟩, hsub⟩
            exact ⟨hSne, fun w hw ↦ hsub (Sym2.mem_toFinset.mpr hw)⟩
      _ = ∑ S ∈ S2, ∑ e ∈ graphEdges G, if e.toFinset ⊆ S then alpha S * y e else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ S2, alpha S * ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
  have hbound1 : (∑ S ∈ S2, alpha S * ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e) ≤
      ∑ S ∈ S2, ((S.card : ℝ) - 1) * alpha S := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS2 := (Finset.mem_filter.mp hS).2
    have halpha : 0 ≤ alpha S := hd.1 S (Finset.mem_filter.mp hS).1 hS2
    calc alpha S * ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e
        ≤ alpha S * ((S.card : ℝ) - 1) := mul_le_mul_of_nonneg_left (hy.2.2 S hS2) halpha
      _ = ((S.card : ℝ) - 1) * alpha S := mul_comm _ _
  have hbound2 : (∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, beta e w * y e) ≤
      ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w := by
    refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun w hw ↦ ?_
    have hbeta : 0 ≤ beta e w := hd.2.1 e he w (Sym2.mem_toFinset.mp hw)
    have hye : y e ≤ 1 - x w := hy.2.1 e he w (Sym2.mem_toFinset.mp hw)
    calc beta e w * y e ≤ beta e w * (1 - x w) := mul_le_mul_of_nonneg_left hye hbeta
      _ = (1 - x w) * beta e w := mul_comm _ _
  rw [dualLPObj]
  linarith

/-- Explicit canonical optimal solution `(alpha*, beta*)` of the dual LP `\eqref{eq:dualLP}` for
`x ∈ {0,1}^V`, attaining objective value `Φ(x)`. -/
theorem dualLP_canonical_opt {G : SimpleGraph V} {x : V → ℝ} (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    ∃ (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ),
      IsDualLPFeasible G alpha beta ∧ dualLPObj G x alpha beta = (phi G x : ℝ) := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := graphOfX G x
  have hH_fin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let compVerts : H.ConnectedComponent → Finset V :=
    fun C ↦ Finset.univ.filter fun v ↦
      ∃ hv : v ∈ (V₀ : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
  let K : Finset (Finset V) := Finset.univ.image compVerts
  let alpha : Finset V → ℝ := fun S ↦ if S ∈ K ∧ 2 ≤ S.card then 1 else 0
  let beta : Sym2 V → V → ℝ := fun _ w ↦ x w
  refine ⟨alpha, beta, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S _ _
    dsimp only [alpha]; split_ifs <;> norm_num
  · intro e _ w _
    rcases hx01 w with hw | hw <;> simp [beta, hw]
  · intro e he
    by_cases hex : ∃ w ∈ e, x w = 1
    · obtain ⟨w₀, hw₀e, hxw₀⟩ := hex
      have hpos : ∀ w ∈ e.toFinset, 0 ≤ beta e w := fun w _ ↦ by
        rcases hx01 w with h | h <;> simp [beta, h]
      have h1 : (1 : ℝ) ≤ ∑ w ∈ e.toFinset, beta e w := by
        simpa [beta, hxw₀] using Finset.single_le_sum hpos (Sym2.mem_toFinset.mpr hw₀e)
      have ha_nn : 0 ≤ ∑ S ∈ edgeSupersetSubsets e, alpha S :=
        Finset.sum_nonneg fun S _ ↦ by dsimp [alpha]; split_ifs <;> norm_num
      linarith
    · push Not at hex
      have heG : e ∈ G.edgeSet := mem_graphEdges_iff.mp he
      have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
      induction e using Sym2.inductionOn with | _ u v =>
        have huv : u ≠ v := fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h)
        have hu : u ∈ (V₀ : Set V)ᶜ := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, V₀]
          exact hex u (Sym2.mem_mk_left u v)
        have hv : v ∈ (V₀ : Set V)ᶜ := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, V₀]
          exact hex v (Sym2.mem_mk_right u v)
        have hadjH : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := heG
        let C := H.connectedComponentMk ⟨u, hu⟩
        have hvC : H.connectedComponentMk ⟨v, hv⟩ = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable).symm
        have huS : u ∈ compVerts C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, rfl⟩
        have hvS : v ∈ compVerts C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hvC⟩
        have hS_K : compVerts C ∈ K := Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
        have hS_card : 2 ≤ (compVerts C).card := by
          have hsub : ({u, v} : Finset V) ⊆ compVerts C := fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact huS
            · rw [Finset.mem_singleton.mp hw']; exact hvS
          simpa [Finset.card_pair huv] using Finset.card_le_card hsub
        have hS_mem : compVerts C ∈ edgeSupersetSubsets s(u, v) :=
          mem_edgeSupersetSubsets_iff.mpr ⟨⟨u, huS⟩, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        have ha1 : alpha (compVerts C) = 1 := by simp [alpha, hS_K, hS_card]
        have hsum_a : (1 : ℝ) ≤ ∑ S ∈ edgeSupersetSubsets s(u, v), alpha S := by
          rw [← ha1]
          exact Finset.single_le_sum (fun S _ ↦ by dsimp [alpha]; split_ifs <;> norm_num) hS_mem
        have hb_nn : 0 ≤ ∑ w ∈ s(u, v).toFinset, beta s(u, v) w :=
          Finset.sum_nonneg fun w _ ↦ by
            rcases hx01 w with h | h <;> simp [beta, h]
        linarith
  · rw [dualLPObj]
    have hbeta0 : ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      rcases hx01 w with h | h <;> simp [beta, h]
    have hK_sub : K.filter (fun S ↦ 2 ≤ S.card) ⊆
        (nonemptySubsets V).filter (fun S ↦ 2 ≤ S.card) := fun S hS ↦ by
      obtain ⟨_, hS2⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨mem_nonemptySubsets_iff.mpr (Finset.card_pos.mp (by omega)), hS2⟩
    have halpha_sum : (∑ S ∈ (nonemptySubsets V).filter (fun S ↦ 2 ≤ S.card),
        ((S.card : ℝ) - 1) * alpha S) = ∑ S ∈ K, ((S.card : ℝ) - 1) := by
      rw [← Finset.sum_subset hK_sub]
      · have hK_eq : ∑ S ∈ K.filter (fun S ↦ 2 ≤ S.card), ((S.card : ℝ) - 1) * alpha S =
            ∑ S ∈ K.filter (fun S ↦ 2 ≤ S.card), ((S.card : ℝ) - 1) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          obtain ⟨hSK, hS2⟩ := Finset.mem_filter.mp hS
          simp [alpha, hSK, hS2]
        rw [hK_eq]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hSK hnot ↦ ?_
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hSK
        obtain ⟨x₀, hx₀⟩ := C.exists_rep
        have hpos : 1 ≤ (compVerts C).card :=
          Finset.card_pos.mpr ⟨x₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.2, hx₀⟩⟩
        have hlt2 : ¬ 2 ≤ (compVerts C).card := fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hSK, h2⟩)
        have hcard1 : (compVerts C).card = 1 := by omega
        simp [hcard1]
      · intro S hS hnot
        have hS2 := (Finset.mem_filter.mp hS).2
        have hnK : S ∉ K := fun hSK ↦ hnot (Finset.mem_filter.mpr ⟨hSK, hS2⟩)
        simp [alpha, hnK]
    have hcomp_inj : Function.Injective compVerts := by
      intro C₁ C₂ hEq
      obtain ⟨p, hp⟩ := C₁.exists_rep
      have hp_mem : p.1 ∈ compVerts C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hp⟩
      rw [hEq] at hp_mem
      obtain ⟨_, hp2⟩ := (Finset.mem_filter.mp hp_mem).2
      exact hp.symm.trans hp2
    have hdisj_verts : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ →
        Disjoint (compVerts C₁) (compVerts C₂) := by
      intro C₁ C₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hv₁).2
      obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
      exact hne (h1.symm.trans h2)
    have hsum_card : ∑ C : H.ConnectedComponent, (compVerts C).card = V₀ᶜ.card := by
      rw [← Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hdisj_verts C₁ C₂ hne)]
      congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compVerts, Finset.mem_filter,
        Finset.mem_compl]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨H.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩⟩
    have hK_eq_C : ∑ S ∈ K, ((S.card : ℝ) - 1) =
        ∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1) :=
      Finset.sum_image fun C₁ _ C₂ _ hEq ↦ hcomp_inj hEq
    have hcompl_card : V₀ᶜ.card + V₀.card = Fintype.card V := Finset.card_compl_add_card V₀
    have hrem_card : remainingComponents G V₀ = Fintype.card H.ConnectedComponent := by
      rw [remainingComponents_def, Nat.card_eq_fintype_card]
    have hphi_eq : (phi G x : ℝ) =
        ∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1) := by
      have h1 : (∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1)) =
          (∑ C : H.ConnectedComponent, ((compVerts C).card : ℝ)) -
            (Fintype.card H.ConnectedComponent : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have h2 : (∑ C : H.ConnectedComponent, ((compVerts C).card : ℝ)) =
          (Fintype.card V : ℝ) - (V₀.card : ℝ) := by
        have hcast : (∑ C : H.ConnectedComponent, (compVerts C).card : ℝ) = (V₀ᶜ.card : ℝ) := by
          exact_mod_cast hsum_card
        have hcast2 : (V₀ᶜ.card : ℝ) + (V₀.card : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hcompl_card
        linarith
      have hnat := phi_add_remainingComponents_eq G x
      have hreal : (phi G x : ℝ) + (remainingComponents G V₀ : ℝ) + (V₀.card : ℝ) =
          (Fintype.card V : ℝ) := by exact_mod_cast hnat
      have hrem : (remainingComponents G V₀ : ℝ) = (Fintype.card H.ConnectedComponent : ℝ) := by
        exact_mod_cast hrem_card
      linarith
    linarith [hbeta0, halpha_sum, hK_eq_C, hphi_eq]

/-- Dual LP optimality equality (`\eqref{eq:dualLP}`): for `x ∈ {0,1}^V`, the infimal value of
the dual LP equals `Φ(x)`. -/
theorem dualLP_sInf_eq_phi {G : SimpleGraph V} {x : V → ℝ} (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    let D := (fun p : (Finset V → ℝ) × (Sym2 V → V → ℝ) ↦ dualLPObj G x p.1 p.2) ''
      {p | IsDualLPFeasible G p.1 p.2}
    D.Nonempty ∧ BddBelow D ∧ sInf D = (phi G x : ℝ) ∧
      ∃ (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ),
        IsDualLPFeasible G alpha beta ∧ dualLPObj G x alpha beta = (phi G x : ℝ) := by
  intro D
  obtain ⟨alpha, beta, hfeas, hobj⟩ := dualLP_canonical_opt hx01
  obtain ⟨y₀, hy₀, hy₀_obj⟩ := isTreeLP_attained_by_spanningForest hx01
  have hne : D.Nonempty := ⟨dualLPObj G x alpha beta, (alpha, beta), hfeas, rfl⟩
  have hlow : ∀ d ∈ D, (phi G x : ℝ) ≤ d := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact hy₀_obj ▸ treeLP_weak_duality hy₀ hab
  have hbdd : BddBelow D := ⟨(phi G x : ℝ), hlow⟩
  have hleast : IsLeast D (phi G x : ℝ) := ⟨⟨(alpha, beta), hfeas, hobj⟩, hlow⟩
  exact ⟨hne, hbdd, hleast.csInf_eq, alpha, beta, hfeas, hobj⟩

/-- Strong LP duality via `LinearProgramming.StrongDuality`: whenever `x ≤ 1` pointwise, the
infimal objective value of `\eqref{eq:dualLP}` equals the supremal objective value of
`IsTreeLPFeasible`. -/
theorem dualLP_sInf_eq_treeLP_sSup_of_le_one {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ v : V, x v ≤ 1) :
    sInf ((fun p : (Finset V → ℝ) × (Sym2 V → V → ℝ) ↦ dualLPObj G x p.1 p.2) ''
        {p | IsDualLPFeasible G p.1 p.2}) =
      sSup (treeLPObj G '' {y : Sym2 V → ℝ | IsTreeLPFeasible G x y}) := by
  classical
  let A : Matrix (Sym2 V) (Finset V ⊕ (Sym2 V × V)) ℝ := Matrix.of fun e j ↦ match j with
    | .inl S => if e ∈ graphEdges G ∧ S ∈ nonemptySubsets V ∧ 2 ≤ S.card ∧ e.toFinset ⊆ S
        then 1 else 0
    | .inr pw => if e ∈ graphEdges G ∧ e = pw.1 ∧ pw.2 ∈ pw.1 then 1 else 0
  let b : Sym2 V → ℝ := fun e ↦ if e ∈ graphEdges G then 1 else 0
  let c : Finset V ⊕ (Sym2 V × V) → ℝ := fun j ↦ match j with
    | .inl S => if S ∈ nonemptySubsets V ∧ 2 ≤ S.card then (S.card : ℝ) - 1 else 0
    | .inr pw => if pw.1 ∈ graphEdges G ∧ pw.2 ∈ pw.1 then 1 - x pw.2 else 0
  have hb_dot : ∀ y : Sym2 V → ℝ, b ⬝ᵥ y = treeLPObj G y := fun y ↦ by
    rw [dotProduct, treeLPObj_def]
    simp_rw [b, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  have hc_dot : ∀ z : Finset V ⊕ (Sym2 V × V) → ℝ,
      c ⬝ᵥ z = dualLPObj G x (fun S ↦ z (.inl S)) (fun e w ↦ z (.inr (e, w))) := fun z ↦ by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, dualLPObj]
    congr 1
    · simp only [c, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl
    · simp only [c, ite_mul, zero_mul]
      have hite : ∀ e : Sym2 V,
          (∑ w : V, if e ∈ graphEdges G ∧ w ∈ e then (1 - x w) * z (.inr (e, w)) else 0) =
            if e ∈ graphEdges G then
              ∑ w : V, if w ∈ e then (1 - x w) * z (.inr (e, w)) else 0 else 0 := fun e ↦ by
        by_cases he : e ∈ graphEdges G <;> simp [he]
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp) fun e _ ↦ ?_
      exact Finset.sum_congr (by ext w; simp [Sym2.mem_toFinset]) fun _ _ ↦ rfl
  have hAz : ∀ z (e : Sym2 V), e ∈ graphEdges G →
      (A *ᵥ z) e = ∑ S ∈ edgeSupersetSubsets e, z (.inl S) +
        ∑ w ∈ e.toFinset, z (.inr (e, w)) := fun z e he ↦ by
    rw [Matrix.mulVec]
    change dotProduct (A e) z = _
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · simp only [A, Matrix.of_apply, ite_mul, one_mul, zero_mul, he, true_and]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSupersetSubsets_iff,
        mem_nonemptySubsets_iff]
      constructor
      · rintro ⟨hSne, _, hsub⟩
        exact ⟨hSne, fun w hw ↦ hsub (Sym2.mem_toFinset.mpr hw)⟩
      · intro hS
        have h2 := two_le_card_of_mem_edgeSupersetSubsets he (mem_edgeSupersetSubsets_iff.mpr hS)
        exact ⟨hS.1, h2, fun w hw ↦ hS.2 w (Sym2.mem_toFinset.mp hw)⟩
    · simp only [A, Matrix.of_apply, ite_mul, one_mul, zero_mul, he, true_and]
      rw [Finset.sum_eq_single e]
      · rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext w; simp [Sym2.mem_toFinset]) fun _ _ ↦ rfl
      · intro e' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ e) h
  have hATy_inl : ∀ y (S : Finset V), S ∈ nonemptySubsets V → 2 ≤ S.card →
      (Aᵀ *ᵥ y) (.inl S) = ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e := by
    intro y S hSne hS2
    rw [Matrix.mulVec]
    change dotProduct (Aᵀ (.inl S)) y = _
    simp only [dotProduct, Matrix.transpose_apply, A, Matrix.of_apply, hSne, hS2,
      true_and, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  have hATy_inr : ∀ y (e : Sym2 V) (w : V), e ∈ graphEdges G → w ∈ e →
      (Aᵀ *ᵥ y) (.inr (e, w)) = y e := fun y e w he hw ↦ by
    rw [Matrix.mulVec]
    change dotProduct (Aᵀ (.inr (e, w))) y = _
    simp only [dotProduct, Matrix.transpose_apply, A, Matrix.of_apply, hw, and_true]
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro e' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hD_to_P : ∀ (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ),
      IsDualLPFeasible G alpha beta →
      ∃ z, LinearProgramming.IsIneqPrimalFeasible A b z ∧ c ⬝ᵥ z = dualLPObj G x alpha beta := by
    intro alpha beta hd
    let z : Finset V ⊕ (Sym2 V × V) → ℝ := fun j ↦ match j with
      | .inl S => if S ∈ nonemptySubsets V ∧ 2 ≤ S.card then alpha S else 0
      | .inr pw => if pw.1 ∈ graphEdges G ∧ pw.2 ∈ pw.1 then beta pw.1 pw.2 else 0
    refine ⟨z, ⟨fun e ↦ ?_, ?_⟩, ?_⟩
    · by_cases he : e ∈ graphEdges G
      · have hb1 : b e = 1 := by simp only [b, he, ↓reduceIte]
        rw [hb1, hAz z e he]
        have hS : ∑ S ∈ edgeSupersetSubsets e, z (.inl S) =
            ∑ S ∈ edgeSupersetSubsets e, alpha S := Finset.sum_congr rfl fun S hS ↦ by
          have hSne := mem_nonemptySubsets_iff.mpr (mem_edgeSupersetSubsets_iff.mp hS).1
          have h2 := two_le_card_of_mem_edgeSupersetSubsets he hS
          simp only [z, hSne, h2, and_self, ↓reduceIte]
        have hW : ∑ w ∈ e.toFinset, z (.inr (e, w)) = ∑ w ∈ e.toFinset, beta e w :=
          Finset.sum_congr rfl fun w hw ↦ by
            simp only [z, he, Sym2.mem_toFinset.mp hw, and_self, ↓reduceIte]
        rw [hS, hW]
        exact hd.2.2 e he
      · have hb0 : b e = 0 := by simp only [b, he, ↓reduceIte]
        have hAz0 : (A *ᵥ z) e = 0 := by
          rw [Matrix.mulVec]
          change dotProduct (A e) z = 0
          rw [dotProduct, Fintype.sum_sum_type]
          simp only [A, Matrix.of_apply, he, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
            add_zero]
        linarith
    · rintro (S | pw)
      · dsimp [z]; split_ifs with h
        · exact hd.1 S h.1 h.2
        · exact le_rfl
      · dsimp [z]; split_ifs with h
        · exact hd.2.1 pw.1 h.1 pw.2 h.2
        · exact le_rfl
    · rw [hc_dot, dualLPObj]
      congr 1
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        obtain ⟨hSne, h2⟩ := Finset.mem_filter.mp hS
        simp only [z, hSne, h2, and_self, ↓reduceIte]
      · refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [z, he, Sym2.mem_toFinset.mp hw, and_self, ↓reduceIte]
  have hT_to_Y : ∀ y' : Sym2 V → ℝ, IsTreeLPFeasible G x y' →
      ∃ y, LinearProgramming.IsIneqDualFeasible A c y ∧ b ⬝ᵥ y = treeLPObj G y' := by
    intro y' hy'
    let y : Sym2 V → ℝ := fun e ↦ if e ∈ graphEdges G then y' e else 0
    refine ⟨y, ⟨?_, fun e ↦ ?_⟩, ?_⟩
    · rintro (S | ⟨e, w⟩)
      · by_cases hS : S ∈ nonemptySubsets V ∧ 2 ≤ S.card
        · rw [hATy_inl y S hS.1 hS.2]
          have hsub : ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y e =
              ∑ e ∈ (graphEdges G).filter (fun e ↦ e.toFinset ⊆ S), y' e :=
            Finset.sum_congr rfl fun e he ↦ by
              simp only [y, (Finset.mem_filter.mp he).1, ↓reduceIte]
          rw [hsub]
          have hcS : c (.inl S) = (S.card : ℝ) - 1 := by
            simp only [c, hS.1, hS.2, and_self, ↓reduceIte]
          rw [hcS]
          exact hy'.2.2 S hS.2
        · have hc0 : c (.inl S) = 0 := by simp only [c, hS, ↓reduceIte]
          have hAT0 : (Aᵀ *ᵥ y) (.inl S) = 0 := by
            rw [Matrix.mulVec]
            change dotProduct (Aᵀ (.inl S)) y = 0
            rw [dotProduct]
            refine Finset.sum_eq_zero fun e _ ↦ ?_
            have hnot : ¬ (e ∈ graphEdges G ∧ S ∈ nonemptySubsets V ∧ 2 ≤ S.card ∧
                e.toFinset ⊆ S) := fun ⟨_, h1, h2, _⟩ ↦ hS ⟨h1, h2⟩
            simp only [Matrix.transpose_apply, A, Matrix.of_apply, hnot, ↓reduceIte, zero_mul]
          linarith
      · by_cases hew : e ∈ graphEdges G ∧ w ∈ e
        · rw [hATy_inr y e w hew.1 hew.2]
          have hcW : c (.inr (e, w)) = 1 - x w := by
            simp only [c, hew.1, hew.2, and_self, ↓reduceIte]
          rw [hcW]
          have hye : y e = y' e := by simp only [y, hew.1, ↓reduceIte]
          rw [hye]
          exact hy'.2.1 e hew.1 w hew.2
        · have hc0 : c (.inr (e, w)) = 0 := by simp only [c, hew, ↓reduceIte]
          have hAT0 : (Aᵀ *ᵥ y) (.inr (e, w)) = 0 := by
            rw [Matrix.mulVec]
            change dotProduct (Aᵀ (.inr (e, w))) y = 0
            rw [dotProduct]
            refine Finset.sum_eq_zero fun e' _ ↦ ?_
            have hnot : ¬ (e' ∈ graphEdges G ∧ e' = e ∧ w ∈ e) := fun ⟨h0, h1, h2⟩ ↦
              hew ⟨h1 ▸ h0, h2⟩
            simp only [Matrix.transpose_apply, A, Matrix.of_apply, hnot, ↓reduceIte, zero_mul]
          linarith
    · dsimp [y]; split_ifs with he
      · exact hy'.1 e he
      · exact le_rfl
    · rw [hb_dot, treeLPObj_def]
      exact Finset.sum_congr rfl fun e he ↦ by simp only [y, he, ↓reduceIte]
  obtain ⟨z₀, hz₀, _⟩ := hD_to_P _ _ isDualLPFeasible_one
  obtain ⟨y₀, hy₀, _⟩ := hT_to_Y 0 (isTreeLPFeasible_zero hx)
  have hstrong := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
    ⟨z₀, hz₀⟩ ⟨y₀, hy₀⟩
  have hsetP :
      ((fun p : (Finset V → ℝ) × (Sym2 V → V → ℝ) ↦ dualLPObj G x p.1 p.2) ''
        {p | IsDualLPFeasible G p.1 p.2}) =
      ((c ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible A b z}) := by
    ext r; constructor
    · rintro ⟨⟨a, bt⟩, hab, rfl⟩
      obtain ⟨z, hz, hEq⟩ := hD_to_P a bt hab
      exact ⟨z, hz, hEq⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(fun S ↦ z (.inl S), fun e w ↦ z (.inr (e, w))), ⟨?_, ?_, ?_⟩, (hc_dot z).symm⟩
      · intro S _ _; exact hz.nonneg _
      · intro e _ w _; exact hz.nonneg _
      · intro e he
        rw [← hAz z e he]
        have hb1 : b e = 1 := by simp only [b, he, ↓reduceIte]
        simpa only [hb1] using hz.le_mulVec e
  have hsetD :
      (treeLPObj G '' {y' : Sym2 V → ℝ | IsTreeLPFeasible G x y'}) =
      ((b ⬝ᵥ ·) '' {y | LinearProgramming.IsIneqDualFeasible A c y}) := by
    ext r; constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨y, hy, hEq⟩ := hT_to_Y y' hy'
      exact ⟨y, hy, hEq⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ⟨fun e _ ↦ hy.nonneg e, ?_, ?_⟩, (hb_dot y).symm⟩
      · intro e he w hw
        have hcW : c (.inr (e, w)) = 1 - x w := by simp only [c, he, hw, and_self, ↓reduceIte]
        have hle := hy.le (.inr (e, w))
        rwa [hATy_inr y e w he hw, hcW] at hle
      · intro S hS2
        have hSne : S ∈ nonemptySubsets V :=
          mem_nonemptySubsets_iff.mpr (Finset.card_pos.mp (by omega))
        have hcS : c (.inl S) = (S.card : ℝ) - 1 := by
          simp only [c, hSne, hS2, and_self, ↓reduceIte]
        have hle := hy.le (.inl S)
        rwa [hATy_inl y S hSne hS2, hcS] at hle
  rw [hsetP, hsetD, hstrong]

end TreeDualLP

end Papers.arxiv_2602_04984
